import Coconut.G2TargetPrefix
import Coconut.G2CarrierRecovery

/-!
# A fixed NoPE loader with the WAIT transition

The two readers and both clock layers keep their order. After the clocks,
each target group and each loader group is conjugated by the same five
exchanges, then gated within its original layer. The common linear commit
uses the actual results of the clocks. The depth is G + 5.

* `readySquare` provides simultaneous space for READY, the old program,
  the five auxiliary cells and a disjoint target bank of W + 2 cells.
* `run_dormant` permits new latch and seed values on output.
  `feedback_dormant` relates proposals on the permuted final input.
* `ordinary_wait`, `commit_wait`, `wait_no_pulse` and
  `capture_after_wait` use this table. The physical path starts at
  an actual RESET on the same word, with a prepared caller state.
* `from_empty_kv_with` and `from_empty_kv` require target silence
  on zero target and workspace cells. The reserve satisfies this check.
  The latter theorem proves the empty-word pulse and nonempty setup.
* `target_transfer` consumes a checked target program output. Wiring
  that program, restoring the target, implementing final cleanup, and
  proving reachability of every READY call remain separate obligations.
-/

/-! ## The five exchanges and the target bank -/

namespace Coconut.G2WaitCommit
noncomputable section
open C7DeployedLayout
open C7R9Network (width)
variable {p d k : ℕ} {L : NoPELayout.Layout p}

/-- Beyond the relocated circuit, reserve five exchanged clock cells and
then a bank of k further coordinates. -/
abbrev Room (d k : ℕ) {p : ℕ} (L : NoPELayout.Layout p) :=
  (5+k)+(width d-205) ≤ NoPELayout.workCount L

def clk (L : NoPELayout.Layout p) (i : Fin 5) : Fin p :=
  Initialization.slot L.base ⟨10+i.val,by omega⟩

def aux (room : Room d k L) (i : Fin 5) : Fin p := extraAt room (i.castAdd k)

def sh (room : Room d k L) (j : Fin k) : Fin p := extraAt room (Fin.natAdd 5 j)

theorem clk_val (L : NoPELayout.Layout p) (i : Fin 5) : (clk L i).val=10+i.val := rfl

theorem aux_val (room : Room d k L) (i : Fin 5) :
    (aux room i).val=NoPELayout.workStart L+(width d-205+i.val) := rfl

theorem sh_val (room : Room d k L) (j : Fin k) :
    (sh room j).val=NoPELayout.workStart L+(width d-205+(5+j.val)) := rfl

theorem clk_lt (L : NoPELayout.Layout p) (i : Fin 5) :
    (clk L i).val < NoPELayout.workStart L := by
  have h : 75 ≤ NoPELayout.workStart L := NoPELayout.firstWork_high L
  rw [clk_val]; omega

theorem aux_ge (room : Room d k L) (i : Fin 5) : NoPELayout.workStart L ≤ (aux room i).val :=
  Nat.le_add_right ..

theorem sh_ge (room : Room d k L) (j : Fin k) : NoPELayout.workStart L ≤ (sh room j).val :=
  Nat.le_add_right ..

theorem clk_injective (L : NoPELayout.Layout p) : Function.Injective (clk L) := by
  intro i j eq
  have h := congrArg Fin.val eq
  rw [clk_val,clk_val] at h
  exact Fin.ext (by omega)

theorem aux_injective (room : Room d k L) : Function.Injective (aux room) := by
  intro i j eq
  have h := congrArg Fin.val eq
  rw [aux_val,aux_val] at h
  exact Fin.ext (by omega)

theorem sh_injective (room : Room d k L) : Function.Injective (sh room) := by
  intro i j eq
  have h := congrArg Fin.val eq
  rw [sh_val,sh_val] at h
  exact Fin.ext (by omega)

theorem clk_ne_aux (room : Room d k L) (i j : Fin 5) : clk L i ≠ aux room j := by
  intro eq
  exact (not_lt_of_ge (aux_ge room j)) (eq ▸ clk_lt L i)

theorem clk_ne_sh (room : Room d k L) (i : Fin 5) (j : Fin k) : clk L i ≠ sh room j := by
  intro eq
  exact (not_lt_of_ge (sh_ge room j)) (eq ▸ clk_lt L i)

theorem aux_ne_sh (room : Room d k L) (i : Fin 5) (j : Fin k) : aux room i ≠ sh room j := by
  intro eq
  have h := congrArg Fin.val eq
  rw [aux_val,sh_val] at h
  omega

theorem aux_off (fit : Fits d L) (room : Room d k L) (i : Fin 5) :
    ¬∃ j, move fit j=aux room i :=
  fun ⟨j,eq⟩ => extra_disjoint fit room (i.castAdd k) j eq.symm

theorem sh_off (fit : Fits d L) (room : Room d k L) (i : Fin k) :
    ¬∃ j, move fit j=sh room i :=
  fun ⟨j,eq⟩ => extra_disjoint fit room (Fin.natAdd 5 i) j eq.symm

variable (room : Room d k L)
open Classical in
private def switch (b : Fin p) : Fin p :=
  if hc : ∃ i, clk L i=b then aux room (Classical.choose hc)
  else if ha : ∃ i, aux room i=b then clk L (Classical.choose ha)
  else b

private theorem switch_clk (i : Fin 5) : switch room (clk L i)=aux room i := by
  have h : ∃ j, clk L j=clk L i := ⟨i,rfl⟩
  rw [switch,dif_pos h,(clk_injective L) (Classical.choose_spec h)]

private theorem switch_aux (i : Fin 5) : switch room (aux room i)=clk L i := by
  have hc : ¬∃ j, clk L j=aux room i := fun ⟨j,eq⟩ => clk_ne_aux room j i eq
  have ha : ∃ j, aux room j=aux room i := ⟨i,rfl⟩
  rw [switch,dif_neg hc,dif_pos ha,(aux_injective room) (Classical.choose_spec ha)]

private theorem switch_other (b : Fin p) (hc : ∀ i, b≠clk L i) (ha : ∀ i, b≠aux room i) :
    switch room b=b := by
  rw [switch,dif_neg (fun ⟨i,eq⟩ => hc i eq.symm),dif_neg (fun ⟨i,eq⟩ => ha i eq.symm)]

private theorem twice (b : Fin p) : switch room (switch room b)=b := by
  by_cases hc : ∃ i, b=clk L i
  · obtain ⟨i,rfl⟩ := hc; rw [switch_clk,switch_aux]
  by_cases ha : ∃ i, b=aux room i
  · obtain ⟨i,rfl⟩ := ha; rw [switch_aux,switch_clk]
  have eq := switch_other room b (by simpa using hc) (by simpa using ha)
  rw [eq,eq]

/-- Simultaneously exchange the five disjoint clock-auxiliary pairs. -/
def perm : Equiv.Perm (Fin p) where
  toFun := switch room
  invFun := switch room
  left_inv := twice room
  right_inv := twice room

@[simp] theorem perm_clk (i : Fin 5) : perm room (clk L i)=aux room i := switch_clk room i
@[simp] theorem perm_aux (i : Fin 5) : perm room (aux room i)=clk L i := switch_aux room i
@[simp] theorem perm_perm (b : Fin p) : perm room (perm room b)=b := twice room b

theorem perm_other (b : Fin p) (hc : ∀ i, b≠clk L i) (ha : ∀ i, b≠aux room i) :
    perm room b=b := switch_other room b hc ha

@[simp] theorem perm_sh (i : Fin k) : perm room (sh room i)=sh room i :=
  perm_other room _ (fun j => (clk_ne_sh room j i).symm) (fun j => (aux_ne_sh room j i).symm)

def turn (x : Vec p) : Vec p := x ∘ perm room

@[simp] theorem turn_clk (x : Vec p) (i : Fin 5) : turn room x (clk L i)=x (aux room i) :=
  congrArg x (perm_clk room i)
@[simp] theorem turn_aux (x : Vec p) (i : Fin 5) : turn room x (aux room i)=x (clk L i) :=
  congrArg x (perm_aux room i)
@[simp] theorem turn_sh (x : Vec p) (j : Fin k) : turn room x (sh room j)=x (sh room j) :=
  congrArg x (perm_sh room j)

@[simp] theorem turn_turn (x : Vec p) : turn room (turn room x)=x := by
  funext b
  exact congrArg x (perm_perm room b)

theorem turn_fixed (x : Vec p) (hz : ∀ i, x (clk L i)=0) (ha : ∀ i, x (aux room i)=0) :
    turn room x=x := by
  funext b
  by_cases hc : ∃ i, b=clk L i
  · obtain ⟨i,rfl⟩ := hc; rw [turn_clk,ha,hz]
  by_cases he : ∃ i, b=aux room i
  · obtain ⟨i,rfl⟩ := he; rw [turn_aux,hz,ha]
  exact congrArg x (perm_other room b (by simpa using hc) (by simpa using he))

theorem turn_norm (x : Vec p) : WaitNorm.squareSum (turn room x) = WaitNorm.squareSum x :=
  Equiv.sum_comp (perm room) (fun i => x i ^ 2)

end
end Coconut.G2WaitCommit

/-! ## Space for READY and the embedded program -/

namespace Coconut.G2WaitCommit

open C7DeployedLayout

/-- Choose the persistent regions first. The additional reserve is large
enough for the five clock cells and W+2 further cells, as well as the
full READY bound after increasing the number of controls. -/
def readyShape (s : Shape) (W : ℕ) : Shape :=
  let t : Shape := {s with
    controls := max 11 s.controls
    controls_ge := (by decide : 9 ≤ 11).trans (le_max_left ..)}
  {t with reserve := max s.reserve (max (5+(W+2)) t.workStart)}

theorem readyShape_regions (s : Shape) (W : ℕ) :
    let t := readyShape s W
    t.states=s.states ∧ t.controls=max 11 s.controls ∧ t.digital=s.digital ∧
      t.shadow=s.shadow ∧ t.analog=s.analog := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem readyShape_reserve (s : Shape) (W : ℕ) :
    let t := readyShape s W
    s.reserve ≤ t.reserve ∧ 5+(W+2) ≤ t.reserve ∧ t.workStart ≤ t.reserve := by
  exact ⟨le_max_left ..,(le_max_left ..).trans (le_max_right ..),
    (le_max_right ..).trans (le_max_right ..)⟩

section Square
variable (d W : ℕ) (s : Shape) (root : ℕ) (hr : rootBound d (readyShape s W) ≤ root)
local notation "T" => readyShape s W
local notation "L" => squareLayout d T root hr

private theorem ready_work : NoPELayout.workStart L ≤ NoPELayout.workCount L := by
  have hw := (square_work d T root hr).1
  have reserve := (readyShape_reserve s W).2.2
  have eq : NoPELayout.workStart L=Shape.workStart T := rfl
  omega

/-- The concrete READY layout uses exactly the square deployment reader
that supplies the capacity for the original C.7 address embedding. -/
def readySquare : ReadySlots.Layout (root*root) where
  base := {
    base := L
    controls_ge := le_max_left ..
    work_ge := by
      have h : 75 ≤ NoPELayout.workStart L := NoPELayout.firstWork_high L
      exact (by omega : 10 ≤ NoPELayout.workStart L).trans (ready_work d W s root hr)
  }
  room := ready_work d W s root hr

theorem readySquare_base : (readySquare d W s root hr).base.base=L := rfl

theorem readySquare_fits : Fits d (readySquare d W s root hr).base.base :=
  square_fits d T root hr

theorem readySquare_room : Room d (W+2) (readySquare d W s root hr).base.base :=
  (Nat.add_le_add_right (readyShape_reserve s W).2.1 _).trans (square_work d T root hr).1

end Square

theorem sh_not_shadow {p d k : ℕ} (R : ReadySlots.Layout p) (room : Room d k R.base.base)
    (j : Fin k) : ¬ReadySlots.Shadow R (sh room j) :=
  fun h => (not_lt_of_ge (sh_ge room j)) (ReadySlots.shadow_before R _ h)

theorem aux_not_shadow {p d k : ℕ} (R : ReadySlots.Layout p) (room : Room d k R.base.base)
    (i : Fin 5) : ¬ReadySlots.Shadow R (aux room i) :=
  fun h => (not_lt_of_ge (aux_ge room i)) (ReadySlots.shadow_before R _ h)

end Coconut.G2WaitCommit

/-! ## A single rational gated group -/

namespace Coconut.G2WaitCommit

open FiniteCircuit (basis dot dot_smul dot_sub dot_neg dot_basis dot_zero)
open UnifiedMask (budget row_bound)

variable {p w : ℕ}

private def delta (g : Groups.Group p w) (j : Fin p) : Fin p → ℚ := g.A j - basis j
private def masked (i : Fin p) (f : Fin p → ℚ) : Fin p → ℚ := f - budget f • basis i

/-- The first two banks recover the signed linear correction when the
gate is off. The last bank contains the original nonlinear rows. -/
def gate (i : Fin p) (g : Groups.Group p w) : Groups.Group p (p+p+w) where
  A := basis
  C := Fin.append (Fin.append (fun j => masked i (delta g j)) (fun j => masked i (-delta g j)))
    (fun k => masked i (g.C k))
  D j := Fin.append (Fin.append (basis j) (-basis j)) (g.D j)

private theorem combine {a b : ℕ} (f : Fin a → ℚ) (g : Fin b → ℚ) (x : Vec (a+b)) :
    dot (Fin.append f g) x =
      dot f (fun j => x (j.castAdd b)) + dot g (fun k => x (Fin.natAdd a k)) := by
  simp only [dot,Fin.sum_univ_add,Fin.append_left,Fin.append_right]

private theorem gate_row (i : Fin p) (g : Groups.Group p w) (x : Vec p) (j : Fin p) :
    Groups.eval (gate i g) x j = x j +
      ((relu (dot (masked i (delta g j)) x) - relu (dot (masked i (-delta g j)) x)) +
       dot (g.D j) (fun k => relu (dot (masked i (g.C k)) x))) := by
  change dot (basis j) x + dot ((gate i g).D j) (fun k => relu (dot ((gate i g).C k) x)) = _
  simp only [gate,combine,Fin.append_left,Fin.append_right,dot_basis,dot_neg,sub_eq_add_neg]

private theorem masked_off (i : Fin p) (f : Fin p → ℚ) (x : Vec p) (off : x i=0) :
    dot (masked i f) x = dot f x := by simp [masked,off]

private theorem masked_on (i : Fin p) (f : Fin p → ℚ) (x : Vec p) (on_ : x i=1)
    (box : WaitClock.Box x) : dot (masked i f) x ≤ 0 := by
  simp only [masked,dot_sub,dot_smul,dot_basis,on_,mul_one]
  exact sub_nonpos.mpr ((le_abs_self _).trans (row_bound f x box))

theorem gate_off (i : Fin p) (g : Groups.Group p w) (x : Vec p) (off : x i=0) :
    Groups.eval (gate i g) x = Groups.eval g x := by
  funext j
  rw [gate_row]
  simp only [masked_off i _ x off,dot_neg,relu_sub_neg,delta,dot_sub,dot_basis]
  let y := dot (g.D j) (fun k => relu (dot (g.C k) x))
  change x j + (dot (g.A j) x - x j + y) = dot (g.A j) x + y
  ring

theorem gate_on (i : Fin p) (g : Groups.Group p w) (x : Vec p) (on_ : x i=1)
    (box : WaitClock.Box x) : Groups.eval (gate i g) x=x := by
  funext j
  rw [gate_row]
  simp only [relu_of_nonpos (masked_on i _ x on_ box),sub_self,zero_add]
  simp [dot]

theorem gate_preserve (i : Fin p) (g : Groups.Group p w) (x : Vec p) (j : Fin p)
    (A : g.A j=basis j) (D : g.D j=0) : Groups.eval (gate i g) x j=x j := by
  rw [gate_row,D,dot_zero]
  simp [delta,A]

end Coconut.G2WaitCommit

/-! ## The original commit on cleared work registers -/

namespace Coconut.G2WaitCommit
noncomputable section
open C7DeployedLayout G2TerminalTransport G2DeployedParameters FiniteCircuit
open C7R9Network (Program width)
open Groups (Group)
open private Coconut.C7R9Merge.padFront Coconut.C7R9Merge.combine
  Coconut.C7R9Merge.combine_eval Coconut.C7R9Merge.padFront_eval from Coconut.C7FixedTrialToRecords
set_option maxRecDepth 7500
set_option maxHeartbeats 900000
set_option quotPrecheck false

variable {p d r s : ℕ} {L : NoPELayout.Layout p} (fit : Fits d L) (pr : Program d r s)
local notation "b" => C7R9Tap.base d
local notation "tail" => C7R9Outer.pad b

theorem old_off (i : Fin p) (off : ¬∃ j, move fit j=i) :
    (commit fit pr).A i=basis i := by
  simp only [commit_A,rawCommit,compileGroup,dif_neg off]

theorem ordinary_off (g : Group p (hidden d r s)) (hg : g∈rawOrdinary fit pr)
    (i : Fin p) (off : ¬∃ j, move fit j=i) : g.A i=basis i ∧ g.D i=0 := by
  obtain ⟨row,_,rfl⟩ := List.mem_map.mp hg
  simp only [compileGroup,dif_neg off,and_self]

private theorem last_form : baseCommit pr = Coconut.C7R9Merge.padFront (C7R9Guard.H b)
    (Coconut.C7R9Merge.combine tail (2+r+s) pr.release) := by
  unfold baseCommit
  simp [C7R9Network.rows,C7R9Join.rows,C7R9Merge.rowsPadded,C7R9Merge.rows]
  rfl

private theorem first_only (x : Vec b) :
    Groups.eval (baseCommit pr) (C7R9Network.stored d x 0)=C7R9Network.stored d x 0 := by
  have stored : C7R9Network.stored d x 0 =
      Fin.append x (Fin.append (0 : Vec b) (Fin.append (0 : Vec b) (0 : Vec tail))) := by
    simp only [C7R9Network.stored,C7R9Guard.embed,ite_self]
    rfl
  have zero : qmul pr.release (0 : Vec b) = 0 := by funext i; simp [qmul]
  rw [last_form,stored]
  erw [Coconut.C7R9Merge.padFront_eval,Coconut.C7R9Merge.combine_eval,zero,add_zero,add_zero]

/-- When all compiler work is zero, the mapped second and third merge banks
are empty. The old commit passes the whole physical vector unchanged. -/
theorem clean_commit (v : Vec p) (clean : ∀ i : Fin p, NoPELayout.workStart L ≤ i.val → v i=0) :
    qmul (commit fit pr).A v=v := by
  let x : Vec b := fun i => v (move fit (i.castAdd (b+(b+tail))))
  have bound : 205≤b := by have := C7R9ReadyLayout.reader_room d; unfold C7R9Tap.base; omega
  have front : v ∘ move fit = C7R9Network.stored d x 0 := by
    rw [C7R9Network.no_scratch]
    funext j
    refine Fin.addCases (fun i => (Fin.append_left x (0:Vec (b+(b+tail))) i).symm)
      (fun i => ?_) j
    rw [Fin.append_right]
    apply clean
    erw [move_val]; unfold address
    have high : 205≤(Fin.natAdd b i).val := by change 205≤b+i.val; omega
    split_ifs <;> omega
  funext i
  by_cases hit : ∃ j,move fit j=i
  · obtain ⟨j,rfl⟩ := hit
    have h := compile_on (move fit) (baseCommit pr) v j
    change Groups.eval (rawCommit fit pr) v (move fit j)=_ at h
    have identity : Groups.eval (baseCommit pr) (v ∘ move fit) = v ∘ move fit := by
      rw [front,first_only]
    rw [identity] at h
    change dot ((rawCommit fit pr).A (move fit j)) v + dot ((rawCommit fit pr).D (move fit j)) _ = _ at h
    rw [rawCommit_D] at h
    change dot ((rawCommit fit pr).A (move fit j)) v + dot (0 : Fin (hidden d r s) → ℚ) _ = v (move fit j) at h
    simpa only [dot_zero,add_zero] using! h
  · change dot ((commit fit pr).A i) v = v i
    rw [old_off fit pr i hit,dot_basis]

end
end Coconut.G2WaitCommit

/-! ## One linear commit for WAIT and ordinary execution -/

namespace Coconut.G2WaitCommit
noncomputable section
open C7DeployedLayout G2TerminalTransport FiniteCircuit
open Groups (Group)
open scoped BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 1000000

variable {p d k r s : ℕ} {L : NoPELayout.Layout p}

private def strip (x : Vec p) (i : Fin p) : ℝ :=
  if 10 ≤ i.val ∧ i.val ≤ 14 then 0 else x i

private def keepRow (i : Fin p) : Fin p → ℚ :=
  if 10 ≤ i.val ∧ i.val ≤ 14 then 0 else basis i

private def clockRow (L : NoPELayout.Layout p) (i : Fin p) : Fin p → ℚ :=
  if i.val=9 then basis (clk L 2) - basis (clk L 3)
  else if i.val=10 then basis (clk L 0) - basis (clk L 2) + basis (clk L 3)
  else if i.val=11 then basis (clk L 4) else 0

private def clockAdd (L : NoPELayout.Layout p) (x : Vec p) (i : Fin p) : ℝ :=
  if i.val=9 then x (clk L 2) - x (clk L 3)
  else if i.val=10 then x (clk L 0) - x (clk L 2) + x (clk L 3)
  else if i.val=11 then x (clk L 4) else 0

variable (fit : Fits d L) (pr : C7R9Network.Program d r s) (room : Room d k L)

/-- Send the cleared and unswapped inputs to the original linear commit.
    The three selected rows also consume this pass's physical clock results. -/
def J : Matrix (Fin p) (Fin p) ℚ := fun i =>
  (∑ j : Fin p, (commit fit pr).A i j • keepRow (perm room j)) + clockRow L i

private theorem J_apply (x : Vec p) (i : Fin p) :
    qmul (J fit pr room) x i =
      qmul (commit fit pr).A (turn room (strip x)) i + clockAdd L x i := by
  change dot ((∑ j : Fin p, (commit fit pr).A i j • keepRow (perm room j)) + clockRow L i) x = _
  have keep (a : Fin p) : dot (keepRow a) x=strip x a := by
    by_cases h : 10 ≤ a.val ∧ a.val ≤ 14 <;> simp [keepRow,strip,h]
  have add : dot (clockRow L i) x=clockAdd L x i := by
    unfold clockRow clockAdd
    split_ifs <;> simp
  simp only [dot_add,dot_sum,dot_smul,keep,add]
  rfl

private theorem strip_clk (L : NoPELayout.Layout p) (x : Vec p) (j : Fin 5) :
    strip x (clk L j)=0 := by
  have := j.isLt
  exact if_pos (by rw [clk_val]; omega)

private theorem strip_idle (L : NoPELayout.Layout p) (x : Vec p) (hz : ∀j, x (clk L j)=0) :
    strip x=x := by
  funext i
  by_cases h : 10 ≤ i.val ∧ i.val ≤ 14
  · let j : Fin 5 := ⟨i.val-10,by omega⟩
    have eq : i=clk L j := Fin.ext (by rw [clk_val]; dsimp [j]; omega)
    exact (if_pos h).trans (eq ▸ (hz j).symm)
  · exact if_neg h

theorem J_back (x : Vec p) (haux : ∀i, x (aux room i)=0) :
    qmul (J fit pr room) (turn room x)=qmul (commit fit pr).A x := by
  have hz (i : Fin 5) : turn room x (clk L i)=0 := (turn_clk room x i).trans (haux i)
  funext i
  rw [J_apply,strip_idle L _ hz,turn_turn]
  unfold clockAdd
  split_ifs <;> simp [hz]

theorem J_sh (x : Vec p) (j : Fin k) :
    qmul (J fit pr room) x (sh room j)=x (sh room j) := by
  have high := sh_ge room j
  have start := NoPELayout.firstWork_high L
  change 75 ≤ NoPELayout.workStart L at start
  rw [J_apply]
  change dot ((commit fit pr).A (sh room j)) _ + _ = _
  rw [old_off fit pr _ (sh_off fit room j),dot_basis,turn_sh]
  simp [strip,clockAdd,show ¬(sh room j).val ≤ 14 by omega,
    show (sh room j).val≠9 by omega,show (sh room j).val≠10 by omega,show (sh room j).val≠11 by omega]

private theorem strip_clock (S : SampleSlots.Layout p) (x : Vec p) (hx : WaitClock.Clean S x) (i : Fin p) :
    strip (WaitClock.clocked S x) i + clockAdd S.base (WaitClock.clocked S x) i =
      WaitClock.step S x i := by
  have hi (j : Fin 17) : i=SampleSlots.reg S j ↔ i.val=j.val := Fin.ext_iff
  have ten : i.val=10 → x (SampleSlots.reg S 10)=x i := fun h => congrArg x ((hi 10).2 h).symm
  have start := NoPELayout.firstWork_high S.base
  change 75 ≤ NoPELayout.workStart S.base at start
  unfold clockAdd
  rw [show clk S.base 0 = SampleSlots.reg S 10 from rfl,show clk S.base 2 = SampleSlots.reg S 12 from rfl,
    show clk S.base 3 = SampleSlots.reg S 13 from rfl,show clk S.base 4 = SampleSlots.reg S 14 from rfl]
  simp only [WaitClock.clocked_reg]
  simp only [if_neg (by decide : (10 : Fin 17)≠12),if_neg (by decide : (10 : Fin 17)≠13),
    if_neg (by decide : (10 : Fin 17)≠14),if_neg (by decide : (13 : Fin 17)≠12),
    if_neg (by decide : (14 : Fin 17)≠12),if_neg (by decide : (14 : Fin 17)≠13)]
  by_cases lo : i.val ≤ 14
  · have before : ¬NoPELayout.workStart S.base ≤ i.val := by omega
    interval_cases h : i.val <;>
      norm_num [strip,WaitClock.clocked,WaitClock.step,hi,before,h,Fin.coe_ofNat_eq_mod,ten]
    all_goals ring
  · have away (j : Fin 17) (h : j.val ≤ 14) : i≠SampleSlots.reg S j := fun eq => lo ((hi j).1 eq ▸ h)
    simp [strip,WaitClock.clocked,WaitClock.step,lo,away _ (by decide : (9 : Fin 17).val ≤ 14),
      away _ (by decide : (10 : Fin 17).val ≤ 14),away _ (by decide : (11 : Fin 17).val ≤ 14),
      away _ (by decide : (12 : Fin 17).val ≤ 14),away _ (by decide : (13 : Fin 17).val ≤ 14),
      away _ (by decide : (14 : Fin 17).val ≤ 14),show i.val≠9 by omega,
      show i.val≠10 by omega,show i.val≠11 by omega]
    exact hx i

theorem J_wait (R : ReadySlots.Layout p) (fit : Fits d R.base.base) (pr : C7R9Network.Program d r s)
    (room : Room d k R.base.base) {m : ℕ} (x : Vec p) (hx : WaitState.Waiting R.base m x) :
    qmul (J fit pr room) (WaitClock.clocked R.base x)=WaitClock.step R.base x := by
  let z := WaitClock.clocked R.base x
  have clean (i : Fin p) (hw : NoPELayout.workStart R.base.base ≤ i.val) : strip z i=0 := by
    simp [strip,show z i=0 from WaitClock.clocked_clean R.base x hx.clean i hw]
  have stay := turn_fixed room (strip z) (strip_clk R.base.base z) (fun j => clean _ (aux_ge room j))
  funext i
  change qmul (J fit pr room) z i = _
  rw [J_apply,stay,clean_commit fit pr _ clean]
  exact strip_clock R.base x hx.clean i

end
end Coconut.G2WaitCommit

/-! ## The two clocks and all gated ordinary groups -/

namespace Coconut.G2WaitCommit
noncomputable section
open C7DeployedLayout G2DeployedParameters G2TerminalTransport
open Groups (Group)
open private C7R9Merge.padFront from Coconut.C7FixedTrialToRecords
open C7FixedTrialToRecords.Round2Clock (pad)
set_option maxRecDepth 7000
set_option maxHeartbeats 900000
set_option quotPrecheck false
variable {p d k r s u w : ℕ} {L : NoPELayout.Layout p}

abbrev span (p u d r s : ℕ) := p+p+(u+hidden d r s)

def wrap (room : Room d k L) (g : Group p w) : Group p (p+p+w) :=
  gate (Initialization.slot L.base 10) (compileGroup (perm room).toEmbedding g)

theorem wrap_off (room : Room d k L) (g : Group p w) (x : Vec p) (h0 : x (aux room 0)=0) :
    Groups.eval (wrap room g) (turn room x) = turn room (Groups.eval g x) := by
  have off : turn room x (Initialization.slot L.base 10)=0 := (turn_clk room x 0).trans h0
  rw [wrap,gate_off _ _ _ off]
  funext i
  obtain ⟨a,rfl⟩ := (perm room).surjective i
  change Groups.eval _ _ ((perm room).toEmbedding a) = _
  rw [compile_on]
  change Groups.eval g (turn room (turn room x)) a = Groups.eval g x (perm room (perm room a))
  rw [turn_turn,perm_perm]

/-- Any finite list can occupy the target positions. Both tables are
zero-padded to a common width before conjugation and gating. -/
def «prefix» (d r s : ℕ) (room : Room d k L) (t : List (Group p u)) : List (Group p (span p u d r s)) :=
  (t.map (pad (hidden d r s))).map (wrap room)

def gs (u : ℕ) (fit : Fits d L) (pr : C7R9Network.Program d r s) (room : Room d k L) :
    List (Group p (span p u d r s)) :=
  ((rawOrdinary fit pr).map (C7R9Merge.padFront u)).map (wrap room)

variable (t : List (Group p u)) (fit : Fits d L) (pr : C7R9Network.Program d r s) (room : Room d k L)

def ordinaryRows := («prefix» d r s room t ++ gs u fit pr room).map widen
def frontRows := clocks L (span p u d r s) ++ ordinaryRows t fit pr room

theorem ordinary_count : (ordinaryRows t fit pr room).length=t.length+groups pr := by
  simp [ordinaryRows,«prefix»,gs,rawOrdinary,compile_length,baseOrdinary_length]

theorem front_length : (frontRows t fit pr room).length=2+(t.length+groups pr) := by
  rw [frontRows,List.length_append,clocks_length,ordinary_count]

theorem gate_prefix (i : Fin p) (ls : List (Group p w)) (x : Vec p)
    (on : x i=1) (box : WaitClock.Box x) (j : ℕ) :
    Groups.run (((ls.map (gate i)).map widen).take j) x=x := by
  induction ls generalizing j with
  | nil => simp [Groups.run]
  | cons g l ih =>
    cases j with
    | zero => rfl
    | succ j => simp only [List.map_cons,List.take_succ_cons,Groups.run,widen_eval,gate_on i g x on box,ih]

theorem ordinary_wait (R : ReadySlots.Layout p) (t : List (Group p u)) (fit : Fits d R.base.base)
    (pr : C7R9Network.Program d r s) (room : Room d k R.base.base)
    {m : ℕ} (x : Vec p) (hw : WaitState.Waiting R.base m x) (i : ℕ) :
    Groups.run ((ordinaryRows t fit pr room).take i) (WaitClock.clocked R.base x) =
      WaitClock.clocked R.base x := by
  have h : WaitClock.clocked R.base x (SampleSlots.reg R.base 10)=1 := by
    simpa [WaitClock.clocked_reg] using hw.waiting
  have box := WaitClock.clocked_box R.base x hw.box hw.waiting
    (WaitState.waiting_clock_bounds R.base m x hw)
  unfold ordinaryRows «prefix» gs
  rw [← List.map_append]
  exact (by
    simpa only [List.map_map,Function.comp_def,wrap] using
      gate_prefix (Initialization.slot R.base.base.base 10)
        (((t.map (pad (hidden d r s))) ++ (rawOrdinary fit pr).map (C7R9Merge.padFront u)).map
          (compileGroup (perm room).toEmbedding)) _ h box i)

end
end Coconut.G2WaitCommit

/-! ## Last block and exact depth -/

namespace Coconut.G2WaitCommit
noncomputable section
open C7DeployedLayout G2DeployedParameters
open Groups (Group)
set_option maxRecDepth 7000
set_option maxHeartbeats 900000
set_option quotPrecheck false

variable {p d k r s u : ℕ} {L : NoPELayout.Layout p}

def linear (u : ℕ) (fit : Fits d L) (pr : C7R9Network.Program d r s) (room : Room d k L) :
    Group p (span p u d r s) := ⟨J fit pr room,0,0⟩

def commit (u : ℕ) (fit : Fits d L) (pr : C7R9Network.Program d r s) (room : Room d k L) :=
  widen (linear u fit pr room)

theorem commit_A (u : ℕ) (fit : Fits d L) (pr : C7R9Network.Program d r s) (room : Room d k L) :
    (commit u fit pr room).A=J fit pr room := rfl

theorem commit_D (u : ℕ) (fit : Fits d L) (pr : C7R9Network.Program d r s) (room : Room d k L) :
    (commit u fit pr room).D=0 := by
  funext i j
  change Fin.append (0 : Fin 2 → ℚ) (0 : Fin (span p u d r s) → ℚ) j=0
  exact Fin.addCases (fun _ => Fin.append_left ..) (fun _ => Fin.append_right ..) j

theorem commit_wait (R : ReadySlots.Layout p) (u : ℕ) (fit : Fits d R.base.base)
    (pr : C7R9Network.Program d r s) (room : Room d k R.base.base)
    {m : ℕ} (x : Vec p) (hw : WaitState.Waiting R.base m x) :
    Groups.eval (commit u fit pr room) (WaitClock.clocked R.base x) = WaitClock.step R.base x := by
  rw [G2TerminalTransport.eval_linear _ (commit_D ..),commit_A,J_wait R fit pr room x hw]

variable (t : List (Group p u)) (fit : Fits d L) (pr : C7R9Network.Program d r s) (room : Room d k L)

def fullRows := frontRows t fit pr room ++ [commit u fit pr room]

theorem full_network (eps K : ℚ) (hp : 0<eps) (fs : List (List Bool)) :
    network L (fullRows t fit pr room) eps K hp fs = network L (frontRows t fit pr room) eps K hp fs ++
      [C7R3ReaderPrefix.compute L eps K hp (commit u fit pr room)] := by
  simp [network,C7R3ReaderPrefix.net,fullRows]

theorem full_depth (eps K : ℚ) (hp : 0<eps) (fs : List (List Bool)) :
    (network L (fullRows t fit pr room) eps K hp fs).length=t.length+groups pr+5 := by
  simp only [network,C7R3ReaderPrefix.net,List.length_cons,List.length_map,fullRows,List.length_append,
    List.length_nil,front_length]
  omega

end
end Coconut.G2WaitCommit

/-! ## Support of the target bank -/

namespace Coconut.G2WaitCommit
noncomputable section
open C7DeployedLayout G2DeployedParameters G2TerminalTransport FiniteCircuit
open C7R9Network (width Program)
open Groups (Group)
open private Coconut.C7R9Merge.padFront Coconut.C7R9Merge.padFront_eval from Coconut.C7FixedTrialToRecords
open private Coconut.C7DeployedLayout.reindex from Coconut.C7DeployedLayout
set_option maxRecDepth 7000
set_option maxHeartbeats 800000
set_option quotPrecheck false

private theorem basis_reindex {p : ℕ} (e : Fin p ↪ Fin p) (j : Fin p) :
    Coconut.C7DeployedLayout.reindex e (basis j)=basis (e j) := by
  classical
  unfold Coconut.C7DeployedLayout.reindex
  rw [Finset.sum_eq_single j]
  · simp [basis]
  · intro i _ hi
    simp [basis,Ne.symm hi]
  · simp

private theorem eval_at_zero {p w : ℕ} (g : Group p w) :
    Groups.eval g (0 : Vec p)=0 := by
  funext i
  simp [Groups.eval,source,qmul,relu]

variable {p d k r s : ℕ} {L : NoPELayout.Layout p}
  (u : ℕ) (fit : Fits d L) (pr : Program d r s) (room : Room d k L)

private theorem compiled_sh {w : ℕ} (g : Group p w) (j : Fin k)
    (ha : g.A (sh room j)=basis (sh room j)) (hd : g.D (sh room j)=0) :
    let f := compileGroup (perm room).toEmbedding (Coconut.C7R9Merge.padFront u g)
    f.A (sh room j)=basis (sh room j) ∧ f.D (sh room j)=0 := by
  let e := (perm room).toEmbedding
  have exists_ : ∃ i, e i=sh room j := ⟨sh room j,perm_sh room j⟩
  have eq : exists_.choose=sh room j := e.injective ((Classical.choose_spec exists_).trans (perm_sh room j).symm)
  change (compileGroup e _).A _ = _ ∧ (compileGroup e _).D _ = _
  simp only [compileGroup,dif_pos exists_,eq,Coconut.C7R9Merge.padFront,ha,hd,basis_reindex]
  refine ⟨congrArg basis (perm_sh room j),?_⟩
  funext i
  exact Fin.addCases (fun _ => Fin.append_left ..) (fun _ => Fin.append_right ..) i

private theorem compiled_supported {w : ℕ} (row : Group (width d) w) (x : Vec p)
    (only : ∀ i, (¬∃ j, sh room j=i) → x i=0) : Groups.eval (compileGroup (move fit) row) x=x := by
  have back (j) : x (move fit j)=0 := only _ (fun ⟨b,eq⟩ => sh_off fit room b ⟨j,eq.symm⟩)
  have allzero : x ∘ move fit=0 := funext back
  funext i
  by_cases inside : ∃ j, move fit j=i
  · obtain ⟨j,rfl⟩ := inside
    rw [compile_on,allzero,eval_at_zero,back]
    rfl
  exact compile_off _ _ _ _ inside

private theorem original_supported (x : Vec p)
    (only : ∀ i, (¬∃ j, sh room j=i) → x i=0) (g : Group p (hidden d r s))
    (hg : g∈rawOrdinary fit pr) : Groups.eval g x=x := by
  obtain ⟨row,_,rfl⟩ := List.mem_map.mp hg
  exact compiled_supported fit room row x only

private theorem old_supported (x : Vec p) (only : ∀ i, (¬∃ j, sh room j=i) → x i=0) :
    qmul (G2TerminalTransport.commit fit pr).A x=x := by
  have eq := compiled_supported fit room (baseCommit pr) x only
  funext i
  have atI := congrFun eq i
  change dot ((rawCommit fit pr).A i) x + dot ((rawCommit fit pr).D i) _ = x i at atI
  have zero : (rawCommit fit pr).D i=0 := congrFun (rawCommit_D fit pr) i
  rw [zero,dot_zero,add_zero] at atI
  exact atI

private theorem holds_row {s : ℕ} (code : List (Group p s)) (i : Fin p)
    (rows : ∀ g∈code, ∀ x, Groups.eval g x i=x i) (x : Vec p) : Groups.run code x i=x i := by
  induction code generalizing x with
  | nil => rfl
  | cons g code ih =>
    exact (ih (fun a ha => rows a (List.mem_cons_of_mem _ ha)) (Groups.eval g x)).trans
      (rows g List.mem_cons_self x)

private theorem holds_vector {s : ℕ} (code : List (Group p s)) (x : Vec p)
    (rows : ∀ g∈code, Groups.eval g x=x) : Groups.run code x=x := by
  induction code with
  | nil => rfl
  | cons g code ih =>
    rw [Groups.run,rows g List.mem_cons_self]
    exact ih (fun b hb => rows b (List.mem_cons_of_mem _ hb))

private theorem run_sh (x : Vec p) (j : Fin k) :
    Groups.run (gs u fit pr room) x (sh room j)=x (sh room j) := by
  apply holds_row
  intro f hf v
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hg
  obtain ⟨ha,hd⟩ := ordinary_off fit pr b hb (sh room j) (sh_off fit room j)
  obtain ⟨a,z⟩ := compiled_sh u room b j ha hd
  exact gate_preserve _ _ _ _ a z

private theorem no_clock (x : Vec p) (only : ∀ i, (¬∃ j, sh room j=i) → x i=0) (i : Fin 5) :
    x (clk L i)=0 := only _ (fun ⟨j,e⟩ => clk_ne_sh room i j e.symm)

private theorem no_aux (x : Vec p) (only : ∀ i, (¬∃ j, sh room j=i) → x i=0) (i : Fin 5) :
    x (aux room i)=0 := only _ (fun ⟨j,e⟩ => aux_ne_sh room i j e.symm)

private theorem run_supported (x : Vec p) (only : ∀ i, (¬∃ j, sh room j=i) → x i=0) :
    Groups.run (gs u fit pr room) x=x := by
  have fixed := turn_fixed room x (no_clock room x only) (no_aux room x only)
  apply holds_vector
  intro f hf
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hg
  have off := wrap_off room (Coconut.C7R9Merge.padFront u b) x (no_aux room x only 0)
  rw [fixed,Coconut.C7R9Merge.padFront_eval,original_supported fit pr room x only b hb,fixed] at off
  exact off

/-- Every hidden gate and the final linear map preserve each spare coordinate
even for arbitrary inputs, including negative gate values. -/
theorem gs_sh (x : Vec p) (j : Fin k) :
    qmul (J fit pr room) (Groups.run (gs u fit pr room) x) (sh room j)=x (sh room j) :=
  (J_sh fit pr room _ j).trans (run_sh u fit pr room x j)

/-- If the original circuit sees a zero input, the whole table fixes a
vector supported on the spare coordinates, with no additional outputs. -/
theorem gs_supported (x : Vec p) (only : ∀ i, (¬∃ j, sh room j=i) → x i=0) :
    qmul (J fit pr room) (Groups.run (gs u fit pr room) x)=x := by
  have haux := no_aux room x only
  have fixed := turn_fixed room x (no_clock room x only) haux
  rw [run_supported u fit pr room x only]
  have h := J_back fit pr room x haux
  rw [fixed] at h
  exact h.trans (old_supported fit pr room x only)

end
end Coconut.G2WaitCommit

/-! ## Execution at every intermediate prefix -/

namespace Coconut.G2WaitCommit
noncomputable section
open C7DeployedLayout G2DeployedParameters G2TerminalTransport
open C7FixedTrialToRecords.Round2Clock (pad pad_run)
open private C7R9Merge.padFront C7R9Merge.padFront_run from Coconut.C7FixedTrialToRecords
open Groups (Group)
set_option maxRecDepth 7200
set_option maxHeartbeats 950000
set_option quotPrecheck false
variable {p d k r s u w : ℕ} {L : NoPELayout.Layout p}

/-- A check on the original target program. During loading its input
has zero target-state coordinates and zero target workspace. -/
def Passive (room : Room d k L) (t : List (Group p u)) : Prop :=
  ∀ x : Vec p, (∀ i, x (targetAt L i)=0) → (∀ j, x (sh room j)=0) →
    ∀ g ∈ t, Groups.eval g x=x

theorem reserve_passive (room : Room d k L) (u h : ℕ) :
    Passive room (G2TargetPrefix.reserve p u h) := by
  intro x _ _ g hg
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp hg
  exact G2TargetPrefix.blank_eval ..

def Vacant (room : Room d k L) (x : Vec p) : Prop := ∀ i, x (aux room i)=0

/-- A program writing only its assigned cells can discharge this by
the per-row criterion below. In particular the gate stays off mid-pass. -/
def ClearPrefixes (room : Room d k L) (t : List (Group p u)) (x : Vec p) : Prop :=
  ∀ i, Vacant room (Groups.run (t.take i) x)

theorem aux_unchanged (room : Room d k L) (t : List (Group p u)) (x : Vec p)
    (start : Vacant room x)
    (keep : ∀ g ∈ t, ∀ v : Vec p, ∀ i, Groups.eval g v (aux room i)=v (aux room i)) :
    ClearPrefixes room t x := by
  intro i
  induction t generalizing i x with
  | nil => simpa [Groups.run] using start
  | cons g t ih =>
    cases i with
    | zero => exact start
    | succ i =>
      rw [List.take_succ_cons,Groups.run]
      exact ih _ (fun j => (keep g (by simp) x j).trans (start j))
        (fun a ha => keep a (List.mem_cons_of_mem _ ha)) i

theorem wrap_run (room : Room d k L) (t : List (Group p u)) (x : Vec p)
    (safe : ClearPrefixes room t x) :
    Groups.run (t.map (wrap room)) (turn room x)=turn room (Groups.run t x) := by
  induction t generalizing x with
  | nil => rfl
  | cons g t ih =>
    rw [List.map_cons,Groups.run,wrap_off room g x (safe 0 0),Groups.run]
    exact ih _ (fun j => by simpa only [List.take_succ_cons,Groups.run] using safe (j+1))

theorem wrapped_take (room : Room d k L) (t : List (Group p u)) (x : Vec p)
    (safe : ClearPrefixes room t x) (i : ℕ) :
    Groups.run ((t.map (wrap room)).take i) (turn room x)=turn room (Groups.run (t.take i) x) := by
  rw [← List.map_take,wrap_run]
  intro j
  rw [List.take_take]
  apply safe

theorem wrapped_trace (room : Room d k L) (t : List (Group p u)) (x : Vec p)
    (safe : ClearPrefixes room t x) :
    ScaleProfile.trace (t.map (wrap room)) (turn room x)=ScaleProfile.trace t x := by
  induction t generalizing x with
  | nil => rfl
  | cons g t ih =>
    rw [List.map_cons,ScaleProfile.trace,wrap_off room g x (safe 0 0),ScaleProfile.trace,
      turn_norm,turn_norm,ih _ (fun j => by simpa only [List.take_succ_cons,Groups.run] using safe (j+1))]

theorem prefix_dormant (d r s : ℕ) (room : Room d k L) (t : List (Group p u)) (x : Vec p)
    (safe : ClearPrefixes room t x) (i : ℕ) :
    Groups.run ((«prefix» d r s room t).take i) (turn room x)=turn room (Groups.run (t.take i) x) := by
  have valid : ClearPrefixes room (t.map (pad (hidden d r s))) x := by
    intro j
    rw [← List.map_take,pad_run]
    exact safe j
  rw [«prefix»,wrapped_take _ _ _ valid,← List.map_take,pad_run]

theorem ordinary_clear (fit : Fits d L) (pr : C7R9Network.Program d r s)
    (room : Room d k L) (x : Vec p) (hx : Vacant room x) :
    ClearPrefixes room (rawOrdinary fit pr) x := by
  apply aux_unchanged _ _ _ hx
  intro g hg v i
  obtain ⟨row,_,rfl⟩ := List.mem_map.mp hg
  exact compile_off _ _ _ _ (aux_off fit room i)

theorem gs_dormant (u : ℕ) (fit : Fits d L) (pr : C7R9Network.Program d r s)
    (room : Room d k L) (x : Vec p) (hx : Vacant room x) (i : ℕ) :
    Groups.run ((gs u fit pr room).take i) (turn room x)=
      turn room (Groups.run ((rawOrdinary fit pr).take i) x) := by
  have valid : ClearPrefixes room ((rawOrdinary fit pr).map (C7R9Merge.padFront u)) x := by
    intro j
    rw [← List.map_take,C7R9Merge.padFront_run]
    exact ordinary_clear fit pr room x hx j
  rw [gs,wrapped_take _ _ _ valid,← List.map_take,C7R9Merge.padFront_run]

end
end Coconut.G2WaitCommit

/-! ## Executing an ordinary pass -/

namespace Coconut.G2WaitCommit
noncomputable section
open C7DeployedLayout G2DeployedParameters
open G2TerminalTransport (rawOrdinary Silent eval_linear)
open Groups (Group)
set_option maxRecDepth 7500
set_option maxHeartbeats 950000
set_option quotPrecheck false
variable {p d k r s u : ℕ} {L : NoPELayout.Layout p}
variable (t : List (Group p u)) (fit : Fits d L) (pr : C7R9Network.Program d r s) (room : Room d k L)

theorem at_rest (x : Vec p) (hz : Dormant L x) (hv : Vacant room x) :
    turn room x=x :=
  turn_fixed room x (fun i => hz ⟨10+i.val,by omega⟩ (by simp) (by simp; omega)) hv

theorem passive_take (silent : Passive room t) (x : Vec p) (hs : Silent L x)
    (free : ∀ j, x (sh room j)=0) (i : ℕ) : Groups.run (t.take i) x=x := by
  have h := silent x hs.2.1 free
  clear silent
  induction t generalizing i with
  | nil => simp [Groups.run]
  | cons g t ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [List.take_succ_cons,Groups.run,h _ (by simp)]
      exact ih i (fun a ha => h _ (List.mem_cons_of_mem g ha))

theorem front_dormant (x : Vec p) (hz : Dormant L x) (safe : ClearPrefixes room t x) :
    Groups.run (frontRows t fit pr room) x =
      turn room (Groups.run (rawOrdinary fit pr) (Groups.run t x)) := by
  have hpre := prefix_dormant d r s room t x safe («prefix» d r s room t).length
  rw [List.take_length,at_rest room x hz (safe 0)] at hpre
  simp only [«prefix»,List.length_map,List.take_length] at hpre
  have f := safe t.length
  rw [List.take_length] at f
  have hgs := gs_dormant u fit pr room (Groups.run t x) f (gs u fit pr room).length
  rw [List.take_length] at hgs
  simp only [gs,List.length_map,List.take_length] at hgs
  rw [frontRows,Groups.run_append,clocks_idle _ _ _ hz,ordinaryRows,widen_run,Groups.run_append,
    «prefix»,hpre]
  exact hgs

/-- The old commit sees every coordinate of the original computation,
including a freshly written waiting latch and clock seed. The hypotheses
refer to the input clock and the auxiliary bank along the target program. -/
theorem run_dormant (x : Vec p) (hz : Dormant L x) (safe : ClearPrefixes room t x) :
    Groups.run (fullRows t fit pr room) x =
      Groups.run (C7DeployedLayout.deployedRows fit pr) (Groups.run t x) := by
  have hx := safe t.length
  rw [List.take_length] at hx
  have hv := ordinary_clear fit pr room _ hx (rawOrdinary fit pr).length
  rw [List.take_length] at hv
  rw [fullRows,Groups.run_append,front_dormant t fit pr room x hz safe,G2TerminalTransport.raw_rows_eq,
    Groups.run_append,Groups.run,Groups.run,Groups.run,Groups.run,
    eval_linear _ (commit_D ..),commit_A,J_back _ _ _ _ hv,
    eval_linear _ (G2TerminalTransport.rawCommit_D ..),G2TerminalTransport.commit_A]

theorem full_run (silent : Passive room t) (x : Vec p) (hz : Dormant L x) (hs : Silent L x)
    (hf : G2TargetPrefix.Free fit x) :
    Groups.run (fullRows t fit pr room) x = Groups.run (G2DeployedParameters.rows fit pr) x := by
  have id := passive_take t room silent x hs (fun j => hf _ (sh_off fit room j))
  have v : ClearPrefixes room t x := by
    intro j
    rw [id]
    exact fun i => hf _ (aux_off fit room i)
  have stay := id t.length
  rw [List.take_length] at stay
  rw [run_dormant t fit pr room x hz v,stay,G2DeployedParameters.rows,
    Groups.run_append,clocks_idle _ _ _ hz,widen_run]

end
end Coconut.G2WaitCommit

/-! ## Physical scales along target prefixes -/

namespace Coconut.G2WaitCommit
noncomputable section
open C7DeployedLayout G2DeployedParameters G2TerminalTransport
open ScaleProfile
open Groups (Group)
open C7FixedTrialToRecords.Round2Clock (pad pad_eval pad_run)
set_option maxRecDepth 7500
set_option maxHeartbeats 950000
set_option quotPrecheck false

private theorem same_trace {p r s : ℕ} (f : Group p r → Group p s)
    (eq : ∀ g x, Groups.eval (f g) x = Groups.eval g x)
    (t : List (Group p r)) (x : Vec p) : trace (t.map f) x = trace t x := by
  induction t generalizing x with
  | nil => rfl
  | cons g t ih => simp only [List.map_cons,trace,eq,ih]

variable {p k u : ℕ} {L : NoPELayout.Layout p} (d r s : ℕ)
    (room : Room d k L) (t : List (Group p u))
local notation "blocks" => («prefix» d r s room t).map widen

/-- Norms at both LayerNorms agree with the corresponding target group
despite permutation, the physical gate, and the padding of its neurons. -/
theorem prefix_trace (x : Vec p) (safe : ClearPrefixes room t x) :
    trace blocks (turn room x) = trace t x := by
  have valid : ClearPrefixes room (t.map (pad (hidden d r s))) x := by
    intro i
    rw [← List.map_take,pad_run]
    exact safe i
  rw [same_trace _ widen_eval,«prefix»,wrapped_trace _ _ _ valid,same_trace _ (pad_eval _)]

theorem prefix_scale (eps K : ℚ) (he : 0<eps) (hk : 0<K) (a : ℝ) (ha : 0<a)
    (x : Vec p) (safe : ClearPrefixes room t x) :
    Groups.runScale eps K blocks a (turn room x) = Groups.runScale eps K t a x := by
  have sq : (Groups.runScale eps K blocks a (turn room x))⁻¹^2 = (Groups.runScale eps K t a x)⁻¹^2 := by
    rw [inverse_trace eps K he hk _ ha,inverse_trace eps K he hk _ ha,prefix_trace d r s room t x safe]
  have eq := congrArg Real.sqrt sq
  simp only [Real.sqrt_sq (inv_nonneg.mpr (Groups.runScale_pos eps K he hk _ ha _).le)] at eq
  exact inv_injective eq

theorem prefix_blocks (eps K : ℚ) (he : 0<eps) (hk : 0<K) (a : ℝ) (ha : 0<a)
    (x : Vec p) (hz : Dormant L x) (safe : ClearPrefixes room t x) :
    Groups.runBlocks eps K blocks (a • pair x) = Groups.runScale eps K t a x • pair (turn room (Groups.run t x)) := by
  have fixed := at_rest room x hz (safe 0)
  have run := prefix_dormant d r s room t x safe («prefix» d r s room t).length
  rw [List.take_length] at run
  have len : («prefix» d r s room t).length=t.length := by simp [«prefix»]
  rw [len,List.take_length] at run
  rw [← fixed,Groups.runBlocks_pair (by have := L.base.room; omega) eps K he hk _ ha, prefix_scale d r s room t eps K he hk a ha x safe,
    widen_run,run,fixed]

private theorem passive_scale (t : List (Group p u)) (eps K : ℚ) (a : ℝ) (x : Vec p)
    (keep : ∀ g ∈ t, Groups.eval g x=x) :
    Groups.runScale eps K t a x = (fun b => BosProtocol.gainScale eps K b x)^[t.length] a := by
  induction t generalizing a with
  | nil => rfl
  | cons g t ih =>
    have fixed := keep g List.mem_cons_self
    have sg : nextScale eps K g.A g.C g.D a x = BosProtocol.gainScale eps K a x := by
      change scale eps (scale eps a x * (K:ℝ)) (Groups.eval g x)=_
      rw [fixed]
      rfl
    rw [Groups.runScale,sg,fixed]
    exact ih _ (fun h hm => keep h (List.mem_cons_of_mem _ hm))

/-- The passive prefix contributes one full two-normalization gain per
physical layer, with the source vector and positive output scale intact. -/
theorem prefix_passive_blocks (eps K : ℚ) (he : 0<eps) (hk : 0<K) (a : ℝ) (ha : 0<a)
    (x : Vec p) (passive : Passive room t) (hz : Dormant L x) (silent : Silent L x)
    (vacant : Vacant room x) (free : ∀ j, x (sh room j)=0) :
    Groups.runBlocks eps K blocks (a • pair x) =
      (fun b => BosProtocol.gainScale eps K b x)^[t.length] a • pair x := by
  have still := passive_take t room passive x silent free
  have safe : ClearPrefixes room t x := by
    intro j
    rw [still]
    exact vacant
  have whole := still t.length
  rw [List.take_length] at whole
  rw [prefix_blocks d r s room t eps K he hk a ha x hz safe,whole,at_rest room x hz vacant,
    passive_scale t eps K a x (passive x silent.2.1 free)]

end
end Coconut.G2WaitCommit

/-! ## The actual comparison field and weights -/

namespace Coconut.G2WaitCommit
noncomputable section
open C7DeployedLayout C7SameNetworkBoot G2DeployedParameters G2TerminalTransport

set_option quotPrecheck false
set_option maxRecDepth 6500
set_option maxHeartbeats 750000
variable {p d r s U B : ℕ} {L : NoPELayout.Layout p}
    (ts : List (Groups.Group p U)) (room : Room d B L)
    (fit : Fits d L) (pr : C7R9Network.Program d r s)
    (eps : ℚ) (hp : 0<eps) (costs : Costs)
local notation "G" => (ts.length+groups pr)
local notation "P" => config costs p G eps
local notation "K" => (gain eps : ℚ)
local notation "R" => (2+span p U d r s)
local notation "fs" => (P).payloads
local notation "gs" => fullRows ts fit pr room
local notation "init" => (fun w => ReaderPadding.initial (r:=R) L.base eps K (constant w) hp)
local notation "allRows" => (fun w => network L gs eps K hp w)

/-- The target prefix contributes to the comparison field and the physical depth.
The chosen cost coefficient determines the encoded budget exponent. -/
structure Fixed : Prop where
  params : Parameters costs p G eps
  square : L.base.reader.base.root * L.base.reader.base.root = (P).fields.width
  large : 6 ≤ (P).fields.width
  positive : 0 < (P).fields.comparison
  sigma : (P).sigma=LoaderBudgetSearch.firstBudgetExponent costs.budgetCoefficient
  shape : gs = clocks L (span p U d r s) ++ (ordinaryRows ts fit pr room ++ [G2WaitCommit.commit U fit pr room]) ∧
    (ordinaryRows ts fit pr room).length=(P).fields.comparison ∧ (G2WaitCommit.commit U fit pr room).D=0
  blockCount : (allRows fs).length=(P).fields.comparison+5
  variation : ∀ σ, let w := fields p (gain eps) G eps σ
    let bos := BosRead.parameters (r:=R) L.base.reader.base eps K hp
    let tail := (gs).map (C7R3ReaderPrefix.compute L eps K hp)
    allRows fs=bos :: init fs :: tail ∧ allRows w=bos :: init w :: tail ∧
      init w={ init fs with W2 := secondWeights K (Initialization.matrix L.base (constant w)) 0 } ∧
      ∀ i, i≠NoPELayout.dconst L →
        (init fs).W2 (.inl i)=(init w).W2 (.inl i) ∧ (init fs).W2 (.inr i)=(init w).W2 (.inr i)

theorem fixed : Fixed ts room fit pr eps hp costs := by
  have big := L.base.reader.base.room
  refine ⟨parameters costs p G eps hp (by omega), L.base.reader.base.square,big,?_,
    config_sigma costs p G eps,⟨?_,ordinary_count ts fit pr room,G2WaitCommit.commit_D U fit pr room⟩,
    full_depth ts fit pr room eps K hp fs,?_⟩
  · change 0 < ts.length+groups pr
    unfold G2DeployedParameters.groups
    omega
  · exact List.append_assoc ..
  · intro σ w bos tail
    have a := varies L gs eps K hp fs w
    exact ⟨a.1,a.2,initial_only_weight L eps K hp fs w,initial_stable_rows L eps K hp fs w⟩

end
end Coconut.G2WaitCommit

/-! ## From RESET to the first reader of CAPTURE -/

namespace Coconut.G2WaitCommit
noncomputable section
open C7DeployedLayout G2DeployedParameters
open ScaleProfile WaitNorm
open Groups (Group)
set_option maxRecDepth 8500
set_option maxHeartbeats 1200000
set_option quotPrecheck false

section Pass
variable {p d k r s u : ℕ} {L : NoPELayout.Layout p}
    (t : List (Group p u)) (fit : Fits d L) (pr : C7R9Network.Program d r s) (room : Room d k L)

theorem wait_read_count (m : ℕ) :
    (CaptureScale.readRows (ordinaryRows t fit pr room).length m).length =
      (m+1)*(t.length+groups pr+5)+1 := by rw [CaptureScale.readRows_length,ordinary_count]

open private C7R3ReaderPrefix.tail_pass from Coconut.C7FixedTrialToRecords

/-- The two readers are inactive on an initialized zero-query input. All
physical gain factors below use the caches of the specified network. -/

theorem wait_pass {n : ℕ} (eps K : ℚ) (he : 0<eps) (hk : 0<K) (fs : List (List Bool))
    (past : CausalNetwork.Caches (network L (fullRows t fit pr room) eps K he fs) n)
    (hh : C7R3ReaderPrefix.EqualHeads (L:=L) (eps:=eps) (K:=K)
      (c:=C7SameNetworkBoot.constant fs) (hp:=he) (gs:=fullRows t fit pr room) past)
    (v : Vec p) (hr : Initialization.Ready L.base v) (hq : v (Initialization.slot L.base 9)=0)
    {a : ℝ} (ha : 0<a) :
    (CausalNetwork.pass (network L (fullRows t fit pr room) eps K he fs) past (a • pair v)).1 =
      Groups.runScale eps K (fullRows t fit pr room)
        (BosProtocol.gainScale eps K (BosProtocol.gainScale eps K a v) v) v •
        pair (Groups.run (fullRows t fit pr room) v) := by
  have hraw : BosRead.raw L.base.reader.base (a • pair v)=0 := by
    rw [← pair_smul]
    exact ReadoutFeedback.ready_raw L.base _ (Initialization.ready_smul L.base a v hr)
  change (CausalNetwork.pass ((fullRows t fit pr room).map (C7R3ReaderPrefix.compute L eps K he)) past.2.2
    (AttentionBlock.step (ReaderPadding.initial L.base eps K (C7SameNetworkBoot.constant fs) he) past.2.1
      (AttentionBlock.step (BosRead.parameters L.base.reader.base eps K he) past.1 (a • pair v)).1).1).1 = _
  rw [BosProtocol.inactive_paired _ eps K he hk _ ha v hh.1.symm hraw,
    ReaderPadding.initial_step_zero,ReadoutFeedback.inactive_initialized L.base eps K _ he hk _
      hh.2.symm v hr hq (BosProtocol.gainScale_pos he hk ha v),C7R3ReaderPrefix.tail_pass,
    Groups.runBlocks_pair (by have := L.base.room; omega) eps K he hk _
      (BosProtocol.gainScale_pos he hk (BosProtocol.gainScale_pos he hk ha v) v)]

end Pass

open C7FixedTrialToRecords.Round2Clock (pad_eval)

variable {p d k r s u n m : ℕ} (R : ReadySlots.Layout p)
    (t : List (Group p u)) (fit : Fits d R.base.base)
    (pr : C7R9Network.Program d r s) (room : Room d k R.base.base)
local notation "L" => R.base.base
local notation "gs" => fullRows t fit pr room
local notation "G" => t.length+groups pr

theorem wait_eval (x : Vec p) (hw : WaitState.Waiting R.base m x) :
    Groups.run gs x = WaitClock.step R.base x := by
  have keep := ordinary_wait R t fit pr room x hw (ordinaryRows t fit pr room).length
  rw [List.take_length] at keep
  rw [fullRows,frontRows,Groups.run_append,Groups.run_append,clock_order,WaitClock.stages,keep]
  exact commit_wait R u fit pr room x hw

/-- The norm table includes each silent ordinary group and the commit's
clock update on its actual input. -/
theorem wait_round_trace (x : Vec p) (hw : WaitState.Waiting R.base m x) (X : ℝ)
    (hn : squareSum x = X + (WaitProfile.initialOffset m : ℝ)) :
    [(squareSum x,squareSum x),(squareSum x,squareSum x)] ++ trace gs x =
      (SeedNorm.rows G m).map (row X) := by
  obtain ⟨h12,hV,hF⟩ := WaitProfile.block_norms R.base x hw X hn
  have idle := ordinary_wait R t fit pr room x hw
  have kept := idle (ordinaryRows t fit pr room).length
  rw [List.take_length] at kept
  rw [fullRows,frontRows,trace_append,trace_append,Groups.run_append,clock_order,WaitClock.stages,
    trace_quiet _ _ idle,ordinary_count,kept]
  simp only [clocks,trace,pad_eval,BootTransition.clock12_eval,BootTransition.clockV_eval,
    WaitClock.stages,commit_wait R u fit pr room x hw,hn,h12,hV,hF]
  simp [SeedNorm.rows,SeedNorm.tailRows,row,List.map_replicate]

variable (eps K : ℚ) (he : 0<eps) (hk : 0<K) (fs : List (List Bool))
    (seed : Phys p) (raw : Fin n → Bool) (k₀ : ℕ)
local notation "net" => network L gs eps K he fs
local notation "wordRun" => C7DeployedLayout.run L gs eps K he fs seed raw
variable (v : Vec p) (prep : ReadyNetwork.Prepared R m v)
local notation "logical" => WaitFeedback.run R.base (ReadyReset.reset R v)

include hk prep

/-- Once RESET has been reached, keep the old word and all the caches of
that specific run. The next j scales are inferred from the table. -/
theorem wait_path {a : ℝ} (ha : 0<a)
    (atReset : (wordRun k₀).hidden = a • pair (ReadyReset.reset R v)) (j : ℕ) (hj : j≤m+1) :
    ∃ b : ℝ, 0<b ∧ (wordRun (k₀+j)).hidden = b • pair (logical j) ∧
      b⁻¹^2 = evolve p eps K ((SeedScale.runRows G m j).map (row (base R v))) (a⁻¹^2) := by
  induction j with
  | zero => exact ⟨a,ha,atReset,rfl⟩
  | succ j ih =>
    have le : j≤m := by omega
    obtain ⟨b,hb,pos,inv⟩ := ih (by omega)
    have waiting : WaitState.Waiting R.base (m-j) (logical j) :=
      WaitFeedback.run_wait R.base (m-j) j _ (by
        rw [Nat.sub_add_cancel le]
        exact ReadyNetwork.prepared_waiting R m v prep)
    have norm : squareSum (logical j)=base R v+(WaitProfile.initialOffset (m-j):ℝ) := by
      simpa only [WaitProfile.initialOffset,Rat.cast_pow,WaitProfile.tick_cast] using WaitProfile.run_norm R v prep j le
    have heads := C7R3ReaderPrefix.real_heads L eps K (C7SameNetworkBoot.constant fs) he gs
      seed (word L raw) (k₀+j)
    let read := BosProtocol.gainScale eps K (BosProtocol.gainScale eps K b (logical j)) (logical j)
    have hr : 0<read := BosProtocol.gainScale_pos he hk (BosProtocol.gainScale_pos he hk hb _) _
    refine ⟨Groups.runScale eps K gs read (logical j), Groups.runScale_pos eps K he hk gs hr _,?_,?_⟩
    · change (CausalNetwork.pass net (wordRun (k₀+j)).caches (wordRun (k₀+j)).hidden).1 = _
      rw [pos]
      exact (wait_pass t fit pr room eps K he hk fs (wordRun (k₀+j)).caches heads _
        waiting.ready waiting.capture hb).trans (congrArg
          (fun y => Groups.runScale eps K gs read (logical j) • pair y)
          (wait_eval R t fit pr room _ waiting))
    · rw [SeedScale.runRows,List.map_append,evolve_append,← inv,
        ← wait_round_trace R t fit pr room (logical j) waiting (base R v) norm,
        evolve_append,inverse_trace eps K he hk gs hr]
      dsimp only [read]
      rw [gain_inverse eps K he hk (BosProtocol.gainScale_pos he hk hb _),gain_inverse eps K he hk hb]
      rfl

/-- This is the actual output of CAPTURE's first reader in the same
network, just before the second reader receives its query. -/
theorem capture_after_wait {a : ℝ} (ha : 0<a)
    (atReset : (wordRun k₀).hidden = a • pair (ReadyReset.reset R v)) :
    let st := wordRun (k₀+(m+1))
    let z := (AttentionBlock.step (BosRead.parameters (r:=2+span p u d r s)
      R.base.base.base.reader.base eps K he) st.caches.1 st.hidden).1
    ∃ b : ℝ, 0<b ∧ z = b • pair (logical (m+1)) ∧
      b⁻¹^2 = (coefficients p eps K (CaptureScale.readRows G m)).1 * base R v +
        (coefficients p eps K (CaptureScale.readRows G m)).2 +
        (beta eps K : ℝ)^((m+1)*(G+5)+1) * a⁻¹^2 ∧
      z (.inl (SampleSlots.reg R.base 8)) = -b * v (ReadySlots.qprep R) := by
  intro st z
  obtain ⟨b,hb,actual,inv⟩ := wait_path R t fit pr room eps K he hk fs seed raw k₀ v prep ha atReset (m+1) le_rfl
  have terminal := WaitFeedback.run_terminal R.base m _ (ReadyNetwork.prepared_waiting R m v prep)
  have heads := C7R3ReaderPrefix.real_heads L eps K (C7SameNetworkBoot.constant fs) he gs
    seed (word L raw) (k₀+(m+1))
  have clean : BosRead.raw R.base.base.base.reader.base (b • pair (logical (m+1)))=0 := by
    rw [← pair_smul]
    exact ReadoutFeedback.ready_raw R.base.base.base _ (Initialization.ready_smul R.base.base.base _ _ terminal.ready)
  let c := BosProtocol.gainScale eps K b (logical (m+1))
  have out : z=c • pair (logical (m+1)) := by
    dsimp only [z,st]
    rw [actual]
    exact BosProtocol.inactive_paired _ eps K he hk _ hb _ heads.1.symm clean
  refine ⟨c,BosProtocol.gainScale_pos he hk hb _,out,?_,?_⟩
  · rw [← CaptureScale.readRows_length G m,← evolve_coefficients,CaptureScale.readRows,
      List.map_append,evolve_append,← inv]
    dsimp only [c]
    rw [gain_inverse eps K he hk hb,WaitProfile.terminal_norm R v prep]
    simp [row,evolve]
  · rw [out,Pi.smul_apply,pair_inl,WaitProfile.query_preserved,smul_eq_mul]
    ring

omit prep in
/-- With no doubling passes, the terminating WAIT pass still runs once.
CAPTURE then reads the two flags from its own first reader. -/
theorem capture_zero (ready : ReadyNetwork.Prepared R 0 v) {a : ℝ} (ha : 0<a)
    (atReset : (wordRun k₀).hidden = a • pair (ReadyReset.reset R v)) :
    let st := wordRun (k₀+1)
    let z := (AttentionBlock.step (BosRead.parameters (r:=2+span p u d r s)
      R.base.base.base.reader.base eps K he) st.caches.1 st.hidden).1
    ∃ b : ℝ, 0<b ∧ z (.inl (SampleSlots.reg R.base 9))=b ∧
      z (.inl (SampleSlots.reg R.base 10))=0 ∧
      b⁻¹^2 = (coefficients p eps K (CaptureScale.readRows G 0)).1 * base R v +
        (coefficients p eps K (CaptureScale.readRows G 0)).2 + (beta eps K : ℝ)^(G+6) * a⁻¹^2 := by
  intro st z
  obtain ⟨b,hb,hidden,inv,_⟩ :=
    capture_after_wait R t fit pr room eps K he hk fs seed raw k₀ v ready ha atReset
  have term := WaitFeedback.run_terminal R.base 0 _ (ReadyNetwork.prepared_waiting R 0 v ready)
  change z = b • pair (logical 1) at hidden
  refine ⟨b,hb,?_,?_,?_⟩
  · rw [hidden,Pi.smul_apply,pair_inl,term.capture,smul_eq_mul,mul_one]
  · rw [hidden,Pi.smul_apply,pair_inl,term.waiting,smul_eq_mul,mul_zero]
  · simpa only [Nat.zero_add,one_mul,Nat.add_assoc] using inv

end
end Coconut.G2WaitCommit

/-! ## Physical proposals during the waiting interval -/

namespace Coconut.G2WaitCommit
noncomputable section
open C7DeployedLayout G2DeployedParameters
open G2TerminalTransport (Silent QuietPair feedbackZ proposed exitSlot)
open Groups (Group)
set_option maxRecDepth 8200
set_option maxHeartbeats 380000
set_option quotPrecheck false

variable {p d k r s u n m : ℕ} (R : ReadySlots.Layout p)
local notation "L" => R.base.base

private theorem reset_low (v : Vec p) (i : Fin p) (lo : 17 ≤ i.val)
    (hi : i.val<24+R.base.base.base.states) :
    ReadyReset.reset R v i=0 ∧ i.val<NoPELayout.workStart L := by
  have hr (j : Fin 17) : i≠SampleSlots.reg R.base j := by
    intro he
    have h : i.val=j.val := congrArg Fin.val he
    omega
  have hc : i≠ReadySlots.capture R := by
    intro he
    have h : i.val=24+R.base.base.base.states+2 := congrArg Fin.val he
    omega
  have before : i.val<NoPELayout.digitalStart L := by
    change i.val < 24+R.base.base.base.states+R.base.base.base.controls
    omega
  obtain ⟨_,_,ds,sa,aw⟩ := ReadySlots.bounds R
  have hs : ¬ReadySlots.Shadow R i := fun h => not_le_of_gt (before.trans_le ds) h.1
  refine ⟨by simp [ReadyReset.reset,hr,hc,hs],?_⟩
  change i.val < ReadySlots.width R
  omega

variable (t : List (Group p u)) (fit : Fits d R.base.base) (pr : C7R9Network.Program d r s) (room : Room d k R.base.base)
    (eps K : ℚ) (he : 0<eps) (hk : 0<K) (fs : List (List Bool))
    (seed : Phys p) (raw : Fin n → Bool) (k₀ : ℕ) (v : Vec p) (prep : ReadyNetwork.Prepared R m v)
local notation "fg" => frontRows t fit pr room
local notation "g" => commit u fit pr room
local notation "wordRun" => C7DeployedLayout.run L (fullRows t fit pr room) eps K he fs seed raw
local notation "mid" => feedbackZ L fg g eps K he fs seed raw
local notation "logical" => WaitFeedback.run R.base (ReadyReset.reset R v)

include hk prep

/-- Even on the last WAIT pass, which sets the capture latch, the actual
terminal proposal has zero target, acceptance and exit coordinates. All
persistent shadow entries are taken from the prepared state. -/
theorem wait_no_pulse {a : ℝ} (ha : 0<a)
    (atReset : (wordRun k₀).hidden = a • pair (ReadyReset.reset R v)) (j : ℕ) (hj : j≤m) :
    QuietPair L (J fit pr room) (mid (k₀+j)) ∧
    ∃ b : ℝ, 0<b ∧ proposed (J fit pr room) (mid (k₀+j)) = b • logical (j+1) ∧
      ∀ i, ReadySlots.Shadow R i → proposed (J fit pr room) (mid (k₀+j)) i=b*v i := by
  obtain ⟨c,hc,atJ,_⟩ := wait_path R t fit pr room eps K he hk fs seed raw k₀ v prep ha atReset j (hj.trans (Nat.le_succ _))
  have wait : WaitState.Waiting R.base (m-j) (logical j) :=
    WaitFeedback.run_wait R.base (m-j) j _ (by
      rw [Nat.sub_add_cancel hj]
      exact ReadyNetwork.prepared_waiting R m v prep)
  unfold C7DeployedLayout.run at atJ
  rw [full_network] at atJ
  obtain ⟨b,hb,out⟩ := G2TerminalTransport.feedback_value L fg g eps K he fs seed raw hk
    (commit_D u fit pr room) (k₀+j) (logical j) ⟨c,hc,atJ⟩ wait.ready wait.capture
  have step : Groups.run (fg ++ [g]) (logical j) = logical (j+1) := by
    have stay := ordinary_wait R t fit pr room (logical j) wait (ordinaryRows t fit pr room).length
    rw [List.take_length] at stay
    rw [frontRows,Groups.run_append,Groups.run_append,clock_order,WaitClock.stages,stay]
    exact commit_wait R u fit pr room (logical j) wait
  rw [commit_A,step] at out
  have low (i : Fin p) (lo : 17 ≤ i.val) (hi : i.val<24+R.base.base.base.states) :
      logical (j+1) i=0 := by
    obtain ⟨zero,before⟩ := reset_low R v i lo hi
    exact (WaitFeedback.run_high R.base (ReadyReset.reset R v) (j+1) _ lo before).trans zero
  have hs : Silent L (logical (j+1)) := by
    refine ⟨?_,fun i => low (targetAt L i) (le_trans (by decide : 17≤24) (Nat.le_add_right ..)) (Nat.add_lt_add_left i.isLt _),
      low (entrySlot L 21) (by change 17≤21; decide) (lt_of_lt_of_le (by decide : 21<24) (Nat.le_add_right ..))⟩
    change 0≤WaitClock.step R.base (logical j) (SampleSlots.reg R.base 0)
    rw [WaitClock.step_front R.base (logical j) (SampleSlots.reg R.base 0) (by change 0<9; decide),wait.carrier]
    norm_num
  refine ⟨⟨?_,G2TerminalTransport.feedback_paired L fg g eps K he fs seed raw hk (k₀+j)⟩,b,hb,out,?_⟩
  · rw [out]
    exact ⟨G2TerminalTransport.silent_scale b hb.le hs,by
      have zero : logical (j+1) (exitSlot L)=0 := WaitClock.step_clean R.base (logical j) (exitSlot L) le_rfl
      rw [Pi.smul_apply,zero,smul_zero]⟩
  · intro i hi
    have lo : 17 ≤ i.val := by
      obtain ⟨a₀,a₁,a₂,_,_⟩ := ReadySlots.bounds R
      have hh := hi.1
      clear * - hh a₀ a₁ a₂
      omega
    rw [out,Pi.smul_apply,WaitFeedback.run_high _ _ _ _ lo (ReadySlots.shadow_before R _ hi),
      ReadyReset.reset_shadow R v i hi,smul_eq_mul]

end
end Coconut.G2WaitCommit

/-! ## Idle clocks through publication and caller setup -/

namespace Coconut.G2WaitCommit
noncomputable section
open C7DeployedLayout C7FixedTrialToRecords C7SameNetworkBoot G2DeployedParameters G2TerminalTransport
open C7R9Network (width stored Live)
open C7R9Tap (base data)
open C7R9Handoff (program)
open C7R9ReadyLayout (packet)
open C7R8RestoredReader (encoded)
open C7R8DualPayload (common portsOut)
open F4ReciprocalBitStream (recordBit)
set_option maxRecDepth 8000
set_option maxHeartbeats 850000
set_option quotPrecheck false

variable {p d r s : ℕ} {L : NoPELayout.Layout p}

def ReadyFrame (fit : Fits d L) (out : Phys p) : Prop :=
  ∃ x : Vec (width d), (∃ a : ℝ, 0<a ∧ out=a • pair (push (move fit) x)) ∧
    Quiet d x ∧ Silent L (push (move fit) x) ∧ push (move fit) x (exitSlot L)=0 ∧
    Dormant L (push (move fit) x)

def Regular {n : ℕ} (fit : Fits d L) (pr : C7R9Network.Program d r s)
    (eps K : ℚ) (hp : 0<eps) (fs : List (List Bool)) (seed : Phys p) (raw : Fin n→Bool)
    (k : ℕ) : Prop :=
  ∀ j≤k, ReadyFrame fit (run L (G2DeployedParameters.rows fit pr) eps K hp fs seed raw j).hidden

open private G2TargetPrefix.profile_silent from Coconut.G2TargetPrefix

theorem profile_valid {p d : ℕ} {L : NoPELayout.Layout p} (fit : Fits d L) (c : ℚ) (z : ℝ) :
    let x := BootTransition.profile L c z false
    Dormant L x ∧ Silent L x ∧ G2TargetPrefix.Free fit x := by
  dsimp only
  refine ⟨?_,G2TargetPrefix.profile_silent c z,?_⟩
  · intro i lo hi
    change BootTransition.profile L c z false (BootTransition.reg L i) = 0
    rw [BootTransition.profile_front]
    split_ifs <;> first | rfl | (subst i; norm_num [Fin.coe_ofNat_eq_mod] at lo)
  · rw [boot fit]
    exact G2TargetPrefix.free_push fit _

variable {p q h s n : ℕ} {L : NoPELayout.Layout p}
    {P : C7R6SearchBank.Ports q} {work : List (Groups.Group q h)} {m : ℕ}
local notation "w" => C7R4CommonRead.w m q
local notation "d" => (w+4)
local notation "u" => (common m q).unit.castAdd 4
local notation "gs" => C7R4CommonRead.table m work P.archive
variable {next : List (Groups.Group (base (C7R4CommonRead.w m q+4)) s)}
    {fit : Fits (C7R4CommonRead.w m q+4) L}
    {eps K : ℚ} {hp : 0<eps} {fs : List (List Bool)}
    {old : Phys (width (C7R4CommonRead.w m q+4))} {seed : Phys p} {raw : Fin n→Bool}
local notation "net" => program P work m next
local notation "v₀" => C7R4ArchiveWriter.base (C7R4CycleEntry.base m n q fs)
local notation "stage" => C7R9Bridge.stage P work m n fs
variable {hf : fs.length=6} {C t : ℕ} {b c : Bool} {v z : List Bool}
local notation "vals" => data n fs hf b v (c::z)
local notation "out" => portsOut b c (v.map recordBit ++ [3]) (z.map recordBit ++ [3])
local notation "sample" => Fin.append (Coupled.logical gs v₀ (t+1)) out
local notation "ex" => Execution P work m next fit eps K hp fs old seed raw hf C t b c v z
local notation "X" => Coupled.logical next (packet d vals)

local notation "seg" => Regular fit net eps K hp fs seed raw
local notation "go" => run L (rows fit net) eps K hp fs seed raw

theorem ready_encoded {p D : ℕ} {L : NoPELayout.Layout p} (fit : Fits D L)
    (i : Fin D) (x : Vec D) (a : ℝ) (unit : x i=1) {y : Phys p}
    (eq : ∃ c : ℝ, 0<c ∧ y=c • pair (push (move fit) (stored D (encoded i x) a))) :
    ReadyFrame fit y :=
  ⟨_,eq,quiet_encoded _ _ _,silent_encoded fit i x a unit,(exit_stored ..).trans (encoded_exit i x),
    dormant_push fit _ (dormant_encoded i x a)⟩

/-- The whole parser, search, publication, latch and release have an idle
reader. All facts at the release itself use the actual packet. -/
theorem release_path (e : ex) : seg (t+2) := by
  intro j hj
  by_cases early : j≤t
  · exact ready_encoded fit u (stage j) 0 (C7R9Bridge.carrier P work m fs hf j) (e.prior j early).2
  rcases (show j=t+1 ∨ j=t+2 by omega) with eq|eq <;> subst j
  · have unit : (sample) u=1 :=
      (Fin.append_left ..).trans (C7R8ShortPhysical.source_unit_one P work m fs hf _)
    exact ready_encoded fit u sample 1 unit e.readFrame.2
  · have live := C7R9Handoff.live_entry d vals rfl (C7R9Tap.entry d n fs hf b v (c::z))
    exact ⟨_,e.released.2,quiet_stored _ _ 0 live.ready live.idle,silent_packet fit vals rfl,
      (exit_stored fit (packet d vals) 0).trans (packet_exit d vals),dormant_push fit _ (dormant_packet d vals)⟩

/-- The caller may depend on the whole program, but each instruction so
far must be justified on the vector it actually encounters. -/
theorem caller_path (hK : 0<K) (e : ex) (k : ℕ)
    (live : ∀ j≤k, Live d (X j)) (steps : ∀ j<k, Waiting d (X j) (X (j+1))) :
    seg (t+2+k) := by
  have path := (waiting_path hK e k (fun j hj => live j hj.le) steps).2
  intro j hj
  by_cases early : j≤t+2
  · exact release_path e j early
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge early)
  have hi : i≤k := by omega
  obtain ⟨off,⟨unit,accept,target,low⟩,hid⟩ := path i hi
  have a := live i hi
  exact ⟨_,hid,quiet_stored d _ 0 a.ready a.idle,
    silent_stored fit (X i) 0 (by rw [unit]; norm_num) accept target,
    (exit_stored fit _ _).trans off,dormant_push fit _ ((low_stored_iff d (X i) 0).mpr low)⟩

end
end Coconut.G2WaitCommit

/-! ## Scale comparison with the reference execution -/

namespace Coconut.G2WaitCommit
noncomputable section
open C7DeployedLayout G2DeployedParameters G2TerminalTransport
open G2TargetPrefix (relative Rescaled free_push)
open C7R9Network (width)
open Groups (Group)
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
set_option quotPrecheck false

variable {p d r s n B U : ℕ} {L : NoPELayout.Layout p}
variable (ts : List (Group p U)) (room : Room d B L) (fit : Fits d L) (pr : C7R9Network.Program d r s)
    (eps K : ℚ) (hp : 0<eps) (fs : List (List Bool)) (seed : Phys p) (raw : Fin n→Bool)
local notation "base" => run L (G2DeployedParameters.rows fit pr) eps K hp fs seed raw
local notation "go" => run L (fullRows ts fit pr room) eps K hp fs seed raw
local notation "J" => (commit U fit pr room).A
local notation "loop" => feedbackZ L (frontRows ts fit pr room) (commit U fit pr room) eps K hp fs seed raw

local notation "past" => Regular fit pr eps K hp fs seed raw
local notation "link" => (fun j => Rescaled (base j).hidden (go j).hidden)

/-- Induct directly on the new feedback state. The first pair comes from
a new prefill, and both copies of physical_step use their own caches. -/
theorem mirror (silent : Passive room ts) (hK : 0<K) (k : ℕ) (valid : ∀ i<k, ReadyFrame fit (base i).hidden) :
    link k := by
  induction k with
  | zero =>
    have left := start L (G2DeployedParameters.rows fit pr) eps K hp fs seed raw hK
    have right := start L (fullRows ts fit pr room) eps K hp fs seed raw hK
    obtain ⟨hd,hs,hf⟩ := profile_valid fit (C7SameNetworkBoot.constant fs) (BosRead.fingerprint (n+1))
    rw [full_run ts fit pr room silent _ hd hs hf] at right
    exact relative left right
  | succ j ih =>
    obtain ⟨x,orig,quiet,hs,_,hd⟩ := valid j (by omega)
    have actual := (ih (fun i hi => valid i (by omega))).transfer orig
    obtain ⟨rdy,idleX⟩ := idle fit _ quiet.1 quiet.2
    have left := physical_step L (G2DeployedParameters.rows fit pr) eps K hp fs seed raw hK j _ orig rdy idleX
    have right := physical_step L (fullRows ts fit pr room) eps K hp fs seed raw hK j _ actual rdy idleX
    rw [full_run ts fit pr room silent _ hd hs (free_push fit x)] at right
    exact relative left right

theorem mirror_on (silent : Passive room ts) (hK : 0<K) {k : ℕ} (seg : past k) (i : ℕ) (hi : i≤k+1) : link i :=
  mirror ts room fit pr eps K hp fs seed raw silent hK i (fun j hj => seg j (by omega))

/-- Proposal on the new commit matrix of the longer network, on
its own first-LN output. This lemma also applies to the first nonquiet
proposal after a legal idle-reader prefix. -/
theorem proposed_step (silent : Passive room ts) (hK : 0<K) {k : ℕ} (seg : past k) :
    ∃ a : ℝ, 0<a ∧ pair (proposed J (loop k))=a • (base (k+1)).hidden := by
  obtain ⟨x,orig,quiet,hs,_,hd⟩ := seg k le_rfl
  have actual := (mirror_on ts room fit pr eps K hp fs seed raw silent hK seg k (by omega)).transfer orig
  obtain ⟨rdy,idleX⟩ := idle fit _ quiet.1 quiet.2
  have left := physical_step L (G2DeployedParameters.rows fit pr) eps K hp fs seed raw hK k _ orig rdy idleX
  unfold run at actual
  rw [full_network] at actual
  obtain ⟨b,hb,eq⟩ := feedback_value L (frontRows ts fit pr room) (commit U fit pr room) eps K hp fs seed raw hK
    (commit_D U fit pr room) k _ actual rdy idleX
  change proposed J (loop k) = b • Groups.run (fullRows ts fit pr room) _ at eq
  rw [full_run ts fit pr room silent _ hd hs (free_push fit x)] at eq
  apply relative left
  exact ⟨b,hb,by rw [eq,pair_smul]⟩

theorem proposed_after (silent : Passive room ts) (hK : 0<K) {k : ℕ} (seg : past k) {y : Vec p}
    (next : ∃ b : ℝ, 0<b ∧ (base (k+1)).hidden=b • pair y) :
    ∃ a : ℝ, 0<a ∧ proposed J (loop k)=a • y := by
  have hstep : Rescaled (base (k+1)).hidden (pair (proposed J (loop k))) :=
    proposed_step ts room fit pr eps K hp fs seed raw silent hK seg
  obtain ⟨a,ha,out⟩ := hstep.transfer next
  exact ⟨a,ha,funext fun i => by simpa only [Pi.smul_apply,pair_inl] using congrFun out (.inl i)⟩

end
end Coconut.G2WaitCommit

namespace Coconut.G2WaitCommit
noncomputable section
open C7DeployedLayout C7FixedTrialToRecords C7SameNetworkBoot G2DeployedParameters G2TerminalTransport
open C7R9Network (width stored Live)
open C7R9Tap (base data)
open C7R9Handoff (program)
open C7R9ReadyLayout (packet)
open C7R8RestoredReader (encoded)
open C7R8DualPayload (common portsOut)
open F4ReciprocalBitStream (recordBit)
set_option maxRecDepth 8000
set_option maxHeartbeats 850000
set_option quotPrecheck false

variable {p q h s n : ℕ} {L : NoPELayout.Layout p}
    {P : C7R6SearchBank.Ports q} {work : List (Groups.Group q h)} {m : ℕ}
local notation "w" => C7R4CommonRead.w m q
local notation "d" => (w+4)
local notation "u" => (common m q).unit.castAdd 4
local notation "gs" => C7R4CommonRead.table m work P.archive
variable {next : List (Groups.Group (base (C7R4CommonRead.w m q+4)) s)}
    {fit : Fits (C7R4CommonRead.w m q+4) L}
    {eps K : ℚ} {hp : 0<eps} {fs : List (List Bool)}
    {old : Phys (width (C7R4CommonRead.w m q+4))} {seed : Phys p} {raw : Fin n→Bool}
local notation "net" => program P work m next
local notation "v₀" => C7R4ArchiveWriter.base (C7R4CycleEntry.base m n q fs)
local notation "stage" => C7R9Bridge.stage P work m n fs
variable {hf : fs.length=6} {C t : ℕ} {b c : Bool} {v z : List Bool}
local notation "vals" => data n fs hf b v (c::z)
local notation "out" => portsOut b c (v.map recordBit ++ [3]) (z.map recordBit ++ [3])
local notation "sample" => Fin.append (Coupled.logical gs v₀ (t+1)) out
local notation "ex" => Execution P work m next fit eps K hp fs old seed raw hf C t b c v z
local notation "X" => Coupled.logical next (packet d vals)

local notation "seg" => Regular fit net eps K hp fs seed raw
local notation "go" => run L (rows fit net) eps K hp fs seed raw

variable {U B : ℕ} (ts : List (Groups.Group p U)) (room : Room (C7R4CommonRead.w m q+4) B L)
local notation "fg" => frontRows ts fit net room
local notation "J" => (commit U fit net room).A
local notation "actual" => run L (fullRows ts fit net room) eps K hp fs seed raw
local notation "loop" => feedbackZ L fg (commit U fit net room) eps K hp fs seed raw
local notation "new" => promptZ L fg (commit U fit net room) eps K hp fs seed raw

theorem raw_pass (silent : Passive room ts) (hK : 0<K) (i : Fin (n+2)) : QuietPair L J (new i) := by
  obtain ⟨x,unit,init⟩ := boot_encoded P work m next (BosRead.fingerprint i.val) fs
  obtain ⟨a,ha,eq⟩ := prompt_value L fg (commit U fit net room) eps K hp fs seed raw hK (commit_D U fit net room) i
  change proposed J (new i) = a • Groups.run (fullRows ts fit net room) _ at eq
  obtain ⟨hd,hs,hfP⟩ := profile_valid fit (constant fs) (BosRead.fingerprint i.val)
  rw [full_run ts fit net room silent _ hd hs hfP,rows_boot] at eq
  erw [init] at eq
  refine ⟨?_,prompt_paired _ _ _ _ _ _ _ _ _ hK i⟩
  rw [eq]
  exact ⟨silent_scale a ha.le (silent_encoded fit _ _ _ unit),
    by rw [Pi.smul_apply,exit_stored,encoded_exit,smul_zero]⟩

theorem caller_output (silent : Passive room ts) (hK : 0<K) (e : ex) (k : ℕ)
    (live : ∀ j≤k, Live d (X j)) (steps : ∀ j<k, Waiting d (X j) (X (j+1))) :
    ∃ a : ℝ, 0<a ∧ proposed J (loop (t+2+k)) =
      a • push (move fit) (stored d (Groups.run next (X k)) 0) := by
  have path := (waiting_path hK e k (fun j hj => live j hj.le) steps).2
  have post := (e.follow_idle hK (k+1) (fun i hi => live i (Nat.le_of_lt_succ hi))
    (fun i hi => (path i (Nat.le_of_lt_succ hi)).2.1.2.2.2)).2
  exact proposed_after ts room fit net eps K hp fs seed raw silent hK (caller_path hK e k live steps) post

end
end Coconut.G2WaitCommit

/-! ## Actual records and trial transcript -/

namespace Coconut.G2WaitCommit
noncomputable section
open G2DeployedParameters
open C7DeployedLayout EncodedParserFeedbackRun
open C7FixedTrialToRecords C7SameNetworkBoot
open C7R9Network (width stored Live)
open C7R9Tap (base data)
open C7R9Handoff (program)
open C7R9FullLayout (frame)
open C7R9ReadyLayout (packet)
open C7R8RestoredReader (encoded)
open C7R8DualPayload (common portsOut)
open F4ReciprocalBitStream
open Round2Output ConstantParserPrefixCost
set_option maxRecDepth 7000
set_option maxHeartbeats 750000
set_option quotPrecheck false

variable {p q r s n m U B : ℕ} {L : NoPELayout.Layout p}
    (ts : List (Groups.Group p U)) (room : Room (C7R4CommonRead.w m q+4) B L)
    (P : C7R6SearchBank.Ports q) (work : List (Groups.Group q r))
local notation "w" => C7R4CommonRead.w m q
local notation "d" => (w+4)
local notation "u" => (common m q).unit.castAdd 4
local notation "gs" => C7R4CommonRead.table m work P.archive
variable (next : List (Groups.Group (base (C7R4CommonRead.w m q+4)) s))
    (fit : Fits (C7R4CommonRead.w m q+4) L)
    (eps K : ℚ) (hp : 0<eps) (fs : List (List Bool))
    (initial : Phys (width (C7R4CommonRead.w m q+4))) (seed : Phys p) (raw : Fin n→Bool)
local notation "net" => program P work m next
local notation "ref" => C7R9Network.run net eps K hp fs initial raw
local notation "go" => run L (fullRows ts fit net room) eps K hp fs seed raw
local notation "same" => (fun j x => SameFrame (move fit) x (ref j).hidden (go j).hidden)
local notation "v₀" => C7R4ArchiveWriter.base (C7R4CycleEntry.base m n q fs)
local notation "read" => (fun j => C7R9Ports.read m q (pull (move fit) (go j).hidden))
local notation "bank" => (fun j => C7R9Ports.bank m q (pull (move fit) (go j).hidden))
local notation "oldRead" => (fun j => C7R9Ports.read m q (ref j).hidden)
local notation "oldBank" => (fun j => C7R9Ports.bank m q (ref j).hidden)
local notation "stage" => C7R9Bridge.stage P work m n fs

variable (hf : fs.length=6) (C t : ℕ) (b c : Bool) (v z : List Bool)
local notation "vals" => data n fs hf b v (c::z)
local notation "out" => portsOut b c (v.map recordBit ++ [3]) (z.map recordBit ++ [3])
local notation "sample" => stored d (encoded u (Fin.append (Coupled.logical gs v₀ (t+1)) out)) 1
local notation "source" => C7R9Handoff.Result P work m next eps K hp fs initial raw hf C t b c v z

local notation "τ" => parserTicks fs
local notation "regAt" => (fun j => (C7R4ArchiveWriter.sourcePort
  (C7R4CycleEntry.leftPort m q (Entry.reg (RawShort.K m) j))).castAdd 4)
local notation "wire" => (fun j => callerAt fit (Fin.natAdd (readerWidth d) j))
local notation "measure" => (fun i => (go τ).hidden (.inl (wire (regAt i))) /
  (go τ).hidden (.inl (wire u)))

/-- A run on the chosen layout, together with its reference implementation.
The program with the WAIT commit starts from the raw word and keeps its own per-layer history.
All the deployed measurements below are on one fixed network and clock. -/
structure Publication : Prop where
  reference : source
  history : History L (fullRows ts fit net room) eps K hp fs seed raw
  depth_eq : (network L (fullRows ts fit net room) eps K hp fs).length =
    ts.length+groups net+5
  start : parserTicks fs ≤ t
  cost : t+3 ≤ parserTicks fs+(C+2)*(C7R5Sizes.L (n+2))^5
  total : b::v=C7RecoveredLengthRecords.payload (n+2)
  length : valueLE (c::z).reverse=n
  prior : ∀ j≤t, same j (stored d (encoded u (stage j)) 0)
  priorRead : ∀ j≤t, BankView fit u (stage j) (go j).hidden
  parser : 0<(go τ).hidden (.inl (wire u)) ∧ ∀ i : EncodedParserGates.Reg,
    measure i = EncodedParserGates.registerVector (EncodedConstantParser.encode
      (parseSix (BosRead.fingerprint (n+1)) (packed fs))) i
  bank_eq : ∀ j≤t, bank j=oldBank j
  quiet : ∀ j<t, read j (pub .ordinary)=0
  published : Published (b::v) (c::z) [] [] (read t) (read (t+1))
  readFrame : same (t+1) sample
  pulseRead : BankView fit u (Fin.append (Coupled.logical gs v₀ (t+1)) out) (go (t+1)).hidden
  released : same (t+2) (frame d vals)
  readings : SixRead fit n fs hf b c v z (go (t+2)).hidden
  first : same (t+3) (stored d (Groups.run next (packet d vals)) 0)

variable {P work next fit eps K hp fs initial seed raw hf C t b c v z}
local notation "receipt" => Execution P work m next fit eps K hp fs initial seed raw hf C t b c v z

theorem publish (silent : Passive room ts) (hK : 0<K) (e : receipt)
    (seg : Regular fit net eps K hp fs seed raw (t+2)) :
    Publication ts room P work next fit eps K hp fs initial seed raw hf C t b c v z := by
  have lift := mirror_on ts room fit net eps K hp fs seed raw silent hK seg
  have pre (j : ℕ) (hj : j≤t) : same j (stored d (encoded u (stage j)) 0) :=
    (lift j (by omega)).frame (e.prior j hj)
  have view (j : ℕ) (hj : j≤t) :=
    bank_view fit u (stage j) 0 (C7R9Bridge.carrier P work m fs hf j) (pre j hj)
  have latch : same (t+1) sample := (lift (t+1) (by omega)).frame e.readFrame
  have released : same (t+2) (frame d vals) := (lift (t+2) (by omega)).frame e.released
  have obs (j : ℕ) (hj : j≤t) := C7DeployedLayout.ports m q fit (pre j hj)
  refine ⟨e.reference,history L (fullRows ts fit net room) eps K hp fs seed raw,
    full_depth ts fit net room eps K hp fs,e.start,e.cost,e.total,e.length,pre,view,?_,?_,?_,?_,latch,?_,
    released,six_read fit n fs hf b c v z released,(lift (t+3) (by omega)).frame e.first⟩
  · have measured := view τ e.start
    refine ⟨measured.1,fun i => ?_⟩
    exact (measured.2 (regAt i)).1.trans ((C7R9Bridge.lane P work m fs τ _).trans
      ((C7R9Bridge.fields P work m eps K hp fs raw hK hf τ le_rfl i).trans
        (finished_registers _ fs hf i).symm))
  · intro j hj
    exact (obs j hj).1
  · intro j hj
    exact (congrFun (obs j hj.le).2 _).trans (e.reference.quiet j hj)
  · dsimp only
    rw [(obs t le_rfl).2,(C7DeployedLayout.ports m q fit latch).2]
    exact e.reference.published
  · apply bank_view fit _ _ 1 _ latch
    exact (Fin.append_left ..).trans (C7R8ShortPhysical.source_unit_one P work m fs hf _)

end
end Coconut.G2WaitCommit

namespace Coconut.G2WaitCommit
noncomputable section
open G2DeployedParameters
open C7DeployedLayout C7FixedTrialToRecords C7SameNetworkBoot C7RecoveredLengthRecords
open C7R6Recirculate (Body ports)
open C7R8CleanReplay (Steps)
open C7R5WriterTiming (writerDelay)
open C7R9Network (width)
open C7R9Tap (base)
open ConstantParserPrefixCost (parserTicks)
open Round2Output
set_option quotPrecheck false
set_option maxRecDepth 8500
set_option maxHeartbeats 1200000

variable {p a r s n m U N : ℕ} {L : NoPELayout.Layout p} (ts : List (Groups.Group p U))
    (room : Room (C7R4CommonRead.w m (C7CycleReset.width a 7)+4) N L) (B : Body a r) (M : ℕ)
local notation "q" => C7CycleReset.width a 7
local notation "d" => (C7R4CommonRead.w m q+4)
local notation "work" => C7R8Retire.rows B M
variable (next : List (Groups.Group (base (C7R4CommonRead.w m (C7CycleReset.width a 7)+4)) s))
    (fit : Fits (C7R4CommonRead.w m (C7CycleReset.width a 7)+4) L)
    (eps K : ℚ) (hp : 0<eps) (fs : List (List Bool))
    (seed : Phys p) (raw : Fin n→Bool)
local notation "τ" => parserTicks fs
local notation "net" => C7R9Handoff.program (ports B) work m next
local notation "go" => run L (fullRows ts fit net room) eps K hp fs seed raw
local notation "bank" => (fun j => C7R9Ports.bank m q (pull (move fit) (go j).hidden))

/-- Reset and comparison samples on this network, up to its first publication. -/
def PrefixTrials (t : ℕ) (tr : Transcript) : Prop :=
  ∃ e, t=τ+e+writerDelay n ∧ Steps B bank n τ initial tr (n+2) (τ+e) ∧
    tr.length≤2*(n+2).log2+3

variable {B M next fit eps K hp fs seed raw}

theorem publish_trials {old : Phys (width d)} {hf : fs.length=6} {t C : ℕ}
    {b c : Bool} {v z : List Bool} {tr : Transcript}
    (e : Execution (ports B) work m next fit eps K hp fs old seed raw hf C t b c v z)
    (real : Publication ts room (ports B) work next fit eps K hp fs old seed raw hf C t b c v z)
    (trial : Trials B M m next fit eps K hp fs seed raw t tr) :
    PrefixTrials ts room B M next fit eps K hp fs seed raw t tr := by
  obtain ⟨finish,eq,path,count⟩ := trial
  refine ⟨finish,eq,path.congr_on ?_,count⟩
  intro j _ hj
  have jt : j≤t := by omega
  exact (real.bank_eq j jt).trans (e.bank_eq j jt).symm

end
end Coconut.G2WaitCommit

/-! ## Physical rows through the handoff -/

namespace Coconut.G2WaitCommit
noncomputable section
open C7DeployedLayout G2DeployedParameters G2TerminalTransport
open C7R9Network (Program)
open G2TargetPrefix (Bound SafeAction Free safe_pass read_bound free_push)
set_option maxRecDepth 8500
set_option maxHeartbeats 1000000
set_option quotPrecheck false

variable {p d r s n U B : ℕ} {L : NoPELayout.Layout p}
    (ts : List (Groups.Group p U)) (room : Room d B L) (fit : Fits d L) (pr : Program d r s)
    (eps K : ℚ) (hp : 0<eps) (fs : List (List Bool)) (seed : Phys p) (raw : Fin n→Bool)
local notation "gs" => frontRows ts fit pr room
local notation "g" => G2WaitCommit.commit U fit pr room
local notation "go" => run L (fullRows ts fit pr room) eps K hp fs seed raw
local notation "input" => promptZ L gs g eps K hp fs seed raw
local notation "loop" => feedbackZ L gs g eps K hp fs seed raw
local notation "window" => Regular fit pr eps K hp fs seed raw

/-- The first k feedback proposals are quiet. The state *entering* the
next pass is still protected. This distinction allows the handoff to fire. -/
structure Before (k : ℕ) : Prop where
  positive : 0<K
  history : History L (fullRows ts fit pr room) eps K hp fs seed raw
  prompt : ∀ i, QuietPair L (g).A (input i)
  feedback : ∀ i<k, QuietPair L (g).A (loop i)
  state : ∀ i≤k, Bound fit (go i).hidden

local notation "pre" => Before ts room fit pr eps K hp fs seed raw

theorem protect (silent : Passive room ts) (hK : 0<K) {k : ℕ} (seg : window k)
    (boot : ∀ i, QuietPair L (g).A (input i)) : pre k := by
  refine ⟨hK,C7DeployedLayout.history L (fullRows ts fit pr room) eps K hp fs seed raw,boot,?_,?_⟩
  · intro j hj
    obtain ⟨x,next,_,hs,zero,_⟩ := seg (j+1) hj
    have prior : window j := fun i hi => seg i (hi.trans hj.le)
    obtain ⟨a,ha,eq⟩ := proposed_after ts room fit pr eps K hp fs seed raw silent hK prior next
    refine ⟨?_,feedback_paired _ _ _ _ _ _ _ _ _ hK j⟩
    rw [eq]
    exact ⟨silent_scale a ha.le hs,by rw [Pi.smul_apply,zero,smul_zero]⟩
  · intro j hj
    obtain ⟨x,orig,quiet,hs,zero,_⟩ := seg j hj
    obtain ⟨a,ha,eq⟩ := (mirror_on ts room fit pr eps K hp fs seed raw silent hK seg j (by omega)).transfer orig
    refine ⟨⟨initialized_scale L ha eq (idle fit x quiet.1 quiet.2).1 hs,?_⟩,?_⟩
    · rw [eq,Pi.smul_apply,pair_inl,zero,smul_zero]
    · intro i hi
      change (go j).hidden (.inl i) = 0
      rw [eq,Pi.smul_apply,pair_inl,free_push fit x i hi,smul_zero]

variable {ts room fit pr eps K hp fs seed raw} {k : ℕ}
local notation "step" => SafeAction fit gs g eps K hp fs seed raw

theorem Before.restrict (w : pre k) {j : ℕ} (le : j≤k) : pre j :=
  ⟨w.positive,w.history,w.prompt,fun i hi => w.feedback i (hi.trans_le le),
    fun i hi => w.state i (hi.trans le)⟩

theorem Before.next (w : pre k) (action : step k) : pre (k+1) := by
  have had := w.state k le_rfl
  unfold run at had
  rw [full_network] at had
  obtain ⟨_,here,after⟩ := safe_pass fit gs g eps K hp fs seed raw w.positive (G2WaitCommit.commit_D U fit pr room) k had action
  refine ⟨w.positive,w.history,w.prompt,?_,?_⟩
  · intro i hi
    obtain lt|rfl := lt_or_eq_of_le (Nat.le_of_lt_succ hi)
    · exact w.feedback _ lt
    · exact here
  · intro i hi
    obtain lt|rfl := lt_or_eq_of_le hi
    · exact w.state _ (Nat.le_of_lt_succ lt)
    · unfold run
      rw [full_network]
      exact after

theorem Before.extend (w : pre k) (count : ℕ) (steps : ∀ i<count, step (k+i)) : pre (k+count) := by
  induction count with
  | zero => exact w
  | succ i ih => exact (ih (fun j hj => steps j (by omega))).next (steps i (by omega))

/-- A selected handoff need not obey the protected instruction predicate.
It suffices to identify the complete logical output on the actual read. -/
theorem Before.output (w : pre k) :
    ∃ x, afterRead L gs g eps K hp fs seed raw k=pair x ∧ Silent L x ∧ Free fit x ∧
      (∃ v, loop k=pair v) ∧
      (∃ a : ℝ, 0<a ∧ proposed (g).A (loop k)=a • Groups.run (fullRows ts fit pr room) x) ∧
      (∃ b : ℝ, 0<b ∧ (go (k+1)).hidden=b • pair (Groups.run (fullRows ts fit pr room) x)) := by
  have had := w.state k le_rfl
  unfold run at had ⊢
  rw [full_network] at had ⊢
  obtain ⟨⟨⟨x,read,_,silent⟩,_⟩,free⟩ := read_bound fit gs g eps K hp fs seed raw w.positive k had
  have fx : Free fit x := by intro i hi; simpa only [read,pair_inl] using free i hi
  exact ⟨x,read,silent,fx,feedback_paired _ _ _ _ _ _ _ _ _ w.positive k,
    inclusive_value L gs g eps K hp fs seed raw w.positive (G2WaitCommit.commit_D U fit pr room) k x read⟩

end
end Coconut.G2WaitCommit

namespace Coconut.G2WaitCommit
noncomputable section
open C7DeployedLayout G2DeployedParameters G2TerminalTransport NoPEExactPathBridge
open T7FirstLower T7FirstLower.Reached T7FirstLower.Reached.Fixed
open G2TargetPrefix (inlet ClearAt clear_prompt clear_feedback)
open private G2TerminalTransport.native_prompt from Coconut.G2TerminalTransport
set_option quotPrecheck false
set_option maxRecDepth 8500
set_option maxHeartbeats 1000000

/-- The exit proposal on the next feedback pass, with the entire preceding
window on the same network, seed and prompt. -/
structure Pulse {p d r s n U B : ℕ} {L : NoPELayout.Layout p}
    (ts : List (Groups.Group p U)) (room : Room d B L) (fit : Fits d L) (pr : C7R9Network.Program d r s)
    (eps K : ℚ) (hp : 0<eps) (fs : List (List Bool)) (seed : Phys p) (raw : Fin n→Bool)
    (k : ℕ) : Prop where
  before : Before ts room fit pr eps K hp fs seed raw k
  fires : ∃ a : ℝ, 0<a ∧ proposed (G2WaitCommit.commit U fit pr room).A
    (feedbackZ L (frontRows ts fit pr room) (G2WaitCommit.commit U fit pr room) eps K hp fs seed raw k)=a • marker L

variable {p d r s U B k : ℕ} {L : NoPELayout.Layout p}
    {ts : List (Groups.Group p U)} {room : Room d B L} {fit : Fits d L} {pr : C7R9Network.Program d r s}
    {eps K : ℚ} {hp : 0<eps} {fs : List (List Bool)} (raw : List Bool)
local notation "gs" => frontRows ts fit pr room
local notation "front" => network L gs eps K hp fs
local notation "g" => G2WaitCommit.commit U fit pr room
local notation "last" => C7R3ReaderPrefix.compute L eps K hp g
local notation "bs" => (front ++ [last])
local notation "z" => (fun i => terminalMid last front
    (stateAt (alphabet L) bs raw i).caches (stream (alphabet L) bs raw i))
local notation "entryAt" => inlet L (ordinaryRows ts fit pr room) g eps K hp fs raw

/-- The handoff's read entrance is protected even though its own proposal
is excluded from the preceding quiet interval. -/
theorem Before.absolute (w : Before ts room fit pr eps K hp fs 0 raw.get k) :
    (∀ i<raw.length+2+k, QuietPair L (g).A (z i)) ∧
    (∀ i≤raw.length+2+k, ClearAt fit (entryAt i)) := by
  constructor
  · intro i hi
    by_cases prompt : i<raw.length+2
    · let a : Fin (raw.length+2) := ⟨i,prompt⟩
      dsimp only
      rw [G2TerminalTransport.native_prompt L gs g eps K hp fs (alphabet L) raw (prompt_rows L raw) a]
      exact w.prompt a
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt prompt)
      dsimp only
      rw [native_feedback L gs g eps K hp fs (alphabet L) raw (prompt_rows L raw) j]
      exact w.feedback j (by omega)
  · intro i hi
    by_cases prompt : i<raw.length+2
    · exact clear_prompt fit (ordinaryRows ts fit pr room) g eps K hp fs raw w.positive ⟨i,prompt⟩
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt prompt)
      exact clear_feedback fit (ordinaryRows ts fit pr room) g eps K hp fs raw w.positive j (w.state j (by omega))

/-- The same paired inlet witnesses the target and reserved workspace zeros, including
the inlet of the first possible handoff. -/
theorem Before.inlet_zero (w : Before ts room fit pr eps K hp fs 0 raw.get k)
    (i : ℕ) (hi : i≤raw.length+2+k) :
    ∃ v, entryAt i=pair v ∧ (∀ j, v (targetAt L j)=0) ∧ (∀ j, v (sh room j)=0) := by
  obtain ⟨v,eq,zs,free⟩ := ((w.absolute raw).2 i hi).extra room
  exact ⟨v,eq,zs,fun j => free (Fin.natAdd 5 j)⟩

theorem Pulse.absolute (w : Pulse ts room fit pr eps K hp fs 0 raw.get k) :
    let i := raw.length+2+k
    (∀ j < i, QuietPair L (g).A (z j)) ∧
    (∀ j ≤ i, ClearAt fit (entryAt j)) ∧ (∃ v, z i=pair v) ∧
    ∃ a : ℝ, 0<a ∧ proposed (g).A (z i)=a • marker L ∧
      proposed (g).A (z i) (exitSlot L)=a ∧ proposed (g).A (z i) (exitSlot L)≠0 := by
  obtain ⟨prior,clear⟩ := w.before.absolute raw
  refine ⟨prior,clear,?_⟩
  dsimp only
  rw [native_feedback L gs g eps K hp fs (alphabet L) raw (prompt_rows L raw) k]
  obtain ⟨a,pos,eq⟩ := w.fires
  have exit : proposed (g).A (feedbackZ L gs g eps K hp fs 0 raw.get k) (exitSlot L)=a := by
    rw [eq,Pi.smul_apply,marker_exit,smul_eq_mul,mul_one]
  exact ⟨feedback_paired _ _ _ _ _ _ _ _ _ w.before.positive k,a,pos,eq,exit,
    exit ▸ pos.ne'⟩

end
end Coconut.G2WaitCommit

/-! ## Target bank and proposal transport -/

namespace Coconut.G2WaitCommit
noncomputable section
open C7DeployedLayout G2DeployedParameters
open G2TerminalTransport (proposed proposed_pair rawOrdinary feedbackZ afterRead Silent marker)
open Groups (Group)
open private G2TerminalTransport.before_linear from Coconut.G2TerminalTransport
set_option maxRecDepth 8500
set_option maxHeartbeats 1200000
set_option quotPrecheck false

variable {p d k r s u n : ℕ} {L : NoPELayout.Layout p}

def shEmbedding (room : Room d k L) : Fin k ↪ Fin p := ⟨sh room,sh_injective room⟩

theorem gs_push (u : ℕ) (fit : Fits d L) (pr : C7R9Network.Program d r s)
    (room : Room d k L) (y : Vec k) :
    qmul (J fit pr room) (Groups.run (gs u fit pr room) (push (shEmbedding room) y)) =
      push (shEmbedding room) y :=
  gs_supported u fit pr room _ (fun i e => push_off (shEmbedding room) y i e)

theorem gs_free (u : ℕ) (fit : Fits d L) (pr : C7R9Network.Program d r s)
    (room : Room d k L) (x : Vec p) (h : ∀ j, x (sh room j)=0) :
    ∀ j, qmul (J fit pr room) (Groups.run (gs u fit pr room) x) (sh room j)=0 :=
  fun j => (gs_sh u fit pr room x j).trans (h j)

variable (t : List (Group p u)) (fit : Fits d L) (pr : C7R9Network.Program d r s) (room : Room d k L)

/-- On a target execution the installed prefix hands the old segment an
actual workspace vector. There is no sign or magnitude condition on y. -/
theorem target_transfer (x : Vec p) (hz : Dormant L x) (safe : ClearPrefixes room t x)
    (y : Vec k) (target : Groups.run t x=push (shEmbedding room) y) :
    qmul (J fit pr room) (Groups.run («prefix» d r s room t ++ gs u fit pr room) x) =
      push (shEmbedding room) y := by
  have h := prefix_dormant d r s room t x safe («prefix» d r s room t).length
  rw [List.take_length,at_rest room x hz (safe 0)] at h
  have len : («prefix» d r s room t).length=t.length := by simp [«prefix»]
  have stay : turn room (push (shEmbedding room) y)=push (shEmbedding room) y := by
    apply turn_fixed
    · exact fun i => push_off _ _ _ (fun ⟨j,e⟩ => clk_ne_sh room i j e.symm)
    · exact fun i => push_off _ _ _ (fun ⟨j,e⟩ => aux_ne_sh room i j e.symm)
  rw [len,List.take_length,target,stay] at h
  rw [Groups.run_append,h,gs_push]

theorem proposal_back (x : Vec p) (ha : Vacant room x) (a : ℝ) :
    proposed (J fit pr room) (a • pair (turn room x)) =
      proposed (G2TerminalTransport.commit fit pr).A (a • pair x) := by
  rw [proposed_pair,proposed_pair,J_back fit pr room _ ha]

variable (eps K : ℚ) (hp : 0<eps) (fs : List (List Bool)) (seed : Phys p) (raw : Fin n → Bool)
local notation "front" => frontRows t fit pr room
local notation "g" => commit u fit pr room
local notation "read" => afterRead L front g eps K hp fs seed raw
local notation "mid" => feedbackZ L front g eps K hp fs seed raw

/-- The first normalization of the final block is evaluated using the new
stack's own caches. The coefficient includes all preceding normalizations
after the two readers. -/
theorem feedback_proposal (hk : 0<K) (j : ℕ) (x : Vec p) (entry : read j=pair x) :
    let y := Groups.run front x
    let a := scale eps (Groups.runScale eps K front 1 x) y
    0<a ∧ mid j=a • pair y ∧
      proposed (J fit pr room) (mid j)=a • Groups.run (fullRows t fit pr room) x := by
  intro y a
  have pos : 0<p := by have := L.base.room; omega
  have out : mid j=a • pair y := by
    rw [feedbackZ,G2TerminalTransport.terminal_split]
    unfold NoPEExactPathBridge.firstLN
    rw [G2TerminalTransport.compute_mix,add_zero,G2TerminalTransport.before_linear,
      entry,← one_smul ℝ (pair x),Groups.runBlocks_pair pos eps K hp hk _ one_pos,layerNorm_pair pos]
    rfl
  refine ⟨scale_pos hp (Groups.runScale_pos eps K hp hk _ one_pos x) _,out,?_⟩
  rw [out,proposed_pair,fullRows,Groups.run_append,Groups.run,Groups.run,
    G2TerminalTransport.eval_linear _ (commit_D ..),commit_A]

theorem feedback_dormant (hk : 0<K) (j : ℕ) (x : Vec p) (entry : read j=pair x)
    (hz : Dormant L x) (safe : ClearPrefixes room t x) :
    let y := Groups.run (rawOrdinary fit pr) (Groups.run t x)
    ∃ a : ℝ, 0<a ∧ mid j=a • pair (turn room y) ∧
      proposed (J fit pr room) (mid j) =
        proposed (G2TerminalTransport.commit fit pr).A (a • pair y) := by
  intro y
  obtain ⟨pos,eq,_⟩ := feedback_proposal t fit pr room eps K hp fs seed raw hk j x entry
  let a := scale eps (Groups.runScale eps K front 1 x) (Groups.run front x)
  have midEq : mid j=a • pair (turn room y) :=
    eq.trans (congrArg (fun z => a • pair z) (front_dormant t fit pr room x hz safe))
  refine ⟨a,pos,midEq,?_⟩
  have hv := safe t.length
  rw [List.take_length] at hv
  have after := ordinary_clear fit pr room _ hv (rawOrdinary fit pr).length
  rw [List.take_length] at after
  rw [midEq,proposal_back fit pr room y after]

end
end Coconut.G2WaitCommit

/-! ## A final caller transition -/

namespace Coconut.G2WaitCommit
noncomputable section
open C7DeployedLayout G2DeployedParameters G2TerminalTransport
open G2TargetPrefix (Free)
set_option maxRecDepth 9000
set_option maxHeartbeats 1100000
set_option quotPrecheck false

variable {p d r s u n k b : ℕ} {L : NoPELayout.Layout p}
    {t : List (Groups.Group p u)} {room : Room d b L}
    {fit : Fits d L} {pr : C7R9Network.Program d r s}
    {eps K : ℚ} {hp : 0<eps} {fs : List (List Bool)} {seed : Phys p} {raw : Fin n→Bool}
local notation "fg" => frontRows t fit pr room
local notation "g" => G2WaitCommit.commit u fit pr room
local notation "read" => afterRead L fg g eps K hp fs seed raw
local notation "go" => run L (fullRows t fit pr room) eps K hp fs seed raw

/-- A caller can discharge the last instruction on the actual observation.
No WAIT pass is counted as a target pulse. -/
theorem Before.handoff (w : Before t room fit pr eps K hp fs seed raw k) (silent : Passive room t)
    (last : ∀ x, read k=pair x → Silent L x → Free fit x →
      Dormant L x ∧ ∃ c : ℝ, 0<c ∧ Groups.run (G2DeployedParameters.rows fit pr) x=c • marker L) :
    Pulse t room fit pr eps K hp fs seed raw k ∧
    ∃ a : ℝ, 0<a ∧ (go (k+1)).hidden=a • pair (marker L) := by
  obtain ⟨x,hx,hs,free,_,⟨a,ha,out⟩,z,hz,eq⟩ := w.output
  obtain ⟨idle,c,hc,logical⟩ := last x hx hs free
  have runEq := full_run t fit pr room silent x idle hs free
  rw [runEq,logical,smul_smul] at out
  rw [runEq,logical,pair_smul,smul_smul] at eq
  exact ⟨⟨w,a*c,mul_pos ha hc,out⟩,z*c,mul_pos hz hc,eq⟩

end
end Coconut.G2WaitCommit

/-! ## Zero padding of the complete network -/

namespace Coconut.G2WaitCommit
noncomputable section
open C7DeployedLayout G2DeployedParameters G2TerminalTransport
open T7FirstLower T7FirstLower.Reached T7FirstLower.Reached.Fixed
open CausalNetwork NoPEExactPathBridge
set_option maxRecDepth 9000
set_option maxHeartbeats 950000
set_option quotPrecheck false

open G2TargetPrefix (wider wider_mid wider_input ClearAt inlet)

variable {p d r s U B k : ℕ} {L : NoPELayout.Layout p}
    {ts : List (Groups.Group p U)} {room : Room d B L}
    {fit : Fits d L} {pr : C7R9Network.Program d r s}
    {eps K : ℚ} {hp : 0<eps} {fs : List (List Bool)} (raw : List Bool) (extra : ℕ)
local notation "gs" => frontRows ts fit pr room
local notation "front" => network L gs eps K hp fs
local notation "g" => G2WaitCommit.commit U fit pr room
local notation "last" => C7R3ReaderPrefix.compute L eps K hp g
local notation "wide" => ((front).map (wider extra))
local notation "net" => (wide ++ [wider extra last])
local notation "z" => (fun i => terminalMid (wider extra last) wide
    (stateAt (alphabet L) net raw i).caches (stream (alphabet L) net raw i))
local notation "atRow" => (fun i j => passInput net
    (stateAt (alphabet L) net raw i).caches (stream (alphabet L) net raw i) j)

/-- The row entering the target prefix and the proposal before the commit
are invariant under common zero padding of the feed-forward width. -/
theorem Before.widened (w : Before ts room fit pr eps K hp fs 0 raw.get k) :
    (∀ i<raw.length+2+k, QuietPair L (g).A (z i)) ∧
    (∀ i≤raw.length+2+k, ∀ j : Fin (net).length, j.val=4 → ClearAt fit (atRow i j)) := by
  obtain ⟨quiet,clear⟩ := w.absolute raw
  constructor
  · intro i hi
    dsimp only
    rw [wider_mid]
    exact quiet i hi
  · intro i hi j hj
    have original := clear i hi
    unfold inlet at original
    have transport := wider_input extra (alphabet L) (front ++ [last]) raw i
    let idx : Fin (front ++ [last]).length := ⟨4,by
      simp [network,C7R3ReaderPrefix.net,frontRows,clocks]⟩
    specialize transport idx
    have rewrite_input (xs ys : Network p 2 p (2+span p U d r s+extra)) (eq : xs=ys)
        (a : Fin xs.length) (b : Fin ys.length) (ab : a.val=b.val) :
        passInput xs (stateAt (alphabet L) xs raw i).caches (stream (alphabet L) xs raw i) a =
        passInput ys (stateAt (alphabet L) ys raw i).caches (stream (alphabet L) ys raw i) b := by
      subst ys
      rw [Fin.ext ab]
    dsimp only
    rw [rewrite_input net ((front++[last]).map (wider extra))
      (by rw [List.map_append,List.map_singleton]) j (Fin.cast (List.length_map _).symm idx) hj,
      transport]
    exact original

theorem Pulse.widened (w : Pulse ts room fit pr eps K hp fs 0 raw.get k) :
    let i := raw.length+2+k
    (∀ j < i, QuietPair L (g).A (z j)) ∧
    (∀ j ≤ i, ∀ l : Fin (net).length, l.val=4 → ClearAt fit (atRow j l)) ∧
    (∃ v, z i=pair v) ∧
    ∃ a : ℝ, 0<a ∧ proposed (g).A (z i)=a • marker L ∧
      proposed (g).A (z i) (exitSlot L)=a ∧ proposed (g).A (z i) (exitSlot L)≠0 := by
  obtain ⟨quiet,clear⟩ := w.before.widened raw extra
  refine ⟨quiet,clear,?_⟩
  dsimp only
  rw [wider_mid]
  exact (w.absolute raw).2.2

end
end Coconut.G2WaitCommit

/-! ## Budget and round registers -/

namespace Coconut.G2WaitCommit
noncomputable section
open G2TerminalTransport C7DeployedLayout C7SameNetworkBoot C7FixedTrialToRecords G2DeployedParameters
open C7R9Network (width stored Live)
open PostC7BudgetSetup
open C7R9ReadyLayout (packet)
open F4ReciprocalBitStream (frame valueLE)
open LoaderPrefixBudget (positionBudget)
set_option maxRecDepth 8500
set_option maxHeartbeats 1200000
set_option quotPrecheck false

variable {p q h n U B m : ℕ} {L : NoPELayout.Layout p}
    (ts : List (Groups.Group p U)) (room : Room (C7R4CommonRead.w m q+4) B L)
    (D : C7R6SearchBank.Ports q) (work : List (Groups.Group q h))
local notation "d" => (C7R4CommonRead.w m q+4)
variable (safe : BudgetTape.SafeRoom (C7R4CommonRead.w m q+4)) (fit : Fits (C7R4CommonRead.w m q+4) L)
    (eps K : ℚ) (hp : 0<eps) (P : G5SharpLoadTime.Program)
    (old : Phys (width (C7R4CommonRead.w m q+4))) (seed : Phys p) (raw : Fin n→Bool)
local notation "rs" => armedRows d safe
local notation "net" => C7R9Handoff.program D work m rs
local notation "fs" => ConstantParserPrefixCost.sixPayloads P.fields P.sigma
local notation "ref" => C7R9Network.run net eps K hp fs old raw
local notation "go" => run L (fullRows ts fit net room) eps K hp fs seed raw
local notation "same" => (fun j x => SameFrame (move fit) (stored d x 0) (ref j).hidden (go j).hidden)
local notation "upto" => Before ts room fit net eps K hp fs seed raw
variable (t : ℕ) (b c : Bool) (v z : List Bool)
local notation "vals" => C7R9Tap.data n fs rfl b v (c::z)
local notation "X" => Coupled.logical rs (packet d vals)
local notation "ex" => Execution D work m rs fit eps K hp fs old seed raw rfl
local notation "digital" => (fun i : Fin 35 => NoPELayout.digital L (i.castLE fit.digital))

/-- The budget and round counters are read from the enlarged stack. All
caller registers have a common physical carrier at the end of setup. -/
structure Setup (k : ℕ) (y : List Bool) : Prop where
  limit : k+1 ≤ 6000*(P.sigma+G5SharpLoadTime.logN n+2)^2
  value : valueLE (true::y).reverse=positionBudget (n+2) P.sigma
  live : ∀ j≤k+2, Live d (X j)
  selected : ∀ j<k+2, Waiting d (X j) (X (j+1))
  trace : ∀ j≤k+2, same (t+2+j) (X j)
  controls : ∀ j≤k+2, ∀ i : Fin 9, reads L (go (t+2+j)).hidden
    (controlAt L (i.castLE fit.controls)) (if i=8 then 1 else 0)
  registers : ∀ i, reads L (go (t+2+(k+2))).hidden (callerAt fit i) (X (k+2) i)
  budget : reads L (go (t+2+(k+2))).hidden (digital 24) (Stack.encode (frame (true::y)))
  round : reads L (go (t+2+(k+2))).hidden (digital 26) (Stack.encode (frame []))
  terminal : upto (t+2+(k+2))

theorem install {C : ℕ} (silent : Passive room ts) (hK : 0<K) (e : ex C t b c v z) (hn : 0<n) :
    ∃ k y, Setup (m:=m) ts room D work safe fit eps K hp P old seed raw t b c v z k y := by
  obtain ⟨k,y,a⟩ := armed_setup D work m safe fit eps K hp P old seed raw t b c v z hK e hn
  have seg := caller_path hK e (k+2) a.live a.selected
  have lift (j : ℕ) (hj : j≤k+2) :=
    mirror_on ts room fit net eps K hp fs seed raw silent hK seg (t+2+j) (by omega)
  exact ⟨k,y,a.limit,a.value,a.live,a.selected,
    fun j hj => (lift j hj).frame (a.trace j hj),
    fun j hj i => (lift j hj).read (a.controls j hj i),
    fun i => (lift _ le_rfl).read (a.registers i),
    (lift _ le_rfl).read a.budget,(lift _ le_rfl).read a.round,
    protect ts room fit net eps K hp fs seed raw silent hK seg (raw_pass ts room silent hK)⟩

end
end Coconut.G2WaitCommit

/-! ## Nonempty setup and the empty exit -/

namespace Coconut.G2WaitCommit
noncomputable section
open G2TerminalTransport C7DeployedLayout C7SameNetworkBoot C7FixedTrialToRecords G2DeployedParameters
open C7R9Network (width stored Live)
open PostC7BudgetSetup
open C7R9ReadyLayout (packet)
open F4ReciprocalBitStream (frame valueLE)
open LoaderPrefixBudget (positionBudget)
set_option maxRecDepth 8500
set_option maxHeartbeats 1200000
set_option quotPrecheck false

variable {p q h n U B m : ℕ} {L : NoPELayout.Layout p}
    (ts : List (Groups.Group p U)) (room : Room (C7R4CommonRead.w m q+4) B L)
    (D : C7R6SearchBank.Ports q) (work : List (Groups.Group q h))
local notation "d" => (C7R4CommonRead.w m q+4)
variable (safe : BudgetTape.SafeRoom (C7R4CommonRead.w m q+4)) (fit : Fits (C7R4CommonRead.w m q+4) L)
    (eps K : ℚ) (hp : 0<eps) (P : G5SharpLoadTime.Program)
    (old : Phys (width (C7R4CommonRead.w m q+4))) (seed : Phys p) (raw : Fin n→Bool)
local notation "rs" => armedRows d safe
local notation "net" => C7R9Handoff.program D work m rs
local notation "fs" => ConstantParserPrefixCost.sixPayloads P.fields P.sigma
local notation "ref" => C7R9Network.run net eps K hp fs old raw
local notation "go" => run L (fullRows ts fit net room) eps K hp fs seed raw
local notation "same" => (fun j x => SameFrame (move fit) (stored d x 0) (ref j).hidden (go j).hidden)
local notation "upto" => Before ts room fit net eps K hp fs seed raw
variable (t : ℕ) (b c : Bool) (v z : List Bool)
local notation "vals" => C7R9Tap.data n fs rfl b v (c::z)
local notation "X" => Coupled.logical rs (packet d vals)
local notation "ex" => Execution D work m rs fit eps K hp fs old seed raw rfl
local notation "digital" => (fun i : Fin 35 => NoPELayout.digital L (i.castLE fit.digital))
local notation "cleared" => BudgetTape.outer d safe (BudgetTape.cleared d vals)

structure Fired : Prop where
  pulse : Pulse ts room fit net eps K hp fs seed raw (t+3)
  clear : same (t+3) cleared
  pc : reads L (go (t+3)).hidden (controlAt L ((8 : Fin 9).castLE fit.controls)) 1
  tag : reads L (go (t+3)).hidden (callerAt fit (BudgetTape.tag d safe 0)) 1
  low : reads L (go (t+3)).hidden (exitSlot L) 0

theorem fire {C : ℕ} (silent : Passive room ts) (hK : 0<K) (e : ex C t b c v z) (hn : n=0) :
    Fired (m:=m) ts room D work safe fit eps K hp P old seed raw t b c v z := by
  have a := armed_empty D work m safe fit eps K hp P old seed raw t b c v z hK e hn
  have orig := C7R9Tap.entry d n fs rfl b v (c::z)
  have empty : BudgetTape.sense ((vals) 0)=1 := (BudgetTape.sense_eq n).trans (if_pos hn)
  have eq1 : X 1=cleared := armed_clear d safe vals rfl orig empty
  have eq2 : Groups.run rs (X 1)=flare d := by
    rw [eq1,armedRows,Groups.run,Groups.run,trimmed d safe vals rfl orig,caller_flare]
  have live (j : ℕ) (hj : j≤1) : Live d (X j) := by
    interval_cases j
    · exact C7R9Handoff.live_entry d vals rfl orig
    · rw [eq1]
      exact ready_exit d safe vals rfl orig
  have steps (j : ℕ) (hj : j<1) : Waiting d (X j) (X (j+1)) := by
    have : j=0 := by omega
    subst j
    exact waiting_caller safe (armed_first d safe vals rfl orig)
  have seg := caller_path hK e 1 live steps
  have link := mirror_on ts room fit net eps K hp fs seed raw silent hK seg (t+3) (by omega)
  obtain ⟨b',pos,eq⟩ := caller_output ts room silent hK e 1 live steps
  rw [eq2,flare_image] at eq
  exact ⟨⟨protect ts room fit net eps K hp fs seed raw silent hK seg (raw_pass ts room silent hK),b',pos,eq⟩,
    link.frame a.clear,link.read a.pc,link.read a.tag,link.read a.low⟩

structure Loaded (C : ℕ) : Prop where
  publication : Publication (m:=m) ts room D work rs fit eps K hp fs old seed raw rfl C t b c v z
  release : upto (t+2)
  empty : n=0 → Fired (m:=m) ts room D work safe fit eps K hp P old seed raw t b c v z
  nonempty : 0<n → ∃ k y, Setup (m:=m) ts room D work safe fit eps K hp P old seed raw t b c v z k y

theorem loaded {C : ℕ} (silent : Passive room ts) (hK : 0<K) (e : ex C t b c v z) :
    Loaded (m:=m) ts room D work safe fit eps K hp P old seed raw t b c v z C :=
  ⟨publish ts room silent hK e (release_path e),
    protect ts room fit net eps K hp fs seed raw silent hK (release_path e) (raw_pass ts room silent hK),
    fire (m:=m) ts room D work safe fit eps K hp P old seed raw t b c v z silent hK e,
    install (m:=m) ts room D work safe fit eps K hp P old seed raw t b c v z silent hK e⟩

end
end Coconut.G2WaitCommit

/-! ## The idle-reader caller interface -/

namespace Coconut.G2WaitCommit
noncomputable section
open C7DeployedLayout C7FixedTrialToRecords C7SameNetworkBoot G2DeployedParameters G2TerminalTransport
open C7R9Network (width stored Live)
open C7R9Tap (base data)
open C7R9Handoff (program)
open C7R9ReadyLayout (packet)
open C7R8RestoredReader (encoded)
open C7R8DualPayload (common portsOut)
open F4ReciprocalBitStream (recordBit)
set_option maxRecDepth 8000
set_option maxHeartbeats 850000
set_option quotPrecheck false

variable {p q h s n U B : ℕ} {L : NoPELayout.Layout p}
    {P : C7R6SearchBank.Ports q} {work : List (Groups.Group q h)} {m : ℕ}
local notation "w" => C7R4CommonRead.w m q
local notation "d" => (w+4)
local notation "u" => (common m q).unit.castAdd 4
local notation "gs" => C7R4CommonRead.table m work P.archive
variable {next : List (Groups.Group (base (C7R4CommonRead.w m q+4)) s)}
    {fit : Fits (C7R4CommonRead.w m q+4) L}
    {eps K : ℚ} {hp : 0<eps} {fs : List (List Bool)}
    {old : Phys (width (C7R4CommonRead.w m q+4))} {seed : Phys p} {raw : Fin n→Bool}
local notation "net" => program P work m next
local notation "v₀" => C7R4ArchiveWriter.base (C7R4CycleEntry.base m n q fs)
local notation "stage" => C7R9Bridge.stage P work m n fs
variable {hf : fs.length=6} {C t : ℕ} {b c : Bool} {v z : List Bool}
local notation "vals" => data n fs hf b v (c::z)
local notation "out" => portsOut b c (v.map recordBit ++ [3]) (z.map recordBit ++ [3])
local notation "sample" => Fin.append (Coupled.logical gs v₀ (t+1)) out
local notation "ex" => Execution P work m next fit eps K hp fs old seed raw hf C t b c v z
local notation "X" => Coupled.logical next (packet d vals)

variable (ts : List (Groups.Group p U)) (room : Room (C7R4CommonRead.w m q+4) B L)
local notation "J" => (G2WaitCommit.commit U fit net room).A
local notation "fg" => frontRows ts fit net room
local notation "loop" => feedbackZ L fg (G2WaitCommit.commit U fit net room) eps K hp fs seed raw
local notation "upto" => Before ts room fit net eps K hp fs seed raw

/-- A caller may be chosen before deployment. While its reader is idle,
only logical instruction facts are required. The next output may fire. -/
def Continuation (D : C7R6SearchBank.Ports q) (ops : List (Groups.Group q h))
    (code : List (Groups.Group (base (C7R4CommonRead.w m q+4)) s))
    (layout : Fits (C7R4CommonRead.w m q+4) L) (epsilon gain : ℚ)
    (pos : 0<epsilon) (fields : List (List Bool)) (init : Phys p) (bits : Fin n→Bool)
    (six : fields.length=6) (time : ℕ) (x y : Bool) (u' w' : List Bool) : Prop :=
  let dim := C7R4CommonRead.w m q+4
  let pr := program D ops m code
  let states := Coupled.logical code (packet dim (data n fields six x u' (y::w')))
  ∀ k, (∀ j≤k, Live dim (states j)) → (∀ j<k, Waiting dim (states j) (states (j+1))) →
    Before ts room layout pr epsilon gain pos fields init bits (time+2+k) ∧
    ∃ a : ℝ, 0<a ∧ proposed (G2WaitCommit.commit U layout pr room).A
      (feedbackZ L (frontRows ts layout pr room) (G2WaitCommit.commit U layout pr room) epsilon gain pos fields init bits (time+2+k)) =
      a • push (move layout) (stored dim (Groups.run code (states k)) 0)

theorem continue_caller (silent : Passive room ts) (hK : 0<K) (e : ex) :
    Continuation (m:=m) ts room P work next fit eps K hp fs seed raw hf t b c v z := by
  intro k live steps
  exact ⟨protect ts room fit net eps K hp fs seed raw silent hK (caller_path hK e k live steps) (raw_pass ts room silent hK),
    caller_output ts room silent hK e k live steps⟩

theorem caller_pulse (path : Continuation (m:=m) ts room P work next fit eps K hp fs seed raw hf t b c v z)
    (k : ℕ) (live : ∀ j≤k, Live d (X j)) (steps : ∀ j<k, Waiting d (X j) (X (j+1)))
    (selected : Groups.run next (X k)=flare d) :
    Pulse ts room fit net eps K hp fs seed raw (t+2+k) := by
  obtain ⟨pre,a,pos,propEq⟩ := path k live steps
  refine ⟨pre,a,pos,?_⟩
  change proposed J (loop (t+2+k))=a • push (move fit) (stored d (Groups.run next (X k)) 0) at propEq
  rwa [selected,flare_image] at propEq

end
end Coconut.G2WaitCommit

/-! ## Empty-cache deployment with a general caller -/

namespace Coconut.G2WaitCommit
noncomputable section
open C7DeployedLayout C7FixedTrialToRecords
open G2DeployedParameters (groups gain gain_pos config Costs Plan)
open G2TerminalTransport (armedRows shield shield_safe)
open C7R9Tap (base)
open G2TargetPrefix (ReferenceDispatch reference)
open C7R6StackTable (Program)
open C7R7BinaryPublish (nativeBody radius rawWidth engineWidth)
open C7R6Recirculate (ports)
open C7R7Loader (publicationCoefficient)
open C7R6ThresholdProgram (program)
open C7R7ThresholdNative (entry inputPort outputPort)
open C7R9Network (width)
open PostC7BudgetSetup
set_option maxRecDepth 9000
set_option maxHeartbeats 1400000
set_option quotPrecheck false

variable {q k : ℕ} (prog : Program q 2 k) (st : Fin q) (pin pout : Fin k)
local notation "B" => nativeBody prog st pin pout
local notation "work" => C7R8Retire.rows B radius

/-- Generic interface for an arbitrary caller. Its size enters the table at the start. -/
def WithPrefix : Prop :=
  ∀ (m s : ℕ) (next : List (Groups.Group (base (rawWidth q k m+4)) s))
    {p : ℕ} (L : NoPELayout.Layout p) (fit : Fits (rawWidth q k m+4) L)
    {U N : ℕ} (ts : List (Groups.Group p U)) (room : Room (rawWidth q k m+4) N L)
    (eps : ℚ) (hp : 0<eps) (costs : Costs),
    Passive room ts →
    let net := C7R9Handoff.program (ports B) work m next
    let P := config costs p (ts.length+groups net) eps
    let K : ℚ := gain eps
    Fixed ts room fit net eps hp costs ∧
    ∀ (old : Phys (width (rawWidth q k m+4))) (seed : Phys p) (n : ℕ) (raw : Fin n → Bool),
      ∃ t b c v z,
        Publication (m:=m) ts room (ports B) work next fit eps K hp P.payloads old seed raw rfl
          publicationCoefficient t b c v z ∧
        Before ts room fit net eps K hp P.payloads seed raw (t+2) ∧
        Continuation (m:=m) ts room (ports B) work next fit eps K hp P.payloads seed raw rfl t b c v z ∧
        Charge P n t ∧ (n≤1 → t=ConstantParserPrefixCost.parserTicks P.payloads) ∧
        (2≤n → ∃ tr, PrefixTrials (m:=m) ts room B radius next fit eps K hp P.payloads seed raw t tr)

theorem bind_with (src : ReferenceDispatch prog st pin pout) :
    WithPrefix prog st pin pout := by
  intro m s next p L fit U N ts room eps hp costs silent net P K
  refine ⟨fixed ts room fit net eps hp costs,?_⟩
  intro old seed n raw
  obtain ⟨t,b,c,v,z,e,charge,small,long⟩ := src ts.length m s next L fit eps hp costs old seed n raw
  have hK : 0<K := Nat.cast_pos.mpr (gain_pos eps hp)
  have seg := release_path e
  have real := publish ts room silent hK e seg
  refine ⟨t,b,c,v,z,real,protect ts room fit net eps K hp P.payloads seed raw silent hK seg (raw_pass ts room silent hK),
    continue_caller ts room silent hK e,charge,small,?_⟩
  intro hn
  obtain ⟨tr,trial⟩ := long hn
  exact ⟨tr,publish_trials ts room e real trial⟩

theorem from_empty_kv_with : WithPrefix program entry inputPort outputPort :=
  bind_with program entry inputPort outputPort reference

end
end Coconut.G2WaitCommit

/-! ## The fixed deployment with budget setup -/

namespace Coconut.G2WaitCommit
noncomputable section
open C7DeployedLayout C7FixedTrialToRecords
open G2DeployedParameters (groups gain gain_pos config Costs Plan)
open G2TerminalTransport (armedRows shield shield_safe)
open C7R9Tap (base)
open G2TargetPrefix (ReferenceDispatch reference)
open C7R6StackTable (Program)
open C7R7BinaryPublish (nativeBody radius rawWidth engineWidth)
open C7R6Recirculate (ports)
open C7R7Loader (publicationCoefficient)
open C7R6ThresholdProgram (program)
open C7R7ThresholdNative (entry inputPort outputPort)
open C7R9Network (width)
open PostC7BudgetSetup
set_option maxRecDepth 9000
set_option maxHeartbeats 1400000
set_option quotPrecheck false

variable {q k : ℕ} (prog : Program q 2 k) (st : Fin q) (pin pout : Fin k)
local notation "B" => nativeBody prog st pin pout
local notation "work" => C7R8Retire.rows B radius

/-- The table, including every target group, determines the loaded fields before
any word is supplied. Both branches use the same compiled network. -/
def ForPrefix (m : ℕ) (safe : BudgetTape.SafeRoom (rawWidth q k m+4))
    {p : ℕ} (L : NoPELayout.Layout p) (fit : Fits (rawWidth q k m+4) L)
    {U N : ℕ} (ts : List (Groups.Group p U)) (room : Room (rawWidth q k m+4) N L)
    (eps : ℚ) (hp : 0<eps) (costs : Costs) : Prop :=
  Passive room ts →
  let rs := armedRows (rawWidth q k m+4) safe
  let net := C7R9Handoff.program (ports B) work m rs
  let P := config costs p (ts.length+groups net) eps
  let K : ℚ := gain eps
  Fixed ts room fit net eps hp costs ∧
    ∀ (old : Phys (width (rawWidth q k m+4))) (seed : Phys p) (n : ℕ) (raw : Fin n → Bool),
      ∃ t b c v z,
        Loaded (m:=m) ts room (ports B) work safe fit eps K hp P old seed raw t b c v z publicationCoefficient ∧
        Charge P n t ∧ (n≤1 → t=ConstantParserPrefixCost.parserTicks P.payloads) ∧
        (2≤n → ∃ tr, PrefixTrials (m:=m) ts room B radius rs fit eps K hp P.payloads seed raw t tr)

def PrefixDispatch : Prop :=
  ∀ (m : ℕ) (safe : BudgetTape.SafeRoom (rawWidth q k m+4))
    {p : ℕ} (L : NoPELayout.Layout p) (fit : Fits (rawWidth q k m+4) L)
    {U N : ℕ} (ts : List (Groups.Group p U)) (room : Room (rawWidth q k m+4) N L)
    (eps : ℚ) (hp : 0<eps) (costs : Costs),
    ForPrefix prog st pin pout m safe L fit ts room eps hp costs

theorem bind_prefix (src : ReferenceDispatch prog st pin pout) :
    PrefixDispatch prog st pin pout := by
  intro m safe p L fit U N ts room eps hp costs
  unfold ForPrefix
  intro silent rs net P K
  refine ⟨fixed ts room fit net eps hp costs,?_⟩
  intro old seed n raw
  obtain ⟨t,b,c,v,z,e,charge,small,long⟩ := src ts.length m _ rs L fit eps hp costs old seed n raw
  have hK : 0<K := Nat.cast_pos.mpr (gain_pos eps hp)
  have real := loaded (m:=m) ts room (ports B) work safe fit eps K hp P old seed raw t b c v z silent hK e
  refine ⟨t,b,c,v,z,real,charge,small,?_⟩
  intro hn
  obtain ⟨tr,trial⟩ := long hn
  exact ⟨tr,publish_trials ts room e real.publication trial⟩

theorem from_empty_kv : PrefixDispatch program entry inputPort outputPort :=
  bind_prefix program entry inputPort outputPort reference

end
end Coconut.G2WaitCommit

/-! ## Support of actual proposals through the exit pulse -/

namespace Coconut.G2WaitCommit
noncomputable section
open C7DeployedLayout G2DeployedParameters G2TerminalTransport NoPEExactPathBridge
open T7FirstLower T7FirstLower.Reached T7FirstLower.Reached.Fixed
open G2TargetPrefix (Free free_scale free_push wider wider_mid)
open private G2TerminalTransport.native_prompt from Coconut.G2TerminalTransport
set_option quotPrecheck false
set_option maxRecDepth 8500
set_option maxHeartbeats 1100000

variable {p d r s U B k n : ℕ} {L : NoPELayout.Layout p}
    {ts : List (Groups.Group p U)} {room : Room d B L} {fit : Fits d L} {pr : C7R9Network.Program d r s}
    {eps K : ℚ} {hp : 0<eps} {fs : List (List Bool)} {seed : Phys p} {bits : Fin n → Bool}
local notation "fg" => frontRows ts fit pr room
local notation "front" => network L fg eps K hp fs
local notation "g" => G2WaitCommit.commit U fit pr room
local notation "last" => C7R3ReaderPrefix.compute L eps K hp g
local notation "bs" => (front ++ [last])
local notation "out" => proposed (J fit pr room)
local notation "loop" => feedbackZ L fg g eps K hp fs seed bits

/-- A pair of positive gains relates the actual proposal to the next
state. Thus the support conclusion also covers active reader steps. -/
theorem Before.feedback_free (w : Before ts room fit pr eps K hp fs seed bits k)
    (i : ℕ) (hi : i<k) : Free fit (out (loop i)) := by
  obtain ⟨x,_,_,_,_,⟨a,_,eq⟩,b,hb,next⟩ := (w.restrict hi.le).output
  rw [commit_A] at eq
  rw [eq]
  apply free_scale
  intro l off
  have z := (w.state (i+1) hi).2 l off
  change (run L (fullRows ts fit pr room) eps K hp fs seed bits (i+1)).hidden (.inl l)=0 at z
  rw [next,Pi.smul_apply,pair_inl,smul_eq_mul] at z
  exact (mul_eq_zero.mp z).resolve_left hb.ne'

theorem Before.prompt_free (w : Before ts room fit pr eps K hp fs seed bits k)
    (silent : Passive room ts) (i : Fin (n+2)) :
    Free fit (out (promptZ L fg g eps K hp fs seed bits i)) := by
  obtain ⟨a,_,eq⟩ := prompt_value L fg g eps K hp fs seed bits w.positive
    (G2WaitCommit.commit_D U fit pr room) i
  obtain ⟨hz,hs,hf⟩ := profile_valid fit (C7SameNetworkBoot.constant fs) (BosRead.fingerprint i.val)
  change out _ = a • Groups.run (fullRows ts fit pr room) _ at eq
  rw [full_run ts fit pr room silent _ hz hs hf,rows_boot] at eq
  rw [eq]
  exact free_scale fit _ (free_push fit _)

variable (raw : List Bool)
local notation "z" => (fun i => terminalMid last front
    (stateAt (alphabet L) bs raw i).caches (stream (alphabet L) bs raw i))

theorem Before.all_free (w : Before ts room fit pr eps K hp fs 0 raw.get k)
    (silent : Passive room ts) (i : ℕ) (hi : i<raw.length+2+k) :
    Free fit (out (z i)) := by
  by_cases prompt : i<raw.length+2
  · let a : Fin (raw.length+2) := ⟨i,prompt⟩
    dsimp only
    rw [G2TerminalTransport.native_prompt L fg g eps K hp fs (alphabet L) raw (prompt_rows L raw) a]
    exact w.prompt_free silent a
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt prompt)
    dsimp only
    rw [native_feedback L fg g eps K hp fs (alphabet L) raw (prompt_rows L raw) j]
    exact w.feedback_free j (Nat.lt_of_add_lt_add_left hi)

/-- The support bound is inclusive. At the endpoint the proposal is the
relocated flare, so the exit is positive and all spare coordinates vanish. -/
theorem Pulse.all_free (w : Pulse ts room fit pr eps K hp fs 0 raw.get k)
    (silent : Passive room ts) (i : ℕ) (hi : i≤raw.length+2+k) :
    Free fit (out (z i)) := by
  obtain lt|rfl := lt_or_eq_of_le hi
  · exact w.before.all_free raw silent i lt
  obtain ⟨a,_,eq,_,_⟩ := (w.absolute raw).2.2.2
  rw [commit_A,← flare_image fit] at eq
  rw [eq]
  exact free_scale fit _ (free_push fit _)

theorem Pulse.all_sh (w : Pulse ts room fit pr eps K hp fs 0 raw.get k)
    (silent : Passive room ts) (i : ℕ) (hi : i≤raw.length+2+k) :
    ∀ j, out (z i) (sh room j)=0 :=
  fun j => w.all_free raw silent i hi _ (sh_off fit room j)

variable (extra : ℕ)
local notation "wide" => ((front).map (wider extra))
local notation "net" => (wide ++ [wider extra last])
local notation "wideZ" => (fun i => terminalMid (wider extra last) wide
    (stateAt (alphabet L) net raw i).caches (stream (alphabet L) net raw i))

theorem Pulse.widened_sh (w : Pulse ts room fit pr eps K hp fs 0 raw.get k)
    (silent : Passive room ts) (i : ℕ) (hi : i≤raw.length+2+k) :
    ∀ j, out (wideZ i) (sh room j)=0 := by
  dsimp only
  rw [wider_mid]
  exact w.all_sh raw silent i hi

end
end Coconut.G2WaitCommit

/-! ## Nonzero target results on the same table -/

namespace Coconut.G2WaitCommit
noncomputable section
open C7DeployedLayout G2DeployedParameters
open G2TerminalTransport (proposed proposed_pair feedbackZ afterRead)
open Groups (Group)
open private G2TerminalTransport.before_linear from Coconut.G2TerminalTransport
set_option maxRecDepth 8500
set_option maxHeartbeats 1100000
set_option quotPrecheck false

variable {p d k r s u n : ℕ} {L : NoPELayout.Layout p}
    (t : List (Group p u)) (fit : Fits d L) (pr : C7R9Network.Program d r s) (room : Room d k L)

/-- The full table evaluation includes the two original clock layers.
A nonzero output written into the target bank survives the actual commit. -/
theorem target_run (x : Vec p) (hz : Dormant L x) (safe : ClearPrefixes room t x)
    (y : Vec k) (target : Groups.run t x=push (shEmbedding room) y) :
    Groups.run (fullRows t fit pr room) x=push (shEmbedding room) y := by
  rw [fullRows,Groups.run_append,Groups.run,Groups.run,G2TerminalTransport.eval_linear _ (commit_D ..),
    commit_A,frontRows,Groups.run_append,clocks_idle _ _ _ hz,ordinaryRows,widen_run]
  exact target_transfer t fit pr room x hz safe y target

variable (eps K : ℚ) (hp : 0<eps) (fs : List (List Bool)) (seed : Phys p) (raw : Fin n → Bool)
local notation "front" => frontRows t fit pr room
local notation "g" => commit u fit pr room
local notation "read" => afterRead L front g eps K hp fs seed raw
local notation "mid" => feedbackZ L front g eps K hp fs seed raw

/-- A target computation can start at any positive physical scale.
The proposal is taken at the first normalization of the final block,
with this feedback row's two reads and its own actual caches. -/
theorem target_proposal (hk : 0<K) (j : ℕ) (x : Vec p) {a : ℝ} (ha : 0<a)
    (entry : read j=a • pair x) (hz : Dormant L x) (safe : ClearPrefixes room t x)
    (y : Vec k) (target : Groups.run t x=push (shEmbedding room) y) :
    let v := Groups.run front x
    let b := scale eps (Groups.runScale eps K front a x) v
    let z := mid j
    0<b ∧ z=b • pair v ∧ proposed (J fit pr room) z=b • push (shEmbedding room) y ∧
      ∀ i, proposed (J fit pr room) z (sh room i)=b*y i ∧
        (y i≠0 → proposed (J fit pr room) z (sh room i)≠0) := by
  intro v b z
  have pos : 0<p := by have := L.base.room; omega
  have hb : 0<b := scale_pos hp (Groups.runScale_pos eps K hp hk _ ha x) v
  have zin : z=b • pair v := by
    dsimp only [z]
    rw [feedbackZ,G2TerminalTransport.terminal_split]
    unfold NoPEExactPathBridge.firstLN
    rw [G2TerminalTransport.compute_mix,add_zero,G2TerminalTransport.before_linear,
      entry,Groups.runBlocks_pair pos eps K hp hk _ ha,layerNorm_pair pos]
    rfl
  have out : proposed (J fit pr room) z=b • push (shEmbedding room) y := by
    rw [zin,proposed_pair,← target_run t fit pr room x hz safe y target,fullRows,Groups.run_append,
      Groups.run,Groups.run,G2TerminalTransport.eval_linear _ (commit_D ..),commit_A]
  refine ⟨hb,zin,out,?_⟩
  intro i
  have cell : push (shEmbedding room) y (sh room i)=y i := push_image (shEmbedding room) y i
  rw [out,Pi.smul_apply,cell,smul_eq_mul]
  exact ⟨rfl,mul_ne_zero hb.ne'⟩

end
end Coconut.G2WaitCommit

/-! ## The carrier on the gated BOOT, publication and latch -/

namespace Coconut.G2WaitCommit
noncomputable section
open C7DeployedLayout G2DeployedParameters
open G2TerminalTransport (boot_encoded silent_encoded)
open G2ExitCarrierBound (idle_read)
open G2CarrierRecovery (Transient encoded_unit stage_unit)
open C7SameNetworkBoot (constant)
open C7R9Network (width stored)
open C7R8RestoredReader (encoded)
open C7R9Tap (base)
open Groups (Group)
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
set_option quotPrecheck false

variable {p n s U B : ℕ} {L : NoPELayout.Layout p}

section Encoded
variable {d r : ℕ} {ts : List (Group p U)} {room : Room d B L}
    {fit : Fits d L} {pr : C7R9Network.Program d r s}
    {eps K : ℚ} {hp : 0<eps} {fs : List (List Bool)} {seed : Phys p} {raw : Fin n → Bool}
local notation "h₀" => Initialization.slot L.base 0
local notation "fg" => frontRows ts fit pr room
local notation "cm" => commit U fit pr room

/-- The scale and row belong to the gated execution. Only the logical
action on the encoded vector is reduced to the unguarded program. -/
private theorem encoded_transient (silent : Passive room ts) (j : ℕ)
    (i : Fin d) (x : Vec d) (z : ℝ) (unit : x i=1)
    (atRow : ∃ a : ℝ, 0<a ∧ (run L (fullRows ts fit pr room) eps K hp fs seed raw j).hidden =
      a • pair (push (move fit) (stored d (encoded i x) z)))
    (carry : Groups.run (rows fit pr) (push (move fit) (stored d (encoded i x) z)) h₀ = 1) :
    Transient L fg cm eps K hp fs seed raw j := by
  obtain ⟨a,ha,row⟩ := atRow
  unfold run at row
  rw [full_network] at row
  have quiet := quiet_encoded i x z
  have ok := idle fit _ quiet.1 quiet.2
  refine ⟨a,_,ha,row,(encoded_unit fit i x z).trans unit,ok.1,?_⟩
  rw [idle_read L fg cm eps K hp fs seed raw j a _ ok.2]
  change Groups.run (fullRows ts fit pr room) _ _ = _
  rw [full_run ts fit pr room silent _ (dormant_push fit _ (dormant_encoded i x z))
    (silent_encoded fit i x z unit) (G2TargetPrefix.free_push fit _)]
  exact carry

/-- Extract a logical equality from two descriptions of a single reference
row. No scalar or cache from the reference is returned. -/
private theorem reference_unit {j : ℕ} (i : Fin d) (x : Vec d) (z : ℝ) (unit : x i=1)
    (atRow : ∃ a : ℝ, 0<a ∧ (run L (G2TargetPrefix.fullRows 0 fit pr) eps K hp fs seed raw j).hidden =
      a • pair (push (move fit) (stored d (encoded i x) z)))
    (w : Transient L (G2TargetPrefix.frontRows 0 fit pr) (G2TerminalTransport.commit fit pr)
      eps K hp fs seed raw j) :
    Groups.run (rows fit pr) (push (move fit) (stored d (encoded i x) z)) h₀ = 1 := by
  unfold run at atRow
  rw [G2TargetPrefix.full_network] at atRow
  obtain ⟨a,y,ha,row,one,_,carry⟩ := w
  have eq := unique_scale y _ h₀ one ((encoded_unit fit i x z).trans unit) _ ⟨a,ha,row⟩ atRow
  subst y
  have quiet := quiet_encoded i x z
  have ok := idle fit _ quiet.1 quiet.2
  rw [idle_read _ _ _ _ _ _ _ _ _ j a _ ok.2] at carry
  rw [←G2TargetPrefix.full_run 0 fit pr]
  exact carry
end Encoded

section Publication
variable {q h m : ℕ}
    (ts : List (Group p U)) (room : Room (C7R4CommonRead.w m q+4) B L)
    (P : C7R6SearchBank.Ports q) (work : List (Group q h))
    (next : List (Group (base (C7R4CommonRead.w m q+4)) s))
    (fit : Fits (C7R4CommonRead.w m q+4) L)
    (fs : List (List Bool))
local notation "net" => C7R9Handoff.program P work m next
local notation "fg" => frontRows ts fit net room
local notation "cm" => commit U fit net room

/-- Every BOOT position has unit logical carrier after the whole gated
table, including the actual target list and the final linear commit. -/
theorem boot_unit (silent : Passive room ts) (i : ℕ) :
    Groups.run (fg ++ [cm]) (InitProtocol.bootState L.base (constant fs) (BosRead.fingerprint i))
      (Initialization.slot L.base 0) = 1 := by
  obtain ⟨x,one,step⟩ := boot_encoded P work m next (BosRead.fingerprint i) fs
  obtain ⟨idleClock,quiet,free⟩ := profile_valid fit (constant fs) (BosRead.fingerprint i)
  change Groups.run (fullRows ts fit net room)
    (BootTransition.profile L (constant fs) (BosRead.fingerprint i) false) _ = _
  rw [full_run ts fit net room silent _ idleClock quiet free,rows_boot]
  erw [step,encoded_unit,one]

variable {ts room P work next fit fs}
    {eps K : ℚ} {hp : 0<eps} {hf : fs.length=6}
    {old : Phys (width (C7R4CommonRead.w m q+4))} {seed : Phys p} {raw : Fin n → Bool}
    {C t : ℕ} {b c : Bool} {v z : List Bool}

/-- The publication row itself still belongs to the comparison loop. -/
theorem Publication.stage_transient
    (w : Publication (m:=m) ts room P work next fit eps K hp fs old seed raw hf C t b c v z)
    (silent : Passive room ts) (j : ℕ) (hj : j≤t) :
    Transient L fg cm eps K hp fs seed raw j :=
  encoded_transient silent j _ _ 0 (C7R9Bridge.carrier P work m fs hf j) (w.prior j hj).2
    (stage_unit (n:=n) P work m next fit fs hf j)

open G2TerminalTransport (proposed feedbackZ)
local notation "commonRun" => run L (rows fit net) eps K hp fs seed raw
local notation "actual" => run L (fullRows ts fit net room) eps K hp fs seed raw
local notation "h₀" => Initialization.slot L.base 0

/-- At every early commit, including the latch releasing the packet,
the physical proposal and the next feedback vector share one normalized
output. Their scale factors need not be equal. The five clock slots vanish
at both endpoints. -/
theorem Publication.early_proposal
    (w : Publication (m:=m) ts room P work next fit eps K hp fs old seed raw hf C t b c v z)
    (silent : Passive room ts) (hK : 0<K) (j : ℕ) (hj : j<t+2) :
    ∃ (x y : Vec p) (a b₁ b₂ : ℝ), 0<a ∧ 0<b₁ ∧ 0<b₂ ∧
      x h₀=1 ∧ Dormant L x ∧ (actual j).hidden=a • pair x ∧
      y h₀=1 ∧ Dormant L y ∧
      proposed (J fit net room) (feedbackZ L fg cm eps K hp fs seed raw j)=b₁ • y ∧
      (actual (j+1)).hidden=b₂ • pair y := by
  have e := execute P work m next fit eps K hp fs old seed raw hf C t b c v z hK w.reference
  have seg := release_path e
  have norm (i : ℕ) (hi : i≤t+2) :
      ∃ x : Vec p, x h₀=1 ∧ Dormant L x ∧
        ∃ a : ℝ, 0<a ∧ (commonRun i).hidden=a • pair x := by
    by_cases early : i≤t
    · exact ⟨_,(encoded_unit fit _ _ _).trans (C7R9Bridge.carrier P work m fs hf i),
        dormant_push fit _ (dormant_encoded _ _ _),(e.prior i early).2⟩
    rcases (show i=t+1 ∨ i=t+2 by omega) with eq|eq <;> subst i
    · refine ⟨_,(encoded_unit fit _ _ _).trans ?_,dormant_push fit _ (dormant_encoded _ _ _),
        e.readFrame.2⟩
      exact (Fin.append_left ..).trans (C7R8ShortPhysical.source_unit_one P work m fs hf _)
    · refine ⟨_,?_,dormant_push fit _ (dormant_packet _ _),e.released.2⟩
      rw [←G2TerminalTransport.moved_carrier fit,push_image]
      exact (C7R9Network.lower (C7R9ReadyLayout.packet _ _) 0
        (C7R9ReadyLayout.fixedSlot _ 0)).trans rfl
  obtain ⟨x,oneX,idleX,hx⟩ := norm j hj.le
  obtain ⟨y,oneY,idleY,hy⟩ := norm (j+1) hj
  have link := mirror_on ts room fit net eps K hp fs seed raw silent hK seg
  obtain ⟨a,ha,here⟩ := (link j (by omega)).transfer hx
  obtain ⟨d,hd,out⟩ := (link (j+1) (by omega)).transfer hy
  have prior : Regular fit net eps K hp fs seed raw j := fun i hi => seg i (hi.trans hj.le)
  obtain ⟨b₁,hb,write⟩ := proposed_after ts room fit net eps K hp fs seed raw silent hK prior hy
  exact ⟨x,y,a,b₁,d,ha,hb,hd,oneX,idleX,here,oneY,idleY,write,out⟩

end Publication

section Release
open C7R7BinaryPublish (nativeBody rawWidth radius)
open C7R6Recirculate (ports)
open C7R7Loader (publicationCoefficient)
open C7R6ThresholdProgram (program)
open C7R7ThresholdNative (entry inputPort outputPort)
open C7R6StackTable (Program)
open ConstantParserPrefixCost (parserTicks)
open G2TerminalTransport (proposed feedbackZ)
open G2ExitCarrierBound (Legal)
variable {q k : ℕ} (prog : Program q 2 k) (st : Fin q) (pin pout : Fin k)
local notation "body" => nativeBody prog st pin pout
local notation "ops" => C7R8Retire.rows body radius
local notation "bus" => ports body

/-- Both early premises of uniform_recovery. The first released caller
packet at t+2 is outside this interval. -/
def RecoveryPrefix : Prop :=
  ∀ (m s : ℕ) (next : List (Group (base (rawWidth q k m+4)) s))
    {p : ℕ} {L : NoPELayout.Layout p} (fit : Fits (rawWidth q k m+4) L)
    {U B : ℕ} (ts : List (Group p U)) (room : Room (rawWidth q k m+4) B L)
    (_ : Passive room ts) (eps K : ℚ) (hp : 0<eps) (_ : 0<K)
    (fs : List (List Bool)) (hf : fs.length=6)
    (old : Phys (width (rawWidth q k m+4))) (seed : Phys p) (n : ℕ) (raw : Fin n → Bool)
    (t : ℕ) (b c : Bool) (v z : List Bool),
    Publication (m:=m) ts room bus ops next fit eps K hp fs old seed raw hf
      publicationCoefficient t b c v z →
    let net := C7R9Handoff.program bus ops m next
    t+2 ≤ parserTicks fs+(publicationCoefficient+2)*C7R5Sizes.L (n+2)^5 ∧
    ∀ j<t+2, Transient L (frontRows ts fit net room) (commit U fit net room) eps K hp fs seed raw j

/-- Reuse the retired writer's latch proof at exactly the time and
payload of this publication. Only its logical equality crosses tables.
The gated reader uses its own hidden state and its own cache history. -/
private theorem prefix_of_reference
    (src : G2CarrierRecovery.Prefix prog st pin pout publicationCoefficient) :
    RecoveryPrefix prog st pin pout := by
  intro m s next p L fit U B ts room silent eps K hp hK fs hf old seed n raw t b c v z w net
  refine ⟨(Nat.le_succ _).trans w.cost,?_⟩
  intro j hj
  by_cases prior : j≤t
  · exact w.stage_transient silent j prior
  have latch : j=t+1 := by omega
  subst j
  have exec := execute bus ops m next fit eps K hp fs old seed raw hf
    publicationCoefficient t b c v z hK w.reference
  have ref := G2TargetPrefix.publish 0 hK exec (G2TargetPrefix.release_path exec)
  have early := (src 0 m s next fit eps K hp hK fs hf
    old seed n raw t b c v z ref).2
  refine encoded_transient silent (t+1) _ _ 1 ?_ w.readFrame.2 ?_
  · exact (Fin.append_left ..).trans (C7R8ShortPhysical.source_unit_one bus ops m fs hf _)
  · refine reference_unit _ _ 1 ?_ ref.readFrame.2 (early (t+1) (Nat.lt_succ_self _))
    exact (Fin.append_left ..).trans (C7R8ShortPhysical.source_unit_one bus ops m fs hf _)

theorem through_release : RecoveryPrefix program entry inputPort outputPort :=
  prefix_of_reference program entry inputPort outputPort G2CarrierRecovery.from_empty

/-- A direct specialization of uniform_recovery to the gated table.
The constants precede the word and the particular publication. The caller
still supplies elapsed time and Legal from the released packet onward. -/
def RecoveryFromPublication : Prop :=
  ∀ (m s : ℕ) (next : List (Group (base (rawWidth q k m+4)) s))
    {p : ℕ} {L : NoPELayout.Layout p} (fit : Fits (rawWidth q k m+4) L)
    {U B : ℕ} (ts : List (Group p U)) (room : Room (rawWidth q k m+4) B L)
    (_ : Passive room ts) (eps K : ℚ) (hp : 0<eps) (_ : BosBounds.GainBudget eps K)
    (fs : List (List Bool)) (hf : fs.length=6) (R target : ℝ),
    4+|((constant fs):ℝ)| ≤ R → 0 < target →
    let net := C7R9Handoff.program bus ops m next
    let fg := frontRows ts fit net room
    let cm := commit U fit net room
    ∃ (μ : ℝ) (out : ℚ), 0 < μ ∧ μ ≤ target ∧ 0 < out ∧ (eps:ℝ) ≤ ((out:ℝ)*μ)^2 ∧
      ∀ (w : List Bool) (old : Phys (width (rawWidth q k m+4)))
        (t : ℕ) (b c : Bool) (v z : List Bool),
        Publication (m:=m) ts room bus ops next fit eps K hp fs old 0 w.get hf
          publicationCoefficient t b c v z →
        ∀ i, t+2 ≤ i → t+2+w.length ≤ i+1 →
          (∀ j, t+2 ≤ j → j ≤ i → Legal L fg cm eps K hp fs 0 w.get R j) →
          μ ≤ proposed (J fit net room) (feedbackZ L fg cm eps K hp fs 0 w.get i)
            (Initialization.slot L.base 0)

private theorem recover_with (early : RecoveryPrefix prog st pin pout) :
    RecoveryFromPublication prog st pin pout := by
  intro m s next p L fit U B ts room silent eps K hp hk fs hf R target budget ht net fg cm
  obtain ⟨μ,out,pos,small,good,large,lower⟩ :=
    G2CarrierRecovery.uniform_recovery L fg cm eps K hp fs hk (commit_D U fit net room)
      budget (boot_unit (m:=m) ts room bus ops next fit fs silent)
      (parserTicks fs) (publicationCoefficient+2) ht
  refine ⟨μ,out,pos,small,good,large,?_⟩
  intro w old t b c v z pub i le length later
  obtain ⟨limit,prior⟩ := early m s next fit ts room silent eps K hp hk.1 fs hf
    old 0 w.length w.get t b c v z pub
  exact lower w (t+2) i limit le length prior later

theorem uniform_recovery : RecoveryFromPublication program entry inputPort outputPort :=
  recover_with program entry inputPort outputPort through_release

end Release
end
end Coconut.G2WaitCommit
