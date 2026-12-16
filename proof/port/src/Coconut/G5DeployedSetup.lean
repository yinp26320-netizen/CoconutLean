import Coconut.G2WaitCommit
import Coconut.G3SetupTape
import Coconut.G2ExitCarrierBound
import Coconut.G2TerminalTransport
import Coconut.G2DeployedParameters

/-! G.1–G.5, 145-R9. Lift the budget and setup prefix to a larger
instruction table selected before prefill. Only the setup instructions
already executed are charged. -/

namespace Coconut.G5DeployedSetup
noncomputable section
open C7FixedTrialToRecords C7SameNetworkBoot C7R9ReadyLayout
open C7R9Tap (base)
open C7DeployedLayout G2DeployedParameters
open PostC7BudgetSetup
open PostC7BudgetSetup.BudgetTape
open F4ReciprocalBitStream (valueLE frame)
open ConstantParserPrefixCost (parserTicks)
open LoaderPrefixBudget (positionBudget)
open C7R7BinaryPublish (rawWidth nativeBody radius)
open C7R6Recirculate (ports)
open C7R7Loader (publicationCoefficient)
open C7R7ThresholdNative (entry inputPort outputPort)
open ReferenceLoaderCost (Timing referenceSchedule)
set_option maxRecDepth 9500
set_option maxHeartbeats 480000
set_option quotPrecheck false

/-- Endpoint of the first real setup pass. The factor 6001 in the ledger
includes the release from the length reader. The next instruction
starts immediately after this endpoint. -/
def FirstPass (P : G5SharpLoadTime.Program) (n t j : ℕ) : Prop :=
  ∀ (c : Timing n) (rest : ℕ),
    let u := afterStart P c t j rest
    u.parseConstants + u.recoverLength + u.writeBudget + 1 = t+2+(j+2) ∧
    u.writeBudget ≤ 6001*(P.sigma+G5SharpLoadTime.logN n+2)^2 ∧ u.setup = 1+rest

theorem first_pass (P : G5SharpLoadTime.Program) {n t j : ℕ} (hn : 0<n)
    (bound : j+1 ≤ 6000*(P.sigma+G5SharpLoadTime.logN n+2)^2) :
    FirstPass P n t j := by
  intro c rest
  have h := setup_clock P c t j rest hn bound
  exact ⟨h.1,(budget_clock P {c with setup := 1+rest} t j hn bound).2,h.2⟩

/-- The storage needed by the consumer, including the accumulator,
temporary read pairs and the backup bank. Only the layout's image of
the 96 backup and 40 analog slots is claimed. -/
def ClearBanks {p d : ℕ} {L : NoPELayout.Layout p} (fit : Fits d L) (x : Phys p) : Prop :=
  (∀ i : Fin 96, reads L x (NoPELayout.shadow L (i.castLE fit.shadow)) 0) ∧
  (∀ i : Fin 40, reads L x (NoPELayout.analog L (i.castLE L.analog_ge)) 0) ∧
  reads L x (callerAt fit (targetLeft d)) 0 ∧ reads L x (callerAt fit (targetRight d)) 0

theorem clear_banks {p d : ℕ} {L : NoPELayout.Layout p} (fit : Fits d L)
    (x : Phys p) (w : Vec (base d)) (all : ∀ i, reads L x (callerAt fit i) (w i))
    (high : ∀ i : Fin (base d), 69 ≤ i.val → i.val < 205 → w i = 0)
    (left : w (targetLeft d) = 0) (right : w (targetRight d) = 0) : ClearBanks fit x := by
  refine ⟨?_,?_,left ▸ all (targetLeft d),right ▸ all (targetRight d)⟩
  · intro i
    let j := NoPELayout.shadow (C7R9ReadyLayout.layout d) i
    have hj : j.val=69+i.val := rfl
    have loc : callerAt fit j=NoPELayout.shadow L (i.castLE fit.shadow) := move_shadow fit i
    have h := all j
    rw [loc,high j (by omega) (by omega)] at h
    exact h
  · intro i
    let j := NoPELayout.analog (C7R9ReadyLayout.layout d) i
    have hj : j.val=165+i.val := rfl
    have loc : callerAt fit j=NoPELayout.analog L (i.castLE L.analog_ge) := move_analog fit i
    have h := all j
    rw [loc,high j (by omega) (by omega)] at h
    exact h

theorem prepared_banks {p d : ℕ} {L : NoPELayout.Layout p} (fit : Fits d L)
    (x : Phys p) (safe : SafeRoom d) {v : Vec 13} {s : State} {w : Vec (base d)}
    (hw : Holds d safe.room v s w)
    (all : ∀ i, reads L x (callerAt fit i) (outer d safe (put d safe.room w) i)) :
    ClearBanks fit x := by
  have keep (i : Fin (base d)) (lo : 69 ≤ i.val ∨ i.val=22 ∨ i.val=23) (hi : i.val<205) :
      outer d safe (put d safe.room w) i=packet d v i := by
    rw [outer_low d safe _ i hi,if_neg (by omega),if_neg (by omega),put,if_neg (by omega),
      if_neg (by omega),if_neg (by omega),if_neg (by omega),hw.2 _ (no_overlap _ _ hi),
      posted,if_neg (by omega),if_neg (by omega)]
  refine clear_banks fit x _ all ?_ ?_ ?_
  · intro i lo hi
    exact (keep i (Or.inl lo) hi).trans (above_clear d v _ (by omega))
  · exact keep _ (Or.inr (Or.inl rfl)) (by change (22:ℕ)<205;decide)
  · exact keep _ (Or.inr (Or.inr rfl)) (by change (23:ℕ)<205;decide)

theorem empty_banks {p d : ℕ} {L : NoPELayout.Layout p} (fit : Fits d L)
    (x : Phys p) (safe : SafeRoom d) (v : Vec 13)
    (all : ∀ i, reads L x (callerAt fit i) (outer d safe (cleared d v) i)) :
    ClearBanks fit x := by
  refine clear_banks fit x _ all ?_ ?_ ?_
  · intro i lo hi
    rw [outer_low _ _ _ _ hi,if_neg (by omega),if_neg (by omega),cleared_data _ _ _ (by omega)]
  · rw [outer_low _ _ _ _ (by change (22:ℕ)<205;decide)]
    rfl
  · rw [outer_low _ _ _ _ (by change (23:ℕ)<205;decide)]
    rfl

open FiniteCircuit in
/-- Reserve the handoff pulse (205) as well as the initialization bit
(6). Even an off-trajectory budget invocation leaves both untouched. -/
theorem caller_reserved (d : ℕ) (safe : SafeRoom d) (x : Vec (base d))
    (i : Fin (base d)) (loc : i.val=6 ∨ i.val=205) :
    Groups.run (callerRows d safe) x i = x i := by
  let f := place d safe.room
  have far (j : Fin 3) : i≠tag d safe j := by
    intro e
    have eq : i.val = 206+W+j.val := congrArg Fin.val e
    omega
  have outside : ¬∃ j, f.reg j=i := by
    rintro ⟨j,hj⟩
    have eq : 206+j.val=i.val := congrArg Fin.val hj
    omega
  have pre : Groups.eval (decPC d safe) x i=x i := by
    change dot ((decPC d safe).A i) x + dot ((decPC d safe).D i) _ = _
    simp only [decPC,if_neg (by omega : i.val ≠ 26),if_neg (by omega : i.val ≠ 31),
      if_neg (by omega : i.val ≠ 32),if_neg (by omega : i.val ≠ 33)]
    simp [far]
  have commit (w : Vec (base d)) : Groups.eval (commitGroup d safe.room) w i=w i := by
    change dot (basis i) w + dot ((commitGroup d safe.room).D i) _ = _
    simp only [commitGroup,if_neg (by omega : ¬(i.val = 31 ∨ i.val = 58)),
      if_neg (by omega : i.val ≠ 32),if_neg (by omega : i.val ≠ 60),dot_zero,dot_basis,add_zero]
  have off (w : Vec (base d)) : kick f w i=w i := by
    let y := Groups.eval (sensor f) w
    have ne : i ≠ f.hdr 35 := by
      intro eq
      have bad : i.val=35 := congrArg Fin.val eq
      omega
    have h : y i=w i := sensor_off f w i ne
    have no : Function.extend f.reg (fun j => BudgetTape.source f j + basis (f.hdr 33)
        - basis (f.hdr 35) - basis (f.hdr 0)) (fun _ => 0) i = 0 := by
      simp [Function.extend,outside]
    change dot (jumpA f i) y + dot (basis i) (fun j => relu (dot ((startGroup f).C j) y)) = _
    rw [dot_basis]
    simp only [startGroup,jumpA,if_neg (by omega : i.val ≠ 32),if_neg (by omega : i.val ≠ 26),
      if_neg (by omega : ¬(33 ≤ i.val ∧ i.val ≤ 56)),if_neg (by omega : ¬(34 ≤ i.val ∧ i.val ≤ 56)),
      no,dot_basis,dot_zero,h,relu_of_nonpos (le_refl (0:ℝ)),add_zero]
  have post (w : Vec (base d)) : outer d safe w i=w i := by
    rw [outer_eval,if_neg (far 0),if_neg (far 1),if_neg (far 2),if_neg (by omega),if_neg (by omega)]
  rw [callerRows,Groups.run,Groups.run_append]
  change outer d safe (Groups.run (setupRows d safe.room) (Groups.eval (decPC d safe) x)) i=x i
  rw [post,setupRows,Groups.run,Round2Clock.pad_eval]
  exact ((suffix_run f _).2 i outside).trans ((off _).trans ((commit _).trans pre))

/-- The fixed caller in this deployment cannot execute a second setup
instruction. Its inner phase is 6 and the done flag alone cannot
re-enable the copy. A continuation must be compiled into next before
prefill. This equation is about logical coordinates, not equality of
hidden scales or of successive KV histories. -/
theorem after_put_fixed (d : ℕ) (safe : SafeRoom d) (v : Vec 13)
    {x : Vec (base d)} {y : List Bool} (hx : Holds d safe.room v (ready y) x)
    (hu : v 10=1) (pos : sense (v 0)=0) (good : Ordinary d (packet d v)) :
    let z := outer d safe (put d safe.room x)
    Groups.run (callerRows d safe) z = z := by
  let w := put d safe.room x
  let f := place d safe.room
  have free : Free d safe w := by
    intro i
    have hi : (tag d safe i).val = 206+W+i.val := rfl
    change put d safe.room x (tag d safe i) = 0
    rw [put,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    exact free_holds d safe v hx i
  have live := put_live d safe.room v hx good
  have h : w (f.reg donePort) + w (f.hdr 32) ≤ 1 := by
    have off : w (f.hdr 32) = 0 := put_pc d safe.room v hx 7
    rw [off,add_zero]
    exact (le_abs_self _).trans (live.box _)
  have keep := commit_off d safe.room w h
    (holds_carrier d safe.room v (x:=x) hx hu) ((le_abs_self _).trans (live.box _))
  have hs : x (f.reg (port .total)) = Stack.encode (frame y) :=
    (congrFun hx.1 (port .total)).trans (bank_read _ _)
  have nonneg (a : List F4ReciprocalBitStream.Glyph) : 0 ≤ Stack.encode a := by
    induction a with
    | nil => exact le_rfl
    | cons i is ih => rw [Stack.encode,Stack.base,Stack.digit]; positivity
  have step := put_step d safe.room v hx hu pos good
  rw [setupRows,Groups.run,Round2Clock.pad_eval,
    commit_on d safe.room v hx hu (hs.symm ▸ nonneg _)] at step
  change Groups.run (callerRows d safe) (outer d safe w) = outer d safe w
  rw [callerRows,Groups.run,roundtrip _ _ w free,Groups.run_append]
  exact congrArg (outer d safe) (keep.trans step)

open C7R9Network (Live)
open ConstantParserPrefixCost (sixPayloads binary)
open C7RecoveredLengthRecords (payload)

def Reserved {d : ℕ} (x : Vec (base d)) : Prop :=
  ∀ i : Fin (base d), i.val=6 ∨ i.val=205 → x i = if i.val=6 then 1 else 0

theorem packet_reserved {d : ℕ} {v : Vec 13} (one : v 10=1) :
    Reserved (packet d v) := by
  intro i loc
  unfold packet
  rcases loc with h|h
  · rw [h]
    exact one
  · rw [h]
    rfl

theorem kept {d : ℕ} (a : SafeRoom d) (x : Vec (base d)) (h : Reserved x) :
    Reserved (Groups.run (callerRows d a) x) :=
  fun i loc => (caller_reserved d a x i loc).trans (h i loc)

section Logic
variable {d s : ℕ} (safe : SafeRoom d) (code : List (Groups.Group (base d) s))

/-- A local instruction selection rule for a larger caller. Check only
the C.7 release packet and tag 7. The rows at tags 1 and 6 are free. -/
def Selects : Prop :=
  (∀ v : Vec 13, v 10 = 1 → Ordinary d (packet d v) →
    Groups.run code (packet d v) = Groups.run (callerRows d safe) (packet d v)) ∧
  (∀ x, Live d x → Reserved x → x (tag d safe 0) = 0 → x (tag d safe 1) = 0 → x (tag d safe 2) = 1 →
    Groups.run code x = Groups.run (callerRows d safe) x)

theorem selects_current : Selects safe (callerRows d safe) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

local notation "inner" => setupRows d safe.room
variable (vals : Vec 13)

/-- A legal budget pass, including the copy instruction, has an
ordinary continuation under any instruction table with this selection
rule. No frame of another run is used. -/
theorem advance (sel : Selects safe code) (unit : vals 10=1)
    (good : Ordinary d (packet d vals)) {k : ℕ}
    (walk : ∀ i, i≤k → ∃ st, Holds d safe.room vals st
      (Coupled.logical inner (packet d vals) (i+1))) :
    let u := Coupled.logical inner (packet d vals)
    let X := Coupled.logical code (packet d vals)
    ∀ j, j≤k+2 → X j = outer d safe (u j) ∧ LowIdle d (X j) ∧ Reserved (X j) ∧
      (∀ i, i<j → X (i+1) = Groups.run (callerRows d safe) (X i)) := by
  intro u X j hj
  induction j with
  | zero => exact ⟨(outer_packet d safe vals unit).symm,low_packet _ _,packet_reserved unit,fun _ hi => by omega⟩
  | succ j ih =>
    obtain ⟨eq,idle,res,selected⟩ := ih (by omega)
    have step : Groups.run code (X j)=Groups.run (callerRows d safe) (X j) ∧
        Live d (X j) ∧ Free d safe (u j) := by
      cases j with
      | zero => exact ⟨sel.1 vals unit good,C7R9Handoff.live_entry d vals unit good,
          free_packet d safe vals⟩
      | succ i =>
        obtain ⟨st,hs⟩ := walk i (by omega)
        have pc : LocalPC d (u (i+1)) := ⟨7,Or.inr (Or.inr (Or.inl rfl)),holds_pc _ _ _ hs⟩
        rw [eq] at res ⊢
        have live := outer_live d safe _ pc (holds_live _ _ _ hs good)
        have tag7 := (outer_tag d safe (u (i+1))).2.2.trans
          ((holds_pc _ _ _ hs 7).trans (if_pos rfl))
        have tag1 : outer d safe (u (i+1)) (tag d safe 0) = 0 :=
          (outer_tag d safe (u (i+1))).1.trans (holds_pc _ _ _ hs 1)
        have tag6 : outer d safe (u (i+1)) (tag d safe 1) = 0 :=
          (outer_tag d safe (u (i+1))).2.1.trans (holds_pc _ _ _ hs 6)
        exact ⟨sel.2 _ live res tag1 tag6 tag7,live,free_holds _ _ _ hs⟩
    refine ⟨?_,?_,?_,?_⟩
    · change Groups.run code (X j) = outer d safe (Groups.run inner (u j))
      rw [step.1,eq,callerRows,Groups.run,roundtrip _ _ _ step.2.2,Groups.run_append]
      rfl
    · change LowIdle d (Groups.run code (X j))
      rw [step.1]
      exact caller_keeps _ _ _ step.2.1 idle
    · change Reserved (Groups.run code (X j))
      rw [step.1]
      exact kept _ _ res
    · intro i hi
      by_cases hij : i=j
      · subst i
        exact step.1
      exact selected i (by omega)

def AtSetup (x : Vec (base d)) (w : List Bool) : Prop :=
  ∃ a, Holds d safe.room vals (ready w) a ∧ x = outer d safe (put d safe.room a)

/-- Record the active phase and all nine public controls before the copy
finishes, so an enclosing selector can be justified on its real domain. -/
theorem budget_control (sel : Selects safe code) (unit : vals 10=1)
    (good : Ordinary d (packet d vals)) (pos : sense (vals 0)=0)
    (n σ : ℕ) (hN : vals 8 = Stack.encode (frame (payload (n+2))))
    (hS : vals 7 = Stack.encode (frame (binary σ))) :
    let X := Coupled.logical code (packet d vals)
    ∃ k y, k+1 ≤ 6000*(σ+G5SharpLoadTime.logN n+2)^2 ∧
      valueLE (true::y).reverse = positionBudget (n+2) σ ∧
      (∀ i, i ≤ k+2 → Live d (X i) ∧ LowIdle d (X i) ∧ Reserved (X i)) ∧
      AtSetup safe vals (X (k+2)) (true::y) ∧
      (∀ i, i<k+2 → X (i+1)=Groups.run (callerRows d safe) (X i)) ∧
      ∀ i<k+2, (∀ j : Fin 9, X i (control d j) = if j=8 then 1 else 0) ∧
        X i (tag d safe 0)=0 ∧ X i (tag d safe 1)=0 := by
  intro X
  obtain ⟨k,y,bound,value,path,first⟩ := first_write n σ
  let u := Coupled.logical inner (packet d vals)
  have walk (i : ℕ) (hi : i ≤ k) :
      Holds d safe.room vals (run (initial (payload (n+2)) (binary σ)) (i+1)) (u (i+1)) := by
    unfold u
    rw [setup_prefix d safe.room vals unit pos good _ _ hN hS k first (i+1) (by omega)]
    exact holds_path d safe.room vals unit pos good _ _ hN hS i
  have adv := advance safe code vals sel unit good (k:=k) (fun i hi => ⟨_,walk i hi⟩)
  have last := walk k le_rfl
  rw [path] at last
  have done : u (k+2)=put d safe.room (u (k+1)) := put_step d safe.room vals last unit pos good
  refine ⟨k,y,bound,value,?_,⟨u (k+1),last,(adv _ le_rfl).1.trans (congrArg (outer d safe) done)⟩,
    (adv _ le_rfl).2.2.2,?_⟩
  swap
  · intro i hi
    cases i with
    | zero =>
      refine ⟨?_,free_packet d safe vals 0,free_packet d safe vals 1⟩
      intro j
      change packet d vals (control d j)=_
      fin_cases j <;> first | rfl | exact unit
    | succ i =>
      have hs := walk i (by omega)
      unfold X
      rw [(adv _ hi.le).1]
      exact ⟨outer_pc _ _ _ ⟨7,Or.inr (Or.inr (Or.inl rfl)),holds_pc _ _ _ hs⟩,
        (outer_tag d safe _).1.trans (holds_pc _ _ _ hs 1),
        (outer_tag d safe _).2.1.trans (holds_pc _ _ _ hs 6)⟩
  intro i hi
  refine ⟨?_,(adv i hi).2.1,(adv i hi).2.2.1⟩
  unfold X
  by_cases h : i ≤ k+1
  · cases i with
    | zero => exact C7R9Handoff.live_entry d vals unit good
    | succ j =>
      have hs := walk j (by omega)
      rw [(adv _ hi).1]
      exact outer_live _ _ _ ⟨7,Or.inr (Or.inr (Or.inl rfl)),holds_pc _ _ _ hs⟩
        (holds_live _ _ _ hs good)
  rw [show i=k+2 by omega,(adv _ le_rfl).1]
  change Live d (outer d safe (u (k+2)))
  rw [done]
  exact outer_live _ _ _ ⟨6,Or.inr (Or.inl rfl),put_pc _ _ _ last⟩ (put_live _ _ _ last good)

/-- Source-level inputs are the recovered N word and the sixth field.
The first moment index and V are produced by the same selected rows. -/
theorem run_setup (sel : Selects safe code) (unit : vals 10=1)
    (good : Ordinary d (packet d vals)) (pos : sense (vals 0)=0)
    (n σ : ℕ) (hN : vals 8 = Stack.encode (frame (payload (n+2))))
    (hS : vals 7 = Stack.encode (frame (binary σ))) :
    let X := Coupled.logical code (packet d vals)
    ∃ k y, k+1 ≤ 6000*(σ+G5SharpLoadTime.logN n+2)^2 ∧
      valueLE (true::y).reverse = positionBudget (n+2) σ ∧
      (∀ i, i ≤ k+2 → Live d (X i) ∧ LowIdle d (X i) ∧ Reserved (X i)) ∧
      AtSetup safe vals (X (k+2)) (true::y) ∧
      (∀ i, i<k+2 → X (i+1)=Groups.run (callerRows d safe) (X i)) := by
  obtain ⟨k,y,hk,hv,valid,atSetup,selected,_⟩ :=
    budget_control safe code vals sel unit good pos n σ hN hS
  exact ⟨k,y,hk,hv,valid,atSetup,selected⟩

/-- On the first setup boundary the selector is phase 6. The clock,
carrier and bank view are all derived from the same logical vector. -/
theorem setup_view {x : Vec (base d)} {w : List Bool}
    (h : AtSetup safe vals x w) (unit : vals 10=1) (good : Ordinary d (packet d vals)) :
    x (Initialization.slot (C7SameNetworkBoot.layout d).base 0) = 1 ∧
    (∀ i : Fin 9, x (control d i) = if i=8 then 1 else 0) ∧
    x (tag d safe 0)=0 ∧ x (tag d safe 1)=1 ∧ x (tag d safe 2)=0 ∧
    ∀ i : Fin 35, let j := NoPELayout.digital (C7R9ReadyLayout.layout d) i
      x j = (if i=24 then Stack.encode (frame w)
        else if i=26 then Stack.encode (frame []) else packet d vals j) ∧ ValidStack (x j) := by
  obtain ⟨a,ha,rfl⟩ := h
  have pc := put_pc d safe.room vals ha
  obtain ⟨h1,h6,h7⟩ := outer_tag d safe (put d safe.room a)
  refine ⟨?_,outer_pc _ _ _ ⟨6,Or.inr (Or.inl rfl),pc⟩,h1.trans (pc 1),
    h6.trans (pc 6),h7.trans (pc 7),?_⟩
  · rw [outer_low _ _ _ _ (by change (0:ℕ)<205; decide)]
    exact holds_carrier d safe.room vals (x:=a) ha unit
  · intro i j
    have eq : outer d safe (put d safe.room a) j = put d safe.room a j := outer_digital _ _ _ i
    rw [eq]
    exact put_digital d safe.room vals ha good i

/-- Projection to the older layout's digital indices on the actual
deployment. The other caller slots remain available via all. -/
theorem setup_reads {p : ℕ} {L : NoPELayout.Layout p} (fit : Fits d L)
    {x : Vec (base d)} {w : List Bool} (h : AtSetup safe vals x w)
    (unit : vals 10=1) (good : Ordinary d (packet d vals))
    {a : Phys p} (all : ∀ i, reads L a (callerAt fit i) (x i)) :
    ClearBanks fit a ∧
    ∀ i : Fin 35, reads L a (NoPELayout.digital L (i.castLE fit.digital))
      (if i=24 then Stack.encode (frame w)
        else if i=26 then Stack.encode (frame []) else
          packet d vals (NoPELayout.digital (C7R9ReadyLayout.layout d) i)) := by
  have view := (setup_view safe vals h unit good).2.2.2.2.2
  constructor
  · obtain ⟨b,hb,rfl⟩ := h
    exact prepared_banks fit a safe hb all
  intro i
  have obs := all (NoPELayout.digital (C7R9ReadyLayout.layout d) i)
  have e : callerAt fit (NoPELayout.digital (C7R9ReadyLayout.layout d) i) =
      NoPELayout.digital L (i.castLE fit.digital) := move_digital fit i
  rw [e,(view i).1] at obs
  exact obs

end Logic

/-- Signed, MSB-first records. In particular n is not postulated to
be the canonical bits: c can be a leading zero. The final two words
are both remaining cursors from this publication. -/
def SourceReads {p d : ℕ} {L : NoPELayout.Layout p} (fit : Fits d L)
    (a : Phys p) (b c : Bool) (v z w : List Bool) : Prop :=
  let digit := fun i : Fin 35 => NoPELayout.digital L (i.castLE fit.digital)
  reads L a (digit 16) (Stack.encode (frame (b::v))) ∧
  reads L a (digit 18) (Stack.encode (frame (c::z))) ∧
  reads L a (digit 20) (Stack.encode (v.map F4ReciprocalBitStream.recordBit ++ [3])) ∧
  reads L a (digit 22) (Stack.encode (C7FixedTrialToRecords.Writer.bits (c::z) ++ [3])) ∧
  reads L a (digit 24) (Stack.encode (frame w)) ∧
  reads L a (digit 26) (Stack.encode (frame []))

theorem project_words {p d : ℕ} {L : NoPELayout.Layout p} (fit : Fits d L)
    (a : Phys p) (n : ℕ) (fs : List (List Bool)) (hf : fs.length=6)
    (b c : Bool) (v z w : List Bool)
    (digits : ∀ i : Fin 35, reads L a (NoPELayout.digital L (i.castLE fit.digital))
      (if i=24 then Stack.encode (frame w) else if i=26 then Stack.encode (frame []) else
        packet d (C7R9Tap.data n fs hf b v (c::z)) (NoPELayout.digital (C7R9ReadyLayout.layout d) i))) :
    SourceReads fit a b c v z w :=
  ⟨digits 16,digits 18,digits 20,digits 22,digits 24,digits 26⟩

/-- Read the terminal frame of selected_setup. Positive scale, untrimmed
length, both cursors, V and the signed r=0 are observations of this frame. -/
theorem source_at_setup {p d n : ℕ} {L : NoPELayout.Layout p} (fit : Fits d L)
    {safe : SafeRoom d} {a : Phys p} {prev : Phys (C7R9Network.width d)}
    {fs : List (List Bool)} {hf : fs.length=6} {b c : Bool} {v z w : List Bool}
    {x : Vec (base d)} (done : AtSetup safe (C7R9Tap.data n fs hf b v (c::z)) x w)
    (trace : SameFrame (move fit) (C7R9Network.stored d x 0) prev a) :
    0 < a (.inl (Initialization.slot L.base 0)) ∧
    (∀ i, reads L a (callerAt fit i) (x i)) ∧ ClearBanks fit a ∧ SourceReads fit a b c v z w := by
  have good := C7R9Tap.entry d n fs hf b v (c::z)
  obtain ⟨positive,all⟩ := caller_read fit _ 0 trace (setup_view safe _ done rfl good).1
  obtain ⟨clear,digits⟩ := setup_reads safe _ fit done rfl good all
  exact ⟨positive,all,clear,project_words fit _ n fs hf b c v z _ digits⟩

section Deployment
variable {p q h n s : ℕ} {L : NoPELayout.Layout p}
    {D : C7R6SearchBank.Ports q} {work : List (Groups.Group q h)} {m : ℕ}
local notation "d" => (C7R4CommonRead.w m q+4)
variable {code : List (Groups.Group (base (C7R4CommonRead.w m q+4)) s)} {safe : SafeRoom (C7R4CommonRead.w m q+4)} {fit : Fits (C7R4CommonRead.w m q+4) L}
    {eps K : ℚ} {hp : 0 < eps} (fields : ConstantParserPrefixCost.FixedFields) (σ : ℕ)
    {old : Phys (C7R9Network.width (C7R4CommonRead.w m q+4))} {seed : Phys p} {raw : Fin n → Bool}
    {C t : ℕ} {b c : Bool} {v z : List Bool}
local notation "fs" => sixPayloads fields σ
local notation "net" => C7R9Handoff.program (s:=s) D work m code
local notation "gs" => G2DeployedParameters.rows fit net
local notation "go" => C7DeployedLayout.run L gs eps K hp fs seed raw
local notation "ref" => C7R9Network.run net eps K hp fs old raw
local notation "ex" => G2DeployedParameters.Execution (p:=p) (q:=q) (h:=h) (s:=s) (n:=n) (L:=L) D work m code fit eps K hp fs old seed raw rfl C t b c v z
local notation "vals" => C7R9Tap.data n fs rfl b v (c::z)
local notation "X" => Coupled.logical code (packet d vals)
local notation "same" => (fun j x => SameFrame (move fit) (C7R9Network.stored d x 0)
  (ref j).hidden (go j).hidden)

/-- Use the very Execution provided by from_empty_kv_with or the
uniform moment consumer. No prefill or additional KV seed is needed.
The second projection of each SameFrame is the deployed At. -/
theorem selected_setup (sel : Selects safe code) (hK : 0<K) (e : ex) (hn : 0<n) :
    C7DeployedLayout.History L gs eps K hp fs seed raw ∧
    ∃ k y, k+1 ≤ 6000*(σ+G5SharpLoadTime.logN n+2)^2 ∧
      valueLE (true::y).reverse = positionBudget (n+2) σ ∧
      (∀ i, i ≤ k+2 → Live d (X i) ∧ LowIdle d (X i) ∧ Reserved (X i) ∧ same (t+2+i) (X i)) ∧
      AtSetup safe vals (X (k+2)) (true::y) ∧
      b::v = payload (n+2) ∧ valueLE (c::z).reverse=n ∧
      (∀ i, i<k+2 → X (i+1)=Groups.run (callerRows d safe) (X i)) ∧
      ∀ P : G5SharpLoadTime.Program, P.fields = fields → P.sigma = σ → FirstPass P n t k := by
  have good := C7R9Tap.entry d n fs rfl b v (c::z)
  have pos : sense ((vals) 0)=0 := (sense_eq n).trans (if_neg hn.ne')
  have hN : (vals) 8 = Stack.encode (frame (payload (n+2))) :=
    congrArg (fun l => Stack.encode (frame l)) e.total
  have hS : (vals) 7 = Stack.encode (frame (binary σ)) := by
    change EncodedConstantParser.symbolStack (ConstantParserPrefixCost.signedRecord (binary σ)) = _
    simp only [EncodedConstantParser.symbolStack,ConstantParserPrefixCost.signedRecord,
      List.map_cons,List.map_append,List.map_map,List.map_nil]
    rfl
  obtain ⟨k,y,bound,value,ok,done,selPath⟩ := run_setup safe code vals sel rfl good pos n σ hN hS
  have trace (i : ℕ) (hi : i≤k+2) := e.follow_idle hK i
    (fun j hj => (ok j (hj.le.trans hi)).1) (fun j hj => (ok j (hj.le.trans hi)).2.1)
  exact ⟨e.history,k,y,bound,value,
    fun i hi => ⟨(ok i hi).1,(ok i hi).2.1,(ok i hi).2.2,trace i hi⟩,done,e.total,e.length,selPath,
    fun P _ eq => first_pass P hn (by rw [eq]; exact bound)⟩

/-- The n=0 branch has no budget or setup steps. Its last position
still carries the loader selector and fingerprint. It does not claim
the final handoff to the target machine. -/
theorem selected_empty (sel : Selects safe code) (e : ex) (hn : n=0) :
    C7DeployedLayout.History L gs eps K hp fs seed raw ∧
    Reserved (outer d safe (cleared d vals)) ∧ same (t+3) (outer d safe (cleared d vals)) ∧
    let a := (go (t+3)).hidden
    0 < a (.inl (Initialization.slot L.base 0)) ∧ ClearBanks fit a ∧
    (∀ i : Fin 35, reads L a (NoPELayout.digital L (i.castLE fit.digital)) 0) ∧
    (∀ j, reads L a (callerAt fit j) (outer d safe (cleared d vals) j)) ∧
    ∀ (P : G5SharpLoadTime.Program), P.fields = fields → P.sigma = σ →
    ∀ u : Timing 0, let c₀ := clock P u t 0
      c₀.writeBudget = 0 ∧ c₀.setup = 0 ∧ c₀.emptyCleanup = 2 ∧
      c₀.parseConstants + c₀.recoverLength + c₀.emptyCleanup = t+3 := by
  have good := C7R9Tap.entry d n fs rfl b v (c::z)
  have emp : sense ((vals) 0)=1 := (sense_eq n).trans (if_pos hn)
  have eq := (setup_first d safe.room vals rfl).trans
    (start_empty d safe.room vals rfl emp good.bounded)
  have res := kept safe (packet d vals) (packet_reserved rfl)
  rw [caller_first d safe vals rfl,eq] at res
  have trace := e.first
  rw [sel.1 vals rfl good,caller_first d safe vals rfl,eq] at trace
  have one : outer d safe (cleared d vals)
      (Initialization.slot (C7SameNetworkBoot.layout d).base 0)=1 := by
    rw [outer_low _ _ _ _ (by change (0:ℕ)<205;decide)]
    rfl
  obtain ⟨pos,all⟩ := caller_read fit _ 0 trace one
  refine ⟨e.history,res,trace,pos,empty_banks fit _ safe vals all,?_,all,fun P _ _ u => empty_clock P u t⟩
  intro j
  have obs := all (NoPELayout.digital (C7R9ReadyLayout.layout d) j)
  have loc : callerAt fit (NoPELayout.digital (C7R9ReadyLayout.layout d) j) =
      NoPELayout.digital L (j.castLE fit.digital) := move_digital fit j
  rw [loc,show outer d safe (cleared d vals) (NoPELayout.digital (C7R9ReadyLayout.layout d) j) = _
    from outer_digital d safe _ j,cleared_data d vals _ (by change 34 ≤ 34+j.val;omega)] at obs
  exact obs

open G5SharpLoadTime in
/-- Joint call with the Charge taken from the same WithCaller witness.
The clock cannot be closed by counting the write of V twice. Here rest
begins after the observed first setup row, and the round, finishing
and decoding clocks still have to be supplied. -/
theorem charged_setup (sel : Selects safe code) (hK : 0<K) (e : ex) (hn : 0<n)
    (P : Program) (hf : P.fields = fields) (hs : P.sigma = σ)
    (bill : Charge P n t) (rate : 6001 ≤ P.rate) :
    C7DeployedLayout.History L gs eps K hp fs seed raw ∧
    ∃ k y, valueLE (true::y).reverse = positionBudget (n+2) σ ∧
      b::v = payload (n+2) ∧ valueLE (c::z).reverse=n ∧
      (∀ i, i ≤ k+2 → Live d (X i) ∧ LowIdle d (X i) ∧ Reserved (X i) ∧ same (t+2+i) (X i)) ∧
      AtSetup safe vals (X (k+2)) (true::y) ∧
      (let a := (go (t+2+(k+2))).hidden
       0 < a (.inl (Initialization.slot L.base 0)) ∧
       (∀ i, reads L a (callerAt fit i) (X (k+2) i)) ∧ ClearBanks fit a ∧ SourceReads fit a b c v z (true::y)) ∧
      FirstPass P n t k ∧
      ∀ (prec rest : ℕ) (nodes : Fin n → ℤ) (num bits : Fin n → ℕ) (clocks : Timing n),
        let u := afterStart P clocks t k rest
        u.setup ≤ extra P n →
        (∀ r, RoundClocks P P.fields.width prec nodes num bits r (u.moments r)) →
        u.rescaleControl + u.offsetControl + u.releaseDecoder + u.cleanup ≤ extra P n →
        (∀ i, u.decodeControl i ≤ (n+2)*scan P n) →
        (referenceSchedule P.fields.width prec nodes u).handoffPosition - (n+2) ≤
          P.D P.fields.width * (n+2)^7 * logN n^2 := by
  obtain ⟨hist,k,y,limit,value,path,done,hN,hLen,_,charged⟩ := selected_setup fields σ sel hK e hn
  have shown := source_at_setup fit done (path _ le_rfl).2.2.2
  refine ⟨hist,k,y,value,hN,hLen,path,done,shown,charged P hf hs,?_⟩
  intro prec rest nodes num bits clocks u cost stages finish dec
  exact sharp_after_start P prec nodes num bits clocks t k rest rate bill
    (fun _ => by rw [hs]; exact limit) (fun _ => cost) stages (fun _ => finish) dec

end Deployment

-- Executable record spelling checks, separate from the universal trace.
#guard readNat (frame []) == some 0
#guard readNat (frame [true]) == some 1
#guard readNat (frame [false,true]) == some 1
#guard readNat (frame [true,false]) == some 2
#guard readNat (frame [false,true,false]) == some 2
#guard readNat (frame [true,true]) == some 3
#guard readNat (frame [true,false,false]) == some 4
#guard readNat (frame [true,false,true]) == some 5
#guard readNat (C7FixedTrialToRecords.Writer.bits [true,false] ++ [3]) == none

end
end Coconut.G5DeployedSetup

namespace Coconut.G5DeployedSetup.Switch
open F4FixedFeedbackSchedule NativeLayerPlan SelectGroup GroupBudget ScaleBounds
noncomputable section
set_option maxRecDepth 8500
set_option maxHeartbeats 500000

variable {p r s : ℕ}

/-- Only prefixes strictly before the output need the input flag.
The last group can write the next instruction. -/
def Stable (c f : Fin p) (b : ℝ) (gs : List (Groups.Group p r)) (x : Vec p) :=
  ∀ i, i<gs.length → let w := Groups.run (gs.take i) x
    w c=1 ∧ w f=b

theorem pad_stable {c f : Fin p} {b : ℝ} {gs : List (Groups.Group p r)} {x : Vec p}
    (d : ℕ) (hc : x c=1) (hf : x f=b) (h : Stable c f b gs x) :
    Stable c f b (padded d gs) x := by
  intro i hi
  let k := d-gs.length
  have lt : i < k + gs.length := by simpa only [padded,List.length_append,List.length_replicate,k] using hi
  have pad : Groups.run ((padded d gs).take i) x = Groups.run (gs.take (i-k)) x := by
    have eq (a j : ℕ) :
        Groups.run ((List.replicate a (idle p r) ++ gs).take j) x =
          Groups.run (gs.take (j-a)) x := by
      induction a generalizing j with
      | zero => simp
      | succ a ih =>
        cases j with
        | zero => simp
        | succ j =>
          rw [List.replicate_succ,List.cons_append,List.take_succ_cons,Groups.run,idle_eval,
              Nat.succ_sub_succ_eq_sub]
          exact ih j
    exact eq k i
  rw [pad]
  by_cases hi' : i ≤ k
  · rw [Nat.sub_eq_zero_of_le hi']
    exact ⟨hc,hf⟩
  exact h _ (by omega)

variable (c f : Fin p) (l : List (Groups.Group p r)) (u : List (Groups.Group p s))
def depth := max l.length u.length
def bound := max (radius (padded (depth l u) l)) (radius (padded (depth l u) u))
def gate (R : ℚ) (z : Groups.Group p r × Groups.Group p s) :=
  select z.1 z.2 c f (boxBudget z.1 z.2 R)

def fork : List (Groups.Group p (neurons p r s)) :=
  ((padded (depth l u) l).zip (padded (depth l u) u)).map (gate c f (bound l u))

theorem equal_size : (padded (depth l u) l).length = (padded (depth l u) u).length :=
  (padded_length (depth l u) l (le_max_left _ _)).trans (padded_length (depth l u) u (le_max_right _ _)).symm

theorem size : (fork c f l u).length = depth l u := by
  rw [fork,List.length_map,List.length_zip,equal_size,min_self,padded_length (depth l u) u (le_max_right _ _)]

theorem column_prefix {t : ℕ} (R : ℚ) (g : Groups.Group p r × Groups.Group p s → Groups.Group p t)
    (b : ℝ) (eq : ∀ z v, port c f R b v → Groups.eval (gate c f R z) v = Groups.eval (g z) v)
    (zs : List (Groups.Group p r × Groups.Group p s)) (x : Vec p)
    (a : Along (port c f R b) (zs.map g) x) (i : ℕ) :
    Groups.run ((zs.map (gate c f R)).take i) x = Groups.run ((zs.map g).take i) x := by
  induction zs generalizing i x with
  | nil => cases i <;> rfl
  | cons z zs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      obtain ⟨now,tail⟩ := a
      simp only [List.map_cons,List.take_succ_cons,Groups.run,eq z x now]
      exact ih _ tail i

theorem bound_nonneg : 0 ≤ bound l u :=
  le_trans (by norm_num : (0:ℚ) ≤ 1) ((radius_one _).trans (le_max_left _ _))

theorem left_prefix (x : Vec p) (box : Bounded 1 x) (hc : x c=1) (hf : x f=0)
    (st : Stable c f 0 l x) (i : ℕ) :
    Groups.run ((fork c f l u).take i) x = Groups.run ((padded (depth l u) l).take i) x := by
  have e := List.map_fst_zip (equal_size l u).le
  have tr := trace_of_box _ x (fun j => abs_le.mp (box j)) c f 0 (bound l u)
    (le_max_left _ _) (pad_stable (depth l u) hc hf st)
  unfold fork
  rw [← e] at tr
  refine (column_prefix c f _ Prod.fst 0 (fun z v h =>
    select_off_box z.1 z.2 _ _ _ (bound_nonneg l u) v h.2.2 h.1 h.2.1) _ _ tr i).trans ?_
  rw [e]

theorem right_prefix (x : Vec p) (box : Bounded 1 x) (hc : x c=1) (hf : x f=1)
    (st : Stable c f 1 u x) (i : ℕ) :
    Groups.run ((fork c f l u).take i) x = Groups.run ((padded (depth l u) u).take i) x := by
  have e := List.map_snd_zip (equal_size l u).ge
  have tr := trace_of_box _ x (fun j => abs_le.mp (box j)) c f 1 (bound l u)
    (le_max_right _ _) (pad_stable (depth l u) hc hf st)
  unfold fork
  rw [← e] at tr
  refine (column_prefix c f _ Prod.snd 1 (fun z v h =>
    select_on_box z.1 z.2 _ _ _ (bound_nonneg l u) v h.2.2 h.1 h.2.1) _ _ tr i).trans ?_
  rw [e]

theorem left (x : Vec p) (box : Bounded 1 x) (hc : x c=1) (hf : x f=0) (st : Stable c f 0 l x) :
    Groups.run (fork c f l u) x = Groups.run l x := by
  have h := left_prefix c f l u x box hc hf st (depth l u)
  rwa [List.take_of_length_le (size c f l u).le,
    List.take_of_length_le (padded_length (depth l u) l (le_max_left _ _)).le,padded_run] at h

theorem right (x : Vec p) (box : Bounded 1 x) (hc : x c=1) (hf : x f=1) (st : Stable c f 1 u x) :
    Groups.run (fork c f l u) x = Groups.run u x := by
  have h := right_prefix c f l u x box hc hf st (depth l u)
  rwa [List.take_of_length_le (size c f l u).le,
    List.take_of_length_le (padded_length (depth l u) u (le_max_right _ _)).le,padded_run] at h

end
end Coconut.G5DeployedSetup.Switch

namespace Coconut.G5DeployedSetup
noncomputable section
open FiniteCircuit C7FixedTrialToRecords C7SameNetworkBoot C7R9ReadyLayout
open C7R9Tap (base)
open PostC7BudgetSetup.BudgetTape
open C7R9Network (Live)
open Switch
set_option maxRecDepth 8600
set_option maxHeartbeats 500000
set_option quotPrecheck false

def init (d : ℕ) := Initialization.slot (C7SameNetworkBoot.layout d).base 6

theorem before_last {p r : ℕ} (pre post : Groups.Group p r) (gs : List (Groups.Group p r))
    (x : Vec p) (i : Fin p) (h : Groups.eval pre x i=x i)
    (pres : ∀ g∈gs, ∀ w, Groups.eval g w i=w i)
    (j : ℕ) (len : j < (pre :: (gs ++ [post])).length) :
    Groups.run ((pre :: (gs ++ [post])).take j) x i=x i := by
  cases j with
  | zero => rfl
  | succ j =>
    have le : j≤gs.length := by simp at len;omega
    rw [List.take_succ_cons,List.take_append_of_le_length le,Groups.run]
    suffices ∀ w, Groups.run (gs.take j) w i=w i from (this _).trans h
    have all (a : List (Groups.Group p r)) (ha : ∀ g∈a, ∀ w, Groups.eval g w i=w i) (w : Vec p) :
        Groups.run a w i=w i := by
      induction a generalizing w with
      | nil => rfl
      | cons g a ih =>
        rw [Groups.run,ih (fun t ht => ha t (List.mem_cons_of_mem _ ht)),ha g (by simp)]
    exact all _ (fun g hg => pres g (List.mem_of_mem_take hg))

section Old
variable {d : ℕ} (a : SafeRoom d)
local notation "f" => place d a.room

theorem before_marker (x : Vec (base d)) (i : Fin (base d)) (hi : i=init d ∨ i=tag d a 1)
    (hz : x (tag d a 1)=0) (j : ℕ) (hj : j < (callerRows d a).length) :
    Groups.run ((callerRows d a).take j) x i=x i := by
  have lo : i.val=6 ∨ i.val=206+W+1 := by
    rcases hi with e|e
    · exact Or.inl (congrArg Fin.val e)
    · exact Or.inr (congrArg Fin.val e)
  have outside : ¬∃ t, (f).reg t=i := by
    rintro ⟨t,e⟩
    have h : 206+t.val=i.val := congrArg Fin.val e
    omega
  have pre : Groups.eval (decPC d a) x i=x i := by
    change dot ((decPC d a).A i) x + dot ((decPC d a).D i) _ = _
    simp only [decPC,if_neg (by omega : i.val ≠ 26),if_neg (by omega : i.val ≠ 31),
      if_neg (by omega : i.val ≠ 32),if_neg (by omega : i.val ≠ 33),dot_zero,add_zero]
    split
    · rename_i h
      have eq : i=tag d a 1 := by
        rcases hi with hi | hi
        · have bad (k : Fin 3) : i≠tag d a k := by
            intro eq
            have h₁ : i.val=6 := congrArg Fin.val hi
            have h₂ : i.val=206+W+k.val := congrArg Fin.val eq
            omega
          exact False.elim (by simp [bad] at h)
        exact hi
      rw [dot_zero,eq,hz]
    · exact dot_basis _ _
  have commit (w : Vec (base d)) : Groups.eval (commitGroup d a.room) w i=w i := by
    change dot (basis i) w + dot ((commitGroup d a.room).D i) _ = _
    simp only [commitGroup,if_neg (by omega : ¬(i.val = 31 ∨ i.val = 58)),
      if_neg (by omega : i.val ≠ 32),if_neg (by omega : i.val ≠ 60),dot_zero,dot_basis,add_zero]
  have sensorFix (w : Vec (base d)) : Groups.eval (sensor f) w i=w i := by
    apply sensor_off
    intro e
    have eq : i.val=35 := congrArg Fin.val e
    omega
  have startFix (w : Vec (base d)) : Groups.eval (startGroup f) w i=w i := by
    have no : Function.extend (f).reg (fun j => PostC7BudgetSetup.BudgetTape.source f j + basis ((f).hdr 33)
        - basis ((f).hdr 35) - basis ((f).hdr 0)) (fun _ => 0) i = 0 := by
      simp [Function.extend,outside]
    change dot (jumpA f i) w + dot (basis i) (fun j => relu (dot ((startGroup f).C j) w)) = _
    rw [dot_basis]
    simp only [startGroup,jumpA,if_neg (by omega : i.val ≠ 32),if_neg (by omega : i.val ≠ 26),
      if_neg (by omega : ¬(33 ≤ i.val ∧ i.val ≤ 56)),if_neg (by omega : ¬(34 ≤ i.val ∧ i.val ≤ 56)),
      no,dot_basis,dot_zero,relu_of_nonpos (le_refl (0:ℝ)),add_zero]
  apply before_last (decPC d a) (encPC d a) (setupRows d a.room) x i pre _ j hj
  intro g hg w
  simp only [setupRows,suffix,List.mem_cons] at hg
  rcases hg with rfl|rfl|rfl|hg
  · rw [Round2Clock.pad_eval,commit]
  · rw [Round2Clock.pad_eval,sensorFix]
  · rw [Round2Clock.pad_eval,startFix]
  · obtain ⟨z,_,rfl⟩ := List.mem_map.mp hg
    exact (run_lifted (f).reg [z] w).2 i outside

theorem stable_caller (x : Vec (base d)) (hu : x (init d)=1) (hf : x (tag d a 1)=0) :
    Stable (init d) (tag d a 1) 0 (callerRows d a) x := by
  intro j hj
  exact ⟨(before_marker a x _ (Or.inl rfl) hf j hj).trans hu,
    (before_marker a x _ (Or.inr rfl) hf j hj).trans hf⟩
end Old

end
end Coconut.G5DeployedSetup

namespace Coconut.G5DeployedSetup
noncomputable section
open FiniteCircuit C7FixedTrialToRecords C7SameNetworkBoot C7R9ReadyLayout
open C7R9Tap (base)
open PostC7BudgetSetup.BudgetTape
open C7R9Network (Live)
open Switch
open G2TerminalTransport (armedRows pulseRow trimRow pulse_at pulse_off exitCell tag_ne_exit
  trimmed caller_flare flare)
set_option maxRecDepth 8500
set_option maxHeartbeats 500000
set_option quotPrecheck false

section Armed
variable {d h : ℕ} (a : SafeRoom d) (tail : List (Groups.Group (base d) h))

/-- Control is chosen from the *incoming* frame. The release and
budget branch contains the real empty-word pulse and trim groups. -/
def routing := fork (init d) (tag d a 1) (armedRows d a) tail

theorem before_pulse {x : Vec (base d)} (one : x (init d)=1) (off : x (tag d a 1)=0)
    (port : let w := Groups.eval (trimRow d) (Groups.eval (pulseRow d a) x)
            w (init d)=1 ∧ w (tag d a 1)=0) :
    Stable (init d) (tag d a 1) 0 (armedRows d a) x := by
  intro i hi
  match i with
  | 0 => exact ⟨one,off⟩
  | 1 =>
    have ne : init d ≠ exitCell d := by
      intro h
      have bad : (6:ℕ)=205 := congrArg Fin.val h
      omega
    exact ⟨(pulse_off _ _ x _ ne).trans one,(pulse_off _ _ x _ (tag_ne_exit _ _ _)).trans off⟩
  | i+2 =>
    exact stable_caller a _ port.1 port.2 i (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi))

theorem quiet (x : Vec (base d)) (live : Live d x) (res : Reserved x) (off : x (tag d a 0)=0) :
    Groups.eval (trimRow d) (Groups.eval (pulseRow d a) x)=x := by
  have hu : x (fixedSlot d 0)=1 := live.ready.2.symm.trans (res (init d) (Or.inl rfl))
  have hz : x (exitCell d)=0 := res _ (Or.inr rfl)
  have idp : Groups.eval (pulseRow d a) x=x := by
    funext i
    by_cases eq : i=exitCell d
    · rw [eq,pulse_at,off,hu,add_zero,hz,relu_of_nonpos
        (sub_nonpos.mpr ((le_abs_self _).trans (live.box _)))]
    exact pulse_off _ _ _ _ eq
  rw [idp]
  funext i
  have hi := (le_abs_self (x i)).trans (live.box i)
  change dot (basis i) x + dot ((trimRow d).D i) (fun j => relu (dot ((trimRow d).C j) x))=_
  simp only [trimRow,dot_basis]
  split <;> simp [hz,hu,relu_of_nonpos (sub_nonpos.mpr hi)]

theorem inactive (x : Vec (base d)) (live : Live d x) (res : Reserved x)
    (off : x (tag d a 0)=0) (old : x (tag d a 1)=0) :
    Groups.run (routing a tail) x = Groups.run (callerRows d a) x := by
  have one : x (init d)=1 := res _ (Or.inl rfl)
  have eq := quiet a x live res off
  have st := before_pulse a one old (by rw [eq]; exact ⟨one,old⟩)
  rw [routing,Switch.left _ _ _ _ _ live.box one old st,armedRows,Groups.run,Groups.run,eq]

theorem routing_selects : Selects a (routing a tail) := by
  constructor
  · intro v one good
    exact inactive a tail _ (C7R9Handoff.live_entry d v one good) (packet_reserved one)
      (free_packet d a v 0) (free_packet d a v 1)
  · intro x live res off old _
    exact inactive a tail x live res off old

theorem routing_empty (v : Vec 13) (one : v 10=1) (good : Ordinary d (packet d v))
    (box : ScaleBounds.Bounded 1 (outer d a (cleared d v))) :
    Groups.run (routing a tail) (outer d a (cleared d v))=flare d := by
  let x := outer d a (cleared d v)
  have unit : x (init d) = 1 := by
    rw [show x=outer d a (cleared d v) from rfl,outer_low _ _ _ _ (by change (6:ℕ)<205;decide)]
    exact one
  have old : x (tag d a 1)=0 :=
    (outer_tag d a (cleared d v)).2.1.trans (cleared_pc d v 6)
  have st := before_pulse a unit old (by
    unfold x
    rw [trimmed d a v one good]
    refine ⟨rfl,?_⟩
    unfold flare
    apply if_neg
    change ¬(206+W+1=0 ∨ 206+W+1=6 ∨ 206+W+1=205)
    omega)
  rw [routing,Switch.left _ _ _ _ _ box unit old st,armedRows,Groups.run,Groups.run,
      trimmed d a v one good,caller_flare]

theorem routing_next (x : Vec (base d)) (live : Live d x) (res : Reserved x)
    (on : x (tag d a 1)=1) (st : Stable (init d) (tag d a 1) 1 tail x) :
    Groups.run (routing a tail) x=Groups.run tail x :=
  Switch.right _ _ _ _ x live.box (res _ (Or.inl rfl)) on st

end Armed
end
end Coconut.G5DeployedSetup

namespace Coconut.G5DeployedSetup
noncomputable section
open FiniteCircuit C7FixedTrialToRecords C7SameNetworkBoot C7R9ReadyLayout
open C7R9Tap (base)
open PostC7BudgetSetup.BudgetTape
open C7R9Network (Live)
open Switch
set_option maxRecDepth 8600
set_option maxHeartbeats 630000
set_option quotPrecheck false

section Inner
variable {p r s : ℕ} (c f b : Fin p) (l : List (Groups.Group p r)) (u : List (Groups.Group p s))
    (x : Vec p)

theorem under_left (box : ScaleBounds.Bounded 1 x) (hc : x c=1) (hb : x b=1) (hf : x f=0)
    (st : Stable c f 0 l x) (ext : Stable c b 1 l x) :
    Stable c b 1 (fork c f l u) x := by
  intro i hi
  have len : i<(F4FixedFeedbackSchedule.NativeLayerPlan.padded (depth l u) l).length := by
    rw [size] at hi
    rwa [F4FixedFeedbackSchedule.NativeLayerPlan.padded_length _ _ (show l.length ≤ depth l u from le_max_left _ _)]
  rw [left_prefix _ _ _ _ _ box hc hf st]
  exact pad_stable _ hc hb ext i len

theorem under_right (box : ScaleBounds.Bounded 1 x) (hc : x c=1) (hb : x b=1) (hf : x f=1)
    (st : Stable c f 1 u x) (ext : Stable c b 1 u x) :
    Stable c b 1 (fork c f l u) x := by
  intro i hi
  have len : i<(F4FixedFeedbackSchedule.NativeLayerPlan.padded (depth l u) u).length := by
    rw [size] at hi
    rwa [F4FixedFeedbackSchedule.NativeLayerPlan.padded_length _ _ (show u.length ≤ depth l u from le_max_right _ _)]
  rw [right_prefix _ _ _ _ _ box hc hf st]
  exact pad_stable _ hc hb ext i len
end Inner

/-- Narrow work offsets. Slot 205 belongs to the final pulse. -/
def B := 206+W+3
theorem Bmin : 206≤B := by unfold B; omega
def Space (d a : ℕ) := B+2+a ≤ readerWidth d
theorem Space.safe {d a : ℕ} (cap : Space d a) : SafeRoom d :=
  (Nat.le_trans (by change B ≤ B+2+a; omega) cap)

section Addresses
variable {d a : ℕ} (cap : Space d a)
def opened (cap : Space d a) : Fin (base d) := ⟨B,by unfold base; unfold Space at cap; omega⟩
def sent (cap : Space d a) : Fin (base d) := ⟨B+1,by unfold base; unfold Space at cap; omega⟩
def localAt (cap : Space d a) : Fin a ↪ Fin (base d) :=
  ⟨fun i => ⟨B+2+i.val,by unfold base; unfold Space at cap;omega⟩,
    fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩

def digit (d : ℕ) (i : Fin 35) := NoPELayout.digital (C7R9ReadyLayout.layout d) i

/-- One linear group broadcasts the actual positive records to the
fixed local stack bank. The original signed records and cursors remain
read-only. -/
def seedRow (d j : ℕ) : Fin (base d) → ℚ :=
  match j with
  | 0 | 1 => basis (init d)
  | 3 => basis (digit d 4)
  | 4 => basis (digit d 18)
  | 5 => basis (digit d 24)
  | 6 => basis (digit d 14)
  | 7 => basis (digit d 16)
  | _ => 0

def issue (d a : ℕ) : Groups.Group (base d) 1 where
  A i := if i.val=B then basis (init d) else
    if B + 2 ≤ i.val ∧ i.val < B + 2 + a then seedRow d (i.val-(B+2)) else basis i
  C := 0
  D := 0

theorem issue_eval (x : Vec (base d)) (i : Fin (base d)) :
    Groups.eval (issue d a) x i =
      if i.val=B then x (init d) else
        if B + 2 ≤ i.val ∧ i.val < B + 2 + a then dot (seedRow d (i.val-(B+2))) x else x i := by
  change dot ((issue d a).A i) x + dot (0 : Fin 1 → ℚ) _ = _
  simp only [issue,dot_zero,add_zero]
  split
  · exact dot_basis _ _
  split
  · rfl
  · exact dot_basis _ _

theorem issue_image (x : Vec (base d)) (i : Fin a) :
    Groups.eval (issue d a) x (localAt cap i) = dot (seedRow d i.val) x := by
  have atI : (localAt cap i).val=B+2+i.val := rfl
  rw [issue_eval,atI,if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left]

variable {g h : ℕ} (micro : List (Groups.Group (base d) g)) (after : List (Groups.Group (base d) h))
local notation "C" => init d
local notation "T" => tag d cap.safe 1

def localCode := fork C (opened cap) [issue d a] micro
def schedule := routing cap.safe (fork C (sent cap) (localCode cap micro) after)

theorem schedule_selects : Selects cap.safe (schedule cap micro after) := routing_selects _ _

theorem fire (x : Vec (base d)) (live : Live d x) (res : Reserved x)
    (on : x T=1) (lo : x (opened cap)=0) (hi : x (sent cap)=0) :
    Groups.run (schedule cap micro after) x = Groups.eval (issue d a) x := by
  have hc : x C=1 := res _ (Or.inl rfl)
  have single (f : Fin (base d)) (z : ℝ) (hz : x f=z) : Stable C f z [issue d a] x := by
    intro i h
    have e : i=0 := by simpa using h
    subst i
    exact ⟨hc,hz⟩
  have localS (b : Fin (base d)) (v : ℝ) (hb : x b=v) :
      Stable C b v (localCode cap micro) x := by
    intro i h
    unfold localCode at *
    rw [size] at h
    rw [left_prefix _ _ _ _ _ live.box hc lo (single _ _ lo)]
    exact pad_stable _ hc hb (single _ _ hb) i (by
      rwa [F4FixedFeedbackSchedule.NativeLayerPlan.padded_length _ _
        (show [issue d a].length ≤ depth [issue d a] micro from le_max_left _ _)])
  have go := under_left C (sent cap) T (localCode cap micro) after x live.box hc on hi
    (localS _ _ hi) (localS _ _ on)
  rw [schedule,routing_next _ _ _ live res on go,
    Switch.left _ _ _ _ x live.box hc hi (localS _ _ hi),
    localCode,Switch.left _ _ _ _ x live.box hc lo (single _ _ lo)]
  rfl

theorem feed (x : Vec (base d)) (live : Live d x) (res : Reserved x)
    (on : x T=1) (lo : x (opened cap)=1) (hi : x (sent cap)=0)
    (s₁ : Stable C T 1 micro x) (s₂ : Stable C (opened cap) 1 micro x)
    (s₃ : Stable C (sent cap) 0 micro x) :
    Groups.run (schedule cap micro after) x = Groups.run micro x := by
  have hc : x C=1 := res _ (Or.inl rfl)
  have st := under_right C (opened cap) T [issue d a] micro x live.box hc on lo s₂ s₁
  have latch : Stable C (sent cap) 0 (localCode cap micro) x := by
    intro i h
    unfold localCode at *
    rw [size] at h
    rw [right_prefix _ _ _ _ _ live.box hc lo s₂]
    exact pad_stable _ hc hi s₃ i (by
      rwa [F4FixedFeedbackSchedule.NativeLayerPlan.padded_length _ _
        (show micro.length ≤ depth [issue d a] micro from le_max_right _ _)])
  have go := under_left C (sent cap) T (localCode cap micro) after x live.box hc on hi latch st
  rw [schedule,routing_next _ _ _ live res on go,
    Switch.left _ _ _ _ x live.box hc hi latch,localCode,Switch.right _ _ _ _ x live.box hc lo s₂]

theorem hand_over (x : Vec (base d)) (live : Live d x) (res : Reserved x)
    (on : x T=1) (hi : x (sent cap)=1)
    (st : Stable C T 1 after x) (ready : Stable C (sent cap) 1 after x) :
    Groups.run (schedule cap micro after) x = Groups.run after x := by
  have hc : x C=1 := res _ (Or.inl rfl)
  have go := under_right C (sent cap) T (localCode cap micro) after x live.box hc on hi ready st
  rw [schedule,routing_next _ _ _ live res on go,Switch.right _ _ _ _ x live.box hc hi ready]

end Addresses

end
end Coconut.G5DeployedSetup

namespace Coconut.G5DeployedSetup
noncomputable section
open FiniteCircuit C7FixedTrialToRecords C7SameNetworkBoot C7R9ReadyLayout
open C7R9Tap (base)
open PostC7BudgetSetup.BudgetTape
open C7R9Network (Live)
open Switch
set_option maxRecDepth 8600
set_option maxHeartbeats 630000
set_option quotPrecheck false

open F4ReciprocalBitStream (frame valueLE)
open ConstantParserPrefixCost (binary sixPayloads FixedFields)
open C7RecoveredLengthRecords (payload)

section Launch
variable {d a : ℕ} (cap : Space d a)

def Outside (d : ℕ) (x y : Vec (base d)) :=
  ∀ i : Fin (base d), i.val < B ∨ readerWidth d ≤ i.val → y i = x i

theorem outside_safe {x y : Vec (base d)} (eq : Outside d x y) (live : Live d x)
    (clk : G2DeployedParameters.LowIdle d x) (res : Reserved x) (box : ScaleBounds.Bounded 1 y) :
    Live d y ∧ G2DeployedParameters.LowIdle d y ∧ Reserved y := by
  have h := Bmin
  have low (i : Fin (base d)) (hi : i.val≤205) := eq i (Or.inl (by omega))
  have lowPC (i : Fin 9) : y (control d i)=x (control d i) :=
    low _ (by change 25+i.val ≤ 205; omega)
  refine ⟨⟨⟨?_,?_⟩,?_,?_,box,?_⟩,?_,?_⟩
  · intro i hi
    exact (low i (by omega)).trans (live.ready.1 i hi)
  · rw [low _ (by change (6:ℕ)≤205;decide),low _ (by change (0:ℕ)≤205;decide)]
    exact live.ready.2
  · exact (low _ (by change (9:ℕ)≤205;decide)).trans live.idle
  · rw [←live.pc]
    simp only [C7R9Tap.enabled,dot_add,dot_basis,lowPC]
  · intro j
    exact (eq _ (Or.inr (Nat.le_add_right _ j.val))).trans (live.clear j)
  · intro i lo hi
    exact (low _ (by change i.val ≤ 205;omega)).trans (clk i lo hi)
  · intro i hi
    exact (low i (by omega)).trans (res i hi)

include cap in
theorem issue_outside (x : Vec (base d)) :
    Outside d x (Groups.eval (issue d a) x) := by
  intro i hi
  have room : B+2+a≤readerWidth d := cap
  rw [issue_eval,if_neg (by omega),if_neg (by omega)]

theorem issue_bounded (a : ℕ) {x : Vec (base d)} (live : Live d x) :
    ScaleBounds.Bounded 1 (Groups.eval (issue d a) x) := by
  intro i
  rw [issue_eval]
  split
  · exact live.box _
  split
  · unfold seedRow
    split <;> simp only [dot_basis,dot_zero,abs_zero] <;> first | exact live.box _ | norm_num
  exact live.box _

theorem initial_empty {v : Vec 13} {x : Vec (base d)} {y : List Bool}
    (a : SafeRoom d) (done : AtSetup a v x y) (i : Fin (base d)) (hi : B ≤ i.val) :
    x i = 0 := by
  obtain ⟨w,hw,rfl⟩ := done
  have lo : 206+W+3 ≤ i.val := hi
  have far (k : Fin 3) : i ≠ tag d a k := by
    intro e
    have eq : i.val=206+W+k.val := congrArg Fin.val e
    omega
  have outside : ¬∃ t, (place d a.room).reg t=i := by
    rintro ⟨t,e⟩
    have h : 206+t.val=i.val := congrArg Fin.val e
    omega
  rw [outer_eval,if_neg (far 0),if_neg (far 1),if_neg (far 2),if_neg (by omega),if_neg (by omega),
    put,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
    hw.2 _ outside,posted,if_neg (by omega),if_neg (by omega)]
  exact above_clear d v _ (by omega)

def seed (a : ℕ) (p σ : ℕ) (nword word Nword : List Bool) : Vec a := fun j =>
  match j.val with
  | 0 | 1 => 1
  | 3 => Stack.encode (frame (binary p))
  | 4 => Stack.encode (frame nword)
  | 5 => Stack.encode (frame word)
  | 6 => Stack.encode (frame (binary σ))
  | 7 => Stack.encode (frame Nword)
  | _ => 0

theorem sign_record (w : List Bool) :
    EncodedConstantParser.symbolStack (ConstantParserPrefixCost.signedRecord w) = Stack.encode (frame w) := by
  simp only [EncodedConstantParser.symbolStack,ConstantParserPrefixCost.signedRecord,
    List.map_cons,List.map_append,List.map_map,List.map_nil]
  rfl

theorem actual_seed {n σ : ℕ} {fields : FixedFields} {b c : Bool} {v z w : List Bool} {x : Vec (base d)}
    (done : AtSetup cap.safe (C7R9Tap.data n (sixPayloads fields σ) rfl b v (c::z)) x w)
    (res : Reserved x) :
    Groups.eval (issue d a) x ∘ localAt cap = seed a fields.width σ (c::z) w (b::v) := by
  have view := (setup_view cap.safe _ done rfl (C7R9Tap.entry _ _ _ _ _ _ _)).2.2.2.2.2
  have u : x (init d)=1 := res _ (Or.inl rfl)
  have p0 : x (digit d 4)=Stack.encode (frame (binary fields.width)) :=
    (view 4).1.trans (sign_record _)
  have n0 : x (digit d 18)=Stack.encode (frame (c::z)) := (view 18).1
  have V0 : x (digit d 24)=Stack.encode (frame w) := (view 24).1
  have s0 : x (digit d 14)=Stack.encode (frame (binary σ)) :=
    (view 14).1.trans (sign_record _)
  have N0 : x (digit d 16)=Stack.encode (frame (b::v)) := (view 16).1
  funext i
  rw [Function.comp_apply,issue_image]
  unfold seedRow seed
  generalize i.val = j
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _+8 => simp [u,p0,n0,V0,s0,N0]

end Launch

end
end Coconut.G5DeployedSetup

namespace Coconut.G5DeployedSetup
noncomputable section
open FiniteCircuit C7FixedTrialToRecords C7SameNetworkBoot C7R9ReadyLayout
open C7R9Tap (base)
open PostC7BudgetSetup.BudgetTape
open C7R9Network (Live)
open Switch
set_option maxRecDepth 8600
set_option maxHeartbeats 630000
set_option quotPrecheck false

open C7DeployedLayout G2DeployedParameters
open G2TerminalTransport (Waiting BeforeExit waiting_path waiting_output waiting_caller before_caller
  Primed exitCell exitSlot marker flare proposed prefixRows commit feedbackZ)
open F4ReciprocalBitStream (frame valueLE)
open ConstantParserPrefixCost (binary sixPayloads FixedFields)
open C7RecoveredLengthRecords (payload)
open LoaderPrefixBudget (positionBudget)

def RunOK (d : ℕ) (X : ℕ → Vec (base d)) (j : ℕ) :=
  (∀ i, i ≤ j → Live d (X i) ∧ LowIdle d (X i) ∧ Reserved (X i)) ∧
  ∀ i, i < j → Waiting d (X i) (X (i+1))

/-- A protected program is used at each step, including the transition into
the local arithmetic bank. -/
theorem extend_ok {d : ℕ} {X : ℕ → Vec (base d)} {j : ℕ}
    (h : RunOK d X j) {g : ℕ} (parts : List (Groups.Group (base d) g))
    (eq : X (j+1)=Groups.run parts (X j)) (outside : ∀ x, Outside d x (Groups.run parts x))
    (box : ScaleBounds.Bounded 1 (X (j+1))) : RunOK d X (j+1) := by
  have prev := h.1 _ le_rfl
  have e : Outside d (X j) (X (j+1)) := eq.symm ▸ outside (X j)
  constructor
  · intro i hi
    by_cases hj : i ≤ j
    · exact h.1 i hj
    rw [show i=j+1 by omega]
    exact outside_safe e prev.1 prev.2.1 prev.2.2 box
  intro i hi
  by_cases hj : i < j
  · exact h.2 _ hj
  rw [show i=j by omega]
  have minB := Bmin
  refine ⟨g,parts,?_,?_,eq⟩
  · intro x idx loc
    unfold G2TerminalTransport.Protected at loc
    exact outside x _ (Or.inl (by omega))
  · intro x
    exact outside x _ (Or.inl (by change 205<B; omega))

section Actual

variable {p q h n s : ℕ} {L : NoPELayout.Layout p}
    {D : C7R6SearchBank.Ports q} {work : List (Groups.Group q h)} {m : ℕ}
local notation "d" => (C7R4CommonRead.w m q+4)
variable {code : List (Groups.Group (base (C7R4CommonRead.w m q+4)) s)}  {fit : Fits (C7R4CommonRead.w m q+4) L}
    {eps K : ℚ} {hp : 0 < eps} (fields : ConstantParserPrefixCost.FixedFields) (σ : ℕ)
    {old : Phys (C7R9Network.width (C7R4CommonRead.w m q+4))} {start : Phys p} {raw : Fin n → Bool}
    {C t : ℕ} {b c : Bool} {v z : List Bool}
local notation "fs" => sixPayloads fields σ
local notation "net" => C7R9Handoff.program (s:=s) D work m code
local notation "gs" => G2DeployedParameters.rows fit net
local notation "go" => C7DeployedLayout.run L gs eps K hp fs start raw
local notation "ref" => C7R9Network.run net eps K hp fs old raw
local notation "ex" => G2DeployedParameters.Execution (p:=p) (q:=q) (h:=h) (s:=s) (n:=n) (L:=L) D work m code fit eps K hp fs old start raw rfl C t b c v z
local notation "vals" => C7R9Tap.data n fs rfl b v (c::z)
local notation "X" => Coupled.logical code (packet d vals)
local notation "same" => (fun j x => SameFrame (move fit) (C7R9Network.stored d x 0)
  (ref j).hidden (go j).hidden)

variable {a g r : ℕ} (cap : Space (C7R4CommonRead.w m q+4) a)
    (micro : List (Groups.Group (base (C7R4CommonRead.w m q+4)) g))
    (after : List (Groups.Group (base (C7R4CommonRead.w m q+4)) r))
local notation "defn" => (∀ x, Groups.run code x=Groups.run (schedule cap micro after) x)
local notation "cert" => BeforeExit fit net eps K hp fs start raw

theorem realizes (h : defn) : Selects cap.safe code := by
  have sel := schedule_selects cap micro after
  exact ⟨fun v one good => (h _).trans (sel.1 v one good),
    fun x l e x0 x1 x2 => (h _).trans (sel.2 x l e x0 x1 x2)⟩

/-- The extra setup pass after put opens the bank and writes five
complete framed records. k counts the same first-done walk as before. -/
theorem dispatch_setup (h : defn) (hK : 0<K) (e : ex) (hn : 0<n) :
    C7DeployedLayout.History L gs eps K hp fs start raw ∧
    ∃ k y, k+1 ≤ 6000*(σ+G5SharpLoadTime.logN n+2)^2 ∧
      valueLE (true::y).reverse = positionBudget (n+2) σ ∧
      valueLE (c::z).reverse=n ∧ AtSetup cap.safe vals (X (k+2)) (true::y) ∧
      RunOK d X (k+3) ∧ cert (t+2+(k+3)) ∧
      same (t+2+(k+3)) (X (k+3)) ∧
      Outside d (X (k+2)) (X (k+3)) ∧
      X (k+3) (tag d cap.safe 1)=1 ∧ X (k+3) (opened cap)=1 ∧ X (k+3) (sent cap)=0 ∧
      (X (k+3)) ∘ localAt cap = seed a fields.width σ (c::z) (true::y) (payload (n+2)) := by
  have sel := realizes cap micro after h
  obtain ⟨hist,k,y,limit,value,path,putState,hw,hz,steps,_⟩ :=
    selected_setup fields σ sel hK e hn
  have prior : RunOK d X (k+2) :=
    ⟨fun i hi => ⟨(path i hi).1,(path i hi).2.1,(path i hi).2.2.1⟩,
     fun i hi => waiting_caller cap.safe (steps i hi)⟩
  obtain ⟨live,_,res⟩ := prior.1 (k+2) le_rfl
  have fresh := initial_empty cap.safe putState
  have first : X (k+2) (opened cap)=0 := fresh _ le_rfl
  have later : X (k+2) (sent cap)=0 := fresh _ (Nat.le_add_right _ 1)
  have flag := (setup_view cap.safe _ putState rfl
    (C7R9Tap.entry _ _ _ _ _ _ _)).2.2.2.1
  have update : X (k+3) = Groups.eval (issue d a) (X (k+2)) :=
    (h _).trans (fire cap micro after _ live res flag first later)
  have legal : RunOK d X (k+3) :=
    extend_ok prior [issue d a] update (issue_outside cap)
      (by rw [update]; exact issue_bounded _ live)
  have before := (before_caller hK e _ (fun j hj => (legal.1 j hj).1) legal.2).1
  have sameAt := e.follow_idle hK (k+3) (fun i hi => (legal.1 i hi.le).1)
    (fun i hi => (legal.1 i hi.le).2.1)
  have saved : Outside d (X (k+2)) (X (k+3)) := by rw [update]; exact issue_outside cap _
  refine ⟨hist,k,y,limit,value,hz,putState,legal,before,sameAt,saved,?_,?_,?_,?_⟩
  · exact (saved _ (Or.inl (by change 206+W+1 < 206+W+3;omega))).trans flag
  · rw [update,issue_eval,if_pos (show (opened cap).val=B from rfl)]
    exact res _ (Or.inl rfl)
  · rw [update,issue_eval,show (sent cap).val=B+1 from rfl,if_neg (by omega),if_neg (by omega)]
    exact later
  · rw [update,actual_seed cap putState res,hw]

local notation "J" => (commit fit net).A
local notation "loop" => feedbackZ L (prefixRows fit net) (commit fit net) eps K hp fs start raw

/-- The proposal in the empty branch uses this table's own last
matrix and incoming state. No setup, including the launch, is run. -/
theorem dispatch_empty (h : defn) (hK : 0<K) (e : ex) (hn : n=0) :
    cert (t+3) ∧ same (t+3) (outer d cap.safe (cleared d vals)) ∧
    (∃ v, loop (t+3)=pair v) ∧ ∃ α : ℝ, 0<α ∧
      proposed J (loop (t+3))=α • marker L ∧
      proposed J (loop (t+3)) (exitSlot L)=α := by
  have sel := realizes cap micro after h
  have orig := C7R9Tap.entry d n fs rfl b v (c::z)
  have emp : sense ((vals) 0)=1 := (sense_eq n).trans (if_pos hn)
  have act := sel.1 vals rfl orig
  have eq1 : X 1=outer d cap.safe (cleared d vals) := by
    change Groups.run code (packet d vals)=_
    rw [act,caller_first _ _ _ rfl,setup_first _ _ _ rfl,start_empty _ _ _ rfl emp orig.bounded]
  have live (i : ℕ) (hi : i≤1) : Live d (X i) := by
    interval_cases i
    · exact C7R9Handoff.live_entry d vals rfl orig
    rw [eq1]
    exact G2TerminalTransport.ready_exit d cap.safe vals rfl orig
  have steps (i : ℕ) (hi : i<1) : Waiting d (X i) (X (i+1)) := by
    have : i=0 := by omega
    subst i
    exact waiting_caller cap.safe act
  have eq2 : Groups.run code (X 1)=flare d := by
    rw [eq1,h,schedule]
    exact routing_empty _ _ vals rfl orig (G2TerminalTransport.ready_exit _ _ _ rfl orig).box
  obtain ⟨pre,paired,α,positive,out,level⟩ := waiting_output hK e 1 live steps
  have sameEnd := (selected_empty fields σ sel e hn).2.2.1
  refine ⟨pre,sameEnd,paired,α,positive,?_,?_⟩
  · rw [eq2,G2TerminalTransport.flare_image] at out
    exact out
  · rw [eq2,show flare d (exitCell d)=1 from rfl,mul_one] at level
    exact level

end Actual

end
end Coconut.G5DeployedSetup

namespace Coconut.G5DeployedSetup
noncomputable section
open FiniteCircuit C7FixedTrialToRecords C7SameNetworkBoot C7R9ReadyLayout
open C7R9Tap (base)
open PostC7BudgetSetup.BudgetTape
open C7R9Network (Live)
open Switch
set_option maxRecDepth 8600
set_option maxHeartbeats 630000
set_option quotPrecheck false

open G2DeployedParameters (LowIdle)
open ScaleBounds (Bounded)
open G2TerminalTransport (Waiting)
section Local
variable {d a g : ℕ} (cap : Space d a) (done : Fin a) (core : List (Groups.Group a g))

/-- Copy the local done bit to B+1 in the *same* pass, after the
local instruction. This is the only phase allowed to raise B+1. -/
def notifyRow : Groups.Group (base d) (base d+g) where
  A i := if i=sent cap then basis (localAt cap done) else basis i
  C := 0
  D := 0

def arithmetic := liftedRows (localAt cap) core ++ [notifyRow (g:=g) cap done]

theorem notify_eval (x : Vec (base d)) (i : Fin (base d)) :
    Groups.eval (notifyRow (g:=g) cap done) x i =
      if i=sent cap then x (localAt cap done) else x i := by
  change dot ((notifyRow (g:=g) cap done).A i) x + dot (0 : Fin (base d+g) → ℚ) _=_
  simp only [notifyRow,dot_zero,add_zero]
  split <;> exact dot_basis _ _

theorem arithmetic_read (x : Vec (base d)) :
    let y := Groups.run (arithmetic cap done core) x
    y ∘ localAt cap = Groups.run core (x ∘ localAt cap) ∧
    y (sent cap) = Groups.run core (x ∘ localAt cap) done ∧
    ∀ i, i≠sent cap → (¬∃ j, localAt cap j=i) → y i=x i := by
  intro y
  have step := run_lifted (localAt cap) core x
  have obs (i : Fin (base d)) : y i =
      if i=sent cap then Groups.run core (x ∘ localAt cap) done
      else Groups.run (liftedRows (localAt cap) core) x i := by
    unfold y
    rw [arithmetic,Groups.run_append,Groups.run,Groups.run,notify_eval]
    rw [←step.1]
    rfl
  refine ⟨?_,(obs _).trans (if_pos rfl),?_⟩
  · funext i
    have ne : localAt cap i≠sent cap := by
      intro e
      have h : B+2+i.val=B+1 := congrArg Fin.val e
      omega
    rw [Function.comp_apply,obs,if_neg ne]
    exact congrFun step.1 i
  intro i ne out
  rw [obs,if_neg ne]
  exact step.2 i out

theorem arithmetic_frame (x : Vec (base d)) (i : Fin (base d)) (hi : i.val ≤ B ∨ B+2+a ≤ i.val) :
    Groups.run (arithmetic cap done core) x i = x i := by
  apply (arithmetic_read cap done core x).2.2
  · intro eq
    have h : i.val=B+1 := congrArg Fin.val eq
    omega
  rintro ⟨j,e⟩
  have h : B+2+j.val=i.val := congrArg Fin.val e
  omega

theorem arithmetic_outside (x : Vec (base d)) :
    Outside d x (Groups.run (arithmetic cap done core) x) := by
  intro i hi
  have room : B+2+a ≤ readerWidth d := cap
  exact arithmetic_frame cap done core x i (by omega)

theorem arithmetic_box (x : Vec (base d)) (box : Bounded 1 x)
    (fin : Bounded 1 (Groups.run core (x ∘ localAt cap))) :
    Bounded 1 (Groups.run (arithmetic cap done core) x) := by
  intro i
  obtain ⟨inside,notice,outside⟩ := arithmetic_read cap done core x
  by_cases eq : i=sent cap
  · rw [eq,notice]; exact fin _
  by_cases hit : ∃ j, localAt cap j=i
  · obtain ⟨j,rfl⟩ := hit
    exact (congrArg (fun t => |t|) (congrFun inside j)).le.trans (fin j)
  rw [outside _ eq hit]
  exact box i

theorem arithmetic_stable (x : Vec (base d)) (one : x (init d)=1)
    (i : Fin (base d)) (hi : i.val≤B+1) :
    Stable (init d) i (x i) (arithmetic cap done core) x := by
  intro j hj
  have len : j ≤ (liftedRows (localAt cap) core).length := by
    rw [arithmetic,List.length_append,List.length_cons,List.length_nil] at hj
    omega
  rw [arithmetic,List.take_append_of_le_length len,liftedRows,←List.map_take,←liftedRows]
  have keep (t : Fin (base d)) (ht : t.val≤B+1) :=
    (run_lifted (localAt cap) (core.take j) x).2 t (by
      rintro ⟨l,e⟩
      have h : B+2+l.val=t.val := congrArg Fin.val e
      omega)
  exact ⟨(keep _ (by have := Bmin;change (6:ℕ)≤B+1;omega)).trans one,keep _ hi⟩

variable {r : ℕ} (after : List (Groups.Group (base d) r))
def fullTable := schedule cap (arithmetic cap done core) after

theorem active_step (x : Vec (base d)) (live : Live d x) (res : Reserved x)
    (on : x (tag d cap.safe 1)=1) (lo : x (opened cap)=1) (hi : x (sent cap)=0) :
    Groups.run (fullTable cap done core after) x = Groups.run (arithmetic cap done core) x := by
  have st := arithmetic_stable cap done core x (res (init d) (Or.inl rfl))
  apply feed _ _ _ x live res on lo hi
  · have h := st (tag d cap.safe 1) (by change 206+W+1 ≤ 206+W+3+1;omega)
    rwa [on] at h
  · have h := st (opened cap) (Nat.le_add_right B 1)
    rwa [lo] at h
  · have h := st (sent cap) le_rfl
    rwa [hi] at h

end Local

end
end Coconut.G5DeployedSetup

namespace Coconut.G5DeployedSetup
noncomputable section
open FiniteCircuit C7FixedTrialToRecords C7SameNetworkBoot C7R9ReadyLayout
open C7R9Tap (base)
open PostC7BudgetSetup.BudgetTape
open C7R9Network (Live)
open Switch
set_option maxRecDepth 8600
set_option maxHeartbeats 630000
set_option quotPrecheck false

open ScaleBounds (Bounded)

section Internal
variable {d a g r : ℕ} (cap : Space d a) (done : Fin a) (core : List (Groups.Group a g))
  (after : List (Groups.Group (base d) r))

/-- Iterate the actual deployed arithmetic row until the first stop.
The theorem uses only a local trajectory. It does not require any
intermediate state of the global program as input. -/
theorem ride (X : ℕ → Vec (base d))
    (next : ∀ i, X (i+1)=Groups.run (fullTable cap done core after) (X i))
    (j T : ℕ) (entry : Vec a)
    (already : RunOK d X j) (tag6 : X j (tag d cap.safe 1)=1)
    (op : X j (opened cap)=1) (previous : X j (sent cap)=0)
    (initial : X j ∘ localAt cap=entry)
    (early : ∀ i < T, Coupled.logical core entry i done=0)
    (runBox : ∀ i ≤ T, Bounded 1 (Coupled.logical core entry i)) :
    ∀ i ≤ T, RunOK d X (j+i) ∧ X (j+i) ∘ localAt cap = Coupled.logical core entry i ∧
      (∀ l : Fin (base d), l.val ≤ B ∨ B+2+a ≤ l.val → X (j+i) l=X j l) ∧
      (0 < i → X (j+i) (sent cap)=Coupled.logical core entry i done) := by
  intro i hi
  induction i with
  | zero => exact ⟨already,initial,fun _ _ => rfl,fun h => False.elim (Nat.lt_irrefl _ h)⟩
  | succ i ih =>
    obtain ⟨before,here,saved,bit⟩ := ih (by omega)
    obtain ⟨live,_,res⟩ := before.1 _ le_rfl
    have low : X (j+i) (sent cap)=0 := by
      by_cases h : i=0
      · subst i; exact previous
      exact (bit (by omega)).trans (early i (by omega))
    have act := active_step cap done core after (X (j+i)) live res
      ((saved _ (Or.inl (by change 206+W+1 ≤ 206+W+3;omega))).trans tag6)
      ((saved _ (Or.inl le_rfl)).trans op) low
    have step := (next (j+i)).trans act
    have ok : Bounded 1 (X (j+i+1)) := by
      rw [step]
      apply arithmetic_box _ _ _ _ live.box
      rw [here]
      exact runBox _ hi
    have good := extend_ok before _ step (arithmetic_outside cap done core) ok
    obtain ⟨view,notice,_⟩ := arithmetic_read cap done core (X (j+i))
    rw [here] at view notice
    rw [Nat.add_succ]
    refine ⟨good,?_,?_,?_⟩
    · rw [step]; exact view
    · intro l hl
      rw [step,arithmetic_frame _ _ _ _ _ hl]
      exact saved l hl
    · intro _
      rw [step]; exact notice

end Internal

end
end Coconut.G5DeployedSetup

namespace Coconut.G5DeployedSetup
noncomputable section
open FiniteCircuit C7FixedTrialToRecords C7SameNetworkBoot C7R9ReadyLayout
open C7R9Tap (base)
open PostC7BudgetSetup.BudgetTape
open C7R9Network (Live)
open Switch
set_option maxRecDepth 8600
set_option maxHeartbeats 630000
set_option quotPrecheck false

open C7DeployedLayout G2DeployedParameters
open G2TerminalTransport (Waiting BeforeExit waiting_path waiting_output waiting_caller before_caller
  Primed exitCell exitSlot marker flare proposed prefixRows commit feedbackZ)
open F4ReciprocalBitStream (frame valueLE)
open ConstantParserPrefixCost (binary sixPayloads FixedFields)
open C7RecoveredLengthRecords (payload)
open LoaderPrefixBudget (positionBudget)

section Entry

variable {p q h n s : ℕ} {L : NoPELayout.Layout p}
    {D : C7R6SearchBank.Ports q} {work : List (Groups.Group q h)} {m : ℕ}
local notation "d" => (C7R4CommonRead.w m q+4)
variable {code : List (Groups.Group (base (C7R4CommonRead.w m q+4)) s)}  {fit : Fits (C7R4CommonRead.w m q+4) L}
    {eps K : ℚ} {hp : 0 < eps} (fields : ConstantParserPrefixCost.FixedFields) (σ : ℕ)
    {old : Phys (C7R9Network.width (C7R4CommonRead.w m q+4))} {start : Phys p} {raw : Fin n → Bool}
    {C t : ℕ} {b c : Bool} {v z : List Bool}
local notation "fs" => sixPayloads fields σ
local notation "net" => C7R9Handoff.program (s:=s) D work m code
local notation "gs" => G2DeployedParameters.rows fit net
local notation "go" => C7DeployedLayout.run L gs eps K hp fs start raw
local notation "ref" => C7R9Network.run net eps K hp fs old raw
local notation "ex" => G2DeployedParameters.Execution (p:=p) (q:=q) (h:=h) (s:=s) (n:=n) (L:=L) D work m code fit eps K hp fs old start raw rfl C t b c v z
local notation "vals" => C7R9Tap.data n fs rfl b v (c::z)
local notation "X" => Coupled.logical code (packet d vals)
local notation "same" => (fun j x => SameFrame (move fit) (C7R9Network.stored d x 0)
  (ref j).hidden (go j).hidden)

variable {a g r : ℕ} (cap : Space (C7R4CommonRead.w m q+4) a)
    (stop : Fin a) (core : List (Groups.Group a g))
    (after : List (Groups.Group (base (C7R4CommonRead.w m q+4)) r))

local notation "tape" => arithmetic cap stop core
local notation "spec" => (∀ x, Groups.run code x=Groups.run (fullTable cap stop core after) x)
local notation "cert" => BeforeExit fit net eps K hp fs start raw
local notation "gate" => tag d cap.safe 1

/-- Consumer-facing endpoint. The local execution is computed on
the five recovered records. Input spelling, clock and caches refer
to the full table, including the chosen downstream continuation. -/
theorem through_local (eq : spec) (hK : 0<K) (e : ex) (hn : 0<n) :
    C7DeployedLayout.History L gs eps K hp fs start raw ∧
    ∃ k y, k+1 ≤ 6000*(σ+G5SharpLoadTime.logN n+2)^2 ∧
      valueLE (true::y).reverse = positionBudget (n+2) σ ∧ valueLE (c::z).reverse=n ∧
      AtSetup cap.safe vals (X (k+2)) (true::y) ∧
      let u := Coupled.logical core (seed a fields.width σ (c::z) (true::y) (payload (n+2)))
      ∀ T : ℕ, 0<T → (∀ i < T, u i stop=0) → u T stop=1 → (∀ i ≤ T, ScaleBounds.Bounded 1 (u i)) →
        let j := k+3+T
        let w := X j
        RunOK d X j ∧ cert (t+2+j) ∧ Primed L (go (t+2+j)).hidden ∧
        (∀ i, i ≤ j → same (t+2+i) (X i)) ∧
        w gate=1 ∧ w (opened cap)=1 ∧ w (sent cap)=1 ∧
        (∀ i : Fin (base d), i.val < B ∨ B+2+a ≤ i.val → w i = X (k+2) i) ∧
        (∀ i, i ≤ T → X (k+3+i) ∘ localAt cap = u i) ∧
        0 < (go (t+2+j)).hidden (.inl (Initialization.slot L.base 0)) ∧
        (∀ l, reads L (go (t+2+j)).hidden (callerAt fit l) (w l)) ∧
        (∀ l, reads L (go (t+2+j)).hidden (callerAt fit (localAt cap l)) (u T l)) ∧
        (Stable (init d) gate 1 after w → Stable (init d) (sent cap) 1 after w →
          X (j+1) = Groups.run after w) := by
  obtain ⟨hist,k,y,limit,V,N,putState,ok,_,_,outside,six,posted,unsent,initial⟩ :=
    dispatch_setup fields σ cap tape after eq hK e hn
  refine ⟨hist,k,y,limit,V,N,putState,?_⟩
  intro u T pos zero yes box j w
  have trace := ride cap stop core after X (fun i => eq (X i)) (k+3) T _ ok six posted unsent
    initial zero box
  obtain ⟨all,last,keep,notify⟩ := trace T le_rfl
  obtain ⟨entered,prepared⟩ := before_caller hK e _ (fun i hi => (all.1 i hi).1) all.2
  have views (i : ℕ) (hi : i ≤ j) := e.follow_idle hK i
    (fun l hl => (all.1 l (hl.le.trans hi)).1) (fun l hl => (all.1 l (hl.le.trans hi)).2.1)
  have active : w gate=1 := (keep _ (Or.inl (by change 206+W+1 ≤ 206+W+3;omega))).trans six
  have sentNow : w (sent cap)=1 := (notify pos).trans yes
  obtain ⟨live,_,res⟩ := all.1 _ le_rfl
  have unit : w (Initialization.slot (C7SameNetworkBoot.layout d).base 0)=1 :=
    live.ready.2.symm.trans (res (init d) (Or.inl rfl))
  obtain ⟨positive,port⟩ := caller_read fit _ 0 (views j le_rfl) unit
  refine ⟨all,entered,prepared,views,active,(keep _ (Or.inl le_rfl)).trans posted,sentNow,
    ?_,fun i hi => (trace i hi).2.1,positive,port,?_,?_⟩
  · intro i hi
    change X (k+3+T) i = _
    rw [keep i (by omega)]
    rcases hi with lo|high
    · exact outside i (Or.inl lo)
    have step : X (k+3)=Groups.eval (issue d a) (X (k+2)) := by
      have first := (ok.1 (k+2) (by omega))
      have fresh := initial_empty cap.safe putState
      have on := (setup_view cap.safe _ putState rfl (C7R9Tap.entry _ _ _ _ _ _ _)).2.2.2.1
      exact (eq _).trans (fire cap tape after _ first.1 first.2.2 on (fresh _ le_rfl)
        (fresh _ (Nat.le_add_right _ 1)))
    rw [step,issue_eval,if_neg (by omega),if_neg (by omega)]
  · intro i
    have h : w (localAt cap i)=u T i := congrFun last i
    exact h ▸ port (localAt cap i)
  · intro st ack
    exact (eq _).trans (hand_over cap tape after w live res active sentNow st ack)

end Entry

end
end Coconut.G5DeployedSetup

namespace Coconut.G5DeployedSetup
open G5SharpLoadTime PostC7BudgetSetup PostC7BudgetSetup.BudgetTape
open ReferenceLoaderCost (Timing referenceSchedule)
set_option maxHeartbeats 450000

/-- One copy pass, one launch pass and T actual local transitions.
The last local transition already selects the downstream program.
The optional remaining setup starts at the following feedback. -/
def elapsed (P : Program) {n : ℕ} (c : Timing n) (t k T rest : ℕ) :=
  afterStart P c t k (1+T+rest)

theorem setup_elapsed (P : Program) {n : ℕ} (c : Timing n) (t k T rest : ℕ)
    (hn : 0<n) (limit : k+1 ≤ 6000*(P.sigma+logN n+2)^2) :
    let u := elapsed P c t k T rest
    u.parseConstants + u.recoverLength + u.writeBudget + (2+T) = t+2+(k+3+T) ∧
    u.writeBudget ≤ 6001*(P.sigma+logN n+2)^2 ∧ u.setup=2+T+rest := by
  intro u
  have h := first_pass P (t:=t) hn limit c (1+T+rest)
  change u.parseConstants + u.recoverLength + u.writeBudget + 1=t+2+(k+2) ∧
    u.writeBudget ≤ 6001*(P.sigma+logN n+2)^2 ∧ u.setup=1+(1+T+rest) at h
  omega

/-- This accounting is for G.5, with the exponent fixed. The bound
on the local program is a separate input. It cannot certify the
pre-search constant in G.4. -/
theorem setup_rate (P : Program) (n T rest A R : ℕ)
    (rate : A+R+2 ≤ P.rate) (ht : T ≤ A*(n+2)^6*logN n)
    (hr : rest ≤ R*(n+2)^6*logN n) :
    2+T+rest ≤ extra P n := by
  have hlog : 0 < logN n := Nat.clog_pos (by decide : 1<2) (by omega : 2 ≤ n+2)
  have base : 1 ≤ (n+2)^6*logN n := by exact Nat.succ_le_of_lt (by positivity)
  calc
    _ ≤ 2*((n+2)^6*logN n) + A*(n+2)^6*logN n + R*(n+2)^6*logN n := by omega
    _ = (A+R+2)*(n+2)^6*logN n := by ring
    _ ≤ P.rate*(n+2)^6*logN n :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ rate)
    _ = extra P n := by unfold extra scan;ring

theorem sharp_after_local (P : Program) {n : ℕ} (s : ℕ) (nodes : Fin n → ℤ)
    (num bits : Fin n → ℕ) (c : Timing n) (t k T rest A R : ℕ)
    (hn : 0<n) (publication : Charge P n t)
    (bound : k+1 ≤ 6000*(P.sigma+logN n+2)^2)
    (rate : 6001 ≤ P.rate) (setupRate : A+R+2 ≤ P.rate)
    (localTime : T ≤ A*(n+2)^6*logN n) (remaining : rest ≤ R*(n+2)^6*logN n) :
    let u := elapsed P c t k T rest
    (∀ r, RoundClocks P P.fields.width s nodes num bits r (u.moments r)) →
    u.rescaleControl + u.offsetControl + u.releaseDecoder + u.cleanup ≤ extra P n →
    (∀ i, u.decodeControl i ≤ (n+2)*scan P n) →
    (referenceSchedule P.fields.width s nodes u).handoffPosition - (n+2) ≤
      P.D P.fields.width * (n+2)^7 * logN n^2 := by
  intro u stages finish decode
  have eq := (setup_elapsed P c t k T rest hn bound).2.2
  have cost : u.setup ≤ extra P n := eq.le.trans (setup_rate P n T rest A R setupRate localTime remaining)
  exact sharp_after_start P s nodes num bits c t k (1+T+rest) rate publication
    (fun _ => bound) (fun _ => cost) stages (fun _ => finish) decode

end Coconut.G5DeployedSetup

namespace Coconut.G5DeployedSetup
noncomputable section
open FiniteCircuit C7FixedTrialToRecords C7SameNetworkBoot C7R9ReadyLayout
open C7R9Tap (base)
open PostC7BudgetSetup.BudgetTape
open C7R9Network (Live)
open Switch
set_option maxRecDepth 8600
set_option maxHeartbeats 630000
set_option quotPrecheck false

open F4ReciprocalBitStream (frame)
open ConstantParserPrefixCost (sixPayloads)
open C7DeployedLayout

/-- Terminal logical ports for SharedLength and the first consumer.
The work block starting at C is still all zero. -/
theorem handoff_view {d a n σ : ℕ} (cap : Space d a)
    {fields : ConstantParserPrefixCost.FixedFields} {b c : Bool} {v z w : List Bool}
    {x y : Vec (base d)}
    (putState : AtSetup cap.safe (C7R9Tap.data n (sixPayloads fields σ) rfl b v (c::z)) x w)
    (keep : ∀ i : Fin (base d), i.val < B ∨ B+2+a ≤ i.val → y i=x i) :
    (∀ i : Fin (base d), B+2+a ≤ i.val → y i=0) ∧
    (∀ i : Fin 9, y (control d i)=if i=8 then 1 else 0) ∧
    y (digit d 18)=Stack.encode (frame (c::z)) ∧
    y (digit d 22)=Stack.encode (Writer.bits (c::z) ++ [3]) ∧
    y (digit d 24)=Stack.encode (frame w) ∧
    y (digit d 26)=Stack.encode (frame []) ∧
    (∀ i : Fin (base d), 69 ≤ i.val → i.val < 205 → y i=0) := by
  have lo := Bmin
  have obs := setup_view cap.safe _ putState rfl (C7R9Tap.entry _ _ _ _ _ _ _)
  have ports := obs.2.2.2.2.2
  have same (i : Fin 35) : y (digit d i) = x (digit d i) :=
    keep _ (Or.inl (by change 34+i.val<B;omega))
  refine ⟨?_,?_,(same 18).trans (ports 18).1,(same 22).trans (ports 22).1,
    (same 24).trans (ports 24).1,(same 26).trans (ports 26).1,?_⟩
  · intro i hi
    exact (keep i (Or.inr hi)).trans (initial_empty _ putState i (by omega))
  · intro i
    exact (keep _ (Or.inl (by change 25+i.val<B;omega))).trans (obs.2.1 i)
  · intro i l h
    rw [keep _ (Or.inl (by omega))]
    obtain ⟨r,hr,rfl⟩ := putState
    rw [outer_low _ _ _ _ h,if_neg (by omega),if_neg (by omega),put,if_neg (by omega),
      if_neg (by omega),if_neg (by omega),if_neg (by omega),hr.2 _ (no_overlap _ _ h),
      posted,if_neg (by omega),if_neg (by omega)]
    exact above_clear d _ i (by omega)

end
end Coconut.G5DeployedSetup

/-! ## Reserved physical prefix and the setup carrier window -/

namespace Coconut.G5DeployedSetup
noncomputable section
open FiniteCircuit C7FixedTrialToRecords C7SameNetworkBoot C7R9ReadyLayout
open C7R9Tap (base)
open C7R9Network (Live stored width HighRow)
open C7DeployedLayout G2DeployedParameters
open G2TargetPrefix (fullRows full_run caller_path mirror_on Before Pulse)
open PostC7BudgetSetup.BudgetTape
set_option maxRecDepth 10000
set_option maxHeartbeats 900000
set_option quotPrecheck false

section Row
variable {p d r s : ℕ} {L : NoPELayout.Layout p} (fit : Fits d L)

def lifted (x : Vec (base d)) := push (move fit) (stored d x 0)

/-- Logical unit and box before the first reader on an actual ordinary
setup row. The absolute physical scale is kept separately. -/
def IdleUnit (L : NoPELayout.Layout p) (z : Vec p) : Prop :=
  Initialization.Ready L.base z ∧ z (Initialization.slot L.base 9)=0 ∧
    z (Initialization.slot L.base 0)=1 ∧ ScaleBounds.Bounded 1 z

theorem lifted_idle {x : Vec (base d)} (h : Live d x) (res : Reserved x) :
    IdleUnit L (lifted fit x) := by
  have q := quiet_stored d x 0 h.ready h.idle
  obtain ⟨ready,off⟩ := idle fit _ q.1 q.2
  have unit : x (Initialization.slot (C7SameNetworkBoot.layout d).base 0)=1 :=
    h.ready.2.symm.trans (res (init d) (Or.inl rfl))
  refine ⟨ready,off,?_,?_⟩
  · unfold lifted
    rw [←G2TerminalTransport.moved_carrier fit,push_image]
    exact (C7R9Network.lower (d:=d) x 0 _).trans unit
  · intro i
    unfold lifted
    by_cases hit : ∃ j, move fit j=i
    · obtain ⟨j,rfl⟩ := hit
      rw [push_image,C7R9Network.no_scratch]
      refine Fin.addCases ?_ ?_ j
      · intro l
        rw [Fin.append_left]
        exact h.box l
      · intro l
        rw [Fin.append_right]
        simp
    rw [push_off _ _ _ hit]
    simp

/-- Complete logical action of both clocks, H reserves, the ordinary
groups and the final commit on the enabled reader-idle row. -/
theorem lifted_step (H : ℕ) (pr : C7R9Network.Program d r s) (high : HighRow pr)
    {x : Vec (base d)} (h : Live d x) (low : LowIdle d x) :
    Groups.run (fullRows H fit pr) (lifted fit x) = lifted fit (Groups.run pr.next x) := by
  unfold lifted
  rw [full_run,rows_idle fit pr _ ((low_stored_iff d x 0).mpr low)]
  exact congrArg (push (move fit))
    (C7R9Join.active _ _ _ _ _ _ _ _ h.pc (by simpa using h.box) (high _ h.clear))

end Row

end
end Coconut.G5DeployedSetup

namespace Coconut.G5DeployedSetup
noncomputable section
open FiniteCircuit C7FixedTrialToRecords C7SameNetworkBoot C7R9ReadyLayout
open C7R9Tap (base)
open C7R9Network (Live stored width HighRow)
open C7DeployedLayout G2DeployedParameters
open G2TargetPrefix (fullRows full_run caller_path mirror_on Before Pulse)
open PostC7BudgetSetup.BudgetTape
set_option maxRecDepth 10000
set_option maxHeartbeats 900000
set_option quotPrecheck false

open G2TerminalTransport (Waiting BeforeExit waiting_path waiting_output waiting_caller before_caller
  Primed exitCell exitSlot marker flare proposed prefixRows commit feedbackZ)
open F4ReciprocalBitStream (frame valueLE)
open ConstantParserPrefixCost (binary sixPayloads FixedFields)
open C7RecoveredLengthRecords (payload)
open LoaderPrefixBudget (positionBudget)

section Padded
variable (H : ℕ)

variable {p q h n s : ℕ} {L : NoPELayout.Layout p}
    {D : C7R6SearchBank.Ports q} {work : List (Groups.Group q h)} {m : ℕ}
local notation "d" => (C7R4CommonRead.w m q+4)
variable {code : List (Groups.Group (base (C7R4CommonRead.w m q+4)) s)}  {fit : Fits (C7R4CommonRead.w m q+4) L}
    {eps K : ℚ} {hp : 0 < eps} (fields : ConstantParserPrefixCost.FixedFields) (σ : ℕ)
    {old : Phys (C7R9Network.width (C7R4CommonRead.w m q+4))} {start : Phys p} {raw : Fin n → Bool}
    {C t : ℕ} {b c : Bool} {v z : List Bool}
local notation "fs" => sixPayloads fields σ
local notation "net" => C7R9Handoff.program (s:=s) D work m code
local notation "gs" => fullRows H fit net
local notation "go" => C7DeployedLayout.run L gs eps K hp fs start raw
local notation "ref" => C7R9Network.run net eps K hp fs old raw
local notation "ex" => G2DeployedParameters.Execution (p:=p) (q:=q) (h:=h) (s:=s) (n:=n) (L:=L) D work m code fit eps K hp fs old start raw rfl C t b c v z
local notation "vals" => C7R9Tap.data n fs rfl b v (c::z)
local notation "X" => Coupled.logical code (packet d vals)
local notation "same" => (fun j x => SameFrame (move fit) (C7R9Network.stored d x 0)
  (ref j).hidden (go j).hidden)

variable {a g r : ℕ} (cap : Space (C7R4CommonRead.w m q+4) a)
    (stop : Fin a) (core : List (Groups.Group a g))
    (after : List (Groups.Group (base (C7R4CommonRead.w m q+4)) r))

local notation "tape" => arithmetic cap stop core
local notation "spec" => (∀ x, Groups.run code x=Groups.run (fullTable cap stop core after) x)

local notation "rangeOK" => Before H fit net eps K hp fs start raw
local notation "unitOK" => IdleUnit L

/-- The same caller after reserving H physical groups. All quantifiers
over i refer to states of this word with the new prefix in place. -/
def Window (j : ℕ) : Prop :=
  RunOK d X j ∧ rangeOK (t+2+j) ∧
  (∀ i ≤ j, same (t+2+i) (X i) ∧ unitOK (lifted fit (X i)) ∧
    0 < (go (t+2+i)).hidden (.inl (Initialization.slot L.base 0)) ∧
    ∀ l, reads L (go (t+2+i)).hidden (callerAt fit l) (X i l)) ∧
  (∀ i < j, Groups.run gs (lifted fit (X i)) = lifted fit (X (i+1)))

local notation "stream" => Window H (D:=D) (work:=work) (m:=m) (code:=code) (fit:=fit)
  (eps:=eps) (K:=K) (hp:=hp) fields σ (old:=old) (start:=start) (raw:=raw)
  (t:=t) (b:=b) (c:=c) (v:=v) (z:=z)

theorem window_of_run (hK : 0 < K) (e : ex) {j : ℕ} (ok : RunOK d X j) : stream j := by
  have live := fun i hi => (ok.1 i hi).1
  have seg := caller_path hK e j live ok.2
  have pre := (G2TargetPrefix.continue_caller H hK e j live ok.2).1
  refine ⟨ok,pre,?_,?_⟩
  · intro i hi
    obtain ⟨a,_,res⟩ := ok.1 i hi
    have unit : X i (Initialization.slot (C7SameNetworkBoot.layout d).base 0)=1 :=
      a.ready.2.symm.trans (res (init d) (Or.inl rfl))
    have views := e.follow_idle hK i (fun l hl => live l (hl.le.trans hi))
      (fun l hl => (ok.1 l (hl.le.trans hi)).2.1)
    have step := mirror_on H fit net eps K hp fs start raw hK seg (t+2+i) (by omega)
    have actual := step.frame views
    exact ⟨actual,lifted_idle fit a res,caller_read fit _ 0 actual unit⟩
  · intro i hi
    exact lifted_step fit H net (C7R9Handoff.high D work m code) (live i hi.le)
      (ok.1 i hi.le).2.1

open Switch
local notation "gate" => tag d cap.safe 1

/-- Direct obligations for the idle-reader carrier estimate. The half-open
window includes the last local transition, not the first consumer row. -/
theorem Window.carrier {j : ℕ} (w : stream j) (i : ℕ) (hi : i < j) :
    let x := lifted fit (X i)
    (∃ a : ℝ, 0<a ∧ (go (t+2+i)).hidden = a • pair x) ∧
    IdleUnit L x ∧ IdleUnit L (Groups.run gs x) := by
  have e := w.2.2.2 i hi
  exact ⟨(w.2.2.1 i hi.le).1.2,(w.2.2.1 i hi.le).2.1,
    e.symm ▸ (w.2.2.1 _ hi).2.1⟩

/-- All records and projections below are on the enlarged network. The
actual launch clock is exposed before requiring the local stopping proof. -/
def Positive : Prop :=
  ∃ k y, k+1 ≤ 6000*(σ+G5SharpLoadTime.logN n+2)^2 ∧
    valueLE (true::y).reverse = positionBudget (n+2) σ ∧ valueLE (c::z).reverse=n ∧
    AtSetup cap.safe vals (X (k+2)) (true::y) ∧
    stream (k+3) ∧
    let u := Coupled.logical core (seed a fields.width σ (c::z) (true::y) (payload (n+2)))
    X (k+3) ∘ localAt cap = u 0 ∧
    ∀ T : ℕ, 0<T → (∀ i < T, u i stop=0) → u T stop=1 → (∀ i ≤ T, ScaleBounds.Bounded 1 (u i)) →
      let j := k+3+T
      let w := X j
      stream j ∧ w gate=1 ∧ w (opened cap)=1 ∧ w (sent cap)=1 ∧
      (∀ i : Fin (base d), i.val < B ∨ B+2+a ≤ i.val → w i = X (k+2) i) ∧
      (∀ i, i ≤ T → X (k+3+i) ∘ localAt cap = u i) ∧
      (∀ l, reads L (go (t+2+j)).hidden (callerAt fit (localAt cap l)) (u T l)) ∧
      (Stable (init d) gate 1 after w → Stable (init d) (sent cap) 1 after w →
        X (j+1) = Groups.run after w)

local notation "success" => Positive H (D:=D) (work:=work) (m:=m) (code:=code) (fit:=fit)
  (eps:=eps) (K:=K) (hp:=hp) fields σ (old:=old) (start:=start) (raw:=raw)
  (t:=t) (b:=b) (c:=c) (v:=v) (z:=z) cap stop core after

theorem full_positive (eq : spec) (hK : 0<K) (e : ex) (hn : 0<n) : success := by
  obtain ⟨_,k,y,limit,V,N,putState,ok,_,_,outside,six,posted,unsent,initial⟩ :=
    dispatch_setup fields σ cap tape after eq hK e hn
  refine ⟨k,y,limit,V,N,putState,window_of_run H fields σ hK e ok,?_⟩
  intro u
  refine ⟨initial,?_⟩
  intro T pos zero yes box j w
  have trace := ride cap stop core after X (fun i => eq (X i)) (k+3) T _ ok six posted unsent
    initial zero box
  obtain ⟨all,last,keep,notify⟩ := trace T le_rfl
  have result := window_of_run H fields σ hK e all
  have port := (result.2.2.1 j le_rfl).2.2.2
  have active : w gate=1 := (keep _ (Or.inl (by change 206+W+1 ≤ 206+W+3;omega))).trans six
  have sentNow : w (sent cap)=1 := (notify pos).trans yes
  obtain ⟨live,_,res⟩ := all.1 _ le_rfl
  refine ⟨result,active,(keep _ (Or.inl le_rfl)).trans posted,sentNow,
    ?_,fun i hi => (trace i hi).2.1,?_,?_⟩
  · intro i hi
    change X (k+3+T) i = _
    rw [keep i (by omega)]
    rcases hi with lo|high
    · exact outside i (Or.inl lo)
    have step : X (k+3)=Groups.eval (issue d a) (X (k+2)) := by
      have first := (ok.1 (k+2) (by omega))
      have fresh := initial_empty cap.safe putState
      have on := (setup_view cap.safe _ putState rfl (C7R9Tap.entry _ _ _ _ _ _ _)).2.2.2.1
      exact (eq _).trans (fire cap tape after _ first.1 first.2.2 on (fresh _ le_rfl)
        (fresh _ (Nat.le_add_right _ 1)))
    rw [step,issue_eval,if_neg (by omega),if_neg (by omega)]
  · intro i
    have h : w (localAt cap i)=u T i := congrFun last i
    exact h ▸ port (localAt cap i)
  · intro st ack
    exact (eq _).trans (hand_over cap tape after w live res active sentNow st ack)

open PostC7BudgetSetup
open ReferenceLoaderCost (Timing)

/-- The exact same extended table raises only its empty-branch
proposal. The replacement of the terminal block remains separate. -/
def Empty : Prop :=
  stream 1 ∧ X 1 = outer d cap.safe (cleared d vals) ∧
    ClearBanks fit (go (t+3)).hidden ∧
    (∀ i : Fin 35, reads L (go (t+3)).hidden (NoPELayout.digital L (i.castLE fit.digital)) 0) ∧
    Groups.run gs (lifted fit (X 1))=marker L ∧
    Pulse H fit net eps K hp fs start raw (t+3) ∧
    ∀ (P : G5SharpLoadTime.Program), P.fields = fields → P.sigma = σ →
    ∀ u : Timing 0, let bill := clock P u t 0
      bill.writeBudget = 0 ∧ bill.setup = 0 ∧ bill.emptyCleanup = 2 ∧
      bill.parseConstants + bill.recoverLength + bill.emptyCleanup = t+3

local notation "bypass" => Empty H (D:=D) (work:=work) (m:=m) (code:=code) (fit:=fit)
  (eps:=eps) (K:=K) (hp:=hp) fields σ (old:=old) (start:=start) (raw:=raw)
  (t:=t) (b:=b) (c:=c) (v:=v) (z:=z) cap

theorem full_empty (eq : spec) (hK : 0<K) (e : ex) (hn : n=0) : bypass := by
  have sel := realizes cap tape after eq
  have orig := C7R9Tap.entry d n fs rfl b v (c::z)
  have emp : sense ((vals) 0)=1 := (sense_eq n).trans (if_pos hn)
  have act := sel.1 vals rfl orig
  have eq1 : X 1=outer d cap.safe (cleared d vals) := by
    change Groups.run code (packet d vals)=_
    rw [act,caller_first _ _ _ rfl,setup_first _ _ _ rfl,start_empty _ _ _ rfl emp orig.bounded]
  obtain ⟨_,res,_,_,_,_,_,cost⟩ := selected_empty fields σ sel e hn
  have exit := G2TerminalTransport.ready_exit d cap.safe vals rfl orig
  have one := C7R9Handoff.live_entry d vals rfl orig
  have ok : RunOK d X 1 := by
    constructor
    · intro i hi
      interval_cases i
      · exact ⟨one,low_packet _ _,packet_reserved rfl⟩
      refine ⟨eq1.symm ▸ exit,?_,eq1.symm ▸ res⟩
      change LowIdle d (Groups.run code (packet d vals))
      rw [act]
      exact caller_keeps _ _ _ one (low_packet _ _)
    · intro i hi
      have zero : i=0 := by omega
      subst i
      exact waiting_caller cap.safe act
  have eq2 : Groups.run code (X 1)=flare d := by
    rw [eq1,eq,fullTable,schedule]
    exact routing_empty _ _ vals rfl orig exit.box
  have wnd := window_of_run H fields σ hK e ok
  have port := (wnd.2.2.1 1 le_rfl).2.2.2
  rw [eq1] at port
  refine ⟨wnd,eq1,empty_banks fit _ cap.safe vals port,?_,?_,?_,cost⟩
  · intro i
    have obs := port (NoPELayout.digital (C7R9ReadyLayout.layout d) i)
    have loc : callerAt fit (NoPELayout.digital (C7R9ReadyLayout.layout d) i) =
        NoPELayout.digital L (i.castLE fit.digital) := move_digital fit i
    rw [loc,show outer d cap.safe (cleared d vals) (NoPELayout.digital (C7R9ReadyLayout.layout d) i) = _
      from outer_digital d cap.safe _ i,cleared_data d vals _ (by change 34 ≤ 34+i.val;omega)] at obs
    exact obs
  · have step := lifted_step fit H net (C7R9Handoff.high D work m code)
      (ok.1 1 le_rfl).1 (ok.1 1 le_rfl).2.1
    exact step.trans ((congrArg (lifted fit) eq2).trans (G2TerminalTransport.flare_image fit))
  · exact G2TargetPrefix.caller_pulse H (G2TargetPrefix.continue_caller H hK e) 1
      (fun i hi => (ok.1 i hi).1) ok.2 eq2

open G2TargetPrefix (frontRows)
open G2ExitCarrierBound (Legal idle_legal)
local notation "domain" => Legal L (frontRows H fit net) (commit fit net) eps K hp fs start raw

/-- The actual carrier certificate in the reserved network. The index is
local to the released caller, not the beginning of physical feedback. -/
theorem Window.legal {j : ℕ} (w : stream j) {R : ℝ} (hr : 1 ≤ R)
    (i : ℕ) (hi : i < j) : domain R (t+2+i) := by
  obtain ⟨⟨a,pos,input⟩,⟨ready,off,unit,box⟩,out⟩ :=
    Window.carrier H fields σ w i hi
  unfold C7DeployedLayout.run at input
  rw [G2TargetPrefix.full_network] at input
  exact idle_legal L _ _ eps K hp fs start raw pos input unit ready
    (fun l => (box l).trans hr) off out.2.2.1

/-- The empty case has one more legal row. Ordinary feedback would
yield the marker, so its carrier is still one at the firing input. -/
theorem Empty.legal (h : bypass) {R : ℝ} (hr : 1 ≤ R)
    (i : ℕ) (hi : i ≤ 1) : domain R (t+2+i) := by
  by_cases small : i < 1
  · exact Window.legal H fields σ h.1 hr _ small
  have eq : i=1 := by omega
  subst i
  obtain ⟨sameAt,⟨ready,off,unit,box⟩,_⟩ := h.1.2.2.1 1 le_rfl
  obtain ⟨a,pos,input⟩ := sameAt.2
  have pulse := h.2.2.2.2.1
  have carry := (congrFun pulse (Initialization.slot L.base 0)).trans
    (G2TerminalTransport.marker_carrier L)
  unfold C7DeployedLayout.run at input
  rw [G2TargetPrefix.full_network] at input
  exact idle_legal L _ _ eps K hp fs start raw pos input unit ready
    (fun l => (box l).trans hr) off carry

end Padded

end
end Coconut.G5DeployedSetup

namespace Coconut.G5DeployedSetup
noncomputable section
open FiniteCircuit C7FixedTrialToRecords C7SameNetworkBoot C7R9ReadyLayout
open C7R9Tap (base)
open C7R9Network (Live stored width HighRow)
open C7DeployedLayout G2DeployedParameters
open G2TargetPrefix (fullRows full_run caller_path mirror_on Before Pulse)
open PostC7BudgetSetup.BudgetTape
set_option maxRecDepth 10000
set_option maxHeartbeats 900000
set_option quotPrecheck false

open PostC7BudgetSetup
open C7R6StackTable (Program)
open C7R7BinaryPublish (rawWidth nativeBody radius)
open C7R6Recirculate (ports)
open C7R7Loader (publicationCoefficient)
open C7R6ThresholdProgram (program)
open C7R7ThresholdNative (entry inputPort outputPort)
open ConstantParserPrefixCost (parserTicks)
set_option maxHeartbeats 1800000

section Origin

variable {q k : ℕ} (prog : Program q 2 k) (st : Fin q) (pin pout : Fin k)
local notation "body" => nativeBody prog st pin pout
local notation "ops" => C7R8Retire.rows body radius

/-- The word-dependent split is made only after the work area, local
arithmetic, successor, reserved groups and all six parameters are fixed.
The same packet spelling is used in both the publication and the clock. -/
def Origin : Prop :=
  ∀ (H m : ℕ) {a g r : ℕ} (cap : Space (rawWidth q k m+4) a) (stop : Fin a)
    (core : List (Groups.Group a g)) (after : List (Groups.Group (base (rawWidth q k m+4)) r))
    {p : ℕ} (L : NoPELayout.Layout p) (fit : Fits (rawWidth q k m+4) L)
    (eps : ℚ) (hp : 0<eps) (costs : Costs),
    let code := fullTable cap stop core after
    let net := C7R9Handoff.program (ports body) ops m code
    let P := config costs p (H+groups net) eps
    let K : ℚ := gain eps
    G2TargetPrefix.Fixed H fit net eps hp costs ∧
    ∀ (old : Phys (width (rawWidth q k m+4))) (start : Phys p) (n : ℕ) (raw : Fin n → Bool),
      ∃ t b c v z,
        G2TargetPrefix.Publication H (ports body) ops m code fit eps K hp P.payloads old start raw rfl
          publicationCoefficient t b c v z ∧
        Charge P n t ∧ (n≤1 → t=parserTicks P.payloads) ∧
        (2≤n → ∃ tr, G2TargetPrefix.PrefixTrials H body radius m code fit eps K hp P.payloads
          start raw t tr) ∧
        (n=0 → Empty H (D:=ports body) (work:=ops) (m:=m) (code:=code) (fit:=fit)
          (eps:=eps) (K:=K) (hp:=hp) P.fields P.sigma (old:=old) (start:=start) (raw:=raw)
          (t:=t) (b:=b) (c:=c) (v:=v) (z:=z) cap) ∧
        (0<n → Positive H (D:=ports body) (work:=ops) (m:=m) (code:=code) (fit:=fit)
          (eps:=eps) (K:=K) (hp:=hp) P.fields P.sigma (old:=old) (start:=start) (raw:=raw)
          (t:=t) (b:=b) (c:=c) (v:=v) (z:=z) cap stop core after)

theorem assemble (src : G2TargetPrefix.ReferenceDispatch prog st pin pout) :
    Origin prog st pin pout := by
  intro H m a g r cap stop core after p L fit eps hp costs code net P K
  refine ⟨G2TargetPrefix.fixed H fit net eps hp costs,?_⟩
  intro old start n raw
  obtain ⟨t,b,c,v,z,e,charge,small,long⟩ := src H m _ code L fit eps hp costs old start n raw
  have hK : 0<K := Nat.cast_pos.mpr (gain_pos eps hp)
  have pub := G2TargetPrefix.publish H hK e (G2TargetPrefix.release_path e)
  refine ⟨t,b,c,v,z,pub,charge,small,?_,?_,?_⟩
  · intro hn
    obtain ⟨tr,trial⟩ := long hn
    exact ⟨tr,G2TargetPrefix.publish_trials H e pub trial⟩
  · exact full_empty H P.fields P.sigma cap stop core after (fun _ => rfl) hK e
  · exact full_positive H P.fields P.sigma cap stop core after (fun _ => rfl) hK e

theorem from_word : Origin program entry inputPort outputPort :=
  assemble program entry inputPort outputPort G2TargetPrefix.reference

end Origin

end
end Coconut.G5DeployedSetup

/-! ## Charging the reached prefix before later captures -/

namespace Coconut.G5DeployedSetup
open ConstantParserPrefixCost G5SharpLoadTime LoaderPrefixBudget
open G2DeployedParameters LoaderStagePrefix
set_option maxHeartbeats 800000

/-- Fixed before the exponent search. The four terms pay for the raw word,
the six-field parser, C.7 and the budget writer respectively. -/
def initFactor (fields : FixedFields) : ℕ :=
  1 + parserBase fields + 32 * (C7R7Loader.publicationCoefficient+2) + 24000

def withInit (costs : Costs) (p G : ℕ) (eps : ℚ) : Costs :=
  { costs with init := initFactor (fixed p (gain eps) G eps) }

theorem withInit_spec (costs : Costs) (p G : ℕ) (eps : ℚ) :
    let P := config (withInit costs p G eps) p G eps
    P.init=initFactor P.fields ∧ P.stage=costs.stage ∧ P.setup=costs.setup ∧
    P.close=costs.close ∧ P.rate=costs.rate := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem counted_init (P : Program) (n t k : ℕ)
    (publication : t+3 ≤ parserTicks P.payloads +
      (C7R7Loader.publicationCoefficient+2)*C7R5Sizes.L (n+2)^5)
    (writer : k+1 ≤ 6000*(P.sigma+logN n+2)^2) :
    n+2+(t+2+(k+1)) ≤ initFactor P.fields * (P.sigma+1)^2 * (n+2)^6 := by
  let N := n+2
  let s := P.sigma+1
  let F := s^2*N^6
  have hN : 2≤N := by unfold N; omega
  have hs : 0<s := by unfold s; omega
  have nf : N^5 ≤ F :=
    (Nat.pow_le_pow_right (by omega : 0<N) (by decide : 5≤6)).trans
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos hs))
  have raw : n+2 ≤ 1*F := by
    rw [one_mul]
    exact (Nat.le_self_pow (by decide : 5≠0) N).trans nf
  have sf : s ≤ F := (Nat.le_self_pow (by decide : 2≠0) s).trans
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega : 0<N)))
  have parse : parserTicks P.payloads ≤ parserBase P.fields*F := by
    obtain ⟨_,_,_,_,_,_,_,_,tick⟩ := parseSix_spec () P.payloads rfl
    rw [←tick,Program.payloads,sigma_cost]
    apply le_trans _ (Nat.mul_le_mul_left _ sf)
    have extra := Nat.mul_le_mul (show 3≤parserBase P.fields by unfold parserBase;omega)
      (Nat.log2_le_self P.sigma)
    unfold s
    rw [Nat.mul_succ]
    omega
  have search : (C7R7Loader.publicationCoefficient+2)*C7R5Sizes.L (n+2)^5 ≤
      32*(C7R7Loader.publicationCoefficient+2)*F := by
    have len := (F4ReciprocalBitStream.ceilLog2_le_iff (N+1) N).mpr (Nat.lt_two_pow_self (n:=N))
    have h : C7R5Sizes.L (n+2) ≤ 2*N := by change 1+F4ReciprocalBitStream.ceilLog2 (N+1) ≤ _;omega
    apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 5)).trans
    rw [Nat.mul_pow,←Nat.mul_assoc,Nat.mul_comm _ (2^5)]
    exact Nat.mul_le_mul_left _ nf
  have write : k+1 ≤ 24000*F := by
    have hg : logN n ≤ N := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
      (Nat.le_of_lt Nat.lt_two_pow_self)
    have hw : P.sigma+logN n+2 ≤ 2*s*N := by
      have := Nat.mul_le_mul_left P.sigma hN
      unfold s
      nlinarith
    have h₂ : N^2 ≤ N^6 := Nat.pow_le_pow_right (by omega) (by decide)
    calc
      _ ≤ 6000*(2*s*N)^2 := writer.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw 2))
      _ = 24000*s^2*N^2 := by ring
      _ ≤ 24000*s^2*N^6 := Nat.mul_le_mul_left _ h₂
      _ = 24000*F := Nat.mul_assoc _ _ _
  rw [Nat.mul_assoc]
  change _ ≤ initFactor P.fields * F
  unfold initFactor
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul]
  omega

/-- Only elapsed slots are charged. In particular there is no cost or
capture-validity premise on a future round. -/
theorem spent_prefix (P : Program) {n t k : ℕ} (hn : 0<n)
    (coeff : initFactor P.fields ≤ P.init)
    (publication : t+3 ≤ parserTicks P.payloads +
      (C7R7Loader.publicationCoefficient+2)*C7R5Sizes.L (n+2)^5)
    (writer : k+1 ≤ 6000*(P.sigma+logN n+2)^2)
    (cut : StagePrefix) :
    let S := P.stage * prefixWidth (n+2) P.sigma ^ 8
    cut.withinStages n S → cut.setup ≤ P.setup*S → cut.closing ≤ P.close*S →
    4*(n+2+(t+2+(k+1))+cut.elapsed) ≤ positionBudget (n+2) P.sigma := by
  intro S spent setup closing
  let I := n+2+(t+2+(k+1))
  have hi : I ≤ P.init*(P.sigma+1)^2*(n+2)^6 :=
    (counted_init P n t k publication writer).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ coeff))
  apply four_mul_prefix_le_budget n P.init (P.setup+P.close+1) P.stage I _ hn hi
  apply initializedPrefix_le cut n (P.setup+P.close) P.stage (prefixWidth (n+2) P.sigma) I I le_rfl spent
  rw [Nat.add_mul]
  exact Nat.add_le_add setup closing

/-- The first two setup passes are the slot copy and launch. Starting
from the measured endpoint of the local bank, charge the setup remainder
and at most one partial round. The index counts the raw prompt once. -/
theorem after_bank (P : Program) {n t k : ℕ} (hn : 0<n)
    (coeff : initFactor P.fields ≤ P.init)
    (publication : t+3 ≤ parserTicks P.payloads +
      (C7R7Loader.publicationCoefficient+2)*C7R5Sizes.L (n+2)^5)
    (writer : k+1 ≤ 6000*(P.sigma+logN n+2)^2)
    (T rest : ℕ) (done : List ℕ) (current : Option ℕ) (close : ℕ) :
    let S := P.stage * prefixWidth (n+2) P.sigma ^ 8
    (StagePrefix.mk (2+T+rest) done current close).withinStages n S →
    2+T+rest ≤ P.setup*S → close ≤ P.close*S →
    4*(n+2+(t+2+(k+3+T))+rest+done.sum+current.getD 0+close) ≤
      positionBudget (n+2) P.sigma := by
  intro S runs initial final
  have paid := spent_prefix P hn coeff publication writer
    ⟨2+T+rest,done,current,close⟩ runs initial final
  simp only [StagePrefix.elapsed] at paid
  omega

/-- No stage bound is needed to validate the absolute index at the
launch. The factor 2 is sufficient even if the code is still at entry. -/
theorem launch_budget (P : Program) {n t k : ℕ} (hn : 0<n)
    (coeff : initFactor P.fields ≤ P.init) (s₀ : 2 ≤ P.setup) (s₁ : 1 ≤ P.stage)
    (publication : t+3 ≤ parserTicks P.payloads +
      (C7R7Loader.publicationCoefficient+2)*C7R5Sizes.L (n+2)^5)
    (writer : k+1 ≤ 6000*(P.sigma+logN n+2)^2) :
    4*(n+2+(t+2+(k+3))) ≤ positionBudget (n+2) P.sigma := by
  have big : 0 < P.stage * prefixWidth (n+2) P.sigma ^ 8 := by
    have : 0 < P.stage := s₁
    unfold prefixWidth
    positivity
  exact after_bank P hn coeff publication writer 0 0 [] none 0
    (by simp [StagePrefix.withinStages]) (s₀.trans (Nat.le_mul_of_pos_right _ big)) (Nat.zero_le _)

end Coconut.G5DeployedSetup

/-! ## The actual eight-field bank and its first consumer -/

namespace Coconut.G5DeployedSetup
noncomputable section
open FiniteCircuit C7FixedTrialToRecords C7SameNetworkBoot C7R9ReadyLayout
open C7R9Tap (base)
open C7R9Network (Live stored width HighRow)
open C7DeployedLayout G2DeployedParameters
open G2TargetPrefix (fullRows full_run caller_path mirror_on Before Pulse)
open PostC7BudgetSetup.BudgetTape
set_option maxRecDepth 10000
set_option maxHeartbeats 900000
set_option quotPrecheck false

open Switch
open G3SetupTape (stopPort resultPort)
open G5SharpLoadTime (logN)
open LoaderPrefixBudget (prefixWidth positionBudget)

theorem actual_entry (p σ : ℕ) (w v N : List Bool) :
    seed G3SetupTape.a p σ w v N = G3SetupTape.entry p σ w v N := by
  rw [←G3SetupTape.incoming_eq]
  funext j
  change seed G3SetupTape.a p σ w v N j = G3SetupTape.incomingVal p σ w v N j.val
  unfold seed
  generalize j.val = i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _+8 => rfl

/-- Choose all three coarse allowances before searching for the exponent.
Only the separate G.5 rate consults that exponent. -/
def reserveSetup (c : Costs) (p G : ℕ) (eps : ℚ) : Costs :=
  let fixedPart := { withInit c p G eps with
    stage := max c.stage (G3SetupTape.factor p+2)
    setup := max c.setup 1 }
  let σ := (config fixedPart p G eps).sigma
  {fixedPart with rate := max c.rate (max 6001 (G3SetupTape.fixedFactor p σ+2))}

theorem reserveSetup_spec (c : Costs) (p G : ℕ) (eps : ℚ) :
    let P := config (reserveSetup c p G eps) p G eps
    P.init = initFactor P.fields ∧ G3SetupTape.factor p + 2 ≤ P.stage ∧ 1 ≤ P.setup ∧
    6001 ≤ P.rate ∧ G3SetupTape.fixedFactor p P.sigma+2 ≤ P.rate := by
  intro P
  refine ⟨rfl,le_max_right _ _,le_max_right _ _,?_,?_⟩
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

theorem bank_cut (P : G5SharpLoadTime.Program) {n t k T : ℕ} (hn : 0<n)
    (coeff : initFactor P.fields ≤ P.init)
    (stage : G3SetupTape.factor P.fields.width + 2 ≤ P.stage) (enable : 1 ≤ P.setup)
    (publication : t+3 ≤ ConstantParserPrefixCost.parserTicks P.payloads +
      (C7R7Loader.publicationCoefficient+2)*C7R5Sizes.L (n+2)^5)
    (writer : k+1 ≤ 6000*(P.sigma+logN n+2)^2)
    (time : T ≤ G3SetupTape.factor P.fields.width * prefixWidth (n+2) P.sigma ^ 8) :
    4*(n+2+(t+2+(k+3+T))) ≤ positionBudget (n+2) P.sigma := by
  have big : 0 < prefixWidth (n+2) P.sigma ^ 8 := by unfold prefixWidth; positivity
  have fee := Nat.mul_le_mul_right (prefixWidth (n+2) P.sigma ^ 8) stage
  rw [Nat.add_mul] at fee
  have add := Nat.le_mul_of_pos_right 2 big
  have paid : 2+T ≤ P.stage * prefixWidth (n+2) P.sigma ^ 8 := by omega
  exact after_bank P hn coeff publication writer T 0 [] none 0
    (by simp [LoaderStagePrefix.StagePrefix.withinStages])
    (paid.trans (Nat.le_mul_of_pos_left _ enable)) (Nat.zero_le _)

end
end Coconut.G5DeployedSetup

namespace Coconut.G5DeployedSetup
noncomputable section
open FiniteCircuit C7FixedTrialToRecords C7SameNetworkBoot C7R9ReadyLayout
open C7R9Tap (base)
open C7R9Network (Live stored width HighRow)
open C7DeployedLayout G2DeployedParameters
open G2TargetPrefix (fullRows full_run caller_path mirror_on Before Pulse)
open PostC7BudgetSetup.BudgetTape
set_option maxRecDepth 10000
set_option maxHeartbeats 900000
set_option quotPrecheck false

open Switch
open G3SetupTape (stopPort resultPort)
open G5SharpLoadTime (logN)
open LoaderPrefixBudget (prefixWidth positionBudget)
open F4ReciprocalBitStream (frame valueLE)
open ConstantParserPrefixCost (binary sixPayloads FixedFields)
open C7RecoveredLengthRecords (payload)
open LoaderPrefixBudget (positionBudget)

section Realized
variable (H : ℕ)

variable {p q h n s : ℕ} {L : NoPELayout.Layout p}
    {D : C7R6SearchBank.Ports q} {work : List (Groups.Group q h)} {m : ℕ}
local notation "d" => (C7R4CommonRead.w m q+4)
variable {code : List (Groups.Group (base (C7R4CommonRead.w m q+4)) s)}  {fit : Fits (C7R4CommonRead.w m q+4) L}
    {eps K : ℚ} {hp : 0 < eps} (P : G5SharpLoadTime.Program)
    {old : Phys (C7R9Network.width (C7R4CommonRead.w m q+4))} {start : Phys p} {raw : Fin n → Bool}
    {t : ℕ} {b c : Bool} {v z : List Bool}
local notation "fs" => P.payloads
local notation "net" => C7R9Handoff.program (s:=s) D work m code
local notation "gs" => fullRows H fit net
local notation "go" => C7DeployedLayout.run L gs eps K hp fs start raw
local notation "vals" => C7R9Tap.data n fs rfl b v (c::z)
local notation "X" => Coupled.logical code (packet d vals)
variable {r : ℕ} (cap : Space (C7R4CommonRead.w m q+4) G3SetupTape.a)
    (after : List (Groups.Group (base (C7R4CommonRead.w m q+4)) r))

local notation "stream" => Window H (D:=D) (work:=work) (m:=m) (code:=code) (fit:=fit)
  (eps:=eps) (K:=K) (hp:=hp) P.fields P.sigma (old:=old) (start:=start) (raw:=raw)
  (t:=t) (b:=b) (c:=c) (v:=v) (z:=z)

local notation "gate" => tag d cap.safe 1

local notation "realRun" => Positive H (D:=D) (work:=work) (m:=m) (code:=code) (fit:=fit)
  (eps:=eps) (K:=K) (hp:=hp) P.fields P.sigma (old:=old) (start:=start) (raw:=raw)
  (t:=t) (b:=b) (c:=c) (v:=v) (z:=z) cap stopPort G3SetupTape.rows after

/-- Entry to the first consumer of the setup fields. The state precedes
length sharing, coefficient evaluation and the first active read. -/
def FirstRound : Prop :=
  ∃ k y T, k+1 ≤ 6000*(P.sigma+logN n+2)^2 ∧
    valueLE (true::y).reverse = positionBudget (n+2) P.sigma ∧ valueLE (c::z).reverse=n ∧
    AtSetup cap.safe vals (X (k+2)) (true::y) ∧
    0<T ∧ T ≤ G3SetupTape.ticks P.fields.width n P.sigma ∧
    T ≤ G3SetupTape.factor P.fields.width * prefixWidth (n+2) P.sigma ^ 8 ∧
    T ≤ G3SetupTape.fixedFactor P.fields.width P.sigma * (n+2)^6 * logN n ∧
    let j := k+3+T
    let w := X j
    stream j ∧ w gate=1 ∧ w (opened cap)=1 ∧ w (sent cap)=1 ∧
    (∀ i : Fin (base d), i.val < B ∨ B+2+G3SetupTape.a ≤ i.val → w i = X (k+2) i) ∧
    (∀ i, i ≤ T → X (k+3+i) ∘ localAt cap =
      G3SetupTape.orbit (G3SetupTape.entry P.fields.width P.sigma
        (c::z) (true::y) (payload (n+2))) i) ∧
    (∀ i<T, X (k+3+i) (localAt cap stopPort)=0) ∧
    w ∘ localAt cap = G3SetupTape.done P.fields.width n P.sigma (c::z) (true::y) ∧
    (∀ i, let word := Stack.encode (frame (binary (G3SetupTape.output P.fields.width n P.sigma i)))
          w (localAt cap (resultPort i)) = word ∧
          reads L (go (t+2+j)).hidden (callerAt fit (localAt cap (resultPort i))) word) ∧
    (Stable (init d) gate 1 after w → Stable (init d) (sent cap) 1 after w →
      X (j+1) = Groups.run after w) ∧
    4*(n+2+(t+2+j)) ≤ positionBudget (n+2) P.sigma ∧
    (∀ bill : ReferenceLoaderCost.Timing n,
      let u := elapsed P bill t k T 0
      u.parseConstants + u.recoverLength + u.writeBudget + (2+T) = t+2+j ∧
      u.writeBudget ≤ 6001*(P.sigma+logN n+2)^2 ∧ u.setup=2+T ∧ u.setup ≤ G5SharpLoadTime.extra P n)

local notation "goal" => FirstRound H (D:=D) (work:=work) (m:=m) (code:=code) (fit:=fit)
  (eps:=eps) (K:=K) (hp:=hp) P (old:=old) (start:=start) (raw:=raw)
  (t:=t) (b:=b) (c:=c) (v:=v) (z:=z) cap after

theorem seed_incoming (p σ : ℕ) (w v N : List Bool) :
    seed G3SetupTape.a p σ w v N = G3SetupTape.incoming p σ w v N :=
  (actual_entry p σ w v N).trans (G3SetupTape.incoming_eq p σ w v N).symm

theorem local_ledger (P : G5SharpLoadTime.Program) {n t k T A : ℕ} (hn : 0<n)
    (writer : k+1 ≤ 6000*(P.sigma+logN n+2)^2)
    (rate : A + 2 ≤ P.rate)
    (fine : T ≤ A * (n+2)^6 * logN n)
    (bill : ReferenceLoaderCost.Timing n) :
      let u := elapsed P bill t k T 0
      u.parseConstants + u.recoverLength + u.writeBudget + (2+T) = t+2+(k+3+T) ∧
      u.writeBudget ≤ 6001*(P.sigma+logN n+2)^2 ∧ u.setup=2+T ∧ u.setup ≤ G5SharpLoadTime.extra P n := by
  obtain ⟨paid,limit,setup⟩ := setup_elapsed P bill t k T 0 hn writer
  exact ⟨paid,limit,setup,setup.le.trans (setup_rate P n T 0 A 0 rate fine (Nat.zero_le _))⟩

theorem first_round_entry (run : realRun) (hn : 0<n) (pos : 0<P.fields.width)
    (coeff : initFactor P.fields ≤ P.init)
    (stage : G3SetupTape.factor P.fields.width + 2 ≤ P.stage) (enable : 1 ≤ P.setup)
    (rate : G3SetupTape.fixedFactor P.fields.width P.sigma + 2 ≤ P.rate)
    (publication : t+3 ≤ ConstantParserPrefixCost.parserTicks P.payloads +
      (C7R7Loader.publicationCoefficient+2)*C7R5Sizes.L (n+2)^5) : goal := by
  obtain ⟨k,y,writer,val,len,putState,_,_,resume⟩ := run
  have readyTape := G3SetupTape.local_ready P.fields.width n P.sigma c z y pos hn len val
  rw [←seed_incoming] at readyTape
  obtain ⟨T,positive,pre,ready,box,last,result,bound,coarse,fine⟩ := readyTape
  obtain ⟨window,on_,opened_,sent_,keep,trace,read_,next⟩ :=
    resume T positive pre ready box
  refine ⟨k,y,T,writer,val,len,putState,positive,bound,coarse,fine,window,on_,opened_,sent_,
    keep,?_,?_,(trace T le_rfl).trans last,?_,next,
    bank_cut P hn coeff stage enable publication writer coarse,?_⟩
  · intro i hi
    have tr := trace i hi
    rw [actual_entry] at tr
    exact tr
  · intro i hi
    exact (congrFun (trace i hi.le) stopPort).trans (pre i hi)
  · intro i
    refine ⟨(congrFun (trace T le_rfl) (resultPort i)).trans (result i),?_⟩
    have reader := read_ (resultPort i)
    rw [result i] at reader
    exact reader
  · exact local_ledger P hn writer rate fine

end Realized

end
end Coconut.G5DeployedSetup

namespace Coconut.G5DeployedSetup
noncomputable section
open FiniteCircuit C7FixedTrialToRecords C7SameNetworkBoot C7R9ReadyLayout
open C7R9Tap (base)
open C7R9Network (Live stored width HighRow)
open C7DeployedLayout G2DeployedParameters
open G2TargetPrefix (fullRows full_run caller_path mirror_on Before Pulse)
open PostC7BudgetSetup.BudgetTape
set_option maxRecDepth 10000
set_option maxHeartbeats 900000
set_option quotPrecheck false

open PostC7BudgetSetup
open C7R6StackTable (Program)
open C7R7BinaryPublish (rawWidth nativeBody radius engineWidth)
open C7R6Recirculate (ports)
open C7R7Loader (publicationCoefficient)
open C7R6ThresholdProgram (program)
open C7R7ThresholdNative (entry inputPort outputPort)
open ConstantParserPrefixCost (parserTicks)
set_option maxHeartbeats 500000

theorem raw_capacity (m q : ℕ) : m ≤ readerWidth (C7R4CommonRead.w m q+4) := by
  let d := C7R4CommonRead.w m q+4
  have cap : m ≤ d := by
    unfold d C7R4CommonRead.w C7R4CommonRead.d C7R4ArchiveWriter.Width Coupled.LW
      Entry.Width RawShort.K
    omega
  have tail : d ≤ readerWidth d := by
    unfold readerWidth
    have eq : (d+76)*(d+76)=d*d+152*d+5776 := by ring
    omega
  exact cap.trans tail

/-- Room for the entire local bank and a caller-specified suffix.
Reserved positions for the target outside the image are counted separately. -/
theorem padded_space (a extra q k : ℕ) :
    let m := B+2+a+extra
    let d := rawWidth q k m+4
    Space d a ∧ B+2+a+extra ≤ readerWidth d := by
  intro m d
  have span : m ≤ readerWidth d := raw_capacity m (C7CycleReset.width (engineWidth q k) 7)
  exact ⟨(Nat.le_add_right _ _).trans span,span⟩

section Origin

variable {q k : ℕ} (prog : Program q 2 k) (st : Fin q) (pin pout : Fin k)
local notation "body" => nativeBody prog st pin pout
local notation "ops" => C7R8Retire.rows body radius

/-- The word-dependent split is made only after the work area, local
arithmetic, successor, reserved groups and all six parameters are fixed.
The same packet spelling is used in both the publication and the clock. -/
def SetupOrigin : Prop :=
  ∀ (H m : ℕ) {r : ℕ} (cap : Space (rawWidth q k m+4) G3SetupTape.a)
    (after : List (Groups.Group (base (rawWidth q k m+4)) r))
    {p : ℕ} (L : NoPELayout.Layout p) (fit : Fits (rawWidth q k m+4) L)
    (eps : ℚ) (hp : 0<eps) (costs : Costs),
    let code := fullTable cap G3SetupTape.stopPort G3SetupTape.rows after
    let net := C7R9Handoff.program (ports body) ops m code
    let costs' := reserveSetup costs p (H+groups net) eps
    let P := config costs' p (H+groups net) eps
    let K : ℚ := gain eps
    G2TargetPrefix.Fixed H fit net eps hp costs' ∧
    ∀ (old : Phys (width (rawWidth q k m+4))) (start : Phys p) (n : ℕ) (raw : Fin n → Bool),
      ∃ t b c v z,
        G2TargetPrefix.Publication H (ports body) ops m code fit eps K hp P.payloads old start raw rfl
          publicationCoefficient t b c v z ∧
        Charge P n t ∧ (n≤1 → t=parserTicks P.payloads) ∧
        (2≤n → ∃ tr, G2TargetPrefix.PrefixTrials H body radius m code fit eps K hp P.payloads
          start raw t tr) ∧
        (n=0 → Empty H (D:=ports body) (work:=ops) (m:=m) (code:=code) (fit:=fit)
          (eps:=eps) (K:=K) (hp:=hp) P.fields P.sigma (old:=old) (start:=start) (raw:=raw)
          (t:=t) (b:=b) (c:=c) (v:=v) (z:=z) cap) ∧
        (0<n → FirstRound H (D:=ports body) (work:=ops) (m:=m) (code:=code) (fit:=fit)
          (eps:=eps) (K:=K) (hp:=hp) P (old:=old) (start:=start) (raw:=raw)
          (t:=t) (b:=b) (c:=c) (v:=v) (z:=z) cap after)

theorem specialize_setup (src : Origin prog st pin pout) :
    SetupOrigin prog st pin pout := by
  intro H m r cap after p L fit eps hp costs code net costs' P K
  obtain ⟨frozen,deploy⟩ := src H m cap G3SetupTape.stopPort G3SetupTape.rows after L fit eps hp costs'
  refine ⟨frozen,?_⟩
  intro old start n raw
  obtain ⟨t,b,c,v,z,pub,charge,small,long,empty,nonempty⟩ := deploy old start n raw
  refine ⟨t,b,c,v,z,pub,charge,small,long,empty,?_⟩
  intro hn
  obtain ⟨init,stage,on_,_,rate⟩ := reserveSetup_spec costs p (H+groups net) eps
  have pos : 0<P.fields.width := (by decide : 0<6).trans_le frozen.large
  exact first_round_entry H P cap after (nonempty hn) hn pos init.ge stage on_ rate pub.cost

/-- A fixed enlarged network with actual G.3 rows, including the
first group's input and the separate empty-word exit. -/
theorem ready_from_word : SetupOrigin program entry inputPort outputPort :=
  specialize_setup program entry inputPort outputPort from_word

end Origin

end
end Coconut.G5DeployedSetup

/-! ## Recovering the leading length digit from this publication -/

namespace Coconut.G5DeployedSetup
noncomputable section
open C7FixedTrialToRecords C7RecoveredLengthRecords C7SameNetworkBoot
open C7R6Recirculate (Body ports)
open C7R8CleanReplay (Steps)
open C7R5WriterTiming (writerDelay)
open C7R9Network (width)
open C7R9Tap (base)
open ConstantParserPrefixCost (parserTicks)
open Round2Output
open C7DeployedLayout
open F4ReciprocalBitStream (valueLE)
set_option quotPrecheck false
set_option maxRecDepth 8500
set_option maxHeartbeats 1200000

theorem positive_canon (v : List Bool) (h : 0 < valueLE (Writer.canon v).reverse) :
    ∃ w, Writer.canon v = true :: w := by
  induction v with
  | nil => exact (Nat.lt_irrefl 0 h).elim
  | cons b v ih =>
    cases b
    · exact ih h
    · exact ⟨v,rfl⟩

theorem same_length_word {u v y z : List Bool} {x a r : Vec pubWidth}
    (h : Published u v [] [] x a) (k : Published y z [] [] x r) : v=z := by
  have eq := Stack.encode_injective (h.length.symm.trans k.length)
  have obs := h.lengthReads
  rw [eq,k.lengthReads] at obs
  exact List.reverse_injective (congrArg (fun s => s.1) (Option.some.inj obs)).symm

/-- Shift the actual observations back to the local origin without
changing an endpoint, an intermediate sample or a reset frame. -/
theorem from_parser {a r n k stop N : ℕ} {body : Body a r} {state : State}
    {f : ℕ → Vec (C7CycleReset.width a 7)} {tr : Transcript}
    (path : Steps body f n k state tr N stop) (offset : ℕ) (le : offset ≤ k) :
    Steps body (fun i => f (offset+i)) n (k-offset) state tr N (stop-offset) := by
  induction path with
  | done i v final =>
    apply Steps.done
    simpa only [Nat.add_sub_of_le le] using final
  | commit i j b l r later waiting sampled frame _ ih =>
    refine .commit _ _ b l r (by omega) ?_ ?_ ?_ (ih (by omega))
    · intro u lo hi
      rw [Nat.add_sub_of_le le]
      exact waiting _ (by omega) (by omega)
    · obtain ⟨u,lo,hi,sample,out⟩ := sampled
      refine ⟨u-offset,by omega,by omega,?_⟩
      rw [Nat.add_sub_of_le (show offset ≤ u by omega)]
      exact ⟨sample,out⟩
    · rw [Nat.add_sub_of_le (show offset ≤ j by omega)]
      exact frame

open C7R6SearchBank (archived)
open C7R6Recirculate (entrance_eq view)
open G2TargetPrefix (PrefixTrials Publication)
section Record
variable {H p a r s n : ℕ} {L : NoPELayout.Layout p} {body : Body a r} {M m : ℕ}
local notation "q" => C7CycleReset.width a 7
local notation "d" => (C7R4CommonRead.w m q+4)
local notation "ops" => C7R8Retire.rows body M
variable {next : List (Groups.Group (base (C7R4CommonRead.w m (C7CycleReset.width a 7)+4)) s)}
    {fit : Fits (C7R4CommonRead.w m (C7CycleReset.width a 7)+4) L}
    {eps K : ℚ} {hp : 0<eps} {fs : List (List Bool)}
    {start : Phys p} {raw : Fin n→Bool} {old : Phys (width (C7R4CommonRead.w m (C7CycleReset.width a 7)+4))}
    {hf : fs.length=6} {C t : ℕ} {b c : Bool} {v z : List Bool}
local notation "τ" => parserTicks fs
local notation "net" => C7R9Handoff.program (ports body) ops m next
local notation "go" => run L (G2TargetPrefix.fullRows H fit net) eps K hp fs start raw
local notation "ref" => C7R9Network.run net eps K hp fs old raw
local notation "bank" => (fun j => C7R9Ports.bank m q (pull (move fit) (go j).hidden))
local notation "atRead" => (fun j => C7R9Ports.read m q (ref j).hidden)
local notation "observe" => C7R6SearchBank.readAt (ports body) ops m eps K hp fs 0 raw

/-- The original read cursor on D+22 starts with a one on every
nonempty word. Recover the exact writer event at its own trial time. -/
theorem published_head (hK : 0<K) (hd : 7≤a)
    (real : Publication H (ports body) ops m next fit eps K hp fs old start raw hf C t b c v z)
    (small : n≤1 → t=τ)
    (large : 2≤n → ∃ tr, PrefixTrials H body M m next fit eps K hp fs start raw t tr)
    (hn : 0<n) : c=true := by
  have align (j : ℕ) (hj : j≤t) :=
    C7R9Ports.ports (ports body) ops m eps K hp fs raw hK hf j (ref j).hidden 0
      (real.reference.prior j hj)
  have viewAt (j : ℕ) := C7R8Wide.ports (ports body) ops m eps K hp fs 0 raw hK hf j
  have obs : atRead t=observe t := (align t le_rfl).2.trans (viewAt t).2
  have record := real.reference.published
  change Published (b::v) (c::z) [] [] (atRead t) (atRead (t+1)) at record
  rw [obs] at record
  by_cases few : n ≤ 1
  · have out := (C7R6SearchBank.raw_short (ports body) ops m eps K hp fs 0 raw hK hf few).1
    rw [small few] at record
    have bits := same_length_word record out
    have eq : n=1 := by omega
    simpa [eq] using (List.cons.inj bits).1
  have two : 2≤n := by omega
  obtain ⟨tr,e,clock,walk,_⟩ := large two
  have localPath := from_parser walk τ le_rfl
  rw [Nat.sub_self,Nat.add_sub_cancel_left] at localPath
  have seq : Steps body (Coupled.logical ops (padded (C7R4CycleEntry.seed n))) n 0
      initial tr (n+2) e := by
    apply localPath.congr_on
    intro i _ hi
    have le : τ+i ≤ t := by omega
    exact (C7R6SearchBank.raw_after (ports body) ops m eps K hp fs 0 raw hK hf two i).symm.trans
      ((viewAt (τ+i)).1.symm.trans ((align (τ+i) le).1.symm.trans (real.bank_eq _ le).symm))
  have cold : C7CycleTrace.ColdArchive (archived (ports body) (padded (C7R4CycleEntry.seed n))) := by
    rw [← entrance_eq hd]
    exact Or.inl (congrFun (view body _ 0 0) 1)
  obtain ⟨_,_,len,published,_⟩ :=
    C7R6SearchBank.raw_commit (ports body) ops m eps K hp fs 0 raw hK hf two cold seq.visits
  rw [clock] at record
  have actual := same_length_word record published
  obtain ⟨tail,left⟩ := positive_canon _ (len.symm ▸ hn)
  exact (List.cons.inj (actual.trans left)).1

end Record

open C7R7BinaryPublish (nativeBody rawWidth engine_room radius)
open G2DeployedParameters (gain gain_pos)
open C7R6StackTable (Program)

section Native

variable {q k H p s m n : ℕ} {L : NoPELayout.Layout p}
    {prog : Program q 2 k} {st : Fin q} {pin pout : Fin k}
    {next : List (Groups.Group (base (rawWidth q k m+4)) s)}
    {fit : Fits (rawWidth q k m+4) L}
    {eps : ℚ} {hp : 0<eps} {fs : List (List Bool)}
    {start : Phys p} {raw : Fin n→Bool} {old : Phys (width (rawWidth q k m+4))}
    {hf : fs.length=6} {C t : ℕ} {b c : Bool} {v z : List Bool}

local notation "body" => nativeBody prog st pin pout
local notation "ops" => C7R8Retire.rows body radius

/-- Apply this directly to the publication, short time and long trials
returned by ready_from_word. No extra tape-normalization hypothesis. -/
theorem native_head
    (real : Publication H (ports body) ops m next fit eps (gain eps) hp fs old start raw hf C t b c v z)
    (small : n≤1 → t=parserTicks fs)
    (large : 2≤n → ∃ tr, PrefixTrials H body radius m next fit eps (gain eps) hp fs start raw t tr)
    (hn : 0<n) : c=true :=
  published_head (Nat.cast_pos.mpr (gain_pos eps hp)) (engine_room q k) real small large hn

end Native

end
end Coconut.G5DeployedSetup

/-! ## Closed carrier windows at the original setup boundary -/

namespace Coconut.G5DeployedSetup
open FiniteCircuit C7FixedTrialToRecords C7SameNetworkBoot C7R9ReadyLayout
open C7R9Tap (base)
open C7R9Network (Live stored width HighRow)
open C7DeployedLayout G2DeployedParameters
open G2TargetPrefix (fullRows frontRows)
open PostC7BudgetSetup.BudgetTape
open G2TerminalTransport (commit)
open G2ExitCarrierBound (Legal idle_legal)
open ConstantParserPrefixCost (sixPayloads)
set_option maxRecDepth 10000
set_option maxHeartbeats 900000
set_option quotPrecheck false

noncomputable section
section Interval
variable (H : ℕ)
variable {p q h n s : ℕ} {L : NoPELayout.Layout p}
    {D : C7R6SearchBank.Ports q} {work : List (Groups.Group q h)} {m : ℕ}
local notation "d" => (C7R4CommonRead.w m q+4)
variable {code : List (Groups.Group (base (C7R4CommonRead.w m q+4)) s)}
    {fit : Fits (C7R4CommonRead.w m q+4) L}
    {eps K : ℚ} {hp : 0 < eps} (fields : ConstantParserPrefixCost.FixedFields) (σ : ℕ)
    {old : Phys (C7R9Network.width (C7R4CommonRead.w m q+4))} {start : Phys p} {raw : Fin n → Bool}
    {t : ℕ} {b c : Bool} {v z : List Bool}
local notation "fs" => sixPayloads fields σ
local notation "net" => C7R9Handoff.program (s:=s) D work m code
local notation "X" => Coupled.logical code (packet d (C7R9Tap.data n fs rfl b v (c::z)))
local notation "stream" => Window H (D:=D) (work:=work) (m:=m) (code:=code) (fit:=fit)
  (eps:=eps) (K:=K) (hp:=hp) fields σ (old:=old) (start:=start) (raw:=raw)
  (t:=t) (b:=b) (c:=c) (v:=v) (z:=z)
local notation "domain" => Legal L (frontRows H fit net) (commit fit net) eps K hp fs start raw
local notation "carrier" => Initialization.slot (C7SameNetworkBoot.layout d).base 0

/-- Closed interval of all setup actions, including the action that commits
the eight results. The following row belongs to the consumer. -/
theorem Window.setup_closed {j : ℕ} (w : stream (j+1)) {R : ℝ} (hr : 1 ≤ R)
    (i : ℕ) (lo : t+2 ≤ i) (hi : i ≤ t+2+j) : domain R i := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le lo
  exact Window.legal H fields σ w hr a (by omega)

/-- To include the consumer's first action as well, only its unit
coordinate on this particular logical successor remains to be checked.
The idle read, bound and frame at entry all come from the same window. -/
theorem Window.handoff_closed {j : ℕ} (w : stream j) {R : ℝ} (hr : 1 ≤ R)
    (carry : X (j+1) carrier = 1) (i : ℕ) (lo : t+2 ≤ i) (hi : i ≤ t+2+j) :
    domain R i := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le lo
  by_cases earlier : a < j
  · exact Window.legal H fields σ w hr a earlier
  obtain rfl : a=j := by omega
  obtain ⟨sameAt,⟨ready,off,unit,box⟩,_⟩ := w.2.2.1 _ le_rfl
  obtain ⟨u,pos,input⟩ := sameAt.2
  obtain ⟨live,low,_⟩ := w.1.1 _ le_rfl
  unfold C7DeployedLayout.run at input
  rw [G2TargetPrefix.full_network] at input
  refine idle_legal L _ _ eps K hp fs start raw pos input unit ready
    (fun l => (box l).trans hr) off ?_
  change Groups.run (fullRows H fit net) (lifted fit (X _)) (Initialization.slot L.base 0) = 1
  rw [lifted_step fit H net (C7R9Handoff.high D work m code) live low]
  unfold lifted
  rw [←G2TerminalTransport.moved_carrier fit,push_image]
  exact (C7R9Network.lower (Groups.run code (X a)) 0 carrier).trans carry

end Interval
end
end Coconut.G5DeployedSetup

/-! ## Setup on the clock-permuted WAIT network -/

namespace Coconut.G5DeployedSetup.OnWait
open FiniteCircuit C7FixedTrialToRecords C7SameNetworkBoot C7R9ReadyLayout
open C7R9Tap (base)
open C7R9Network (Live stored width HighRow)
open C7DeployedLayout G2DeployedParameters
open G2WaitCommit (fullRows frontRows Passive Before Pulse)
open PostC7BudgetSetup.BudgetTape
open G2TerminalTransport (waiting_path silent_stored exitCell flare marker)
open G2ExitCarrierBound (Legal idle_legal)
open ConstantParserPrefixCost (sixPayloads)
set_option maxRecDepth 10000
set_option maxHeartbeats 900000
set_option quotPrecheck false

noncomputable section
section Interval

variable {p q h n s : ℕ} {L : NoPELayout.Layout p}
    {D : C7R6SearchBank.Ports q} {work : List (Groups.Group q h)} {m : ℕ}
local notation "d" => (C7R4CommonRead.w m q+4)
variable {code : List (Groups.Group (base (C7R4CommonRead.w m q+4)) s)}
    {fit : Fits (C7R4CommonRead.w m q+4) L}
    {eps K : ℚ} {hp : 0 < eps} (P : G5SharpLoadTime.Program)
    {old : Phys (C7R9Network.width (C7R4CommonRead.w m q+4))} {start : Phys p} {raw : Fin n → Bool}
    {C t : ℕ} {b c : Bool} {v z : List Bool}
local notation "fs" => P.payloads
variable {U u : ℕ} (ts : List (Groups.Group p U)) (room : G2WaitCommit.Room (C7R4CommonRead.w m q+4) u L)
local notation "net" => C7R9Handoff.program (s:=s) D work m code
local notation "X" => Coupled.logical code (packet d (C7R9Tap.data n fs rfl b v (c::z)))
local notation "go" => C7DeployedLayout.run L (fullRows ts fit net room) eps K hp fs start raw
local notation "domain" => Legal L (frontRows ts fit net room) (G2WaitCommit.commit U fit net room)
  eps K hp fs start raw
local notation "ex" => Execution D work m code fit eps K hp fs old start raw rfl C t b c v z
local notation "carrier" => Initialization.slot (C7SameNetworkBoot.layout d).base 0

/-- Window on the clock-permuted table. This includes all old KV
observations through the handoff, using the same seed and target rows. -/
def Segment (j : ℕ) : Prop :=
  RunOK d X j ∧ G2WaitCommit.Before ts room fit net eps K hp fs start raw (t+2+j) ∧
  (∀ i ≤ j, 0 < (go (t+2+i)).hidden (.inl (Initialization.slot L.base 0)) ∧
    ∀ l, reads L (go (t+2+i)).hidden (callerAt fit l) (X i l)) ∧
  (∀ (R : ℝ), 1 ≤ R → ∀ i, t+2 ≤ i → i < t+2+j → domain R i) ∧
  (X (j+1) carrier=1 → ∀ (R : ℝ), 1 ≤ R → ∀ i, t+2 ≤ i → i ≤ t+2+j → domain R i)

local notation "actual" => Segment (D:=D) (work:=work) (m:=m) (code:=code) (fit:=fit)
  (eps:=eps) (K:=K) (hp:=hp) P (start:=start) (raw:=raw)
  (t:=t) (b:=b) (c:=c) (v:=v) (z:=z) ts room

theorem segment (passive : Passive room ts) (hK : 0<K) (e : ex)
    {j : ℕ} (ok : RunOK d X j) : actual j := by
  have live := fun i hi => (ok.1 i hi).1
  have seg := G2WaitCommit.caller_path hK e j live ok.2
  have pre := (G2WaitCommit.continue_caller ts room passive hK e j live ok.2).1
  have path := (waiting_path hK e j (fun i hi => live i hi.le) ok.2).2
  have frameAt (i : ℕ) (hi : i ≤ j) :
      SameFrame (move fit) (stored d (X i) 0)
        (C7R9Network.run net eps K hp fs old raw (t+2+i)).hidden (go (t+2+i)).hidden := by
    have views := e.follow_idle hK i (fun l hl => live l (hl.le.trans hi))
      (fun l hl => (ok.1 l (hl.le.trans hi)).2.1)
    exact (G2WaitCommit.mirror_on ts room fit net eps K hp fs start raw
      passive hK seg (t+2+i) (by omega)).frame views
  have legal (R : ℝ) (hr : 1 ≤ R) (i : ℕ) (hi : i ≤ j)
      (unit' : X (i+1) carrier=1) : domain R (t+2+i) := by
    obtain ⟨a,pos,input⟩ := (frameAt i hi).2
    obtain ⟨li,low,res⟩ := ok.1 i hi
    obtain ⟨ready,off,unit,box⟩ := lifted_idle fit li res
    obtain ⟨_,⟨one,accept,target,_⟩,_⟩ := path i hi
    have quiet := silent_stored fit (X i) 0 (by rw [one]; norm_num) accept target
    have dormant := dormant_push fit _ ((low_stored_iff d (X i) 0).mpr low)
    unfold C7DeployedLayout.run at input
    rw [G2WaitCommit.full_network] at input
    refine idle_legal L _ _ eps K hp fs start raw pos input unit ready
      (fun l => (box l).trans hr) off ?_
    change Groups.run (fullRows ts fit net room) (lifted fit (X i)) (Initialization.slot L.base 0)=1
    have step := lifted_step fit ts.length net (C7R9Handoff.high D work m code) li low
    rw [G2TargetPrefix.full_run] at step
    rw [G2WaitCommit.full_run ts fit net room passive (lifted fit (X i)) dormant quiet (G2TargetPrefix.free_push fit _),
      step]
    unfold lifted
    rw [←G2TerminalTransport.moved_carrier fit,push_image]
    exact (C7R9Network.lower (Groups.run code (X i)) 0 carrier).trans unit'
  have early (R : ℝ) (hr : 1 ≤ R) (i : ℕ) (lo : t+2 ≤ i) (hi : i < t+2+j) : domain R i := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le lo
    exact legal R hr k (by omega) (path (k+1) (by omega)).2.1.1
  refine ⟨ok,pre,?_,early,?_⟩
  · intro i hi
    exact caller_read fit _ 0 (frameAt i hi) (path i hi).2.1.1
  · intro unit R hr i lo hi
    rcases hi.eq_or_lt with rfl|lt
    · exact legal R hr _ le_rfl unit
    · exact early R hr i lo lt

open LoaderPrefixBudget (positionBudget prefixWidth)
open G5SharpLoadTime (logN)
open F4ReciprocalBitStream (frame valueLE)
open ConstantParserPrefixCost (binary)
open C7RecoveredLengthRecords (payload)
open G3SetupTape (stopPort resultPort)
open Switch
variable {r : ℕ} (cap : Space (C7R4CommonRead.w m q+4) G3SetupTape.a)
    (after : List (Groups.Group (base (C7R4CommonRead.w m q+4)) r))
local notation "gate" => tag d cap.safe 1
local notation "vals" => C7R9Tap.data n fs rfl b v (c::z)
local notation "matchTable" =>
  (∀ x, Groups.run code x=Groups.run (fullTable cap stopPort G3SetupTape.rows after) x)

/-- The receipt on the actual WAIT-compatible table. The last setup action
and the first consumer action have different owners. -/
def Entry : Prop :=
  ∃ k y T, k+1 ≤ 6000*(P.sigma+logN n+2)^2 ∧
    valueLE (true::y).reverse = positionBudget (n+2) P.sigma ∧ valueLE (c::z).reverse=n ∧
    AtSetup cap.safe vals (X (k+2)) (true::y) ∧
    0<T ∧ T ≤ G3SetupTape.ticks P.fields.width n P.sigma ∧
    T ≤ G3SetupTape.factor P.fields.width * prefixWidth (n+2) P.sigma ^ 8 ∧
    T ≤ G3SetupTape.fixedFactor P.fields.width P.sigma * (n+2)^6 * logN n ∧
    let j := k+3+T
    let w := X j
    actual j ∧ w gate=1 ∧ w (opened cap)=1 ∧ w (sent cap)=1 ∧
    (∀ i : Fin (base d), i.val < B ∨ B+2+G3SetupTape.a ≤ i.val → w i = X (k+2) i) ∧
    (∀ i, i ≤ T → X (k+3+i) ∘ localAt cap =
      G3SetupTape.orbit (G3SetupTape.entry P.fields.width P.sigma
        (c::z) (true::y) (payload (n+2))) i) ∧
    (∀ i<T, X (k+3+i) (localAt cap stopPort)=0) ∧
    w ∘ localAt cap = G3SetupTape.done P.fields.width n P.sigma (c::z) (true::y) ∧
    (∀ i, let word := Stack.encode (frame (binary (G3SetupTape.output P.fields.width n P.sigma i)))
          w (localAt cap (resultPort i)) = word ∧
          reads L (go (t+2+j)).hidden (callerAt fit (localAt cap (resultPort i))) word) ∧
    (Stable (init d) gate 1 after w → Stable (init d) (sent cap) 1 after w →
      X (j+1) = Groups.run after w) ∧
    4*(n+2+(t+2+j)) ≤ positionBudget (n+2) P.sigma ∧
    (∀ bill : ReferenceLoaderCost.Timing n,
      let u := elapsed P bill t k T 0
      u.parseConstants + u.recoverLength + u.writeBudget + (2+T) = t+2+j ∧
      u.writeBudget ≤ 6001*(P.sigma+logN n+2)^2 ∧ u.setup=2+T ∧ u.setup ≤ G5SharpLoadTime.extra P n)

local notation "entryNow" => Entry (D:=D) (work:=work) (m:=m) (code:=code) (fit:=fit)
  (eps:=eps) (K:=K) (hp:=hp) P (start:=start) (raw:=raw)
  (t:=t) (b:=b) (c:=c) (v:=v) (z:=z) ts room cap after

/-- Extract only logical facts and clocks from the common table.
Re-establish all physical reads on the new rows. -/
theorem positive (passive : Passive room ts) (hK : 0<K) (e : ex)
    (eq : matchTable) (hn : 0<n) (pos : 0<P.fields.width)
    (coeff : initFactor P.fields ≤ P.init)
    (stage : G3SetupTape.factor P.fields.width + 2 ≤ P.stage) (enable : 1 ≤ P.setup)
    (rate : G3SetupTape.fixedFactor P.fields.width P.sigma + 2 ≤ P.rate)
    (publication : t+3 ≤ ConstantParserPrefixCost.parserTicks P.payloads +
      (C7R7Loader.publicationCoefficient+2)*C7R5Sizes.L (n+2)^5) : entryNow := by
  have prev := full_positive ts.length P.fields P.sigma cap stopPort G3SetupTape.rows after eq hK e hn
  obtain ⟨k,y,T,write,V,N,state,posT,upper,coarse,fine,prior,on_,started,stop,keep,
    trace,zero,final,results,next,margin,bill⟩ :=
    first_round_entry ts.length P cap after prev hn pos coeff stage enable rate publication
  have actualRun := segment P ts room passive hK e prior.1
  refine ⟨k,y,T,write,V,N,state,posT,upper,coarse,fine,actualRun,on_,started,stop,keep,
    trace,zero,final,?_,next,margin,bill⟩
  intro i
  refine ⟨(results i).1,?_⟩
  have r := (actualRun.2.2.1 _ le_rfl).2 (localAt cap (resultPort i))
  rw [(results i).1] at r
  exact r

/-- No positive-branch timing is charged on the empty word. -/
def Bypass : Prop :=
  actual 1 ∧ X 2 = flare d ∧
  (∀ i : Fin 35, reads L (go (t+3)).hidden (NoPELayout.digital L (i.castLE fit.digital)) 0) ∧
  G2WaitCommit.Pulse ts room fit net eps K hp fs start raw (t+3) ∧
  (∀ (R : ℝ), 1 ≤ R → ∀ i, t+2 ≤ i → i ≤ t+3 → domain R i) ∧
  ∀ u : ReferenceLoaderCost.Timing 0, let bill := clock P u t 0
    bill.writeBudget = 0 ∧ bill.setup = 0 ∧ bill.emptyCleanup = 2 ∧
    bill.parseConstants + bill.recoverLength + bill.emptyCleanup = t+3

local notation "bypassNow" => Bypass (D:=D) (work:=work) (m:=m) (code:=code) (fit:=fit)
  (eps:=eps) (K:=K) (hp:=hp) P (start:=start) (raw:=raw)
  (t:=t) (b:=b) (c:=c) (v:=v) (z:=z) ts room

theorem zero (passive : Passive room ts) (hK : 0<K) (e : ex) (eq : matchTable)
    (hn : n=0) : bypassNow := by
  obtain ⟨wnd,eq1,_,_,_,_,cost⟩ :=
    full_empty ts.length P.fields P.sigma cap stopPort G3SetupTape.rows after eq hK e hn
  change X 1 = outer d cap.safe (cleared d vals) at eq1
  have ok := wnd.1
  have run := segment P ts room passive hK e ok
  have eq2 : Groups.run code (X 1)=flare d := by
    rw [eq1,eq,fullTable,schedule]
    have orig := C7R9Tap.entry d n fs rfl b v (c::z)
    exact routing_empty _ _ vals rfl orig (G2TerminalTransport.ready_exit d cap.safe vals rfl orig).box
  have cp := G2WaitCommit.continue_caller ts room passive hK e
  have pulse := G2WaitCommit.caller_pulse ts room cp 1 (fun i hi => (ok.1 i hi).1) ok.2 eq2
  have unit : X 2 carrier=1 := (congrFun eq2 carrier).trans (if_pos (Or.inl rfl))
  refine ⟨run,eq2,?_,pulse,run.2.2.2.2 unit,cost P rfl rfl⟩
  intro i
  have port := (run.2.2.1 1 le_rfl).2
  rw [eq1] at port
  have obs := port (NoPELayout.digital (C7R9ReadyLayout.layout d) i)
  have loc : callerAt fit (NoPELayout.digital (C7R9ReadyLayout.layout d) i) =
      NoPELayout.digital L (i.castLE fit.digital) := move_digital fit i
  rw [loc,show outer d cap.safe (cleared d vals) (NoPELayout.digital (C7R9ReadyLayout.layout d) i) = _
    from outer_digital d cap.safe _ i,cleared_data d vals _ (by change 34 ≤ 34+i.val;omega)] at obs
  exact obs

end Interval
end
end Coconut.G5DeployedSetup.OnWait

namespace Coconut.G5DeployedSetup.OnWait
open FiniteCircuit C7FixedTrialToRecords C7SameNetworkBoot C7R9ReadyLayout
open C7R9Tap (base)
open C7R9Network (Live stored width HighRow)
open C7DeployedLayout G2DeployedParameters
open G2TargetPrefix (fullRows frontRows)
open PostC7BudgetSetup.BudgetTape
open G2TerminalTransport (commit)
open G2ExitCarrierBound (Legal idle_legal)
open ConstantParserPrefixCost (sixPayloads)
set_option maxRecDepth 10000
set_option maxHeartbeats 900000
set_option quotPrecheck false

open C7R7BinaryPublish (rawWidth nativeBody radius engineWidth)
open C7R6Recirculate (ports)
open C7R7Loader (publicationCoefficient)
open C7R6ThresholdProgram (program)
open C7R7ThresholdNative (entry inputPort outputPort)
open ConstantParserPrefixCost (parserTicks)

section Billing
variable {q k : ℕ} (prog : C7R6StackTable.Program q 2 k) (st : Fin q) (pin pout : Fin k)
local notation "body" => nativeBody prog st pin pout
local notation "ops" => C7R8Retire.rows body radius

theorem charge (checked : C7R8Wide.Dispatch prog st pin pout publicationCoefficient)
    {m s n t : ℕ} {next : List (Groups.Group (base (rawWidth q k m+4)) s)}
    {eps K : ℚ} {hp : 0<eps} {fs : List (List Bool)} {hf : fs.length=6}
    {old : Phys (width (rawWidth q k m+4))} {raw : Fin n → Bool}
    {b c : Bool} {v z : List Bool} (hK : 0<K)
    (receipt : C7R9Handoff.Result (ports body) ops m next eps K hp fs old raw hf
      publicationCoefficient t b c v z) :
    t+1 ≤ parserTicks fs + publicationCoefficient * C7R5Sizes.L (n+2)^5 := by
  have path := checked n m eps K hp hK fs hf 0 raw
  by_cases hn : n≤1
  · rw [if_pos hn] at path
    have other := C7R9Loader.short body radius m next eps K hp fs old raw hK hf
      publicationCoefficient hn path.1 path.2
    have order : t ≤ parserTicks fs := by
      by_contra! later
      exact zero_ne_one ((receipt.quiet _ later).symm.trans other.published.ordinary)
    exact (Nat.succ_le_succ order).trans path.1.2.1
  rw [if_neg hn] at path
  obtain ⟨tr,e,live⟩ := path
  obtain ⟨_,_,_,_,_,_,other⟩ := C7R9Loader.long body radius m next eps K hp fs old raw
    hK hf (by omega) (C7R7BinaryPublish.engine_room q k) tr e publicationCoefficient live
  have order : t ≤ parserTicks fs+e+C7R5WriterTiming.writerDelay n := by
    by_contra! later
    exact zero_ne_one ((receipt.quiet _ later).symm.trans other.published.ordinary)
  exact (Nat.succ_le_succ order).trans live.2.2.2.2.2.2.1

def Parse : Prop := ∀
    {m s n t : ℕ} {next : List (Groups.Group (base (rawWidth q k m+4)) s)}
    {eps K : ℚ} {hp : 0<eps} {fs : List (List Bool)} {hf : fs.length=6}
    {old : Phys (width (rawWidth q k m+4))} {raw : Fin n → Bool}
    {b c : Bool} {v z : List Bool} (_hK : 0<K)
    (_receipt : C7R9Handoff.Result (ports body) ops m next eps K hp fs old raw hf
      publicationCoefficient t b c v z),
    t+1 ≤ parserTicks fs + publicationCoefficient * C7R5Sizes.L (n+2)^5

theorem parse_of_dispatch (checked : C7R8Wide.Dispatch prog st pin pout publicationCoefficient) :
    Parse prog st pin pout := by
  intro m s n t next eps K hp fs hf old raw b c v z hK receipt
  exact charge prog st pin pout checked hK receipt

end Billing

/-- Apply to the same publication's reference receipt. -/
theorem parse_cost : Parse program entry inputPort outputPort :=
  parse_of_dispatch program entry inputPort outputPort C7R8Wide.from_empty_kv

section Native
variable {q k : ℕ} (prog : C7R6StackTable.Program q 2 k) (st : Fin q) (pin pout : Fin k)
local notation "body" => nativeBody prog st pin pout
local notation "ops" => C7R8Retire.rows body radius

/-- One choice of caller and WAIT-compatible target before the word.
The target can contain any fixed prefix of blank groups. -/
def Deployment : Prop :=
  ∀ (m : ℕ) {r : ℕ} (cap : Space (rawWidth q k m+4) G3SetupTape.a)
    (after : List (Groups.Group (base (rawWidth q k m+4)) r))
    {p : ℕ} (L : NoPELayout.Layout p) (fit : Fits (rawWidth q k m+4) L)
    {U N : ℕ} (ts : List (Groups.Group p U)) (room : G2WaitCommit.Room (rawWidth q k m+4) N L)
    (eps : ℚ) (hp : 0<eps) (costs : Costs),
    G2WaitCommit.Passive room ts →
    let code := fullTable cap G3SetupTape.stopPort G3SetupTape.rows after
    let net := C7R9Handoff.program (ports body) ops m code
    let G := ts.length+G2DeployedParameters.groups net
    let fixedCosts := reserveSetup costs p G eps
    let P := config fixedCosts p G eps
    let K : ℚ := gain eps
    G2WaitCommit.Fixed ts room fit net eps hp fixedCosts ∧
    ∀ (old : Phys (width (rawWidth q k m+4))) (start : Phys p) (n : ℕ) (raw : Fin n → Bool),
      ∃ t b c v z,
        G2WaitCommit.Publication (m:=m) ts room (ports body) ops code fit eps K hp P.payloads
          old start raw rfl publicationCoefficient t b c v z ∧
        G2WaitCommit.Continuation (m:=m) ts room (ports body) ops code fit eps K hp P.payloads
          start raw rfl t b c v z ∧
        t+1 ≤ parserTicks P.payloads + publicationCoefficient * C7R5Sizes.L (n+2)^5 ∧
        (n=0 → Bypass (D:=ports body) (work:=ops) (m:=m) (code:=code) (fit:=fit)
          (eps:=eps) (K:=K) (hp:=hp) P (start:=start) (raw:=raw)
          (t:=t) (b:=b) (c:=c) (v:=v) (z:=z) ts room) ∧
        (0<n → c=true ∧ Entry (D:=ports body) (work:=ops) (m:=m) (code:=code) (fit:=fit)
          (eps:=eps) (K:=K) (hp:=hp) P (start:=start) (raw:=raw)
          (t:=t) (b:=b) (c:=c) (v:=v) (z:=z) ts room cap after)

theorem deploy (src : G2WaitCommit.WithPrefix prog st pin pout)
    (parse : Parse prog st pin pout) : Deployment prog st pin pout := by
  intro m r cap after p L fit U N ts room eps hp costs passive code net G fixedCosts P K
  obtain ⟨frozen,startRun⟩ := src m _ code L fit ts room eps hp fixedCosts passive
  refine ⟨frozen,?_⟩
  intro old start n raw
  obtain ⟨t,b,c,v,z,pub,_,continue_,_,small,long⟩ := startRun old start n raw
  have hK : 0<K := Nat.cast_pos.mpr (gain_pos eps hp)
  have e := execute (ports body) ops m code fit eps K hp P.payloads old start raw rfl
    publicationCoefficient t b c v z hK pub.reference
  refine ⟨t,b,c,v,z,pub,continue_,parse hK pub.reference,?_,?_⟩
  · exact zero P ts room cap after passive hK e (fun _ => rfl)
  intro hn
  obtain ⟨init,stage,on_,_,rate⟩ := reserveSetup_spec costs p G eps
  have pos : 0<P.fields.width := (by decide : 0<6).trans_le frozen.large
  refine ⟨?_,positive P ts room cap after passive hK e (fun _ => rfl) hn pos init.ge stage on_ rate pub.cost⟩
  -- Only the decoded logical digit crosses this comparison. The two
  -- networks observe their own banks through the common reference.
  have reference := G2TargetPrefix.publish ts.length hK e (G2TargetPrefix.release_path e)
  apply native_head reference small _ hn
  intro two
  obtain ⟨tr,e₀,clock,walk,count⟩ := long two
  refine ⟨tr,e₀,clock,?_,count⟩
  apply walk.congr_on
  intro j _ hj
  have cut : j ≤ t := by omega
  exact (reference.bank_eq j cut).trans (pub.bank_eq j cut).symm

end Native

theorem from_word : Deployment program entry inputPort outputPort :=
  deploy program entry inputPort outputPort G2WaitCommit.from_empty_kv_with parse_cost

end Coconut.G5DeployedSetup.OnWait

/-! ## Executable dimensions and schedule coefficients -/

namespace Coconut.G5DeployedSetup
open FiniteCircuit C7FixedTrialToRecords C7SameNetworkBoot C7R9ReadyLayout
open C7R9Tap (base)
open C7R9Network (Live stored width HighRow)
open C7DeployedLayout G2DeployedParameters
open G2TargetPrefix (fullRows frontRows)
open PostC7BudgetSetup.BudgetTape
open G2TerminalTransport (commit)
open G2ExitCarrierBound (Legal idle_legal)
open ConstantParserPrefixCost (sixPayloads)
set_option maxRecDepth 950
set_option maxHeartbeats 180000
set_option quotPrecheck false

open C7R7BinaryPublish (rawWidth nativeBody radius)
open C7R6Recirculate (ports)
namespace Effective

open Turing.PartrecToTM2
def alphabetSize : ℕ := 2*(4+1)^4

theorem alphabet_eq : C7Round2JoinEndpoints.M = alphabetSize := by
  let key : K' ≃ Fin 4 :=
    ⟨fun x => match x with | .main => 0 | .rev => 1 | .aux => 2 | .stack => 3,
      ![K'.main,.rev,.aux,.stack], by intro x; cases x <;> rfl,
      by intro i; fin_cases i <;> rfl⟩
  let sym : Γ' ≃ Fin 4 :=
    ⟨fun x => match x with | .consₗ => 0 | .cons => 1 | .bit0 => 2 | .bit1 => 3,
      ![Γ'.consₗ,.cons,.bit0,.bit1], by intro x; cases x <;> rfl,
      by intro i; fin_cases i <;> rfl⟩
  let e : ThresholdMachine.Alphabet ≃ Bool × (Fin 4 → Option (Fin 4)) :=
    Equiv.prodCongr (Equiv.refl Bool) (Equiv.arrowCongr key (Equiv.optionCongr sym))
  have first : C7Round2JoinEndpoints.M = Nat.card ThresholdMachine.Alphabet :=
    (@Nat.card_eq_fintype_card _ ThresholdMachine.alphabetFinite).symm
  refine first.trans ((Nat.card_congr e).trans ?_)
  rw [Nat.card_prod,Nat.card_fun,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card,Fintype.card_bool,Fintype.card_option,Fintype.card_fin]
  rfl

def engineFor (q k alphabet : ℕ) :=
  C7R7BinaryLap.Micro q k + 1 + 7 + 7 + R2Capture.Q + 7 +
    C7R6StackTable.width C7R6EndpointProgram.Q alphabet C7R6EndpointProgram.K + 7 +
    C7R2Decode.dim

def narrowFor (q k pad alphabet : ℕ) :=
  C7R4CommonRead.w pad (C7CycleReset.width (engineFor q k alphabet) 7) + 4

theorem narrowFor_eq (q k pad : ℕ) :
    narrowFor q k pad alphabetSize = rawWidth q k pad + 4 :=
  congrArg (narrowFor q k pad) alphabet_eq.symm

def narrow (pad : ℕ) := narrowFor C7R6ThresholdProgram.Q C7R6ThresholdProgram.K pad alphabetSize

theorem narrow_eq (pad : ℕ) :
    narrow pad = rawWidth C7R6ThresholdProgram.Q C7R6ThresholdProgram.K pad + 4 :=
  narrowFor_eq _ _ _

set_option maxHeartbeats 430000
set_option maxRecDepth 4500

theorem arm_depth {d : ℕ} (room : SafeRoom d) :
    (G2TerminalTransport.armedRows d room).length=10 := rfl

theorem table_depth {d r : ℕ} (room : Space d G3SetupTape.a)
    (after : List (Groups.Group (base d) r)) :
    (fullTable room G3SetupTape.stopPort G3SetupTape.rows after).length =
      max 10 after.length := by
  simp only [fullTable,schedule,routing,Switch.size,Switch.depth,localCode,
    arithmetic,liftedRows,List.length_map,List.length_append,List.length_cons,
    List.length_nil,G3SetupTape.rows_length,arm_depth,← max_assoc]
  rfl

theorem native_table_depth {q s : ℕ} (pad : ℕ) (work : List (Groups.Group q s))
    (ar : Fin 7 → Fin q) :
    (C7R4CommonRead.table pad work ar).length=work.length+40 := by
  simp only [C7R4CommonRead.table,C7R4ArchiveWriter.rows,C7R2Terminal.joined,
    C7R2Terminal.source,C7R4ArchiveWriter.clipRows,C7R4CycleEntry.rows,R2Join.program,
    Transfer.join,GateReplay.sourceRows,List.length_cons,List.length_nil,
    List.length_append,List.length_map]
  have parser : (Coupled.leftRows pad).length=29 := rfl
  rw [parser]
  simp only [show (Round2Output.program Round2Output.coordinates Round2Output.neurons
    Round2Output.publicNeurons).length=3 from rfl]
  omega

theorem retire_depth {d h : ℕ} (body : C7R6Recirculate.Body d h) (M : ℕ) :
    (C7R8Retire.rows body M).length=body.groups.length+5 := by
  simp only [C7R8Retire.rows,C7R4Park.rows,C7CycleRepeat.rows,C7CycleRepeat.working,
    C7CycleReset.rows,List.length_cons,List.length_nil,List.length_append,List.length_map]

theorem scan_depth {p s : ℕ} (F : C7R6EndpointLap.Front p s) :
    (C7R6EndpointLap.body F).groups.length = F.gs.length + 38 := by
  change (C7R6EndpointLap.scan F.io F.gs).length=_
  simp only [C7R6EndpointLap.scan,C7R6StackAdapter.scanned,
    C7R6StackAdapter.installed,C7R6NativeBackend.attached,R2Join.program,Transfer.join,
    GateReplay.sourceRows,List.length_cons,List.length_nil,List.length_append,List.length_map]
  have stack : (C7R6StackTable.groups (C7R6EndpointProgram.program C7R6EndpointProgram.native)).length=3 := rfl
  have decode : (C7R2Decode.groups C7R2Decode.layout Unpack.mainOf).length=27 := rfl
  rw [stack,decode]
  omega

theorem body_depth {q k : ℕ} (prog : C7R6StackTable.Program q 2 k)
    (st : Fin q) (pin pout : Fin k) (pad : ℕ) :
    let body := nativeBody prog st pin pout
    (C7R4CommonRead.table pad (C7R8Retire.rows body radius) (ports body).archive).length=174 := by
  intro body
  rw [native_table_depth,retire_depth]
  unfold body nativeBody
  rw [scan_depth]
  have front : (C7R7BinaryLap.front prog st pin pout).gs.length=91 := by
    change (R2Reserialize.rows _ _ _).length=91
    simp only [R2Reserialize.rows,Transfer.join,R2Reserialize.source,GateReplay.sourceRows,
      List.length_append,List.length_map,List.length_cons,List.length_nil]
    have endp : (C7Round2JoinEndpoints.program R2Capture.addr).length=34 := rfl
    rw [endp]
    rfl
  rw [front]

theorem caller_depth {q h s : ℕ} (D : C7R6SearchBank.Ports q) (work : List (Groups.Group q h))
    (pad : ℕ) (next : List (Groups.Group (base (C7R4CommonRead.w pad q+4)) s)) :
    groups (C7R9Handoff.program D work pad next) =
      (C7R4CommonRead.table pad work D.archive).length + 11 + next.length := by
  simp only [G2DeployedParameters.groups,C7R9Network.original,C7R9Handoff.program,C7R8RestoredReader.rows,
    C7R8DualPayload.rows,C7SameNetworkBoot.groups,List.length_cons,List.length_append,
    List.length_nil,List.length_map]
  have boot (n b : ℕ) (L : BootTransition.Layout b) :
      (bootGroups n L).length = 4 := rfl
  rw [boot]
  omega

theorem native_depth {q k : ℕ} (prog : C7R6StackTable.Program q 2 k)
    (st : Fin q) (pin pout : Fin k) (pad : ℕ) {s : ℕ}
    (next : List (Groups.Group (base (rawWidth q k pad+4)) s)) :
    let body := nativeBody prog st pin pout
    groups (C7R9Handoff.program (ports body) (C7R8Retire.rows body radius) pad next) =
      185 + next.length := by
  intro body
  exact (caller_depth _ _ _ next).trans
    (congrArg (fun u => u+11+next.length) (body_depth prog st pin pout pad))

/-- Finite sizes from the fixed caller, independent of the input word.
The initial allowance is determined by the layout and is not an argument.
An additional fixed cost for a downstream consumer does not change the
G.3 projection. -/
structure Profile where
  extra : ℕ
  reserved : ℕ
  successor : ℕ
  stage : ℕ
  setup : ℕ
  close : ℕ
  rate : ℕ

def padding (f : Profile) := B+2+G3SetupTape.a+(2+f.extra)

/-- Five work cells for the clock permutation precede the buffered target. -/
def shape (q m : ℕ) : Shape :=
  G2WaitCommit.readyShape (Shape.forStates (max 1 q) (le_max_left _ _)) (MachineCircuit.width q m)

def root (f : Profile) (q m : ℕ) := rootBound (narrow (padding f)) (shape q m)

def physicalWidth (f : Profile) (q m : ℕ) := root f q m * root f q m

def ordinaryCount (f : Profile) := f.reserved+(185 + max 10 f.successor)

/-- This coefficient is selected before the exponent search. The second
tape uses the same width as the eight-field tape. -/
def rough (f : Profile) (p : ℕ) : Costs :=
  ⟨0,max f.stage (71*G3SetupTape.factor p+2),f.setup,f.close,0⟩

def coarse (f : Profile) (p G : ℕ) (eps : ℚ) : Costs :=
  reserveSetup (rough f p) p G eps

/-- Only rate sees the selected exponent. -/
def costs (f : Profile) (p G : ℕ) (eps : ℚ) : Costs :=
  let σ := LoaderBudgetSearch.firstBudgetExponent (coarse f p G eps).budgetCoefficient
  {rough f p with rate := max f.rate (71*G3SetupTape.fixedFactor p σ+2)}

def scheduleFor (f : Profile) (p G : ℕ) (eps : ℚ) :=
  config (reserveSetup (costs f p G eps) p G eps) p G eps

def plan (f : Profile) (eps : ℚ) (q m : ℕ) :=
  let p := physicalWidth f q m
  let G := ordinaryCount f
  scheduleFor f p G eps

def boundFor (f : Profile) (eps : ℚ) (q m : ℕ) :=
  (plan f eps q m).D (physicalWidth f q m)

/-- The fixed setup prefix reserves six target groups, the two length
sharing cells and space under the ten-group dispatch. Its allowance
does not include the costs of later sampling or decoding. -/
def setupPrefix (h : ℕ) : Profile := ⟨1+G3SetupTape.Ratio.a,h+6,0,0,0,0,0⟩

def setupOnly : Profile := setupPrefix 0

def bound (eps : ℚ) (q m : ℕ) : ℕ := boundFor setupOnly eps q m

theorem plan_spec (f : Profile) (eps : ℚ) (q m : ℕ) :
    let p := physicalWidth f q m
    let G := ordinaryCount f
    let P := plan f eps q m
    let init := initFactor (fixed p (gain eps) G eps)
    let stage := max (max f.stage (71*G3SetupTape.factor p+2)) (G3SetupTape.factor p+2)
    let setup := max f.setup 1
    let D := init+(setup+f.close+1)*stage+1
    let σ := LoaderBudgetSearch.firstBudgetExponent D
    P.init=init ∧ P.stage=stage ∧ P.setup=setup ∧ P.close=f.close ∧
    P.fields=fixed p (gain eps) G eps ∧ P.sigma=σ ∧
    P.payloads=G2DeployedParameters.fields p (gain eps) G eps σ ∧
    P.rate=max (max f.rate (71*G3SetupTape.fixedFactor p σ+2)) (max 6001 (G3SetupTape.fixedFactor p σ+2)) ∧
    P.D p=boundFor f eps q m := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem square (f : Profile) (q m : ℕ) (hq : 1 ≤ q) :
    let d := rawWidth C7R6ThresholdProgram.Q C7R6ThresholdProgram.K (padding f)+4
    let s := shape q m
    s.states=q ∧
    Space d G3SetupTape.a ∧ B+2+G3SetupTape.a+(2+f.extra) ≤ readerWidth d ∧
    ∃ hr : rootBound d s ≤ root f q m,
      let L := squareLayout d s (root f q m) hr
      Fits d L ∧ (5+(MachineCircuit.width q m+2))+(width d-205) ≤ NoPELayout.workCount L := by
  intro d s
  have enough := padded_space G3SetupTape.a (2+f.extra) C7R6ThresholdProgram.Q C7R6ThresholdProgram.K
  have hr : rootBound d s ≤ root f q m := by
    unfold root
    rw [narrow_eq]
  exact ⟨max_eq_right hq,enough.1,enough.2,hr,square_fits d s _ hr,
    G2WaitCommit.readySquare_room d (MachineCircuit.width q m)
      (Shape.forStates (max 1 q) (le_max_left _ _)) _ hr⟩

/-- Equality for the program actually encoded before prefill. Only list
lengths enter. No matrix evaluation or reduction of a real constant is used. -/
theorem installed_eq (f : Profile) (eps : ℚ) (q m : ℕ)
    {p : ℕ} (hp : p = physicalWidth f q m) {q₀ k : ℕ}
    (prog : C7R6StackTable.Program q₀ 2 k) (st : Fin q₀) (pin pout : Fin k)
    (pad : ℕ) {u r : ℕ} (ts : List (Groups.Group p u)) (ht : ts.length=f.reserved)
    (code : List (Groups.Group (base (rawWidth q₀ k pad+4)) r))
    (ha : code.length=max 10 f.successor) :
    let body := nativeBody prog st pin pout
    let net := C7R9Handoff.program (ports body) (C7R8Retire.rows body radius) pad code
    let G := ts.length+G2DeployedParameters.groups net
    let P := scheduleFor f p G eps
    P=plan f eps q m ∧ P.D p=boundFor f eps q m := by
  intro body net G P
  have count : G=ordinaryCount f := by
    unfold G
    rw [ht,show G2DeployedParameters.groups net = 185+code.length from
      native_depth prog st pin pout pad code]
    rw [ha]
    rfl
  have same : P=plan f eps q m := congrArg₂ (fun w z => scheduleFor f w z eps) hp count
  exact ⟨same,congrArg₂ G5SharpLoadTime.Program.D same hp⟩

/-- Specialization before inserting priority selectors. -/
theorem deployed_eq (f : Profile) (eps : ℚ) (q m : ℕ)
    {p : ℕ} (hp : p = physicalWidth f q m) {q₀ k : ℕ}
    (prog : C7R6StackTable.Program q₀ 2 k) (st : Fin q₀) (pin pout : Fin k)
    (pad : ℕ) {u r : ℕ} (ts : List (Groups.Group p u)) (ht : ts.length=f.reserved)
    (room : Space (rawWidth q₀ k pad+4) G3SetupTape.a)
    (after : List (Groups.Group (base (rawWidth q₀ k pad+4)) r))
    (ha : max 10 after.length=max 10 f.successor) :
    let body := nativeBody prog st pin pout
    let code := fullTable room G3SetupTape.stopPort G3SetupTape.rows after
    let net := C7R9Handoff.program (ports body) (C7R8Retire.rows body radius) pad code
    let G := ts.length+G2DeployedParameters.groups net
    let P := scheduleFor f p G eps
    P=plan f eps q m ∧ P.D p=boundFor f eps q m := by
  exact installed_eq f eps q m hp prog st pin pout pad ts ht
    (fullTable room G3SetupTape.stopPort G3SetupTape.rows after) ((table_depth room after).trans ha)

theorem pad_count (p u h : ℕ) (ts : List (Groups.Group p u)) (ht : ts.length=6) :
    (G2TargetPrefix.reserve p u h ++ ts).length = (setupPrefix h).reserved := by
  simp only [List.length_append,G2TargetPrefix.reserve,List.length_replicate,ht]
  rfl

theorem pair_arith (P : G5SharpLoadTime.Program) (n time A D : ℕ)
    (stage : A+2 ≤ P.stage) (rate : D+2 ≤ P.rate)
    (upper : time ≤ A * LoaderPrefixBudget.prefixWidth (n+2) P.sigma ^ 8)
    (fine : time ≤ D * (n+2)^6 * G5SharpLoadTime.logN n) :
    2+time ≤ P.stage * LoaderPrefixBudget.prefixWidth (n+2) P.sigma ^ 8 ∧
    2+time ≤ G5SharpLoadTime.extra P n := by
  constructor
  · let w := LoaderPrefixBudget.prefixWidth (n+2) P.sigma ^ 8
    have hw : 0<w := by unfold w LoaderPrefixBudget.prefixWidth; positivity
    have h := Nat.mul_le_mul_right w stage
    rw [Nat.add_mul] at h
    exact (Nat.add_comm _ _).le.trans ((Nat.add_le_add upper (Nat.le_mul_of_pos_right 2 hw)).trans h)
  · exact setup_rate P n time 0 D 0 rate fine (Nat.zero_le _)

/-- Rate of the two local tapes, including the two setup dispatches.
Any subsequent routing around the ratio tape is accounted separately. -/
theorem pair_cost_aux (P : G5SharpLoadTime.Program) (p n T R : ℕ)
    (stage : 71*G3SetupTape.factor p+2 ≤ P.stage)
    (rate : 71*G3SetupTape.fixedFactor p P.sigma+2 ≤ P.rate)
    (ht : T ≤ G3SetupTape.ticks p n P.sigma)
    (hr : R ≤ G3SetupTape.Ratio.ticks p n P.sigma) :
    2+(T+R) ≤ P.stage * LoaderPrefixBudget.prefixWidth (n+2) P.sigma ^ 8 ∧
    2+(T+R) ≤ G5SharpLoadTime.extra P n := by
  have b := G3SetupTape.Ratio.together p n P.sigma T R ht hr
  exact pair_arith P n (T+R) (71*G3SetupTape.factor p)
    (71*G3SetupTape.fixedFactor p P.sigma) stage rate b.1 b.2

theorem pair_cost (f : Profile) (eps : ℚ) (p G n T R : ℕ)
    (ht : T ≤ G3SetupTape.ticks p n (scheduleFor f p G eps).sigma)
    (hr : R ≤ G3SetupTape.Ratio.ticks p n (scheduleFor f p G eps).sigma) :
    let P := scheduleFor f p G eps
    2+(T+R) ≤ P.stage * LoaderPrefixBudget.prefixWidth (n+2) P.sigma ^ 8 ∧
    2+(T+R) ≤ G5SharpLoadTime.extra P n := by
  intro P
  have stage : 71*G3SetupTape.factor p+2 ≤ P.stage :=
    (le_max_right _ _).trans (le_max_left _ _)
  have rate : 71*G3SetupTape.fixedFactor p P.sigma+2 ≤ P.rate :=
    (le_max_right _ _).trans (le_max_left _ _)
  exact pair_cost_aux P p n T R stage rate ht hr

end Effective
end Coconut.G5DeployedSetup

/-! ## A uniform exponent for the coarse budget coefficient

Both the width and the **final** number of ordinary groups may vary.
The bound below ignores the fine rate, including its dependence on σ. -/
namespace Coconut.G5DeployedSetup.Effective
open G2DeployedParameters ConstantParserPrefixCost
set_option maxHeartbeats 650000

def initialConstant (eps : ℚ) :=
  1 + (37+3*((gain eps).log2+eps.num.natAbs.log2+eps.den.log2+2)) +
    32*(C7R7Loader.publicationCoefficient+2)+24000

def majorant (f : Profile) (eps : ℚ) :=
  initialConstant eps +
    (max f.setup 1+f.close+1) * max f.stage (71*G3SetupTape.factor 1+2) + 1

def exponent (f : Profile) (eps : ℚ) := (majorant f eps).log2+4

theorem initial_arith (c k a b u v z : ℕ) (hu : u≤z) (hv : v≤z) (hz : 1≤z) :
    1 + (22 + 3 * (u+1+(k+1+(v+1+(a+1+(b+1+0)))))) + 32*(c+2)+24000 ≤
    (1 + (37+3*(k+a+b+2)) + 32*(c+2)+24000) * z := by
  have paid := Nat.le_mul_of_pos_right (1 + (37+3*(k+a+b)) + 32*(c+2)+24000) hz
  rw [show 1 + (37+3*(k+a+b+2)) + 32*(c+2)+24000 =
    1 + (37+3*(k+a+b)) + 32*(c+2)+24000+6 by omega, Nat.add_mul]
  omega

theorem initial_le (eps : ℚ) (p G X : ℕ) (hp : p ≤ X) (hg : G ≤ X) (hx : 1≤X) :
    initFactor (fixed p (gain eps) G eps) ≤ initialConstant eps * X^3 := by
  have big : X ≤ X^3 := Nat.le_self_pow (by decide : 3≠0) _
  have pos : 1 ≤ X^3 := hx.trans big
  have a := (Nat.log2_le_self p).trans (hp.trans big)
  have b := (Nat.log2_le_self G).trans (hg.trans big)
  unfold initFactor
  simp only [parserBase,fixedPayloads,fixed,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,binary_length]
  exact initial_arith C7R7Loader.publicationCoefficient (gain eps).log2 eps.num.natAbs.log2
    eps.den.log2 _ _ _ a b pos

theorem factor_le (p X : ℕ) (hp : p ≤ X) (hx : 1 ≤ X) :
    G3SetupTape.factor p ≤ G3SetupTape.factor 1 * X^3 := by
  have small : 1026*(1+p) ≤ 1026*(1+1)*X := by omega
  have e := Nat.mul_le_mul_left (G3SetupTape.units (List.finRange 8) * 100)
    (Nat.pow_le_pow_left small 3)
  rw [mul_pow _ X,←Nat.mul_assoc _ _ (X^3)] at e
  unfold G3SetupTape.factor
  rw [Nat.add_mul,one_mul]
  exact Nat.add_le_add e (hx.trans (Nat.le_self_pow (by decide : 3≠0) _))

theorem coarse_poly (f : Profile) (eps : ℚ) (p G X : ℕ)
    (hp : p≤X) (hg : G≤X) (hx : 1≤X) :
    (reserveSetup (costs f p G eps) p G eps).budgetCoefficient ≤ majorant f eps * X^3 := by
  have pos : 1 ≤ X^3 := hx.trans (Nat.le_self_pow (by decide : 3≠0) _)
  have st : max (max f.stage (71*G3SetupTape.factor p+2)) (G3SetupTape.factor p+2) ≤
      max f.stage (71*G3SetupTape.factor 1+2) * X^3 := by
    have aux := Nat.mul_le_mul_right (X^3) (le_max_right f.stage (71*G3SetupTape.factor 1+2))
    rw [Nat.add_mul,Nat.mul_assoc] at aux
    have base := factor_le p X hp hx
    have pay := (Nat.le_mul_of_pos_right f.stage pos).trans
      (Nat.mul_le_mul_right (X^3) (le_max_left f.stage (71*G3SetupTape.factor 1+2)))
    omega
  unfold majorant
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc,one_mul]
  exact Nat.add_le_add (Nat.add_le_add (initial_le eps p G X hp hg hx)
    (Nat.mul_le_mul_left (max f.setup 1+f.close+1) st)) pos

/-- The cost argument of G.2's layout bound with any fixed additional
target prefix. The multiplier depends only on the fixed allowances
stage, setup and close and on ε. -/
theorem cost_bits (f : Profile) (eps : ℚ) (p G : ℕ) :
    (reserveSetup (costs f p G eps) p G eps).budgetCoefficient.log2 ≤
      exponent f eps * (Nat.clog 2 p + 4 + (G+2).log2) := by
  let w := Nat.clog 2 p + 4 + (G+2).log2
  have hw : 1≤w := by unfold w;omega
  have pw : p≤2^w := (Nat.le_pow_clog (by decide : 1<2) p).trans
    (Nat.pow_le_pow_right (by decide) (by unfold w; omega))
  have gw : G≤2^w := by
    have h : G+2 < 2^((G+2).log2+1) := Nat.lt_log2_self
    exact (show G ≤ 2^((G+2).log2+1) by omega).trans
      (Nat.pow_le_pow_right (by decide) (by unfold w;omega))
  let D := (reserveSetup (costs f p G eps) p G eps).budgetCoefficient
  have bound : D ≤ majorant f eps * (2^w)^3 := coarse_poly f eps p G _ pw gw (Nat.succ_le_of_lt (by positivity))
  have h := Nat.mul_lt_mul_of_pos_right (show majorant f eps < 2^((majorant f eps).log2+1) from Nat.lt_log2_self)
    (by positivity : 0 < (2^w)^3)
  rw [←pow_mul] at bound
  rw [←pow_mul,←pow_add] at h
  have le : (majorant f eps).log2+1 + w*3 ≤ exponent f eps*w := by
    have t := Nat.le_mul_of_pos_right ((majorant f eps).log2+1) hw
    unfold exponent
    rw [Nat.add_mul _ 1 w] at t
    rw [Nat.add_mul _ 4 w]
    omega
  have lt : D < 2^(exponent f eps*w) :=
    (bound.trans_lt h).trans_le (Nat.pow_le_pow_right (by decide) le)
  by_cases he : D=0
  · change D.log2 ≤ _
    rw [he]
    exact (Nat.log2_le_self 0).trans (Nat.zero_le _)
  change D.log2 ≤ exponent f eps * w
  exact (Nat.le_of_not_gt (fun hgt =>
    (Nat.not_le_of_gt lt) ((Nat.pow_le_pow_right (by decide : 0<2) hgt.le).trans
      (Nat.log2_self_le he))))

/-- Additional passive target rows change the recorded depth, but not
the multiplier used to select their number. -/
theorem setup_exponent (eps : ℚ) (h : ℕ) :
    exponent (setupPrefix h) eps = exponent setupOnly eps := rfl

end Coconut.G5DeployedSetup.Effective

/-! ## Setup under a priority selector for the three read phases -/

namespace Coconut.G5DeployedSetup.OnWait
open FiniteCircuit C7FixedTrialToRecords C7SameNetworkBoot C7R9ReadyLayout
open C7R9Tap (base)
open C7R9Network (Live stored width HighRow)
open C7DeployedLayout G2DeployedParameters
open G2WaitCommit (fullRows frontRows Passive Before Pulse)
open PostC7BudgetSetup.BudgetTape
open G2TerminalTransport (waiting_path silent_stored exitCell flare marker)
open G2ExitCarrierBound (Legal idle_legal)
open ConstantParserPrefixCost (sixPayloads)
set_option maxRecDepth 10000
set_option maxHeartbeats 900000
set_option quotPrecheck false

noncomputable section
open Switch ScaleBounds F4FixedFeedbackSchedule.NativeLayerPlan
open G2TerminalTransport (pulse_off armedRows waiting_caller)

section Branch
variable {d r s : ℕ}

def PC8 (x : Vec (base d)) : Prop :=
  ∀ i : Fin 9, x (control d i) = if i=8 then 1 else 0

/-- The routing theorem for the enclosing program only has to apply
on the actual frame, and the tested coordinates must remain available
at each strict prefix of the selected arm. -/
def Fallback (code : List (Groups.Group (base d) r))
    (other : List (Groups.Group (base d) s)) : Prop :=
  ∀ x, x (fixedSlot d 0)=1 → Bounded 1 x →
    x (control d 2)=0 → x (control d 3)=0 → x (control d 4)=0 →
    Stable (fixedSlot d 0) (control d 2) 0 other x →
    Stable (fixedSlot d 0) (control d 3) 0 other x →
    Stable (fixedSlot d 0) (control d 4) 0 other x →
    Groups.run code x=Groups.run other x

def OriginPhase {a : ℕ} (cap : Space d a) (x : Vec (base d)) : Prop :=
  (x (tag d cap.safe 0)=0 ∧ x (tag d cap.safe 1)=0) ∨
  (x (tag d cap.safe 1)=1 ∧ x (sent cap)=0 ∧
    (x (opened cap)=0 ∨ x (opened cap)=1))

/-- Only the primary carrier and the reserved read controls are tested. -/
def Tested (i : Fin (base d)) : Prop := i.val = 0 ∨ (27 ≤ i.val ∧ i.val ≤ 29)

section Decoder
variable (a : SafeRoom d)
local notation "f" => place d a.room

theorem caller_prefix (x : Vec (base d)) (i : Fin (base d)) (hi : Tested i)
    (j : ℕ) (hj : j < (callerRows d a).length) :
    Groups.run ((callerRows d a).take j) x i=x i := by
  unfold Tested at hi
  have outside : ¬∃ t, (f).reg t=i := by
    rintro ⟨t,e⟩
    have h : 206+t.val=i.val := congrArg Fin.val e
    omega
  have pre : Groups.eval (decPC d a) x i=x i := by
    change dot ((decPC d a).A i) x + dot ((decPC d a).D i) _ = _
    simp only [decPC,if_neg (by omega : i.val ≠ 26),if_neg (by omega : i.val ≠ 31),
      if_neg (by omega : i.val ≠ 32),if_neg (by omega : i.val ≠ 33),dot_zero,add_zero]
    have far (k : Fin 3) : i ≠ tag d a k := by
      intro e
      have h : i.val=206+W+k.val := congrArg Fin.val e
      omega
    simp [far]
  have commit (w : Vec (base d)) : Groups.eval (commitGroup d a.room) w i=w i := by
    change dot (basis i) w + dot ((commitGroup d a.room).D i) _ = _
    simp only [commitGroup,if_neg (by omega : ¬(i.val = 31 ∨ i.val = 58)),
      if_neg (by omega : i.val ≠ 32),if_neg (by omega : i.val ≠ 60),dot_zero,dot_basis,add_zero]
  have sensorFix (w : Vec (base d)) : Groups.eval (sensor f) w i=w i := by
    apply sensor_off
    intro e
    have eq : i.val=35 := congrArg Fin.val e
    omega
  have startFix (w : Vec (base d)) : Groups.eval (startGroup f) w i=w i := by
    have no : Function.extend (f).reg (fun j => PostC7BudgetSetup.BudgetTape.source f j + basis ((f).hdr 33)
        - basis ((f).hdr 35) - basis ((f).hdr 0)) (fun _ => 0) i = 0 := by
      simp [Function.extend,outside]
    change dot (jumpA f i) w + dot (basis i) (fun j => relu (dot ((startGroup f).C j) w)) = _
    rw [dot_basis]
    simp only [startGroup,jumpA,if_neg (by omega : i.val ≠ 32),if_neg (by omega : i.val ≠ 26),
      if_neg (by omega : ¬(33 ≤ i.val ∧ i.val ≤ 56)),if_neg (by omega : ¬(34 ≤ i.val ∧ i.val ≤ 56)),
      no,dot_basis,dot_zero,relu_of_nonpos (le_refl (0:ℝ)),add_zero]
  apply before_last (decPC d a) (encPC d a) (setupRows d a.room) x i pre _ j hj
  intro g hg w
  simp only [setupRows,suffix,List.mem_cons] at hg
  rcases hg with rfl|rfl|rfl|hg
  · rw [Round2Clock.pad_eval,commit]
  · rw [Round2Clock.pad_eval,sensorFix]
  · rw [Round2Clock.pad_eval,startFix]
  · obtain ⟨z,_,rfl⟩ := List.mem_map.mp hg
    exact (run_lifted (f).reg [z] w).2 i outside

theorem armed_prefix (x : Vec (base d)) (live : Live d x) (res : Reserved x)
    (off : x (tag d a 0)=0) (old : x (tag d a 1)=0) (i : Fin (base d)) (hi : Tested i) :
    Stable (init d) i (x i) (armedRows d a) x := by
  have one : x (init d)=1 := res _ (Or.inl rfl)
  have ordinary := quiet a x live res off
  intro j hj
  match j with
  | 0 => exact ⟨one,rfl⟩
  | 1 =>
    have ne : i≠exitCell d := by
      intro e
      have h : i.val=205 := congrArg Fin.val e
      unfold Tested at hi
      omega
    exact ⟨(pulse_off d a x (init d) (by
      intro e
      have bad : (6:ℕ)=205 := congrArg Fin.val e
      omega)).trans one,pulse_off d a x i ne⟩
  | j+2 =>
    have lt := Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj)
    rw [armedRows,List.take_succ_cons,List.take_succ_cons,Groups.run,Groups.run,ordinary]
    have initEq := before_marker a x (init d) (Or.inl rfl)
    exact ⟨(initEq old j lt).trans one,caller_prefix a x i hi j lt⟩

end Decoder

theorem guard_left {p : ℕ} (c f i : Fin p) (l : List (Groups.Group p r))
    (u : List (Groups.Group p s)) (x : Vec p) (box : Bounded 1 x)
    (hc : x c=1) (hf : x f=0) (st : Stable c f 0 l x)
    (inner : Stable c i (x i) l x) : Stable c i (x i) (fork c f l u) x := by
  intro k hk
  rw [size] at hk
  rw [left_prefix _ _ _ _ _ box hc hf st]
  exact pad_stable _ hc rfl inner k
    (by rwa [padded_length _ _ (show l.length ≤ depth l u from le_max_left _ _)])

theorem guard_right {p : ℕ} (c f i : Fin p) (l : List (Groups.Group p r))
    (u : List (Groups.Group p s)) (x : Vec p) (box : Bounded 1 x)
    (hc : x c=1) (hf : x f=1) (st : Stable c f 1 u x)
    (inner : Stable c i (x i) u x) : Stable c i (x i) (fork c f l u) x := by
  intro k hk
  rw [size] at hk
  rw [right_prefix _ _ _ _ _ box hc hf st]
  exact pad_stable _ hc rfl inner k
    (by rwa [padded_length _ _ (show u.length ≤ depth l u from le_max_right _ _)])

variable {a g : ℕ} (cap : Space d a) (done : Fin a)
    (core : List (Groups.Group a g)) (after : List (Groups.Group (base d) r))
local notation "arm" => fullTable cap done core after
local notation "gate" => tag d cap.safe 1

theorem protected_prefix (x : Vec (base d)) (live : Live d x) (res : Reserved x)
    (phase : OriginPhase cap x) (i : Fin (base d)) (hi : Tested i) :
    Stable (init d) i (x i) arm x := by
  have one : x (init d)=1 := res _ (Or.inl rfl)
  rcases phase with ⟨off,old⟩ | ⟨on_,low,bit⟩
  · have st := before_pulse cap.safe one old (by rw [quiet _ _ live res off]; exact ⟨one,old⟩)
    exact guard_left _ _ _ _ _ _ live.box one old st (armed_prefix cap.safe x live res off old i hi)
  let rows := arithmetic cap done core
  have localS (b : Fin (base d)) (hb : b.val≤B+1) :
      Stable (init d) b (x b) (localCode cap rows) x := by
    rcases bit with zero|high
    · have single (u : Fin (base d)) : Stable (init d) u (x u) [issue d a] x := by
        intro j hj
        have := show j=0 by simpa using hj
        subst j
        exact ⟨one,rfl⟩
      have st := single (opened cap)
      rw [zero] at st
      exact guard_left _ _ _ _ _ _ live.box one zero st (single b)
    · have st := arithmetic_stable cap done core x one (opened cap) (Nat.le_add_right B 1)
      rw [high] at st
      exact guard_right _ _ _ _ _ _ live.box one high st (arithmetic_stable cap done core x one b hb)
  have latch := localS (sent cap) le_rfl
  rw [low] at latch
  have go := localS gate (by change 206+W+1≤206+W+3+1;omega)
  rw [on_] at go
  have path := under_left (init d) (sent cap) gate (localCode cap rows) after x live.box one on_ low latch go
  have sm : i.val≤B+1 := by unfold Tested at hi; have := Bmin;omega
  exact guard_right _ _ _ _ _ _ live.box one on_ path
    (guard_left _ _ _ _ _ _ live.box one low latch (localS i sm))

theorem route_step {code : List (Groups.Group (base d) s)}
    (law : Fallback code arm)
    (x : Vec (base d)) (live : Live d x) (res : Reserved x)
    (pc : PC8 x) (phase : OriginPhase cap x) :
    Groups.run code x=Groups.run arm x := by
  have unit : x (fixedSlot d 0)=1 := live.ready.2.symm.trans (res (init d) (Or.inl rfl))
  have protectedAt := protected_prefix cap done core after x live res phase
  have seen (j : Fin 9) (h : Tested (control d j)) (hz : x (control d j)=0) :
      Stable (fixedSlot d 0) (control d j) 0 arm x :=
    fun i hi => ⟨(protectedAt (fixedSlot d 0) (Or.inl rfl) i hi).2.trans unit,(protectedAt _ h i hi).2.trans hz⟩
  exact law x unit live.box (pc 2) (pc 3) (pc 4)
    (seen 2 (Or.inr ⟨by change 27 ≤ 27; decide, by change 27 ≤ 29; decide⟩) (pc 2))
    (seen 3 (Or.inr ⟨by change 27 ≤ 28; decide, by change 28 ≤ 29; decide⟩) (pc 3))
    (seen 4 (Or.inr ⟨by change 27 ≤ 29; decide, by change 29 ≤ 29; decide⟩) (pc 4))

end Branch
end
end Coconut.G5DeployedSetup.OnWait

namespace Coconut.G5DeployedSetup.OnWait
open FiniteCircuit C7FixedTrialToRecords C7SameNetworkBoot C7R9ReadyLayout
open C7R9Tap (base)
open C7R9Network (Live stored width HighRow)
open C7DeployedLayout G2DeployedParameters
open G2WaitCommit (fullRows frontRows Passive Before Pulse)
open PostC7BudgetSetup.BudgetTape
open G2TerminalTransport (waiting_path silent_stored exitCell flare marker)
open G2ExitCarrierBound (Legal idle_legal)
open ConstantParserPrefixCost (sixPayloads)
set_option maxRecDepth 10000
set_option maxHeartbeats 900000
set_option quotPrecheck false

noncomputable section
open Switch
open G2TerminalTransport (waiting_caller)
open F4ReciprocalBitStream (frame valueLE)
open ConstantParserPrefixCost (binary)
open LoaderPrefixBudget (positionBudget)
open C7RecoveredLengthRecords (payload)

section Transfer
variable {d a g r s : ℕ} (cap : Space d a) (done : Fin a)
    (core : List (Groups.Group a g)) (after : List (Groups.Group (base d) r))
local notation "arm" => fullTable cap done core after
variable {code : List (Groups.Group (base d) s)}

/-- A pointwise law on boxed frames suffices. The logical trajectory
of the original arm is only compared up to the indicated cut. -/
theorem prefix_match {f : ℕ} {fallback : List (Groups.Group (base d) f)}
    (law : Fallback code arm) (rows : ∀ x, Groups.run fallback x=Groups.run arm x)
    (v : Vec (base d)) (j : ℕ)
    (ok : RunOK d (Coupled.logical fallback v) j)
    (pc : ∀ i ≤ j, PC8 (Coupled.logical fallback v i))
    (phase : ∀ i < j, OriginPhase cap (Coupled.logical fallback v i)) :
    (∀ i≤j, Coupled.logical code v i=Coupled.logical fallback v i) ∧
    RunOK d (Coupled.logical code v) j := by
  have eq (i : ℕ) (hi : i≤j) : Coupled.logical code v i=Coupled.logical fallback v i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      change Groups.run code (Coupled.logical code v i)=Groups.run fallback (Coupled.logical fallback v i)
      rw [ih (by omega)]
      obtain ⟨live,_,res⟩ := ok.1 i (by omega)
      exact (route_step cap done core after law _ live res (pc i (by omega)) (phase i hi)).trans
        (rows _).symm
  refine ⟨eq,?_,?_⟩
  · intro i hi
    rw [eq i hi]
    exact ok.1 i hi
  · intro i hi
    rw [eq i hi.le,eq _ hi]
    exact ok.2 i hi

end Transfer
end
end Coconut.G5DeployedSetup.OnWait

namespace Coconut.G5DeployedSetup.OnWait
open FiniteCircuit C7FixedTrialToRecords C7SameNetworkBoot C7R9ReadyLayout
open C7R9Tap (base)
open C7R9Network (Live stored width HighRow)
open C7DeployedLayout G2DeployedParameters
open G2WaitCommit (fullRows frontRows Passive Before Pulse)
open PostC7BudgetSetup.BudgetTape
open G2TerminalTransport (waiting_path silent_stored exitCell flare marker)
open G2ExitCarrierBound (Legal idle_legal)
open ConstantParserPrefixCost (sixPayloads)
set_option maxRecDepth 10000
set_option maxHeartbeats 900000
set_option quotPrecheck false

noncomputable section
theorem issue_frame {d a : ℕ} (x : Vec (base d)) (i : Fin (base d))
    (hi : B+2+a ≤ i.val) : Groups.eval (issue d a) x i = x i := by
  rw [issue_eval,if_neg (by omega),if_neg (by omega)]

theorem split_cost {u w t k T : ℕ}
    (paid : u+w+(2+T) = t+2+(k+3+T)) (hw : w=k+2) :
    u=t+1 := by omega

theorem outer_free {d a : ℕ} {v : Vec 13} {x : Vec (base d)} {y : List Bool}
    (s : SafeRoom d) (h : AtSetup s v x y)
    (i : Fin (base d)) (hi : B+2+a ≤ i.val) : x i=0 :=
  initial_empty s h i (by omega)

section LogicalRoute
open LoaderPrefixBudget (positionBudget)
open G5SharpLoadTime (logN)
open F4ReciprocalBitStream (frame valueLE)
open ConstantParserPrefixCost (binary)
open C7RecoveredLengthRecords (payload)
open Switch
open G2TerminalTransport (waiting_caller)

variable {n d a s g r : ℕ} (fields : ConstantParserPrefixCost.FixedFields) (σ : ℕ)
    {code : List (Groups.Group (base d) s)}
    {b c : Bool} {v z : List Bool} (cap : Space d a) (stop : Fin a)
    (core : List (Groups.Group a g)) (after : List (Groups.Group (base d) r))
local notation "fs" => sixPayloads fields σ
local notation "vals" => C7R9Tap.data n fs rfl b v (c::z)
local notation "gate" => tag d cap.safe 1
local notation "micro" => arithmetic cap stop core
local notation "arm" => fullTable cap stop core after
variable {f : ℕ} {fallback : List (Groups.Group (base d) f)}
local notation "Y" => Coupled.logical fallback (packet d vals)
local notation "X" => Coupled.logical code (packet d vals)

/-- Budget copy through the first dispatch, recording the protected
control bits on every earlier input. -/
theorem routed_dispatch (rows : ∀ x, Groups.run fallback x=Groups.run arm x)
    (selected : Selects cap.safe fallback) (hn : 0<n) (total : b::v=payload (n+2)) :
    ∃ k y, k+1 ≤ 6000*(σ+logN n+2)^2 ∧
      valueLE (true::y).reverse = positionBudget (n+2) σ ∧
      AtSetup cap.safe vals (Y (k+2)) (true::y) ∧
      RunOK d Y (k+2) ∧ RunOK d Y (k+3) ∧
      (∀ i < k+2, PC8 (Y i) ∧ OriginPhase cap (Y i)) ∧
      PC8 (Y (k+2)) ∧ OriginPhase cap (Y (k+2)) ∧
      (∀ i : Fin (base d), i.val < B ∨ B+2+a ≤ i.val → Y (k+3) i=Y (k+2) i) ∧
      Y (k+3) gate=1 ∧ Y (k+3) (opened cap)=1 ∧ Y (k+3) (sent cap)=0 ∧
      Y (k+3) ∘ localAt cap = seed a fields.width σ (c::z) (true::y) (payload (n+2)) := by
  have good := C7R9Tap.entry d n fs rfl b v (c::z)
  have nonempty : sense ((vals) 0)=0 := (sense_eq n).trans (if_neg hn.ne')
  have hN : (vals) 8 = Stack.encode (frame (payload (n+2))) :=
    congrArg (fun l => Stack.encode (frame l)) total
  have hS : (vals) 7 = Stack.encode (frame (binary σ)) := by
    change EncodedConstantParser.symbolStack (ConstantParserPrefixCost.signedRecord (binary σ)) = _
    simp only [EncodedConstantParser.symbolStack,ConstantParserPrefixCost.signedRecord,
      List.map_cons,List.map_append,List.map_map,List.map_nil]
    rfl
  obtain ⟨k,y,writer,val,path,putState,steps,early⟩ := budget_control cap.safe fallback vals
    selected rfl good nonempty n σ hN hS
  have prior : RunOK d Y (k+2) := ⟨path,fun i hi => waiting_caller cap.safe (steps i hi)⟩
  obtain ⟨live,_,res⟩ := prior.1 (k+2) le_rfl
  have fresh := initial_empty cap.safe putState
  have first : Y (k+2) (opened cap)=0 := fresh _ le_rfl
  have later : Y (k+2) (sent cap)=0 := fresh _ (Nat.le_add_right _ 1)
  have view := setup_view cap.safe _ putState rfl good
  have flag := view.2.2.2.1
  have update : Y (k+3) = Groups.eval (issue d a) (Y (k+2)) :=
    (rows (Y (k+2))).trans (fire cap micro after _ live res flag first later)
  have legal : RunOK d Y (k+3) :=
    extend_ok prior [issue d a] update (issue_outside cap)
      (by rw [update]; exact issue_bounded _ live)
  have saved : Outside d (Y (k+2)) (Y (k+3)) := by rw [update]; exact issue_outside cap _
  have six := (saved _ (Or.inl (show (gate).val<B by change 206+W+1 < 206+W+3;omega))).trans flag
  have posted : Y (k+3) (opened cap)=1 := by
    rw [update,issue_eval,if_pos (show (opened cap).val=B from rfl)]
    exact res _ (Or.inl rfl)
  have unsent : Y (k+3) (sent cap)=0 := by
    rw [update,issue_eval,show (sent cap).val=B+1 from rfl,if_neg (by omega),if_neg (by omega)]
    exact later
  have initial : Y (k+3) ∘ localAt cap =
      seed a fields.width σ (c::z) (true::y) (payload (n+2)) := by
    rw [update,actual_seed cap putState res,total]
  refine ⟨k,y,writer,val,putState,prior,legal,fun i hi => ⟨(early i hi).1,Or.inl (early i hi).2⟩,
    view.2.1,Or.inr ⟨flag,later,Or.inl first⟩,?_,six,posted,unsent,initial⟩
  intro i hi
  rcases hi with lo|high
  · exact saved i (Or.inl lo)
  rw [update,issue_frame _ _ high]

/-- On every actual step up to notification, the priority route and its
fallback agree. The auxiliary parameter keeps the large local table folded.
In `routed` the fallback is the table itself, so `rows` is reflexivity. -/
theorem routed_core (law : Fallback code arm) (rows : ∀ x, Groups.run fallback x=Groups.run arm x)
    (selected : Selects cap.safe fallback) (hn : 0<n) (total : b::v=payload (n+2)) :
    ∃ k y, k+1 ≤ 6000*(σ+logN n+2)^2 ∧
      valueLE (true::y).reverse = positionBudget (n+2) σ ∧
      AtSetup cap.safe vals (X (k+2)) (true::y) ∧
      let u := Coupled.logical core (seed a fields.width σ (c::z) (true::y) (payload (n+2)))
      ∀ T : ℕ, 0<T → (∀ i < T, u i stop=0) → u T stop=1 → (∀ i ≤ T, ScaleBounds.Bounded 1 (u i)) →
        let j := k+3+T
        let w := X j
        RunOK d X j ∧ (∀ i≤j, PC8 (X i)) ∧
        (∀ i<j, OriginPhase cap (X i) ∧ X (i+1)=Groups.run arm (X i)) ∧
        w gate=1 ∧ w (opened cap)=1 ∧ w (sent cap)=1 ∧
        (∀ i : Fin (base d), i.val < B ∨ B+2+a ≤ i.val → w i = X (k+2) i) ∧
        ∀ i, i ≤ T → X (k+3+i) ∘ localAt cap = u i := by
  obtain ⟨k,y,writer,val,putState,prior,legal,early,middle,issuePhase,saved,six,posted,unsent,initial⟩ :=
    routed_dispatch fields σ (c:=c) (z:=z) cap stop core after rows selected hn total
  refine ⟨k,y,writer,val,?_,?_⟩
  · have pcs (i : ℕ) (hi : i≤k+2) : PC8 (Y i) := by
      by_cases eq : i=k+2
      · subst i; exact middle
      exact (early i (by omega)).1
    have h := prefix_match cap stop core after law rows (packet d vals) (k+2) prior
      pcs (fun i hi => (early i hi).2)
    rw [h.1 _ le_rfl]; exact putState
  intro u T tpos pre yes box
  have trace := ride cap stop core after Y (fun i => rows (Y i))
    (k+3) T _ legal six posted unsent initial pre box
  obtain ⟨all,_,keep,notify⟩ := trace T le_rfl
  have gateLo : (gate).val≤B := by change 206+W+1 ≤ 206+W+3;omega
  have pc (i : ℕ) (hi : i≤k+3+T) : PC8 (Y i) := by
    by_cases lo : i<k+2
    · exact (early i lo).1
    by_cases same : i=k+2
    · subst i; exact middle
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (by omega : k+3 ≤ i)
    intro r
    have sm : (control d r).val<B := Nat.lt_of_lt_of_le (by change 25+r.val<206; omega) Bmin
    rw [(trace l (by omega)).2.2.1 _ (Or.inl sm.le),saved _ (Or.inl sm)]
    exact middle r
  have phase (i : ℕ) (hi : i<k+3+T) : OriginPhase cap (Y i) := by
    by_cases lo : i<k+2
    · exact (early i lo).2
    by_cases same : i=k+2
    · subst i; exact issuePhase
    right
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (by omega : k+3 ≤ i)
    obtain ⟨_,_,retain,bit⟩ := trace l (by omega)
    refine ⟨(retain _ (Or.inl gateLo)).trans six,?_,
      Or.inr ((retain _ (Or.inl le_rfl)).trans posted)⟩
    by_cases zero : l=0
    · subst l; exact unsent
    exact (bit (by omega)).trans (pre l (by omega))
  obtain ⟨same,ok⟩ := prefix_match cap stop core after law rows
    (packet d vals) (k+3+T) all pc phase
  have kept (i : Fin (base d)) (hi : i.val < B ∨ B+2+a ≤ i.val) :
      X (k+3+T) i = X (k+2) i := by
    rw [same _ le_rfl,same _ (by omega),keep i (hi.imp Nat.le_of_lt id)]
    exact saved i hi
  refine ⟨ok,?_,?_,?_,?_,?_,kept,?_⟩
  · intro i hi; rw [same i hi]; exact pc i hi
  · intro i hi
    rw [same i hi.le,same (i+1) hi]
    exact ⟨phase i hi,rows (Y i)⟩
  · rw [same _ le_rfl]; exact (keep _ (Or.inl gateLo)).trans six
  · rw [same _ le_rfl]; exact (keep _ (Or.inl le_rfl)).trans posted
  · rw [same _ le_rfl]; exact (notify tpos).trans yes
  intro i hi
  rw [same (k+3+i) (by omega)]
  exact (trace i hi).2.1

end LogicalRoute

open G2TerminalTransport (armedRows pulse_off trimmed)
open Switch ScaleBounds
section Release
variable {d r : ℕ} (a : SafeRoom d) (tail : List (Groups.Group (base d) r))

theorem exit_prefix (v : Vec 13) (one : v 10=1) (good : Ordinary d (packet d v))
    (i : Fin (base d)) (hi : Tested i) :
    let x := outer d a (cleared d v)
    Stable (init d) i (x i) (routing a tail) x := by
  intro x
  have live := G2TerminalTransport.ready_exit d a v one good
  have unit : x (init d)=1 := by
    unfold x
    rw [outer_low _ _ _ _ (by change (6:ℕ)<205;decide)]
    exact one
  have old : x (tag d a 1)=0 :=
    (outer_tag d a (cleared d v)).2.1.trans (cleared_pc d v 6)
  have untagged : flare d (tag d a 1)=0 := by
    unfold flare
    apply if_neg
    change ¬(206+W+1=0 ∨ 206+W+1=6 ∨ 206+W+1=205)
    omega
  have st := before_pulse a unit old (by unfold x; rw [trimmed d a v one good]; exact ⟨rfl,untagged⟩)
  apply guard_left _ _ _ _ _ _ live.box unit old st
  intro j hj
  match j with
  | 0 => exact ⟨unit,rfl⟩
  | 1 =>
    have ne : i≠exitCell d := by
      intro e
      have h : i.val=205 := congrArg Fin.val e
      unfold Tested at hi
      omega
    exact ⟨(st 1 hj).1,pulse_off d a x i ne⟩
  | j+2 =>
    have lt := Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj)
    refine ⟨(st (j+2) hj).1,?_⟩
    rw [armedRows,List.take_succ_cons,List.take_succ_cons,Groups.run,Groups.run,trimmed d a v one good,
      caller_prefix a _ i hi _ lt]
    rw [outer_low _ _ _ _ (by unfold Tested at hi;omega),if_neg (by unfold Tested at hi;omega),
      if_neg (by unfold Tested at hi;omega)]
    rcases hi with h|h
    · have eq : i=fixedSlot d 0 := Fin.ext h
      rw [eq]
      exact one.symm
    have choices : i=control d 2 ∨ i=control d 3 ∨ i=control d 4 := by
      have val : i.val=27 ∨ i.val=28 ∨ i.val=29 := by omega
      rcases val with h|h|h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    rcases choices with rfl|rfl|rfl <;> rw [cleared_pc] <;> rfl

theorem release_route {s : ℕ} {code : List (Groups.Group (base d) s)}
    (v : Vec 13) (one : v 10=1) (good : Ordinary d (packet d v))
    (law : Fallback code (routing a tail)) :
    Groups.run code (outer d a (cleared d v))=flare d := by
  let x := outer d a (cleared d v)
  have live := G2TerminalTransport.ready_exit d a v one good
  have unit : x (fixedSlot d 0)=1 := by
    unfold x
    rw [outer_low _ _ _ _ (by change (0:ℕ)<205;decide)]
    exact one
  have pc : PC8 x :=
    outer_pc d a _ ⟨1,Or.inl rfl,cleared_pc d v⟩
  have seen (j : Fin 9) (h : Tested (control d j)) (hz : x (control d j)=0) :
      Stable (fixedSlot d 0) (control d j) 0 (routing a tail) x :=
    fun i hi => ⟨(exit_prefix a tail v one good (fixedSlot d 0) (Or.inl rfl) i hi).2.trans unit,
      (exit_prefix a tail v one good _ h i hi).2.trans hz⟩
  refine (law x unit live.box (pc 2) (pc 3) (pc 4) ?_ ?_ ?_).trans
    (routing_empty a tail v one good live.box)
  · exact seen 2 (Or.inr ⟨by change 27 ≤ 27; decide, by change 27 ≤ 29; decide⟩) (pc 2)
  · exact seen 3 (Or.inr ⟨by change 27 ≤ 28; decide, by change 28 ≤ 29; decide⟩) (pc 3)
  · exact seen 4 (Or.inr ⟨by change 27 ≤ 29; decide, by change 29 ≤ 29; decide⟩) (pc 4)

end Release

section Interval

variable {p q h n s : ℕ} {L : NoPELayout.Layout p}
    {D : C7R6SearchBank.Ports q} {work : List (Groups.Group q h)} {m : ℕ}
local notation "d" => (C7R4CommonRead.w m q+4)
variable {code : List (Groups.Group (base (C7R4CommonRead.w m q+4)) s)}
    {fit : Fits (C7R4CommonRead.w m q+4) L}
    {eps K : ℚ} {hp : 0 < eps} (P : G5SharpLoadTime.Program)
    {old : Phys (C7R9Network.width (C7R4CommonRead.w m q+4))} {start : Phys p} {raw : Fin n → Bool}
    {C t : ℕ} {b c : Bool} {v z : List Bool}
local notation "fs" => P.payloads
variable {U u : ℕ} (ts : List (Groups.Group p U)) (room : G2WaitCommit.Room (C7R4CommonRead.w m q+4) u L)
local notation "net" => C7R9Handoff.program (s:=s) D work m code
local notation "X" => Coupled.logical code (packet d (C7R9Tap.data n fs rfl b v (c::z)))
local notation "go" => C7DeployedLayout.run L (fullRows ts fit net room) eps K hp fs start raw
local notation "ex" => Execution D work m code fit eps K hp fs old start raw rfl C t b c v z
local notation "carrier" => Initialization.slot (C7SameNetworkBoot.layout d).base 0
local notation "actual" => Segment (D:=D) (work:=work) (m:=m) (code:=code) (fit:=fit)
  (eps:=eps) (K:=K) (hp:=hp) P (start:=start) (raw:=raw)
  (t:=t) (b:=b) (c:=c) (v:=v) (z:=z) ts room

open LoaderPrefixBudget (positionBudget prefixWidth)
open G5SharpLoadTime (logN)
open F4ReciprocalBitStream (frame valueLE)
open ConstantParserPrefixCost (binary)
open C7RecoveredLengthRecords (payload)
open G3SetupTape (stopPort resultPort)
open Switch
variable {r : ℕ} (cap : Space (C7R4CommonRead.w m q+4) G3SetupTape.a)
    (after : List (Groups.Group (base (C7R4CommonRead.w m q+4)) r))
local notation "gate" => tag d cap.safe 1
local notation "vals" => C7R9Tap.data n fs rfl b v (c::z)
open G2TerminalTransport (waiting_caller)
local notation "micro" => arithmetic cap stopPort G3SetupTape.rows
local notation "arm" => fullTable cap stopPort G3SetupTape.rows after

/-- End at the very input of the first consumer, without running it.
The trace used for the comparison is logical. The publication, segment
and read observations all refer to the original enclosing program. -/
def Routed : Prop :=
  ∃ k y T, k+1 ≤ 6000*(P.sigma+logN n+2)^2 ∧
    valueLE (true::y).reverse = positionBudget (n+2) P.sigma ∧ valueLE (c::z).reverse=n ∧
    AtSetup cap.safe vals (X (k+2)) (true::y) ∧
    0<T ∧ T ≤ G3SetupTape.ticks P.fields.width n P.sigma ∧
    T ≤ G3SetupTape.factor P.fields.width * prefixWidth (n+2) P.sigma ^ 8 ∧
    T ≤ G3SetupTape.fixedFactor P.fields.width P.sigma * (n+2)^6 * logN n ∧
    let j := k+3+T
    let w := X j
    actual j ∧ (∀ i≤j, PC8 (X i)) ∧
    (∀ i<j, OriginPhase cap (X i) ∧ X (i+1)=Groups.run arm (X i)) ∧
    w gate=1 ∧ w (opened cap)=1 ∧ w (sent cap)=1 ∧
    (∀ i : Fin (base d), i.val < B ∨ B+2+G3SetupTape.a ≤ i.val → w i = X (k+2) i) ∧
    (∀ i, i ≤ T → X (k+3+i) ∘ localAt cap =
      G3SetupTape.orbit (G3SetupTape.entry P.fields.width P.sigma
        (c::z) (true::y) (payload (n+2))) i) ∧
    (∀ i<T, X (k+3+i) (localAt cap stopPort)=0) ∧
    w ∘ localAt cap = G3SetupTape.done P.fields.width n P.sigma (c::z) (true::y) ∧
    (∀ i, let word := Stack.encode (frame (binary (G3SetupTape.output P.fields.width n P.sigma i)))
          w (localAt cap (resultPort i)) = word ∧
          reads L (go (t+2+j)).hidden (callerAt fit (localAt cap (resultPort i))) word) ∧
    (∀ i : Fin (base d), B+2+G3SetupTape.a ≤ i.val → w i=0) ∧
    4*(n+2+(t+2+j)) ≤ positionBudget (n+2) P.sigma ∧
    (∀ bill : ReferenceLoaderCost.Timing n,
      let u := elapsed P bill t k T 0
      u.parseConstants + u.recoverLength + u.writeBudget + (2+T) = t+2+j ∧
      u.parseConstants + u.recoverLength = t+1 ∧
      u.parseConstants + u.recoverLength + u.writeBudget + u.setup = t+2+j ∧
      u.writeBudget=k+2 ∧ u.writeBudget ≤ 6001*(P.sigma+logN n+2)^2 ∧
      u.setup=2+T ∧ u.setup ≤ G5SharpLoadTime.extra P n)

theorem routed (passive : Passive room ts) (hK : 0<K) (e : ex)
    (law : Fallback code arm) (hn : 0<n) (pos : 0<P.fields.width)
    (coeff : initFactor P.fields ≤ P.init)
    (stage : G3SetupTape.factor P.fields.width + 2 ≤ P.stage) (enable : 1 ≤ P.setup)
    (rate : G3SetupTape.fixedFactor P.fields.width P.sigma + 2 ≤ P.rate)
    (publication : t+3 ≤ ConstantParserPrefixCost.parserTicks P.payloads +
      (C7R7Loader.publicationCoefficient+2)*C7R5Sizes.L (n+2)^5) : Routed (D:=D) (work:=work) (m:=m)
        (code:=code) (fit:=fit) (eps:=eps) (K:=K) (hp:=hp) P (start:=start) (raw:=raw)
        (t:=t) (b:=b) (c:=c) (v:=v) (z:=z) ts room cap after := by
  obtain ⟨k,y,writer,val,putState,resume⟩ :=
    routed_core P.fields P.sigma (c:=c) (z:=z) cap stopPort G3SetupTape.rows after (fallback:=arm)
      law (fun _ => rfl) (schedule_selects cap micro after) hn e.total
  have ready := G3SetupTape.local_ready P.fields.width n P.sigma c z y pos hn e.length val
  rw [←seed_incoming] at ready
  obtain ⟨T,tpos,pre,yes,box,last,result,bound,coarse,fine⟩ := ready
  obtain ⟨ok,pc,phase,six,posted,notify,kept,trace⟩ := resume T tpos pre yes box
  have seg := segment P ts room passive hK e ok
  have final := trace T le_rfl
  refine ⟨k,y,T,writer,val,e.length,putState,tpos,bound,coarse,fine,seg,pc,phase,six,posted,
    notify,kept,?_,?_,final.trans last,?_,?_,bank_cut P hn coeff stage enable publication writer coarse,?_⟩
  · intro i hi
    have tr := trace i hi
    rw [actual_entry] at tr
    exact tr
  · intro i hi
    exact (congrFun (trace i hi.le) stopPort).trans (pre i hi)
  · intro i
    have h : X (k+3+T) (localAt cap (resultPort i)) =
        Stack.encode (frame (binary (G3SetupTape.output P.fields.width n P.sigma i))) :=
      (congrFun final (resultPort i)).trans (result i)
    have read := (seg.2.2.1 _ le_rfl).2 (localAt cap (resultPort i))
    rw [h] at read
    exact ⟨h,read⟩
  · intro i hi
    exact (kept i (Or.inr hi)).trans (outer_free cap.safe putState i hi)
  · intro bill
    obtain ⟨paid,fee,setup,rate'⟩ := local_ledger P hn writer rate fine bill
    have h : (elapsed P bill t k T 0).writeBudget = k+2 := by
      change (if n=0 then 0 else k+2) = k+2
      exact if_neg hn.ne'
    exact ⟨paid,split_cost paid h,by rw [setup]; exact paid,h,fee,setup,rate'⟩

/-- The empty word reaches the original release pulse under the same selector. -/
theorem routed_zero (passive : Passive room ts) (hK : 0<K) (e : ex)
    (law : Fallback code arm) (hn : n=0) :
    Bypass (D:=D) (work:=work) (m:=m) (code:=code) (fit:=fit)
      (eps:=eps) (K:=K) (hp:=hp) P (start:=start) (raw:=raw)
      (t:=t) (b:=b) (c:=c) (v:=v) (z:=z) ts room := by
  have orig := C7R9Tap.entry d n fs rfl b v (c::z)
  have emp : sense ((vals) 0)=1 := (sense_eq n).trans (if_pos hn)
  have one := C7R9Handoff.live_entry d vals rfl orig
  have pc : PC8 (packet d vals) := by intro i; fin_cases i <;> rfl
  have sel := route_step cap stopPort G3SetupTape.rows after law _ one (packet_reserved rfl)
    pc (Or.inl ⟨free_packet d cap.safe vals 0,free_packet d cap.safe vals 1⟩)
  have act := sel.trans ((schedule_selects cap micro after).1 vals rfl orig)
  have eq1 : X 1=outer d cap.safe (cleared d vals) := by
    change Groups.run code (packet d vals)=_
    rw [act,caller_first _ _ _ rfl,setup_first _ _ _ rfl,start_empty _ _ _ rfl emp orig.bounded]
  have exit := G2TerminalTransport.ready_exit d cap.safe vals rfl orig
  have ok : RunOK d X 1 := by
    constructor
    · intro i hi
      interval_cases i
      · exact ⟨one,low_packet _ _,packet_reserved rfl⟩
      refine ⟨eq1.symm ▸ exit,?_,?_⟩
      · change LowIdle d (Groups.run code (packet d vals))
        rw [act]
        exact caller_keeps _ _ _ one (low_packet _ _)
      · change Reserved (Groups.run code (packet d vals))
        rw [act]
        exact kept cap.safe _ (packet_reserved rfl)
    · intro i hi
      have zero : i=0 := by omega
      subst i
      exact waiting_caller cap.safe act
  have seg := segment P ts room passive hK e ok
  have eq2 : Groups.run code (X 1)=flare d := by
    rw [eq1]
    exact release_route cap.safe (fork (init d) (sent cap) (localCode cap micro) after) vals rfl orig law
  have cp := G2WaitCommit.continue_caller ts room passive hK e
  have pulse := G2WaitCommit.caller_pulse ts room cp 1 (fun i hi => (ok.1 i hi).1) ok.2 eq2
  have unit : X 2 carrier=1 := (congrFun eq2 carrier).trans (if_pos (Or.inl rfl))
  refine ⟨seg,eq2,?_,pulse,seg.2.2.2.2 unit,fun u => empty_clock P u t⟩
  intro i
  have port := (seg.2.2.1 1 le_rfl).2
  rw [eq1] at port
  have obs := port (NoPELayout.digital (C7R9ReadyLayout.layout d) i)
  have loc : callerAt fit (NoPELayout.digital (C7R9ReadyLayout.layout d) i) =
      NoPELayout.digital L (i.castLE fit.digital) := move_digital fit i
  rw [loc,show outer d cap.safe (cleared d vals) (NoPELayout.digital (C7R9ReadyLayout.layout d) i) = _
    from outer_digital d cap.safe _ i,cleared_data d vals _ (by change 34 ≤ 34+i.val;omega)] at obs
  exact obs

end Interval
end
end Coconut.G5DeployedSetup.OnWait

namespace Coconut.G5DeployedSetup.Effective

/-- E starts the request conversion after the fixed caller tapes.
The selector is at E+w. The following 512 addresses are private.
The lane width of the feed-forward layers is a separate quantity. -/
def pulseSpace (C E w gap tail : ℕ) : ℕ := E-(C+2)+w+545+gap+tail

theorem pulse_room (C E w gap tail R : ℕ) (sep : C+2 ≤ E) (ports : 4 ≤ w)
    (room : C+(2+pulseSpace C E w gap tail) ≤ R) :
    let S := E+w+1
    let U := S+512+gap
    E+3 < S-1 ∧ S-1=E+w ∧ S+313+199=S+512 ∧ S+512 ≤ U ∧
      U+32+tail=C+(2+pulseSpace C E w gap tail) ∧ U+32+tail ≤ R := by
  intro S U
  unfold pulseSpace at room ⊢
  omega

end Coconut.G5DeployedSetup.Effective
