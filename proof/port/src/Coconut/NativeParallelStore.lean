import Coconut.C7FixedTrialToRecords
import Coconut.NativeStackCompiler

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024

/-!
# Simultaneous stack writes and native calls (D.1, D.3, F.3, G.6)

The proofs from StoreAction through StoreWalk are by the Coconut project's
second mathematical lead (第二数学负责人), package eleven, reviewed by the
mathematical lead (…7bed). Original manifest SHA-256
55701ea989c53feb2fc05def96c6eb0fe06196604a9bedd8adad9d64bb76aa1f.
They are included in manifest order, with local imports replaced by the two
project imports above. The native installation and return proofs following
StoreWalk are by Codex …1139, using NativeStackCompiler at 059b4f28.
-/

/- StoreAction.lean -/
namespace Coconut.ParallelStore
open C7R6StackTable FiniteCircuit
variable {q m k : ℕ}
set_option maxHeartbeats 780000
set_option maxRecDepth 9500


/-- A per-port edit cannot copy a long word in a bounded number of steps
into an empty port. This lower bound allows an arbitrary finite table. -/
theorem stays_local (P : Program q m k) (c : Config q m k) (j : Fin k) (t : ℕ) :
    ((C7R6StackTable.run P c t).stacks j).length ≤ (c.stacks j).length + t ∧
    (c.stacks j).length ≤ ((C7R6StackTable.run P c t).stacks j).length + t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [run_succ]
    generalize C7R6StackTable.run P c t = u at *
    unfold C7R6StackTable.step
    split
    · omega
    · rename_i r _
      simp only
      cases h : r.actions j <;> simp [Act.apply] <;> omega

abbrev Bank (m k : ℕ) := Fin k → List (Fin m)

/-- One source stack or its tail, or the empty stack. Sources are
read simultaneously, before any update or erasure. -/
inductive Origin (k : ℕ) where
  | empty
  | copy (src : Fin k)
  | tail (src : Fin k)

def Origin.read (b : Bank m k) : Origin k → List (Fin m)
  | .empty => []
  | .copy j => b j
  | .tail j => (b j).tail

structure Edit (m k : ℕ) where
  front : List (Fin m)
  src : Origin k

def Edit.read (b : Bank m k) (e : Edit m k) := e.front ++ e.src.read b

def Edit.old (i : Fin k) : Act m → Edit m k
  | .keep => ⟨[],.copy i⟩
  | .pop => ⟨[],.tail i⟩
  | .push d => ⟨[d],.copy i⟩
  | .replace d => ⟨[d],.tail i⟩

theorem old_read (b : Bank m k) (i : Fin k) (a : Act m) :
    (Edit.old i a).read b = a.apply (b i) := by cases a <;> rfl

structure RuleX (q m k : ℕ) where
  pc : Fin q
  write : Fin k → Edit m k

structure Table (q m k : ℕ) where
  code : Fin q → (Fin k → Option (Fin m)) → Option (RuleX q m k)

def Table.control (P : Table q m k) : Program q m k :=
  ⟨fun a h => (P.code a h).map (fun r => ⟨r.pc,fun _ => .keep⟩)⟩

def decode (P : Table q m k) (b : Branch q m k) :=
  P.code b.1 (fun i => finSuccEquiv m (b.2 i))

def edit (P : Table q m k) (b : Branch q m k) (i : Fin k) :=
  match decode P b with
  | none => Edit.old i .keep
  | some r => r.write i

def next (P : Table q m k) (c : Config q m k) : Config q m k :=
  ⟨(C7R6StackTable.step P.control c).pc,fun i => (edit P (active c) i).read c.stacks⟩

theorem apply_next (P : Table q m k) (c : Config q m k) :
    next P c = match P.code c.pc (fun i => (c.stacks i).head?) with
      | none => c
      | some r => ⟨r.pc,fun i => (r.write i).read c.stacks⟩ := by
  simp only [next,edit,decode,active,tag_to_head,C7R6StackTable.step,instruction,Table.control]
  cases P.code c.pc (fun i => (c.stacks i).head?) <;> rfl

def legacy (P : Program q m k) : Table q m k :=
  ⟨fun a h => (P.table a h).map (fun r => ⟨r.pc,fun i => Edit.old i (r.actions i)⟩)⟩

theorem extend (P : Program q m k) (c : Config q m k) :
    next (legacy P) c = C7R6StackTable.step P c ∧
    haltValue (legacy P).control c = haltValue P c := by
  have erase {α β : Type} (f : α → β) (x : Option α) : (x.map f).isNone = x.isNone := by cases x <;> rfl
  rw [apply_next]
  simp only [legacy,C7R6StackTable.step,instruction,haltValue,Table.control,erase]
  constructor
  · cases P.table c.pc (fun i => (c.stacks i).head?) <;> simp [old_read]
  · trivial

end Coconut.ParallelStore

/- StoreRows.lean -/
namespace Coconut.ParallelStore
open C7R6StackTable FiniteCircuit
variable {q m k : ℕ}
set_option maxHeartbeats 780000
set_option maxRecDepth 9500


abbrev Row (q m k : ℕ) := Reg q m k → ℚ

def startRow (b : Branch q m k) : Origin k → Row q m k
  | .empty => 0
  | .copy i => basis (data (stack i))
  | .tail i => popRow b i

def prependRow (x : List (Fin m)) (r : Row q m k) : Row q m k :=
  x.foldr pushRow r

def proposal (b : Branch q m k) (e : Edit m k) :=
  prependRow e.front (startRow b e.src)

variable (c : Config q m k) (done : ℝ) (T : Threshold m k → ℝ) (F : Branch q m k → ℝ)

theorem actual (e : Edit m k) :
    dot (proposal (active c) e) (frame (values c done) T F) = Stack.encode (e.read c.stacks) := by
  rcases e with ⟨x,a⟩
  unfold proposal Edit.read prependRow
  induction x with
  | nil =>
    cases a with
    | empty => simp [startRow,Origin.read,Stack.encode]
    | copy j => simp [startRow,Origin.read,values,stack]
    | tail j => simpa only [List.foldr_nil,List.nil_append,startRow,popRow_eval,active,
        values,stack,Origin.read] using Machine.pop_tag (c.stacks j)
  | cons d ds ih =>
    rw [List.foldr_cons,pushRow_eval,ih,List.cons_append,Stack.encode]

theorem prepend_bound (a : Fin m) (r : Row q m k)
    (h : |dot r (frame (values c done) T F)| ≤ (Machine.radius m:ℝ)) :
    |dot (pushRow a r) (frame (values c done) T F)| ≤ (Machine.radius m:ℝ) := by
  rw [pushRow_eval,abs_div,abs_of_pos (Stack.base_pos _),div_le_iff₀ (Stack.base_pos _)]
  apply (abs_add_le ..).trans
  rw [abs_of_pos (Stack.digit_pos _)]
  apply (add_le_add (Stack.digit_le a) h).trans
  rw [Machine.radius_eq,Stack.base]
  nlinarith [Nat.cast_nonneg (α:=ℝ) m]

theorem bounded (b : Branch q m k) (e : Edit m k) :
    |dot (proposal b e) (frame (values c done) T F)| ≤ (Machine.radius m:ℝ) := by
  rcases e with ⟨x,a⟩
  unfold proposal prependRow
  induction x with
  | nil =>
    have hr := MachineBounds.radius_ge_one m
    cases a with
    | empty => simp [startRow,zero_le_one.trans hr]
    | copy j =>
      simpa [startRow,values,stack] using (Machine.abs_encode_le_one (c.stacks j)).trans hr
    | tail j =>
      simp only [List.foldr_nil,startRow,popRow_eval,stack,values]
      exact (Machine.tail_bound (c.stacks j) (b.2 j)).trans (by rw [Machine.radius_eq];linarith)
  | cons d ds ih => exact prepend_bound c done T F d _ ih

def candidate (P : Table q m k) (b : Branch q m k) : Data q k → Row q m k
  | .inr (.inl i) => proposal b (edit P b i)
  | d => candidateRow P.control b d

theorem apply_candidate (P : Table q m k) (d : Data q k) :
    dot (candidate P (active c) d) (frame (values c done) T F) =
      values (next P c) (haltValue P.control c) d := by
  rcases d with a | (i | z)
  · exact candidate_active P.control c done T F (.inl a)
  · exact actual c done T F _
  · exact candidate_active P.control c done T F (.inr (.inr z))

theorem bound_candidate (P : Table q m k) (b : Branch q m k) (d : Data q k) :
    |dot (candidate P b d) (frame (values c done) T F)| ≤ (Machine.radius m : ℝ) := by
  rcases d with a | (i | z)
  · exact candidate_bound P.control c done T F b (.inl a)
  · exact bounded c done T F b _
  · exact candidate_bound P.control c done T F b (.inr (.inr z))

end Coconut.ParallelStore

/- StoreGroups.lean -/
namespace Coconut.ParallelStore
open C7R6StackTable FiniteCircuit
variable {q m k : ℕ}
set_option maxHeartbeats 780000
set_option maxRecDepth 9500


/-- As in C7R6StackTable, the first two groups have no program-dependent
weights. The last gate reads a source specified by the selected row. -/
def selectRow {q m k : ℕ} (P : Table q m k) (g : Gates q m k) : Reg q m k → ℚ :=
  (if g.2.2 = 0 then candidate P g.2.1 g.1 else -candidate P g.2.1 g.1) +
    Machine.radius m • (basis (flag g.2.1) - basis carrier)

theorem activated {q m k : ℕ} (P : Table q m k) (c : Config q m k) (done : ℝ)
    (T : Threshold m k → ℝ) (b : Branch q m k) (d : Data q k) :
    let v := frame (values c done) T (flags c)
    relu (dot (selectRow P (d, b, 0)) v) - relu (dot (selectRow P (d, b, 1)) v) =
      if b = active c then values (next P c) (haltValue P.control c) d else 0 := by
  dsimp only
  let z := dot (candidate P b d) (frame (values c done) T (flags c))
  have hg : ((1 : Fin 2) ≠ 0) := by decide
  simp only [selectRow, hg, if_false, dot_add, dot_neg, dot_smul, dot_sub,
    dot_basis, frame_carrier, frame_flag, flags]
  by_cases hb : b = active c
  · simp only [hb, if_true, sub_self, mul_zero, add_zero]
    rw [relu_sub_neg, apply_candidate c done T (flags c) P d]
  · change relu (z + (Machine.radius m : ℝ) * ((if b = active c then 1 else 0) - 1)) -
        relu (-z + (Machine.radius m : ℝ) * ((if b = active c then 1 else 0) - 1)) = _
    simp only [hb, if_false]
    have h := abs_le.mp (bound_candidate c done T (flags c) P b d)
    rw [relu_of_nonpos (by dsimp [z]; linarith [h.2]),
      relu_of_nonpos (by dsimp [z]; linarith [h.1]), sub_self]

def writeLayer {q m k : ℕ} (P : Table q m k) : Layer (Reg q m k) (Wire q m k) where
  writes := Finset.univ.erase carrier
  linear := 0
  reluInput
    | .inr (.inr g) => selectRow P g
    | _ => 0
  reluOutput
    | .inr (.inl d) =>
      ∑ b, (basis (.inr (.inr (d, b, 0))) - basis (.inr (.inr (d, b, 1))))
    | _ => 0

theorem writeLayer_eval {q m k : ℕ} (P : Table q m k) (c : Config q m k)
    (done : ℝ) (T : Threshold m k → ℝ) :
    evalLayer (writeLayer P) (frame (values c done) T (flags c)) =
      frame (values (next P c) (haltValue P.control c)) 0 0 := by
  funext i
  rcases i with a | (d | (t | b))
  · have ha : a = 0 := Subsingleton.elim _ _
    subst a
    simp [evalLayer, writeLayer, carrier, frame]
  · change _ = values (next P c) (haltValue P.control c) d
    have hm : Sum.inr (Sum.inl d) ∈ (writeLayer P).writes := by
      simp [writeLayer, carrier]
    rw [evalLayer, if_pos hm]
    simp only [writeLayer, Pi.zero_apply, dot_zero, zero_add, dot_sum,
      dot_sub, dot_basis, activated, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  · simp [evalLayer, writeLayer, carrier, frame]
  · simp [evalLayer, writeLayer, carrier, frame]

def stages {q m k : ℕ} (P : Table q m k) : List (Layer (Reg q m k) (Wire q m k)) :=
  [thresholdLayer q m k, flagLayer q m k, writeLayer P]

/-- Actual rational bundle for a fixed transition table. The input is only a
finite program. The same three groups execute every machine transition. -/
def bundle {q m k : ℕ} (P : Table q m k) :
    List (Groups.Group (width q m k) (hidden q m k)) :=
  ((stages P).map (lower (regIndex q m k) (wireIndex q m k))).map Circuit.compileLayer

@[simp] theorem bundle_length {q m k : ℕ} (P : Table q m k) : (bundle P).length = 3 :=
  rfl

theorem bundle_run {q m k : ℕ} (P : Table q m k) (c : Config q m k) (done : ℝ) :
    Groups.run (bundle P) (pack c done) = pack (next P c) (haltValue P.control c) := by
  unfold pack bundle
  rw [Circuit.compileLayers_eval, lower_run]
  simp only [stages, FiniteCircuit.run, thresholdLayer_eval, flagLayer_eval, writeLayer_eval]
theorem initial_prefix (P : Table q m k) (n : ℕ) (h : n < 3) :
    (bundle P).take n = (C7R6StackTable.groups P.control).take n := by
  obtain rfl|rfl|rfl : n=0 ∨ n=1 ∨ n=2 := by omega
  all_goals rfl

theorem all_prefix (P : Table q m k) (c : Config q m k) (done : ℝ)
    (h : |done| ≤ 1) (n : ℕ) :
    (∀ i, |Groups.run ((bundle P).take n) (pack c done) i| ≤ 1) ∧
      Groups.run ((bundle P).take n) (pack c done) (regIndex q m k carrier) = 1 := by
  by_cases lt : n < 3
  · rw [initial_prefix P n lt]
    exact prefix_properties P.control c done h n
  rw [List.take_of_length_le (show (bundle P).length ≤ n by rw [bundle_length];omega),bundle_run]
  exact ⟨fun _ => frame_bound (values_bound _ _ (haltValue_bound P.control c))
    (by simp) (by simp) _,pack_carrier _ _⟩

theorem preserved (P : Program q m k) (c : Config q m k) (done : ℝ) :
    Groups.run (bundle (legacy P)) (pack c done) =
    Groups.run (C7R6StackTable.groups P) (pack c done) := by
  rw [bundle_run,groups_run,(extend P c).1,(extend P c).2]

end Coconut.ParallelStore

/- StoreOverlay.lean -/
namespace Coconut.ParallelStore
open C7R6StackTable FiniteCircuit
variable {q m k : ℕ}
set_option maxHeartbeats 780000
set_option maxRecDepth 9500


abbrev Path (q m k : ℕ) := List (Groups.Group (width q m k) (hidden q m k))

def steps (P : Table q m k) : ℕ → Path q m k
  | 0 => []
  | t+1 => bundle P ++ steps P t

@[simp] theorem length (P : Table q m k) (t : ℕ) : (steps P t).length = 3*t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [steps,List.length_append,bundle_length,ih];omega

def On (P : Table q m k) (Q : Program q m k) (inside : Fin q → Prop) : Prop :=
  ∀ a, inside a → ∀ h, P.code a h = (legacy Q).code a h

theorem one_step {P : Table q m k} {Q : Program q m k} {inside : Fin q → Prop}
    (agree : On P Q inside) (x : Config q m k) (hx : inside x.pc) :
    next P x = C7R6StackTable.step Q x ∧
    haltValue P.control x = haltValue Q x := by
  obtain ⟨st,h⟩ := extend Q x
  rw [← st,← h,apply_next,apply_next,agree _ hx]
  refine ⟨rfl,?_⟩
  simp only [haltValue,instruction,Table.control,agree x.pc hx]

theorem atomic {P : Table q m k} {Q : Program q m k} {inside : Fin q → Prop}
    (agree : On P Q inside) (x : Config q m k) (hx : inside x.pc) (done : ℝ) (n : ℕ) :
    Groups.run ((bundle P).take n) (pack x done) =
      Groups.run ((C7R6StackTable.groups Q).take n) (pack x done) := by
  by_cases hn : n < 3
  · obtain rfl|rfl|rfl : n=0 ∨ n=1 ∨ n=2 := by omega
    all_goals rfl
  rw [List.take_of_length_le (show (bundle P).length ≤ n by rw [bundle_length];omega),
    List.take_of_length_le (show (C7R6StackTable.groups Q).length ≤ n by rw [groups_length];omega),
    bundle_run,groups_run,(one_step agree x hx).1,(one_step agree x hx).2]

/-- The old passes can be NativeStackCompiler.passes Q, with both equations
by reflexivity. No condition is imposed on the first return PC. -/
theorem replay {P : Table q m k} {Q : Program q m k} {inside : Fin q → Prop}
    (agree : On P Q inside) (old : ℕ → Path q m k)
    (zero : old 0 = []) (more : ∀ t, old (t+1) = C7R6StackTable.groups Q ++ old t)
    (x : Config q m k) (t : ℕ)
    (stay : ∀ i < t, inside (C7R6StackTable.run Q x i).pc) (done : ℝ) (j : ℕ) :
    Groups.run ((steps P t).take j) (pack x done) =
      Groups.run ((old t).take j) (pack x done) := by
  induction t generalizing x done j with
  | zero => rw [steps,zero]
  | succ t ih =>
    have hx : inside x.pc := stay 0 (by omega)
    rw [steps,more,List.take_append,List.take_append,
      bundle_length,groups_length,Groups.run_append,Groups.run_append,atomic agree x hx]
    by_cases hj : j < 3
    · rw [Nat.sub_eq_zero_of_le hj.le,List.take_zero,List.take_zero]
    rw [List.take_of_length_le (show (C7R6StackTable.groups Q).length ≤ j by
        rw [groups_length];omega),groups_run]
    apply ih
    intro i hi
    have u := stay (i+1) (by omega)
    rw [C7R6StackTable.run,Function.iterate_succ_apply] at u
    exact u

theorem at_exit {P : Table q m k} {Q : Program q m k} {inside : Fin q → Prop}
    (agree : On P Q inside) (x : Config q m k) (t : ℕ)
    (stay : ∀ i < t, inside (C7R6StackTable.run Q x i).pc ∧
      ¬ halted Q (C7R6StackTable.run Q x i)) :
    Groups.run (steps P t) (pack x 0) = pack (C7R6StackTable.run Q x t) 0 := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    obtain ⟨hx,h⟩ := stay 0 (by omega)
    rw [steps,Groups.run_append,bundle_run,(one_step agree x hx).1,
      (one_step agree x hx).2,(haltValue_zero Q x).mpr h,C7R6StackTable.run,
      Function.iterate_succ_apply]
    apply ih
    intro i hi
    have u := stay (i+1) (by omega)
    simp only [C7R6StackTable.run,Function.iterate_succ_apply] at u
    exact u

end Coconut.ParallelStore

/- StoreGrid.lean -/
namespace Coconut.ParallelStore
open C7R6StackTable FiniteCircuit
variable {q m k : ℕ}
set_option maxHeartbeats 780000
set_option maxRecDepth 9500


open MachineCircuit (qbase qcap qdigit)

def Integer (x : ℚ) := ∃ z : ℤ, x = (z:ℚ)
variable {x y : ℚ}

theorem iz : Integer 0 := ⟨0,by simp⟩
theorem io : Integer 1 := ⟨1,by simp⟩
theorem ic (n : ℕ) : Integer (n:ℚ) := ⟨n,by simp⟩
theorem Integer.add (hx : Integer x) (hy : Integer y) : Integer (x+y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a+b,by push_cast;rfl⟩
theorem Integer.sub (hx : Integer x) (hy : Integer y) : Integer (x-y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a-b,by push_cast;rfl⟩
theorem Integer.mul (hx : Integer x) (hy : Integer y) : Integer (x*y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a*b,by push_cast;rfl⟩
theorem Integer.pow (hx : Integer x) (n : ℕ) : Integer (x^n) := by
  obtain ⟨a,rfl⟩ := hx
  exact ⟨a^n,by push_cast;rfl⟩
theorem Integer.neg (hx : Integer x) : Integer (-x) := by
  simpa using iz.sub hx
theorem ib {ι : Type} [DecidableEq ι] (a b : ι) : Integer (basis a b) := by
  unfold basis;split
  · exact io
  · exact iz
theorem isum {ι : Type} [Fintype ι] (f : ι → ℚ)
    (h : ∀ i,Integer (f i)) : Integer (∑ i,f i) := by
  choose z hz using h
  exact ⟨∑ i,z i,by simp only [hz,Int.cast_sum]⟩
theorem ir (m : ℕ) : Integer (Machine.radius m) := by
  exact ⟨5*(m:ℤ)+3,by unfold Machine.radius;push_cast;rfl⟩
theorem iq (m : ℕ) : Integer (qbase m) := by
  exact ⟨2*(m:ℤ)+2,by unfold qbase;push_cast;rfl⟩
theorem idigit (d : Fin m) : Integer (qdigit d) := (ic d.val).add io

theorem stack_int (b : Branch q m k) (o : Origin k) (j : Reg q m k) :
    Integer (startRow b o j) := by
  cases o with
  | empty => exact iz
  | copy _ => exact ib _ _
  | tail i =>
    exact ((iq m).mul (ib _ _)).sub ((ic (b.2 i).val).mul (ib _ _))

theorem word_int (v : List (Fin m)) (r : Row q m k) (j : Reg q m k)
    (hr : Integer (r j)) {h : ℕ} (len : v.length ≤ h) :
    Integer (qbase m^h * prependRow v r j) := by
  induction v generalizing h with
  | nil => exact ((iq m).pow h).mul hr
  | cons a v ih =>
    cases h with
    | zero => simp at len
    | succ h =>
      have ha := ((iq m).pow h).mul ((idigit a).mul (ib (carrier : Reg q m k) j))
      have hb := ih (h:=h) (by simpa using len)
      have hp : qbase m ≠ 0 := by unfold qbase; positivity
      simp only [prependRow,List.foldr_cons,pushRow,Pi.smul_apply,smul_eq_mul,
        Pi.add_apply,pow_succ,mul_assoc, mul_inv_cancel_left₀ hp,mul_add]
      exact ha.add hb

/-- One uniform bound on the finite set of prefixes fixed in this table. -/
def Short (P : Table q m k) (H : ℕ) :=
  ∀ b i, (edit P b i).front.length ≤ H

def common (m H : ℕ) := (m+1)*(2*m+2)^H

theorem common_cast (m H : ℕ) :
    (common m H:ℚ) = ((m:ℚ)+1)*(qbase m)^H := by simp [common,qbase]

theorem common_pos (m H : ℕ) : 0 < common m H := by unfold common;positivity

theorem proposal_int {P : Table q m k} {H : ℕ} (h : Short P H)
    (b : Branch q m k) (i : Fin k) (j : Reg q m k) :
    Integer ((common m H:ℚ)*proposal b (edit P b i) j) := by
  rw [common_cast,mul_assoc]
  exact ((ic m).add io).mul (word_int _ _ _ (stack_int _ _ _) (h b i))

end Coconut.ParallelStore

/- StorePrice.lean -/
namespace Coconut.ParallelStore
open C7R6StackTable FiniteCircuit
variable {q m k : ℕ}
set_option maxHeartbeats 780000
set_option maxRecDepth 9500


open MachineCircuit (qbase qcap qdigit)

theorem expand_threshold (m t : ℕ) (x y : ℚ) :
    ((m:ℚ)+1) * (1 / (1-qcap m) * (qbase m*x-((t:ℚ)-1+qcap m)*y)) =
      (2*(m:ℚ)+1)*(qbase m*x-((t:ℚ)-1)*y)-(m:ℚ)*y := by
  have e : qcap m = (m:ℚ)/(2*m+1) := by unfold qcap qbase;ring_nf
  have d : 1-qcap m = ((m:ℚ)+1)/(2*m+1) := by
    rw [e]
    field_simp
    ring
  rw [d,e]
  field_simp
  ring

theorem threshold_int (H : ℕ) (t : Threshold m k) (j : Reg q m k) :
    Integer ((common m H:ℚ)*thresholdRow t j) := by
  rw [common_cast,mul_comm ((m:ℚ)+1),mul_assoc]
  apply ((iq m).pow H).mul
  simp only [thresholdRow,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,expand_threshold]
  have h : Integer (2*(m:ℚ)+1) := ⟨2*(m:ℤ)+1,by push_cast;rfl⟩
  exact (h.mul (((iq m).mul (ib _ _)).sub (((ic t.2.val).sub io).mul (ib _ _)))).sub
    ((ic m).mul (ib _ _))

theorem flag_int (b : Branch q m k) (j : Reg q m k) :
    Integer (flagRow b j) := by
  simp only [flagRow,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
  refine ((ib _ _).add (isum _ ?_)).sub ((ic k).mul (ib _ _))
  intro i
  unfold detectRow;split <;> exact (ib _ _).sub (ib _ _)

theorem candidate_int {P : Table q m k} {H : ℕ} (h : Short P H)
    (b : Branch q m k) (d : Data q k) (j : Reg q m k) :
    Integer ((common m H:ℚ)*candidate P b d j) := by
  rcases d with a | (i | z)
  · apply (ic _).mul
    simp only [candidate,candidateRow,Pi.smul_apply,smul_eq_mul]
    split
    · exact io.mul (ib _ _)
    · exact iz.mul (ib _ _)
  · exact proposal_int h b i j
  · apply (ic _).mul
    simp only [candidate,candidateRow,Pi.smul_apply,smul_eq_mul]
    split
    · exact io.mul (ib _ _)
    · exact iz.mul (ib _ _)

theorem select_int {P : Table q m k} {H : ℕ} (h : Short P H)
    (g : Gates q m k) (j : Reg q m k) :
    Integer ((common m H:ℚ)*selectRow P g j) := by
  simp only [selectRow,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,mul_add]
  refine Integer.add ?_ ((ic _).mul ((ir m).mul ((ib _ _).sub (ib _ _))))
  split
  · exact candidate_int h _ _ _
  · rw [Pi.neg_apply,mul_neg]; exact (candidate_int h _ _ _).neg

end Coconut.ParallelStore

/- StoreMatrices.lean -/
namespace Coconut.ParallelStore
open C7R6StackTable FiniteCircuit
variable {q m k : ℕ}
set_option maxHeartbeats 780000
set_option maxRecDepth 9500


structure Exact (D : ℕ) (L : Layer (Reg q m k) (Wire q m k)) : Prop where
  linear : ∀ i j, Integer ((D:ℚ)*L.linear i j)
  input : ∀ i j, Integer ((D:ℚ)*L.reluInput i j)
  output : ∀ i j, Integer ((D:ℚ)*L.reluOutput i j)

structure Placed {p r : ℕ} (D : ℕ) (g : Groups.Group p r) : Prop where
  a : ∀ i j, Integer ((D:ℚ)*g.A i j)
  c : ∀ i j, Integer ((D:ℚ)*g.C i j)
  d : ∀ i j, Integer ((D:ℚ)*g.D i j)

theorem lower_exact {D : ℕ} {L : Layer (Reg q m k) (Wire q m k)} (e : Exact D L) :
    Placed D (Circuit.compileLayer (lower (regIndex q m k) (wireIndex q m k) L)) := by
  constructor
  · intro i j
    simp only [Circuit.compileLayer,lower]
    split
    · exact e.linear _ _
    · split
      · exact (ic _).mul io
      · exact (ic _).mul iz
  · exact fun _ _ => e.input _ _
  · intro i j
    simp only [Circuit.compileLayer,lower]
    split
    · exact e.output _ _
    · exact (ic _).mul iz

theorem threshold_exact (H : ℕ) : Exact (common m H) (thresholdLayer q m k) := by
  constructor
  · exact fun _ _ => (ic _).mul iz
  · intro i j
    rcases i with ⟨t,s⟩|w
    · simp only [thresholdLayer,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub]
      exact (threshold_int _ _ _).sub ((ic _).mul ((ic _).mul (ib _ _)))
    · exact (ic _).mul iz
  · intro i j
    rcases i with a|(d|(t|b))
    · exact (ic _).mul iz
    · exact (ic _).mul iz
    · exact (ic _).mul ((ib _ _).sub (ib _ _))
    · exact (ic _).mul iz

theorem flag_exact (H : ℕ) : Exact (common m H) (flagLayer q m k) := by
  constructor
  · exact fun _ _ => (ic _).mul iz
  · intro i j
    rcases i with t|(b|g)
    · exact (ic _).mul iz
    · exact (ic _).mul (flag_int b j)
    · exact (ic _).mul iz
  · intro i j
    rcases i with a|(d|(t|b))
    · exact (ic _).mul iz
    · exact (ic _).mul iz
    · exact (ic _).mul iz
    · exact (ic _).mul (ib _ _)

theorem write_exact {P : Table q m k} {H : ℕ} (h : Short P H) :
    Exact (common m H) (writeLayer P) := by
  constructor
  · exact fun _ _ => (ic _).mul iz
  · intro i j
    rcases i with t|(b|g)
    · exact (ic _).mul iz
    · exact (ic _).mul iz
    · exact select_int h _ _
  · intro i j
    rcases i with a|(d|(t|b))
    · exact (ic _).mul iz
    · apply (ic _).mul
      simp only [writeLayer,Finset.sum_apply,Pi.sub_apply]
      exact isum _ (fun _ => (ib _ _).sub (ib _ _))
    · exact (ic _).mul iz
    · exact (ic _).mul iz

theorem common_entries {P : Table q m k} {H : ℕ} (h : Short P H) :
    ∀ g ∈ bundle P, Placed (common m H) g := by
  intro g hg
  simp only [bundle,stages,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,
    or_false] at hg
  rcases hg with rfl|rfl|rfl
  · exact lower_exact (threshold_exact _)
  · exact lower_exact (flag_exact _)
  · exact lower_exact (write_exact h)

end Coconut.ParallelStore

/- StoreRadius.lean -/
namespace Coconut.ParallelStore
open C7R6StackTable FiniteCircuit
variable {q m k : ℕ}
set_option maxHeartbeats 780000
set_option maxRecDepth 9500


open MachineCircuit (qbase qcap qdigit)

theorem basis_abs {ι : Type} [DecidableEq ι] (a b : ι) : |basis a b| ≤ 1 := by
  unfold basis;split <;> norm_num

theorem basis_sub_abs {ι : Type} [DecidableEq ι] (a b c : ι) :
    |basis a c - basis b c| ≤ 2 := by
  exact (abs_sub _ _).trans ((add_le_add (basis_abs a c) (basis_abs b c)).trans (by norm_num))

theorem basis_mul_abs {ι : Type} [DecidableEq ι] (x : ℚ) (a b : ι) :
    |x*basis a b| ≤ |x| := by
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (basis_abs _ _)

theorem start_bound (b : Branch q m k) (o : Origin k) (j : Reg q m k) :
    |startRow b o j| ≤ Machine.radius m := by
  cases o with
  | empty => simp [startRow,Machine.radius];positivity
  | copy _ => exact (basis_abs _ _).trans (by unfold Machine.radius;linarith [(Nat.cast_nonneg (α:=ℚ) m)])
  | tail i =>
    simp only [startRow,popRow,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    apply (abs_sub ..).trans
    apply (add_le_add (basis_mul_abs ..) (basis_mul_abs ..)).trans
    have z : ((b.2 i).val:ℚ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp (b.2 i).isLt
    unfold qbase Machine.radius
    rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
    linarith

theorem proposal_bound (b : Branch q m k) (e : Edit m k) (j : Reg q m k) :
    |proposal b e j| ≤ Machine.radius m := by
  rcases e with ⟨x,a⟩
  unfold proposal prependRow
  induction x with
  | nil => exact start_bound b a j
  | cons d ds ih =>
    have hq : 0 < qbase m := by unfold qbase;positivity
    have hd : qdigit d ≤ (m:ℚ) := by
      unfold qdigit; exact_mod_cast d.isLt
    simp only [List.foldr_cons,pushRow,Pi.smul_apply,smul_eq_mul,Pi.add_apply]
    rw [abs_mul,abs_of_pos (inv_pos.mpr hq),inv_mul_le_iff₀ hq]
    apply (abs_add_le ..).trans
    have cd : |qdigit d| ≤ (m:ℚ) := by rw [abs_of_nonneg (by unfold qdigit;positivity)];exact hd
    refine (add_le_add ((basis_mul_abs ..).trans cd) ih).trans ?_
    · unfold Machine.radius qbase
      nlinarith [Nat.cast_nonneg (α:=ℚ) m]

theorem candidate_abs (P : Table q m k) (b : Branch q m k) (d : Data q k) (j : Reg q m k) :
    |candidate P b d j| ≤ Machine.radius m := by
  have h : 1 ≤ Machine.radius m := by unfold Machine.radius;linarith [Nat.cast_nonneg (α:=ℚ) m]
  rcases d with a | (i | z)
  · simp only [candidate,candidateRow,Pi.smul_apply,smul_eq_mul]
    apply (basis_mul_abs ..).trans
    split <;> norm_num <;> linarith
  · exact proposal_bound b _ _
  · simp only [candidate,candidateRow,Pi.smul_apply,smul_eq_mul]
    apply (basis_mul_abs ..).trans
    split <;> norm_num <;> linarith

theorem select_abs (P : Table q m k) (g : Gates q m k) (j : Reg q m k) :
    |selectRow P g j| ≤ 3*Machine.radius m := by
  have hr : 0 ≤ Machine.radius m := by unfold Machine.radius;positivity
  simp only [selectRow,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
  apply (abs_add_le ..).trans
  have hv := candidate_abs P g.2.1 g.1 j
  rw [abs_mul,abs_of_nonneg hr]
  have hm := mul_le_mul_of_nonneg_left (basis_sub_abs (flag g.2.1) carrier j) hr
  split
  · linarith
  · rw [Pi.neg_apply,abs_neg];linarith

end Coconut.ParallelStore

/- StoreStatic.lean -/
namespace Coconut.ParallelStore
open C7R6StackTable FiniteCircuit
variable {q m k : ℕ}
set_option maxHeartbeats 780000
set_option maxRecDepth 9500


open MachineCircuit (qbase qcap)

theorem threshold_abs (t : Threshold m k) (j : Reg q m k) :
    |thresholdRow t j| ≤ 6*(m:ℚ)+10 := by
  have hz := Nat.cast_nonneg (α:=ℚ) m
  have a : 0 ≤ qcap m := by
    unfold qcap qbase
    exact div_nonneg hz (by linarith)
  have b : qcap m ≤ 1/2 := by
    unfold qcap qbase
    rw [div_le_iff₀ (by linarith : 0 < 2*(m:ℚ)+2-1)]
    linarith
  have ht : (t.2.val:ℚ) ≤ (m:ℚ)+1 := by exact_mod_cast Nat.lt_succ_iff.mp t.2.isLt
  have v : |(t.2.val:ℚ)-1+qcap m| ≤ (m:ℚ)+2 := by
    have := Nat.cast_nonneg (α:=ℚ) t.2.val
    rw [abs_le];constructor <;> linarith
  have s : |1/(1-qcap m)| ≤ 2 := by
    have p : 0 < 1-qcap m := by linarith
    rw [abs_of_pos (by positivity),div_le_iff₀ p];linarith
  simp only [thresholdRow,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
  rw [abs_mul]
  apply (mul_le_mul s (abs_sub ..) (abs_nonneg _) (by norm_num)).trans
  apply (mul_le_mul_of_nonneg_left (add_le_add (basis_mul_abs ..) (basis_mul_abs ..))
    (by norm_num : (0:ℚ)≤2)).trans
  rw [abs_of_nonneg (show 0≤qbase m by unfold qbase;positivity)]
  unfold qbase
  linarith

theorem abs_total {ι : Type} [Fintype ι] (f : ι → ℚ) (h : ∀ i, |f i| ≤ 2) :
    |∑ i,f i| ≤ 2*(Fintype.card ι:ℚ) := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact (Finset.sum_le_sum (fun i _ => h i)).trans (by simp [mul_comm])

theorem flag_abs (b : Branch q m k) (j : Reg q m k) :
    |flagRow b j| ≤ 1+3*(k:ℚ) := by
  have z (i : Fin k) : |detectRow i (b.2 i) j| ≤ 2 := by
    unfold detectRow;split <;> exact basis_sub_abs _ _ _
  have w := abs_total _ z
  rw [Fintype.card_fin] at w
  simp only [flagRow,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
  apply (abs_sub ..).trans
  apply (add_le_add ((abs_add_le ..).trans (add_le_add (basis_abs ..) w))
    (basis_mul_abs ..)).trans
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  linarith

theorem write_abs (P : Table q m k) (d : Data q k) (j : Wire q m k) :
    |(writeLayer P).reluOutput (data d) j| ≤ 2*(branches q m k:ℚ) := by
  simp only [writeLayer,data,Finset.sum_apply,Pi.sub_apply]
  have card : Fintype.card (Branch q m k) = branches q m k :=
    (Fintype.card_congr (branchIndex q m k)).trans (Fintype.card_fin _)
  rw [←card]
  exact abs_total _ (fun _ => basis_sub_abs _ _ _)

end Coconut.ParallelStore

/- StoreUniform.lean -/
namespace Coconut.ParallelStore
open C7R6StackTable FiniteCircuit
variable {q m k : ℕ}
set_option maxHeartbeats 780000
set_option maxRecDepth 9500


def cap (q m k : ℕ) := 15*(m+1) + 3*k + 2*branches q m k

theorem limits (q m k : ℕ) :
    let B : ℚ := cap q m k
    2 ≤ B ∧ 6*(m:ℚ)+11 ≤ B ∧ 1+3*(k:ℚ) ≤ B ∧
      3*Machine.radius m ≤ B ∧ 2*(branches q m k:ℚ) ≤ B := by
  unfold cap Machine.radius
  generalize branches q m k = n
  push_cast
  have := Nat.cast_nonneg (α:=ℚ) m
  have := Nat.cast_nonneg (α:=ℚ) k
  have := Nat.cast_nonneg (α:=ℚ) n
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

structure Range (B : ℚ) (L : Layer (Reg q m k) (Wire q m k)) : Prop where
  linear : L.linear = 0
  input : ∀ i j, |L.reluInput i j| ≤ B
  output : ∀ i j, |L.reluOutput i j| ≤ B

structure Size {p r : ℕ} (B : ℚ) (g : Groups.Group p r) : Prop where
  a : ∀ i j, |g.A i j| ≤ B
  c : ∀ i j, |g.C i j| ≤ B
  d : ∀ i j, |g.D i j| ≤ B

theorem lowered {B : ℚ} (h : 1 ≤ B) {L : Layer (Reg q m k) (Wire q m k)}
    (e : Range B L) : Size B (Circuit.compileLayer (lower (regIndex q m k) (wireIndex q m k) L)) := by
  constructor
  · intro i j
    simp only [Circuit.compileLayer,lower,e.linear,Pi.zero_apply]
    split_ifs <;> norm_num <;> linarith
  · exact fun _ _ => e.input _ _
  · intro i j
    simp only [Circuit.compileLayer,lower]
    split
    · exact e.output _ _
    · simpa using (show 0 ≤ B by linarith)

theorem threshold_range (q m k : ℕ) : Range (cap q m k) (thresholdLayer q m k) := by
  obtain ⟨h,a,_⟩ := limits q m k
  have z : |(0:ℚ)| ≤ cap q m k := by rw [abs_zero];linarith
  refine ⟨rfl,?_,?_⟩
  · intro i j
    rcases i with ⟨t,s⟩ | i
    · simp only [thresholdLayer,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      apply (abs_sub ..).trans
      apply (add_le_add (threshold_abs ..) (basis_mul_abs ..)).trans
      have hs : (s.val:ℚ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp s.isLt
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      linarith
    · exact z
  · intro i j
    rcases i with a|(d|(t|b))
    · exact z
    · exact z
    · exact (basis_sub_abs _ _ _).trans h
    · exact z

theorem flag_range (q m k : ℕ) : Range (cap q m k) (flagLayer q m k) := by
  obtain ⟨h,_,a,_⟩ := limits q m k
  have z : |(0:ℚ)| ≤ cap q m k := by rw [abs_zero];linarith
  refine ⟨rfl,?_,?_⟩
  · intro i j
    rcases i with t|(b|g)
    · exact z
    · exact (flag_abs b j).trans a
    · exact z
  · intro i j
    rcases i with a|(d|(t|b))
    · exact z
    · exact z
    · exact z
    · exact (basis_abs _ _).trans (by linarith)

theorem write_range (P : Table q m k) : Range (cap q m k) (writeLayer P) := by
  obtain ⟨h,_,_,a,c⟩ := limits q m k
  have z : |(0:ℚ)| ≤ cap q m k := by rw [abs_zero];linarith
  refine ⟨rfl,?_,?_⟩
  · intro i j
    rcases i with t|(b|g)
    · exact z
    · exact z
    · exact (select_abs P g j).trans a
  · intro i j
    rcases i with a|(d|(t|b))
    · exact z
    · exact (write_abs P d j).trans c
    · exact z
    · exact z

theorem all_weights (P : Table q m k) : ∀ g ∈ bundle P, Size (cap q m k) g := by
  intro g hg
  have h : (1:ℚ) ≤ cap q m k := le_trans (by norm_num) (limits q m k).1
  simp only [bundle,stages,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,
    or_false] at hg
  rcases hg with rfl|rfl|rfl
  · exact lowered h (threshold_range q m k)
  · exact lowered h (flag_range q m k)
  · exact lowered h (write_range P)

end Coconut.ParallelStore

/- StoreFamily.lean -/
namespace Coconut.ParallelStore
open C7R6StackTable FiniteCircuit
variable {q m k : ℕ}
set_option maxHeartbeats 780000
set_option maxRecDepth 9500


/-- Static slots are indexed only by PC, top observations and destination.
The arrays may vary with the deployment, never with the input. -/
def literals (P : Table q m k) (u : Branch q m k × Fin k) := (edit P u.1 u.2).front
def height (P : Table q m k) :=
  Finset.univ.sup (fun u : Branch q m k × Fin k => (literals P u).length)

theorem slots : Fintype.card (Branch q m k × Fin k) = branches q m k * k := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_congr (branchIndex q m k),
    Fintype.card_fin]

theorem short (P : Table q m k) : Short P (height P) := by
  intro b i
  exact Finset.le_sup (f:=fun u => (literals P u).length) (Finset.mem_univ (b,i))

theorem height_le {P : Table q m k} {H : ℕ} (h : Short P H) : height P ≤ H :=
  Finset.sup_le (fun u _ => h u.1 u.2)

def bits (q m k L : ℕ) :=
  Nat.clog 2 (m+1) + Nat.clog 2 (2*m+2)*L + Nat.clog 2 (cap q m k)

theorem estimate {H L W : ℕ} (pos : 0<W) (len : H ≤ L*W) :
    common m H * cap q m k ≤ 2^(bits q m k L*W) := by
  have small (c : ℕ) : c ≤ 2^(Nat.clog 2 c * W) :=
    (Nat.le_pow_clog (by decide : 1<2) c).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ pos))
  have core : (2*m+2)^H ≤ 2^(Nat.clog 2 (2*m+2)*L*W) := by
    rw [Nat.mul_assoc,pow_mul]
    exact (Nat.pow_le_pow_right (by omega : 0<2*m+2) len).trans
      (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1<2) _) _)
  unfold common bits
  rw [Nat.add_mul _ _ W,Nat.add_mul _ _ W,pow_add,pow_add]
  exact Nat.mul_le_mul (Nat.mul_le_mul (small _) core) (small _)

def Represented (D B : ℕ) (x : ℚ) := ∃ z : ℤ, (D:ℚ)*x=z ∧ z.natAbs ≤ B

theorem numerator {x : ℚ} {D C B : ℕ} (h : Integer ((D:ℚ)*x))
    (r : |x| ≤ (C:ℚ)) (bound : D*C ≤ B) : Represented D B x := by
  obtain ⟨z,hz⟩ := h
  refine ⟨z,hz,?_⟩
  have a : (z.natAbs:ℚ) ≤ ((D*C:ℕ):ℚ) := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,←hz,abs_mul,
      abs_of_nonneg (Nat.cast_nonneg _),Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left r (Nat.cast_nonneg _)
  exact (show z.natAbs ≤ D*C by exact_mod_cast a).trans bound

theorem family (P : Table q m k) {H L W : ℕ} (fixed : Short P H) (pos : 0<W)
    (len : H ≤ L*W) :
    let D := common m H
    let B := 2^(bits q m k L*W)
    0 < D ∧ D ≤ B ∧ (bundle P).length = 3 ∧
    ∀ g ∈ bundle P, Size (cap q m k) g ∧
      (∀ i j, Represented D B (g.A i j)) ∧
      (∀ i j, Represented D B (g.C i j)) ∧
      (∀ i j, Represented D B (g.D i j)) := by
  intro D B
  have enough : D*cap q m k ≤ B := estimate pos len
  have nonzero : 0 < cap q m k := by unfold cap;omega
  refine ⟨common_pos _ _,(Nat.le_mul_of_pos_right _ nonzero).trans enough,rfl,?_⟩
  intro g hg
  have a := common_entries fixed g hg
  have b := all_weights P g hg
  exact ⟨b,fun i j => numerator (a.a i j) (b.a i j) enough,
    fun i j => numerator (a.c i j) (b.c i j) enough,
    fun i j => numerator (a.d i j) (b.d i j) enough⟩

theorem fixed_table (P : Table q m k) :
    0 < common m (height P) ∧
    ∀ g ∈ bundle P, Placed (common m (height P)) g ∧ Size (cap q m k) g :=
  ⟨common_pos _ _,fun g hg => ⟨common_entries (short P) g hg,all_weights P g hg⟩⟩

end Coconut.ParallelStore

/- StorePatch.lean -/
namespace Coconut.ParallelStore
open C7R6StackTable FiniteCircuit
variable {q m k : ℕ}
set_option maxHeartbeats 780000
set_option maxRecDepth 9500


/-- The caller chooses the internal addresses. No test on the next PC or
on the contents of any stack is used when installing a component. -/
def install (P : Table q m k) (Q : Program q m k) (s : Fin q → Prop) [DecidablePred s] :
    Table q m k where
  code a h := if s a then (legacy Q).code a h else P.code a h

theorem installed (P : Table q m k) (Q : Program q m k) (s : Fin q → Prop) [DecidablePred s] :
    On (install P Q s) Q s := by
  intro a ha h
  simp only [install,if_pos ha]

theorem untouched (P : Table q m k) (Q R : Program q m k)
    (s t : Fin q → Prop) [DecidablePred s] (dis : ∀ i, t i → ¬s i)
    (h : On P R t) : On (install P Q s) R t := by
  intro a ha w
  simp only [install,if_neg (dis a ha),h a ha]

theorem legacy_short (Q : Program q m k) : Short (legacy Q) 1 := by
  intro b i
  unfold edit decode legacy
  simp only
  split
  · exact Nat.zero_le _
  · rename_i r e
    obtain ⟨d,_,hd⟩ := Option.map_eq_some_iff.mp e
    subst r
    change (Edit.old i (d.actions i)).front.length ≤ 1
    cases d.actions i <;> simp [Edit.old]

theorem installed_short {P : Table q m k} {H : ℕ} (shortP : Short P H)
    (Q : Program q m k) (s : Fin q → Prop) [DecidablePred s] :
    Short (install P Q s) (max 1 H) := by
  intro b i
  by_cases h : s b.1
  · simpa only [edit,decode,install,if_pos h] using
      (legacy_short Q b i).trans (le_max_left 1 H)
  · simpa only [edit,decode,install,if_neg h] using (shortP b i).trans (le_max_right 1 H)

/-- One transition can preserve the source, duplicate it and also return
its tail. The targets may start with arbitrary words, including the source
word itself. No static letters are needed. -/
def fork (m : ℕ) : Table 1 m 3 :=
  ⟨fun _ _ => some ⟨0,fun i => ⟨[], if i=2 then .tail 0 else .copy 0⟩⟩⟩

theorem fork_short (m : ℕ) : Short (fork m) 0 := fun _ _ => Nat.le_refl _

theorem fork_run (b : Bank m 3) :
    Groups.run (bundle (fork m)) (pack ⟨0,b⟩ 0) =
      pack ⟨0,fun i => if i=2 then (b 0).tail else b 0⟩ 0 := by
  rw [bundle_run,apply_next]
  have e : (fun i : Fin 3 => (Edit.mk [] (if i=2 then .tail 0 else .copy 0)).read b) =
      fun i => if i=2 then (b 0).tail else b 0 := by
    funext i
    split <;> rfl
  simp only [fork,haltValue,instruction,Table.control,Option.map_some,Option.isNone_some,
    Bool.false_eq_true,if_false,e]

end Coconut.ParallelStore

/- StoreWalk.lean -/
namespace Coconut.ParallelStore
open C7R6StackTable FiniteCircuit
variable {q m k : ℕ}
set_option maxHeartbeats 780000
set_option maxRecDepth 9500


theorem visible (P : Table q m k) (x : Config q m k) (r : ℕ) (hr : r < 3)
    (i : Data q k) :
    Groups.run ((bundle P).take r) (pack x 0) (regIndex q m k (data i)) = values x 0 i := by
  unfold bundle pack
  rw [← List.map_take,Circuit.compileLayers_eval,← List.map_take,lower_run]
  simp only [FiniteCircuit.encode,Equiv.symm_apply_apply]
  obtain rfl|rfl|rfl : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  all_goals simp only [stages,List.take_succ_cons,List.take_zero,FiniteCircuit.run,
    thresholdLayer_eval,flagLayer_eval,frame_data]

def Walk (P : Table q m k) (x : ℕ → Config q m k) (t : ℕ) : Prop :=
  ∀ i < t, next P (x i) = x (i+1) ∧ ¬ halted P.control (x i)

theorem physical {P : Table q m k} {x : ℕ → Config q m k} {t : ℕ}
    (w : Walk P x t) :
    Groups.run (steps P t) (pack (x 0) 0) = pack (x t) 0 ∧
    ∀ j ≤ 3*t, let z := Groups.run ((steps P t).take j) (pack (x 0) 0)
      (∀ i, |z i| ≤ 1) ∧ z (regIndex q m k carrier) = 1 ∧
      ∀ d, z (regIndex q m k (data d)) = values (x (j/3)) 0 d := by
  induction t generalizing x with
  | zero =>
    refine ⟨rfl,?_⟩
    intro j hj
    obtain rfl : j = 0 := by omega
    have h := all_prefix P (x 0) 0 (by simp) 0
    exact ⟨h.1,h.2,visible P (x 0) 0 (by decide)⟩
  | succ t ih =>
    have h := w 0 (by omega)
    have step : Groups.run (bundle P) (pack (x 0) 0) = pack (x 1) 0 := by
      rw [bundle_run,h.1,(haltValue_zero _ _).mpr h.2]
    have rest := ih (x:=fun i => x (i+1)) (fun i hi => w (i+1) (by omega))
    refine ⟨by rw [steps,Groups.run_append,step];exact rest.1,?_⟩
    intro j hj
    by_cases small : j < 3
    · rw [steps,List.take_append_of_le_length (show j ≤ (bundle P).length by
        rw [bundle_length];omega), show j/3 = 0 by omega]
      have a := all_prefix P (x 0) 0 (by simp) j
      exact ⟨a.1,a.2,visible P (x 0) j small⟩
    · rw [steps,List.take_append,bundle_length,List.take_of_length_le
        (show (bundle P).length ≤ j by rw [bundle_length];omega),
        Groups.run_append,step,show j/3 = (j-3)/3+1 by omega]
      exact rest.2 (j-3) (by omega)

theorem inherited {P : Table q m k} {Q : Program q m k} {s : Fin q → Prop}
    (agree : On P Q s) (x : Config q m k) (t : ℕ)
    (stay : ∀ i < t, s (C7R6StackTable.run Q x i).pc ∧
      ¬ halted Q (C7R6StackTable.run Q x i)) : Walk P (C7R6StackTable.run Q x) t := by
  intro i hi
  obtain ⟨hin,go⟩ := stay i hi
  obtain ⟨step,halt⟩ := one_step agree _ hin
  refine ⟨step.trans (run_succ Q x i).symm,(haltValue_zero _ _).mp ?_⟩
  exact halt.trans ((haltValue_zero _ _).mpr go)

end Coconut.ParallelStore

/- NativeStackCompiler interface -/
namespace Coconut.ParallelStore

open C7R6StackTable
open NativeStackCompiler (Codec PC Separate Installed Segment State encode store wire
  passes first_return program program_installed store_at store_away)

variable {q k m : ℕ}

theorem install_off (P : Table q m k) (Q : Program q m k)
    (s : Fin q → Prop) [DecidablePred s] {a : Fin q} (outside : ¬s a) :
    (install P Q s).code a = P.code a := by
  funext h
  exact if_neg outside

/-- The same table supports all inherited instructions and then a real
parallel update at an external address. All right sides read b. -/
theorem write_at {P : Table q m k} {a : Fin q} {b : Bank m k} {r : RuleX q m k}
    (hit : P.code a (fun i => (b i).head?) = some r) :
    next P ⟨a,b⟩ = ⟨r.pc,fun i => (r.write i).read b⟩ ∧
    ¬ halted P.control ⟨a,b⟩ ∧
    Groups.run (bundle P) (pack ⟨a,b⟩ 0) =
      pack ⟨r.pc,fun i => (r.write i).read b⟩ 0 := by
  have st : next P ⟨a,b⟩ = ⟨r.pc,fun i => (r.write i).read b⟩ := by
    rw [apply_next]
    simp only [hit]
  have live : ¬ halted P.control ⟨a,b⟩ := by
    simp [halted,instruction,Table.control,hit]
  exact ⟨st,live,by rw [bundle_run,st,(haltValue_zero _ _).mpr live]⟩

/-- Install a component without increasing the bit coefficient for any
positive literal budget. The empty literal pool still permits one digit. -/
theorem install_family {P : Table q m k} {H L W : ℕ}
    (h : Short P H) (pos : 0 < W) (paid : H ≤ L * W)
    (Q : Program q m k) (s : Fin q → Prop) [DecidablePred s] :
    let T := install P Q s
    let D := common m (max 1 H)
    let B := 2^(bits q m k (max 1 L) * W)
    On T Q s ∧ 0 < D ∧ D ≤ B ∧ (bundle T).length = 3 ∧
    ∀ g ∈ bundle T, Size (cap q m k) g ∧
      (∀ i j, Represented D B (g.A i j)) ∧
      (∀ i j, Represented D B (g.C i j)) ∧
      (∀ i j, Represented D B (g.D i j)) := by
  have len : max 1 H ≤ max 1 L * W := by
    exact max_le ((show 1 ≤ W from pos).trans
      (Nat.le_mul_of_pos_left W (by omega)))
      (paid.trans (Nat.mul_le_mul_right W (le_max_right _ _)))
  exact ⟨installed P Q s, family _ (installed_short h Q s) pos len⟩

variable {ι α Λ σ : Type} {M : NativeStackCompiler.Table ι α Λ σ}
  {port : ι ↪ Fin k} {pc : PC M ↪ Fin q} {P : Table q 4 k} {Q : Program q 4 k}
  {x y : Config q 4 k} {t : ℕ}

/-- Even a prefix ending in the middle of the threshold or flag calculation
agrees on every coordinate. The exit row need not belong to Q. -/
theorem native_segment (agree : On P Q (Set.range pc))
    (seg : Segment Q port pc x y t) :
    Walk P (run Q x) t ∧ Groups.run (steps P t) (pack x 0) = pack y 0 ∧
    ∀ j, Groups.run ((steps P t).take j) (pack x 0) =
      Groups.run ((passes Q t).take j) (pack x 0) := by
  have stay : ∀ i < t, (run Q x i).pc ∈ Set.range pc ∧ ¬ halted Q (run Q x i) := by
    intro i hi
    obtain ⟨⟨a,h⟩,live⟩ := seg.2.1 i hi
    exact ⟨⟨a,h.symm⟩,live⟩
  exact ⟨inherited agree x t stay, (at_exit agree x t stay).trans (by rw [seg.1]),
    replay agree (passes Q) rfl (fun _ => rfl) x t (fun i hi => (stay i hi).1) 0⟩

/-- First arrival on the extended table. The command at the returned PC
has not yet run, and every strict group prefix shows an internal PC. -/
theorem native_return [DecidableEq ι] (c : Codec α) (ret : σ → Fin q)
    {b n : ℕ} (inst : Installed c M port pc ret Q) (apart : Separate M pc ret)
    (agree : On P Q (Set.range pc))
    (bound : ∀ l, NativeStackCompiler.primitiveCount (M l) ≤ b)
    (base : NativeStackCompiler.Bank k) {a z : State ι α Λ σ}
    (trace : NativeStackCompiler.follow M a n = some z) (stop : z.l = none) :
    let start := encode c M port pc ret base a
    let finish : Config q 4 k := ⟨ret z.var,store c port base z.stk⟩
    ∃ t, n ≤ t ∧ t ≤ 2*b*n ∧ Segment Q port pc start finish t ∧
      Walk P (run Q start) t ∧ (∀ i < t, ∀ v, (run Q start i).pc ≠ ret v) ∧
      (steps P t).length = 3*t ∧ (steps P t).length ≤ 6*b*n ∧
      Groups.run (steps P t) (pack start 0) = pack finish 0 ∧
      ∀ j ≤ 3*t, let r := Groups.run ((steps P t).take j) (pack start 0)
        (∀ i, |r i| ≤ 1) ∧ r (regIndex q 4 k carrier) = 1 ∧
        (∀ d, r (regIndex q 4 k (data d)) = values (run Q start (j/3)) 0 d) ∧
        (∀ i, (∀ u, port u ≠ i) → r (regIndex q 4 k (data (stack i))) =
          Stack.encode (base i)) ∧
        (j < 3*t → ∀ v, (run Q start (j/3)).pc ≠ ret v) := by
  intro start finish
  obtain ⟨t,lo,hi,seg,early⟩ := first_return c ret inst apart bound base trace stop
  obtain ⟨walk,out,same⟩ := native_segment agree seg
  refine ⟨t,lo,hi,seg,walk,early,length P t,?_,out,?_⟩
  · rw [length]
    rw [Nat.mul_assoc] at hi ⊢
    omega
  intro j hj
  rw [show Groups.run ((steps P t).take j) (pack start 0) = _ from same j]
  obtain ⟨size,carry,fields,kept,_⟩ := seg.physical.2 j hj
  refine ⟨size,carry,fields,?_,fun h => early (j/3) (by omega)⟩
  intro i off
  exact (kept i off).trans (congrArg Stack.encode (store_away c port base a.stk i off))

theorem steps_last (P : Table q m k) (t : ℕ) :
    steps P (t+1) = steps P t ++ bundle P := by
  induction t with
  | zero => simp [steps]
  | succ t ih =>
    change bundle P ++ steps P (t+1) = (bundle P ++ steps P t) ++ bundle P
    rw [ih,List.append_assoc]

/-- A single concrete patch. The host chooses the continuation from the
returned register and the actual top digits. The final three groups execute
that command, including any simultaneous copies and erasures. -/
theorem native_writeback [DecidableEq ι] (host : Table q 4 k)
    (c : Codec α) (M : NativeStackCompiler.Table ι α Λ σ)
    (port : ι ↪ Fin k) (pc : PC M ↪ Fin q) (ret : σ → Fin q)
    [DecidablePred (Set.range pc)] (apart : Separate M pc ret)
    {b n : ℕ} (bound : ∀ l, NativeStackCompiler.primitiveCount (M l) ≤ b)
    (base : NativeStackCompiler.Bank k) {a z : State ι α Λ σ}
    (trace : NativeStackCompiler.follow M a n = some z) (stop : z.l = none)
    {r : RuleX q 4 k}
    (hit : host.code (ret z.var) (fun i => (store c port base z.stk i).head?) = some r) :
    let Q := program c M port pc ret
    let T := install host Q (Set.range pc)
    let start := encode c M port pc ret base a
    let bank := store c port base z.stk
    ∃ t, n ≤ t ∧ t ≤ 2*b*n ∧
      Segment Q port pc start ⟨ret z.var,bank⟩ t ∧
      Walk T (run Q start) t ∧
      (∀ i < t, ∀ v, (run Q start i).pc ≠ ret v) ∧
      (∀ i, bank (port i) = wire c (z.stk i)) ∧
      (∀ i, (∀ u, port u ≠ i) → bank i = base i) ∧
      Groups.run (steps T t) (pack start 0) = pack ⟨ret z.var,bank⟩ 0 ∧
      (steps T (t+1)).length = 3*t+3 ∧ (steps T (t+1)).length ≤ 6*b*n+3 ∧
      Groups.run (steps T (t+1)) (pack start 0) =
        pack ⟨r.pc,fun i => (r.write i).read bank⟩ 0 := by
  intro Q T start bank
  have outside : ret z.var ∉ Set.range pc := by
    rintro ⟨i,e⟩
    exact apart i z.var e
  have live : T.code (ret z.var) (fun i => (bank i).head?) = some r := by
    unfold T
    rw [install_off host Q (Set.range pc) (a := ret z.var) outside]
    exact hit
  obtain ⟨t,lo,hi,seg,walk,early,len,cost,out,_⟩ :=
    native_return c ret (program_installed c M port pc ret) apart
      (installed host Q (Set.range pc)) bound base trace stop
  refine ⟨t,lo,hi,seg,walk,early,store_at c port base z.stk,store_away c port base z.stk,
    out,?_,?_,?_⟩
  · rw [length,Nat.mul_succ]
  · rw [length,Nat.mul_succ]
    exact Nat.add_le_add_right (len ▸ cost) 3
  · rw [steps_last,Groups.run_append]
    exact (congrArg (Groups.run (bundle T)) out).trans (write_at live).2.2

end Coconut.ParallelStore
