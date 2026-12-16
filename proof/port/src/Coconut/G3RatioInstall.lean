import Coconut.G5DeployedSetup

/-!
# Install the two ratio stacks on a caller's table

The outer dispatch has already selected this arm (C+1 is high). The
caller supplies the eight G.3 addresses and an unrelated private bank.
Control addresses 0,1,2 are arm, the delayed local stop bit and done.
Addresses 3,4 are the caller's two bare stacks (C+11 and C+12).
One call loads three signed frames, R calls advance the actual local
machine, and the last call exports both stacks and clears the bank.
The caller dispatches elsewhere once done is high.
-/

namespace Coconut.G3RatioInstall
noncomputable section
open FiniteCircuit C7FixedTrialToRecords
open Groups (Group)
open G3SetupTape
open PostC7BudgetSetup.BudgetTape (liftedRows run_lifted)
open G5DeployedSetup.Switch
open G5DeployedSetup.OnWait (guard_left guard_right)
open F4FixedFeedbackSchedule.SelectGroup (neurons neuron_count)
open ScaleBounds (Bounded)
open EncodedConstantParser (bitStack)
open ConstantParserPrefixCost (binary)

set_option maxRecDepth 8500
set_option maxHeartbeats 850000

variable {d : ℕ}

/-- Everything outside the private machine and five named cells stays put. -/
def Outside (bank : Fin Ratio.a ↪ Fin d) (ctl : Fin 5 ↪ Fin d) (i : Fin d) : Prop :=
  (¬ ∃ j, bank j = i) ∧ (¬ ∃ j, ctl j = i)

structure Layout (d : ℕ) where
  one : Fin d
  source : Fin 8 ↪ Fin d
  bank : Fin Ratio.a ↪ Fin d
  ctl : Fin 5 ↪ Fin d
  split : ∀ j, ¬ ∃ k, bank k = ctl j
  unit : Outside bank ctl one
  keep : ∀ j, Outside bank ctl (source j)
  distinct : ∀ j, one ≠ source j

variable (L : Layout d)

def inputs (x : Vec d) : Vec 3 := fun i => x (L.source (Fin.castAdd 5 i))

/-- A wiring instruction has either a real input pin or a zero row. -/
def wire (pin : Option (Fin d)) : Fin d → ℚ :=
  match pin with
  | none => 0
  | some i => basis i

def sample (x : Vec d) (pin : Option (Fin d)) : ℝ :=
  match pin with
  | none => 0
  | some i => x i

theorem wire_eval (x : Vec d) (pin : Option (Fin d)) :
    dot (wire pin) x = sample x pin := by
  cases pin
  · exact dot_zero _
  · exact dot_basis _ _

def move (r : ℕ) (b : Fin Ratio.a → Option (Fin d)) (c : Fin 5 → Option (Fin d)) :
    Group d r where
  A := Function.extend L.bank (wire ∘ b) (Function.extend L.ctl (wire ∘ c) basis)
  C := 0
  D := 0

structure Image (x y : Vec d) (z : Vec Ratio.a) (c : Vec 5) : Prop where
  local_eq : y ∘ L.bank = z
  ports : ∀ j, y (L.ctl j) = c j
  held : ∀ i, Outside L.bank L.ctl i → y i = x i

theorem move_eval (r : ℕ) (b : Fin Ratio.a → Option (Fin d)) (c : Fin 5 → Option (Fin d))
    (x : Vec d) :
    Image L x (Groups.eval (move L r b c) x) (sample x ∘ b) (sample x ∘ c) := by
  have E (i : Fin d) :
      Groups.eval (move L r b c) x i = dot ((move L r b c).A i) x := by
    change dot ((move L r b c).A i) x + dot (0 : Fin r → ℚ) _ = _
    rw [dot_zero, add_zero]
  constructor
  · funext i
    rw [Function.comp_apply,E]
    simp only [move,L.bank.injective.extend_apply,Function.comp_apply,wire_eval]
  · intro j
    rw [E]
    have out : (move L r b c).A (L.ctl j) =
        Function.extend L.ctl (wire ∘ c) basis (L.ctl j) := by
      simp only [move,Function.extend,L.split j,↓reduceDIte]
    rw [out,L.ctl.injective.extend_apply]
    exact wire_eval _ _
  · intro i h
    rw [E]
    simp [move, Function.extend, h.1, h.2]

theorem Image.box {x y : Vec d} {z : Vec Ratio.a} {c : Vec 5}
    (h : Image L x y z c) (hx : Bounded 1 x) (hz : Bounded 1 z) (hc : Bounded 1 c) :
    Bounded 1 y := by
  intro i
  by_cases ib : ∃ j, L.bank j = i
  · obtain ⟨j,rfl⟩ := ib
    change |(y ∘ L.bank) j| ≤ 1
    rw [h.local_eq]
    exact hz j
  by_cases ic : ∃ j, L.ctl j = i
  · obtain ⟨j,rfl⟩ := ic
    rw [h.ports]
    exact hc j
  rw [h.held _ ⟨ib,ic⟩]
  exact hx i

def seed : Fin Ratio.a → Option (Fin d) :=
  Fin.append (Fin.append (Fin.append
    ![some L.one, some L.one, none]
    ![some (L.source 0), none, some (L.source 1), none, some (L.source 2)])
      (fun _ : Fin 8 => none))
    (fun _ : Fin (C7R6StackTable.width (G3SetupTape.Q Ratio.machine) 4 G3SetupTape.K) => none)

theorem seed_eq (x : Vec d) (one : x L.one = 1) :
    sample x ∘ seed L = Ratio.entry (inputs L x) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Function.comp_apply, seed, Ratio.entry, Fin.append_left]
    fin_cases j <;> first | rfl | exact one
  · simp only [Function.comp_apply,seed,Ratio.entry,Fin.append_right,sample,Pi.zero_apply]

/-- The last group of an advance samples the stop cell *after* all
five local groups. The switch sees its old value throughout the call. -/
def load : Group d 0 :=
  move L 0 (seed L) ![some L.one, none, none, none, none]

def notice : Group d (d + Ratio.g) :=
  move L (d + Ratio.g) (fun i => some (L.bank i))
    ![some L.one, some (L.bank Ratio.stopPort), none, none, none]

def send : Group d 0 :=
  move L 0 (fun _ => none)
    ![none, none, some L.one, some (L.bank Ratio.uPort), some (L.bank Ratio.lPort)]

def advance : List (Group d (d + Ratio.g)) :=
  liftedRows L.bank Ratio.rows ++ [notice L]

def work := fork L.one (L.ctl 1) (advance L) [send L]

def rows := fork L.one (L.ctl 0) [load L] (work L)

theorem depth_eq : (rows L).length = 6 := by
  simp only [rows,work,size,depth,advance,List.length_append,liftedRows,List.length_map,
    Ratio.rows_length,List.length_cons,List.length_nil]
  rfl

theorem width_eq (p : ℕ) :
    neurons p 0 (neurons p (p + Ratio.g) 0) = Ratio.g + 5*p := by
  rw [neuron_count,neuron_count]
  omega

def active (z : Vec Ratio.a) : Vec 5 := ![1, z Ratio.stopPort, 0, 0, 0]
def finished (z : Vec Ratio.a) : Vec 5 := ![0, 0, 1, z Ratio.uPort, z Ratio.lPort]

/-- The controls below are outside the private bank. In particular even
the caller's selector may change only on the last group of a call. -/
def Quiet (x : Vec d) : Prop :=
  ∀ i, (¬ ∃ j, L.bank j = i) → Stable L.one i (x i) (rows L) x

theorem single {r : ℕ} (x : Vec d) (one : x L.one = 1)
    (i : Fin d) (g : Group d r) :
    Stable L.one i (x i) [g] x := by
  intro k hk
  have h : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)
  subst k
  exact ⟨one,rfl⟩

theorem before (x : Vec d) (one : x L.one = 1)
    (i : Fin d) (out : ¬ ∃ j, L.bank j = i) :
    Stable L.one i (x i) (advance L) x := by
  intro k hk
  have le : k ≤ (liftedRows L.bank Ratio.rows).length := by
    simp only [advance, List.length_append, List.length_cons, List.length_nil] at hk
    exact Nat.le_of_lt_succ hk
  rw [advance,List.take_append_of_le_length le]
  have same : (liftedRows L.bank Ratio.rows).take k = liftedRows L.bank (Ratio.rows.take k) := by
    rw [liftedRows,liftedRows,←List.map_take]
  rw [same]
  have h := (run_lifted L.bank (Ratio.rows.take k) x).2
  exact ⟨(h _ L.unit.1).trans one, h _ out⟩

theorem load_call (x : Vec d) (hx : Bounded 1 x) (one : x L.one = 1)
    (idle : x (L.ctl 0) = 0) :
    Quiet L x ∧ Image L x (Groups.run (rows L) x)
      (Ratio.entry (inputs L x)) (active (Ratio.entry (inputs L x))) := by
  have st := single L x one (L.ctl 0) (load L)
  rw [idle] at st
  constructor
  · intro i _
    exact guard_left _ _ _ _ _ _ hx one idle st (single L x one i _)
  rw [rows,left _ _ _ _ _ hx one idle st]
  have e : sample x ∘ ![some L.one, none, none, none, none] =
      active (Ratio.entry (inputs L x)) := by
    unfold active
    rw [(Ratio.entry_ports _).2.2.1]
    funext j
    fin_cases j <;> first | exact one | rfl
  rw [← e, ← seed_eq L x one]
  exact move_eval L 0 _ _ x

theorem advance_call (x : Vec d) (hx : Bounded 1 x) (one : x L.one = 1)
    (arm : x (L.ctl 0) = 1) (flag : x (L.ctl 1) = 0) :
    Quiet L x ∧ Image L x (Groups.run (rows L) x)
      (Ratio.step (x ∘ L.bank)) (active (Ratio.step (x ∘ L.bank))) := by
  have st := before L x one (L.ctl 1) (L.split 1)
  rw [flag] at st
  have hold (i : Fin d) (out : ¬ ∃ j, L.bank j = i) :
      Stable L.one i (x i) (work L) x :=
    guard_left _ _ _ _ _ _ hx one flag st (before L x one i out)
  have ht := hold (L.ctl 0) (L.split 0)
  rw [arm] at ht
  constructor
  · intro i hi
    exact guard_right _ _ _ _ _ _ hx one arm ht (hold i hi)
  rw [rows,right _ _ _ _ _ hx one arm ht,work,left _ _ _ _ _ hx one flag st,
    advance,Groups.run_append]
  let y := Groups.run (liftedRows L.bank Ratio.rows) x
  have hy : y ∘ L.bank = Ratio.step (x ∘ L.bank) := (run_lifted L.bank Ratio.rows x).1
  have h := (run_lifted L.bank Ratio.rows x).2
  have last := move_eval L (d+Ratio.g) (fun i => some (L.bank i))
    ![some L.one, some (L.bank Ratio.stopPort), none, none, none] y
  rw [← hy]
  refine ⟨last.local_eq,?_,fun i hi => (last.held i hi).trans (h i hi.1)⟩
  intro j
  refine (last.ports j).trans ?_
  fin_cases j <;> first | rfl | exact (h _ L.unit.1).trans one

theorem send_call (x : Vec d) (hx : Bounded 1 x) (one : x L.one = 1)
    (arm : x (L.ctl 0) = 1) (flag : x (L.ctl 1) = 1) :
    Quiet L x ∧ Image L x (Groups.run (rows L) x) 0 (finished (x ∘ L.bank)) := by
  have st := single L x one (L.ctl 1) (send L)
  rw [flag] at st
  have hold (i : Fin d) : Stable L.one i (x i) (work L) x :=
    guard_right _ _ _ _ _ _ hx one flag st (single L x one i _)
  have ht := hold (L.ctl 0)
  rw [arm] at ht
  constructor
  · intro i _
    exact guard_right _ _ _ _ _ _ hx one arm ht (hold i)
  rw [rows,right _ _ _ _ _ hx one arm ht,work,right _ _ _ _ _ hx one flag st]
  have last := move_eval L 0 (fun _ => none)
    ![none, none, some L.one, some (L.bank Ratio.uPort), some (L.bank Ratio.lPort)] x
  refine ⟨last.local_eq,?_,last.held⟩
  intro j
  refine (last.ports j).trans ?_
  fin_cases j <;> first | rfl | exact one

theorem active_box (z : Vec Ratio.a) (hz : Bounded 1 z) : Bounded 1 (active z) := by
  intro j
  fin_cases j <;> first | exact hz Ratio.stopPort | norm_num [active]

theorem finished_box (z : Vec Ratio.a) (hz : Bounded 1 z) : Bounded 1 (finished z) := by
  intro j
  fin_cases j <;> first | exact hz Ratio.uPort | exact hz Ratio.lPort | norm_num [finished]

/-- Bank and five cells are empty when the caller selects this segment. -/
def Cleared (x : Vec d) : Prop :=
  (∀ i, x (L.bank i) = 0) ∧ ∀ j, x (L.ctl j) = 0

def run (x : Vec d) := Coupled.logical (rows L) x

theorem run_step (x : Vec d) (i : ℕ) :
    run L x (i+1) = Groups.run (rows L) (run L x i) := rfl

/-- At physical offset i+1 this is exactly local time i, on every private
wire, including the two cells sampled by the output instruction. -/
theorem simulate (x : Vec d) (hx : Bounded 1 x) (one : x L.one = 1)
    (cold : Cleared L x) (R : ℕ)
    (pre : ∀ i < R, Ratio.trace (inputs L x) i Ratio.stopPort = 0)
    (box : ∀ i ≤ R, Bounded 1 (Ratio.trace (inputs L x) i)) :
    let z := Ratio.trace (inputs L x)
    ∀ i ≤ R, Image L x (run L x (i+1)) (z i) (active (z i)) ∧
      Bounded 1 (run L x (i+1)) ∧ Quiet L (run L x i) := by
  intro z i
  induction i with
  | zero =>
    intro _
    have a := load_call L x hx one (cold.2 0)
    exact ⟨a.2,Image.box L a.2 hx (box 0 (Nat.zero_le _))
      (active_box _ (box 0 (Nat.zero_le _))),a.1⟩
  | succ i ih =>
    intro hi
    obtain ⟨m,b,_⟩ := ih (Nat.le_of_succ_le hi)
    have flag : run L x (i+1) (L.ctl 1) = 0 := (m.ports 1).trans (pre i hi)
    have step := advance_call L _ b ((m.held _ L.unit).trans one) (m.ports 0) flag
    rw [m.local_eq] at step
    have next : Image L x (run L x (i+1+1)) (z (i+1)) (active (z (i+1))) :=
      ⟨step.2.local_eq,step.2.ports,
        fun j h => (step.2.held j h).trans (m.held j h)⟩
    exact ⟨next,Image.box L next hx (box _ hi) (active_box _ (box _ hi)),step.1⟩

/-- Entry reads the actual eight caller fields. The same R controls the
trace, the first return and each charge. In the last image all private
wires are clear. The control vector is arm, delayed stop, done, u, L. -/
theorem run_spec (p n σ : ℕ) (hp : 0 < p) (hn : 0 < n)
    (x : Vec d) (hx : Bounded 1 x) (one : x L.one = 1) (cold : Cleared L x)
    (read : ∀ i, x (L.source i) = Stack.encode (fields p n σ i)) :
    let z := Ratio.trace (inputs L x)
    let y := run L x
    ∃ R, 0 < R ∧ (∀ i < R, z i Ratio.stopPort = 0) ∧ z R Ratio.stopPort = 1 ∧
      (∀ i ≤ R, Image L x (y (i+1)) (z i) (active (z i))) ∧
      (∀ i < R+2, Quiet L (y i) ∧ y i (L.ctl 2) = 0 ∧
        y i (L.ctl 3) = 0 ∧ y i (L.ctl 4) = 0) ∧
      (∀ i ≤ R+2, Bounded 1 (y i) ∧ ∀ j, Outside L.bank L.ctl j → y i j = x j) ∧
      Image L x (y (R+2)) 0
        ![0,0,1,bitStack (binary (F4ClippedRatio.workBits n (output p n σ 1) (output p n σ 2))),
          bitStack (binary (F4ClippedRatio.rounds (output p n σ 1) (output p n σ 2)))] ∧
      R ≤ Ratio.ticks p n σ ∧
      R ≤ Ratio.factor p * LoaderPrefixBudget.prefixWidth (n+2) σ ^ 8 ∧
      R ≤ Ratio.fixedFactor p σ * (n+2)^6 * G5SharpLoadTime.logN n := by
  intro z y
  obtain ⟨R,pos,pre,flag,box,uu,ll,_,_,_,ht,hq,hf⟩ :=
    Ratio.at_row p n σ hp hn x L.source read
  have sim := simulate L x hx one cold R pre box
  obtain ⟨m,b,_⟩ := sim R le_rfl
  have sendNow := send_call L _ b ((m.held _ L.unit).trans one)
    (m.ports 0) ((m.ports 1).trans flag)
  rw [m.local_eq] at sendNow
  have last : Image L x (y (R+2)) 0 (finished (z R)) :=
    ⟨sendNow.2.local_eq,sendNow.2.ports,
      fun j h => (sendNow.2.held j h).trans (m.held j h)⟩
  refine ⟨R,pos,pre,flag,fun i hi => (sim i hi).1,?_,?_,?_,ht,hq,hf⟩
  · intro i hi
    have q : Quiet L (y i) := by
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with eq | lt
      · rw [eq]
        exact sendNow.1
      exact (sim i (Nat.le_of_lt_succ lt)).2.2
    cases i with
    | zero => exact ⟨q,cold.2 2,cold.2 3,cold.2 4⟩
    | succ j =>
      have v := (sim j (by omega)).1
      exact ⟨q,v.ports 2,v.ports 3,v.ports 4⟩
  · intro i hi
    rcases hi.eq_or_lt with eq | lt
    · rw [eq]
      exact ⟨Image.box L last hx (fun _ => by simp) (finished_box _ (box R le_rfl)),last.held⟩
    cases i with
    | zero => exact ⟨hx,fun _ _ => rfl⟩
    | succ j =>
      have v := sim j (by omega)
      exact ⟨v.2.1,v.1.held⟩
  · change z R Ratio.uPort = _ at uu
    change z R Ratio.lPort = _ at ll
    unfold finished at last
    rw [uu,ll] at last
    exact last

/-- Total charge for a nonempty call, including both physical moves.
The first coefficient can be fixed before choosing σ. -/
theorem local_cost (p n σ R : ℕ) (pos : 0 < R) (time : R ≤ Ratio.ticks p n σ) :
    R+2 ≤ 3 * Ratio.factor p * LoaderPrefixBudget.prefixWidth (n+2) σ ^ 8 ∧
    R+2 ≤ 3 * Ratio.fixedFactor p σ * (n+2)^6 * G5SharpLoadTime.logN n := by
  have h : R+2 ≤ 3 * Ratio.ticks p n σ := by omega
  constructor
  · rw [Nat.mul_assoc 3]
    exact h.trans (Nat.mul_le_mul_left 3 (Ratio.ticks_prefix p n σ))
  · rw [Nat.mul_assoc 3,Nat.mul_assoc 3]
    exact h.trans (Nat.mul_le_mul_left 3 (Ratio.ticks_fixed p n σ))

/-- The caller has already paid two passes for the C+1 copy. Here e
counts any other initialization. Only R belongs in the ratio term. -/
theorem charge {T R e bound : ℕ} (paid : 2 + T + (R + (2+2+e)) ≤ bound) :
    2 + T + 2 + (R+2) + e ≤ bound := by omega

end
end Coconut.G3RatioInstall
