import Coconut.DecodedMachineHandoff
import Coconut.MomentCoefficientBound
import Coconut.MomentDecodeHandoff

/-! The logical reference loader of Appendix F, with the Appendix G.3
precision schedule. The supplied row contains the output of the query and
coefficient routines for that round. The loader consumes these outputs,
then runs the decoder, the handoff, and the first target instruction.
Physical capture positions, counter execution, and numerical evaluation
under §2.2 and Appendix J are caller obligations. -/
noncomputable section
namespace Coconut.ReferenceMomentLoader

open BaseFourCodeInit DecodePrecisionSchedule MomentReconstruction
open scoped BigOperators

/-- The coefficient routine and the ratio routine supply these two values
for each round in order. -/
structure RoundData where
  coefficient : ℝ
  reading : ℝ

/-- Schedules and node conditions are needed only on the nonempty branch.
The coefficient and moment on the right of each error bound are computed
by the actual interpolant definitions. -/
structure DataBounds {n : ℕ} (p : ℕ) (bits : Fin n → Bool)
    (x ω : Fin n → ℝ) (data : Fin n → RoundData) : Prop where
  dimension_pos : 0 < p
  nodes : ∀ j, x j ∈ Set.Icc (1/2 : ℝ) 1
  separation : ∀ j k, j ≠ k →
    1 / (640*(p : ℝ)*((n : ℝ)+2)^5) ≤ |x j - x k|
  weights : ∀ j, (1/3 : ℝ) ≤ ω j
  reading_range : ∀ r, 0 ≤ (data r).reading ∧ (data r).reading ≤ 1
  reading_error : ∀ r, |(data r).reading - moment x ω (MomentReconstruction.bitValue bits) r.val| ≤
    precision (queryBits p n) + precision (queryBits p n)/16
  coefficient_error : ∀ r, |(data r).coefficient - codeCoeff x ω r.val| ≤
    precision (coefficientBits n)

private def atRound {n : ℕ} (data : Fin n → RoundData) (r : ℕ) : RoundData :=
  if hr : r < n then data ⟨r, hr⟩ else ⟨0, 0⟩

/-- The empty branch starts at the independent F.9 empty exit. For
nonempty input, run the scaled accumulator, F.6 and F.7, then the
actual F.8 loop for n rounds. -/
def decodeExit {n : ℕ} (p m : ℕ) (data : Fin n → RoundData) :
    List Bool × RobustCodeStackDecode.Registers :=
  if n = 0 then ([], DecodedMachineHandoff.emptyExit)
  else
    let entry := MomentDecodeHandoff.run n (accumulatorBits p n)
      (fun r => (atRound data r).coefficient) (fun r => (atRound data r).reading)
      ⟨0, 0, 0, 0, 0, 0⟩
    let out := RobustCodeStackDecode.run m n
      ⟨entry.zcode, entry.readBit, entry.rightStack, entry.leftStack⟩
    (out.1, RobustCodeStackDecode.finish out.2)

structure Result (q workSlots tapeHeads : ℕ) where
  readBits : List Bool
  installed : DecodedMachineHandoff.Registers q workSlots tapeHeads
  firstPass : Bool × DecodedMachineHandoff.Registers q workSlots tapeHeads

/-- Return the state installed by the loader and the result of the
following target pass. The input bits are reconstructed from the rows. -/
def referenceLoader {q m n w t : ℕ} (p : ℕ) (M : Machine.Program q m)
    (A : Finset (Fin q)) (q0 : Fin q) (data : Fin n → RoundData)
    (work : Fin w → ℝ) (heads : Fin t → ℕ) (initFlag : ℝ) : Result q w t :=
  let exit := decodeExit p m data
  let installed := DecodedMachineHandoff.enter M A q0
    (DecodedMachineHandoff.loaderExit exit.2 work heads initFlag)
  ⟨exit.1, installed, DecodedMachineHandoff.pass M A q0 installed⟩

private theorem bitCode_range {n : ℕ} (hn : 0 < n) (bits : Fin n → Bool) :
    0 ≤ BaseFourCodeInit.bitCode bits ∧ BaseFourCodeInit.bitCode bits ≤ 1 := by
  constructor
  · rw [bitCode_eq_inputCode, inputCode]
    apply Finset.sum_nonneg
    intro i _
    apply mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/4) _)
    cases h : bits i <;> simp [MomentReconstruction.bitValue, h]
  · have hoff : 0 ≤ offset n := by
      rw [offset_eq_sum]
      exact Finset.sum_nonneg fun _ _ => pow_nonneg (by norm_num) _
    linarith [(trueCode_bounds hn bits).2, trueCode_eq_offset_add bits]

private theorem decoderEntry_error {n : ℕ} (p : ℕ) (hn : 0 < n) (bits : Fin n → Bool)
    (x ω : Fin n → ℝ) (data : Fin n → RoundData) (bounds : DataBounds p bits x ω data) :
    let entry := MomentDecodeHandoff.run n (accumulatorBits p n)
      (fun r => (atRound data r).coefficient) (fun r => (atRound data r).reading)
      ⟨0, 0, 0, 0, 0, 0⟩
    |entry.zcode - trueCode bits| < codeTolerance n ∧
      entry.leftStack = 0 ∧ entry.rightStack = 0 ∧ entry.readBit = 0 := by
  let C : ℝ := coefficientBound p n
  let ν := precision (queryBits p n)
  let θ := precision (coefficientBits n)
  let a := codeCoeff x ω
  let approx := fun r => (atRound data r).coefficient
  let readings := fun r => (atRound data r).reading
  let ideal := moment x ω (MomentReconstruction.bitValue bits)
  have hp : 0 < (p : ℝ) := by exact_mod_cast bounds.dimension_pos
  have hnReal : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : Function.Injective x := by
    intro j k h
    by_contra hjk
    have hsep := bounds.separation j k hjk
    rw [h, sub_self, abs_zero] at hsep
    exact (not_le_of_gt (by positivity : (0 : ℝ) < 1/(640*(p : ℝ)*((n : ℝ)+2)^5))) hsep
  have hω (j : Fin n) : ω j ≠ 0 := by
    exact ne_of_gt (lt_of_lt_of_le (by norm_num) (bounds.weights j))
  have hcode : (∑ r ∈ Finset.range n, a r * ideal r) = bitCode bits :=
    (bitCode_eq_sum_moments hn x ω hx hω bits).symm
  have hmass : (∑ r ∈ Finset.range n, |a r|) ≤ C :=
    MomentCoefficientBound.codeCoeff_mass_le_schedule
      bounds.dimension_pos x ω bounds.nodes bounds.separation bounds.weights
  obtain ⟨_, hν, _, hprec, hθ, hcoef, hscale⟩ := f5_budget p n hn
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hk : 1 ≤ accumulatorBits p n := by
    by_contra hk
    have hz : accumulatorBits p n = 0 := by omega
    rw [hz, pow_zero] at hscale
    have hs : 4 ≤ 4 * (n : ℝ) * (C + 1) := by nlinarith
    linarith
  have θ_le_one : θ ≤ 1 := by
    apply hcoef.trans
    have hδ := (codeTolerance_pos_le n hn).2
    apply (div_le_iff₀ (show 0 < 4*(n : ℝ) by linarith)).2
    linarith
  have ha (r : ℕ) (hr : r < n) : |approx r - a r| ≤ θ := by
    simpa only [approx, atRound, dif_pos hr] using bounds.coefficient_error ⟨r, hr⟩
  have happrox (r : ℕ) (hr : r < n) : |approx r| ≤ C + 1 := by
    have hterm : |a r| ≤ C := (Finset.single_le_sum (f := fun i => |a i|)
      (fun i _ => abs_nonneg (a i)) (Finset.mem_range.mpr hr)).trans hmass
    calc
      |approx r| = |(approx r - a r) + a r| := by rw [sub_add_cancel]
      _ ≤ |approx r - a r| + |a r| := abs_add_le _ _
      _ ≤ C + 1 := by linarith [ha r hr]
  have hread (r : ℕ) (hr : r < n) : 0 ≤ readings r ∧ readings r ≤ 1 := by
    simpa only [readings, atRound, dif_pos hr] using bounds.reading_range ⟨r, hr⟩
  have herr (r : ℕ) (hr : r < n) : |readings r - ideal r| ≤ ν + ν / 16 := by
    simpa only [readings, atRound, dif_pos hr] using bounds.reading_error ⟨r, hr⟩
  obtain ⟨_, _, he, _, _, hframe⟩ :=
    MomentDecodeHandoff.decoderEntry_spec hn (accumulatorBits p n) hk bits a approx ideal
      readings ⟨0, 0, 0, 0, 0, 0⟩ C ν ν θ hcode (bitCode_range hn bits)
      hmass hscale happrox hread herr ha hν rfl hprec hθ hcoef
  exact ⟨he, congrArg Prod.fst hframe, congrArg (fun v => v.2.1) hframe,
    congrArg (fun v => v.2.2) hframe⟩

/-- Both branches furnish the same interface to F.9. In the nonempty
case the read order comes from the actual F.8 run. -/
theorem decodeExit_spec {m n : ℕ} (hm : 2 ≤ m) (p : ℕ) (bits : Fin n → Bool)
    (x ω : Fin n → ℝ) (data : Fin n → RoundData) (hb : 0 < n → DataBounds p bits x ω data) :
    let exit := decodeExit p m data
    exit.1 = (List.ofFn bits).reverse ∧
    exit.2.leftStack = 0 ∧
    exit.2.rightStack = Stack.encode ((List.ofFn bits).map (RobustCodeStackDecode.symbol hm)) ∧
    exit.2.zcode = 0 ∧ exit.2.readSlot = 0 := by
  by_cases h : n = 0
  · subst n
    simp [decodeExit, DecodedMachineHandoff.emptyExit, Stack.encode]
  · have hn := Nat.pos_of_ne_zero h
    obtain ⟨he, hl, hr, _⟩ := decoderEntry_error p hn bits x ω data (hb hn)
    unfold decodeExit
    rw [if_neg h]
    dsimp only
    let entry := MomentDecodeHandoff.run n (accumulatorBits p n)
      (fun r => (atRound data r).coefficient) (fun r => (atRound data r).reading)
      ⟨0, 0, 0, 0, 0, 0⟩
    let initial : RobustCodeStackDecode.Registers :=
      ⟨entry.zcode, entry.readBit, entry.rightStack, entry.leftStack⟩
    obtain ⟨href, _, _, _, _⟩ := RobustCodeStackDecode.decode_correct hm bits initial hr he
    obtain ⟨hpush, hleft, hz, hbit⟩ := RobustCodeStackDecode.finish_correct hm bits initial hr he
    exact ⟨href, hleft.trans hl, hpush, hz, hbit⟩

/-- On either input path the initial configuration is installed with the
correct stack and acceptance, and its first transition is executed only
by the following pass. No accumulator or code equation is supplied. -/
theorem referenceLoader_spec {q m n w t : ℕ} (hm : 2 ≤ m) (p : ℕ) (M : Machine.Program q m)
    (A : Finset (Fin q)) (q0 : Fin q) (bits : Fin n → Bool) (x ω : Fin n → ℝ)
    (data : Fin n → RoundData) (hb : 0 < n → DataBounds p bits x ω data)
    (work : Fin w → ℝ) (heads : Fin t → ℕ) (initFlag : ℝ) :
    let out := referenceLoader p M A q0 data work heads initFlag
    let start : Machine.Config q m :=
      ⟨q0, [], (List.ofFn bits).map (RobustCodeStackDecode.symbol hm)⟩
    let next := Machine.step M start
    out.readBits = (List.ofFn bits).reverse ∧
    out.installed = ⟨Machine.encodeConfig start, .idle, DecodedMachineHandoff.accepted A q0,
      fun _ => 0, fun _ => 0, initFlag, 1⟩ ∧
    out.firstPass = (true, ⟨Machine.encodeConfig next, .idle,
      DecodedMachineHandoff.accepted A next.state, fun _ => 0, fun _ => 0, initFlag, 1⟩) := by
  obtain ⟨hreads, hleft, hright, _, _⟩ := decodeExit_spec hm p bits x ω data hb
  refine ⟨hreads, ?_, ?_⟩
  · exact (DecodedMachineHandoff.enter_spec M A q0 work heads initFlag
      (decodeExit p m data).2 [] _ hleft hright).2.2
  · exact DecodedMachineHandoff.first_target_pass M A q0 work heads initFlag
      (decodeExit p m data).2 [] _ hleft hright

/-- The number of logical decoder reads equals the number of supplied
rounds. The empty branch consumes no rows. This counts the recorded
decoder bits, with the physical query schedule supplied separately. -/
theorem read_count {m n : ℕ} (hm : 2 ≤ m) (p : ℕ) (bits : Fin n → Bool)
    (x ω : Fin n → ℝ) (data : Fin n → RoundData) (hb : 0 < n → DataBounds p bits x ω data) :
    (decodeExit p m data).1.length = n := by
  rw [(decodeExit_spec hm p bits x ω data hb).1]
  simp

private def testMachine : Machine.Program 2 3 where
  blank := 2
  table _ _ := some ⟨1, 0, .stay⟩

-- Empty input needs neither node assumptions nor a positive loading dimension.
example :
    let out := referenceLoader 0 testMachine {0} 0 (n := 0) (fun i => i.elim0)
      (w := 1) (t := 1) (fun _ => 7) (fun _ => 5) 1
    out.readBits = [] ∧ out.installed.target.right = 0 ∧ out.installed.accept = 1 ∧
      out.firstPass.1 = true ∧ out.firstPass.2.accept = 0 := by
  dsimp only
  obtain ⟨hr, hinit, hnext⟩ := referenceLoader_spec (by decide : 2 ≤ 3) 0 testMachine
    {0} 0 (n := 0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (by omega) (w := 1) (t := 1) (fun _ => 7) (fun _ => 5) 1
  rw [hinit, hnext]
  exact ⟨hr, rfl, by simp [DecodedMachineHandoff.accepted], rfl,
    by norm_num [DecodedMachineHandoff.accepted, Machine.step, Machine.applyRule, testMachine]⟩

private def oneRow (_ : Fin 1) : RoundData := ⟨1/2 + 1/2048, 1/2⟩

-- The single nonempty row is supplied with a nonzero coefficient error.
-- Its true bit enters the installed stack and the next pass accepts.
example :
    let out := referenceLoader 1 testMachine {1} 0 oneRow
      (w := 1) (t := 1) (fun _ => 7) (fun _ => 5) 1
    out.readBits = [true] ∧ out.installed.target.right = 1/4 ∧ out.installed.accept = 0 ∧
      out.firstPass.1 = true ∧ out.firstPass.2.accept = 1 := by
  dsimp only
  let bits : Fin 1 → Bool := fun _ => true
  let x : Fin 1 → ℝ := fun _ => 1
  let ω : Fin 1 → ℝ := fun _ => 1/2
  have hu : (Finset.univ : Finset (Fin 1)) = {0} := Finset.univ_unique
  have hm : moment x ω (MomentReconstruction.bitValue bits) 0 = 1/2 := by
    simp [moment, ω, bits, MomentReconstruction.bitValue]
  have ha : codeCoeff x ω 0 = 1/2 := by
    norm_num [codeCoeff, hu, isolateCoeff, lagrangeCoeff, Lagrange.basis_singleton, codeWeight, ω]
  have hd : DataBounds 1 bits x ω oneRow := by
    refine ⟨by decide, fun _ => by norm_num [x, Set.mem_Icc], ?_,
      fun _ => by norm_num [ω], fun _ => by norm_num [oneRow], ?_, ?_⟩
    · intro j k hjk
      exact (hjk (Subsingleton.elim j k)).elim
    · intro r
      have hr : r = 0 := Subsingleton.elim r 0
      subst r
      change |(oneRow 0).reading - moment x ω (MomentReconstruction.bitValue bits) 0| ≤ _
      rw [hm, (single_input_exponents 1).1]
      norm_num [oneRow, precision]
    · intro r
      have hr : r = 0 := Subsingleton.elim r 0
      subst r
      change |(oneRow 0).coefficient - codeCoeff x ω 0| ≤ _
      rw [ha, (single_input_exponents 1).2.1]
      norm_num [oneRow, precision, abs_of_nonneg]
  obtain ⟨hr, hinit, hnext⟩ := referenceLoader_spec (by decide : 2 ≤ 3) 1 testMachine
    {1} 0 bits x ω oneRow (fun _ => hd) (w := 1) (t := 1) (fun _ => 7) (fun _ => 5) 1
  rw [hinit, hnext]
  refine ⟨hr, ?_, by norm_num [DecodedMachineHandoff.accepted], rfl, ?_⟩
  · change Stack.encode [RobustCodeStackDecode.symbol (m := 3) (by decide) true] = _
    norm_num [Stack.encode, Stack.digit, Stack.base, RobustCodeStackDecode.symbol]
  · norm_num [DecodedMachineHandoff.accepted, Machine.step, Machine.applyRule, testMachine]

#print axioms read_count
#print axioms decodeExit_spec
#print axioms referenceLoader_spec

end Coconut.ReferenceMomentLoader
