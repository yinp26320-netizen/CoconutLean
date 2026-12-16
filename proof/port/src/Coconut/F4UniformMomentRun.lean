import Batteries.Tactic.OpenPrivate
import Coconut.E3PrivateTrace
import Coconut.E3RequestWord
import Coconut.F1ReturnToNextRequest
import Coconut.F3CoefficientRun
import Coconut.G2DeployedParameters
import Coconut.F4ReciprocalTape
import Coconut.G5DeployedSetup
import Coconut.G2TargetPrefix
import Coconut.G2WaitCommit
import Coconut.G2CaptureResidual
import Coconut.G2ExitCarrierBound
import Coconut.G3SetupTape

/-! # Fixed computation after an arbitrary F.4 return packet

145-page manuscript e882d36c, E.2, F.3–F.5 and G.1–G.3.
The ordinary column uses the same rational groups for all lengths, bit
words and clocks. It starts with the observations and tapes installed.
It has no raw-prompt or CALL/PREP reachability hypothesis hidden in
its guard bounds. The deployed lemmas use the single shared pair of clock
groups in G+5 and the actual cache in that network. The raw prefix,
shared-length successor, coefficient installation, capture and ordinary
segment have separate entry lemmas. The post-return table includes the
integer division from the two input records. The intervening query and
controller programs still have to establish their entry conditions.

Successor.raw_setup closes the local setup clock on the reserved table.
Sample.active uses actual caches independently of any WAIT compiler.
Sample.wait_capture only needs the logical WaitLaw and reached RESET.
Sample.wait_obstruction shows why the old final merge cannot be used.
Caller.returned links the shadow and the two local write instructions
without inferring that the global table already runs them.
Caller.installed_wait discharges the revised G2WaitCommit clock law,
derives the inverse-square identity with an exact caller sum, and
takes the physical run through DISPATCH given local installation.
Caller.deployed_call supplies that installation for the routed program
on the revised decoder given a reached RESET.
The old raw_setup result is not a prefix of this new decoder.
Caller.word_calls_magnitude obtains the gated publication from empty KV, and
eliminates both the scale residual and the query-error hypotheses.
For each use it needs the intervening legal segment up to the recorded
RESET, the stored magnitude estimate, and the absolute position bound.
Caller.word_calls derives this case from the integer root record.
Caller.exit_next selects the final single group through the old setup,
shared length, and completion branches with the CALL priority intact.
Caller.copy_window extends the logical orbit through the actual shared-length copy.
Caller.request_inputs duplicates the three real operands without changing the sources.
Caller.PulseSpace.next reserves the 512-cell query region and routes two groups or RESET.
Caller.halt_calls consumes the reached HALT row, the final gate's logical postcondition
and the held shadows. The physical closing pass is part of the resulting execution.
Caller.copy_from_word enters the same priority program from an empty cache and
derives the two shared-length steps from the actual nonempty publication.
Caller.PulseSpace.request_from_call executes ISSUE, SAVE and request conversion
from the reached CALL row up to the first input of the pulse initializer.
Caller.PulseSpace.engine uses the two fixed query groups at their own physical depth.
Caller.PulseSpace.answer_from_word consumes the installed CALL and takes the same
run through RESET and, once the CAPTURE index is bounded, through DISPATCH.
Caller.PulseSpace.resume_at gives the two real operands and the rearmed
control, including the cleared converter and the preserved source words.
Reaching CALL from the coefficient engine remains a deployment obligation.
The delivered sample estimate concerns the mathematical ratio loop.
-/

namespace Coconut.F4UniformMomentRun
open FiniteCircuit F4FixedFeedbackSchedule F4FixedFeedbackSchedule.CallerBank
open ScaleBounds (Bounded)
noncomputable section
set_option maxHeartbeats 1000000

open private slotOrder arithmetic_chain_prefix waiting_valid clip_mem entryValid
  from Coconut.F4FixedFeedbackSchedule

private theorem binary_box (s : BinaryInput.State) (hs : BinaryPhysical.WellFormed s) :
    Bounded 1 (BinaryPhysical.encoded s) := by
  have code (n : ℕ) : |SeedCounter.code n| ≤ 1 := by
    obtain ⟨lo,hi⟩ := SeedCounter.code_bounds n
    rw [abs_of_nonneg lo]
    exact hi.le.trans (by norm_num)
  obtain ⟨q,b,a,k,h,l,rfl⟩ := hs
  have stack : |EncodedConstantParser.bitStack b| ≤ 1 := by
    unfold EncodedConstantParser.bitStack
    obtain ⟨lo,hi⟩ := Stack.encode_bounds (b.map EncodedConstantParser.bitGlyph)
    rw [abs_of_nonneg lo]
    exact hi.trans ((Stack.cap_lt_half _).le.trans (by norm_num))
  have flag (P : Prop) [Decidable P] : |if P then (1 : ℝ) else 0| ≤ 1 := by
    by_cases hP : P <;> simp [hP]
  intro i
  unfold BinaryPhysical.encoded FiniteCircuit.encode
  cases BinaryPhysical.index.symm i with
  | reg r =>
    cases r <;> simp only [BinaryPhysical.render,BinaryPhysical.read,BinaryPhysical.model] <;>
      first | exact code _ | exact stack | exact flag _ | norm_num
  | _ => simp [BinaryPhysical.render]

private theorem bank_box (s : State) (hs : s.Valid) (b c : BinaryInput.State)
    (hb : BinaryPhysical.WellFormed b) (hc : BinaryPhysical.WellFormed c)
    (d : ℝ) (hd : |d| ≤ 1) :
    Bounded 1 (Joined.statePack s noneKept b c d) := by
  have main : Bounded 1 (encoded s noneKept) := by
    intro i
    obtain ⟨t,rfl⟩ := (slotOrder 0).surjective i
    rw [show slotOrder 0 t = location t from rfl,encoded_coordinate]
    cases t with
    | reg r =>
      by_cases hr : r = .productResult
      · subst r; exact hs.2
      · exact (abs_of_nonneg (hs.1 r hr).1).trans_le (hs.1 r hr).2
    | pc q => simp only [render]; split <;> norm_num
    | work w => simp [render]
    | flag f => simp [render]
    | kept j => exact Fin.elim0 j
  intro i
  unfold Joined.statePack Joined.pack
  rcases (Joined.order 0).symm i with j | ⟨_ | _,j⟩ | (_ | _)
  · exact main j
  · exact binary_box b hb j
  · exact binary_box c hc j
  · exact hd
  · norm_num

private theorem valid_before {m : ℕ} {s t : State} (path : Chain m s t) (j : ℕ) (hj : j < m) :
    ((step^[j]) s).Valid := by
  induction path generalizing j with
  | nil => omega
  | cons valid _ ih =>
    cases j with
    | zero => exact valid
    | succ j =>
      rw [Function.iterate_succ_apply]
      exact ih _ (by omega)

private theorem output_valid (u L : ℕ) (x y : ℝ) (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
    (Joined.outputState u L x y).Valid := by
  have values : (repeatedResult u L x y).1 ∈ Set.Icc 0 1 ∧ (repeatedResult u L x y).2 ∈ Set.Icc 0 1 := by
    induction L generalizing x y with
    | zero => exact ⟨hx,hy⟩
    | succ L ih => exact ih _ _ (clip_mem _) (clip_mem _)
  have h := entryValid u 0 values.1 values.2
  exact ⟨fun r hr => by cases r <;> exact h.1 _ hr,h.2⟩

theorem joined_box (u L : ℕ) (x y : ℝ) (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1)
    (j : ℕ) (hj : j ≤ Joined.totalPasses u L) :
    Bounded 1 ((Groups.run (Joined.groups 0))^[j] (Joined.start u L x y noneKept)) := by
  by_cases early : j ≤ binaryPairTicks u L
  · rw [Joined.load_prefix _ _ _ _ hx hy _ _ early]
    exact bank_box _ (waiting_valid x y hx hy) _ _ (Joined.walk_wf _ _) (Joined.walk_wf _ _) _ (by norm_num)
  have sub : j = (j - (binaryPairTicks u L + 1)) + (binaryPairTicks u L + 1) := by omega
  have len : j - (binaryPairTicks u L + 1) ≤ L * roundSteps u + 1 := by
    unfold Joined.totalPasses at hj; omega
  have done (z : ℕ) : BinaryPhysical.WellFormed (binaryDone z) := by
    rw [← binary_done_ge z (binaryTicks z) le_rfl]
    exact Joined.walk_wf _ _
  rcases len.eq_or_lt with eq|lt
  · rw [show j = Joined.totalPasses u L by unfold Joined.totalPasses; omega, Joined.run_groups _ _ _ _ hx hy]
    exact bank_box _ (output_valid u L x y hx hy) _ _ (done _) (done _) _ (by norm_num)
  · rw [sub,Function.iterate_add_apply,Joined.run_to_handoff _ _ _ _ hx hy,
      arithmetic_chain_prefix (exitChain u L x y hx hy) _ _ _ lt.le]
    exact bank_box _ (valid_before (exitChain u L x y hx hy) _ lt) _ _ (done _) (done _) _ (by norm_num)

end
end Coconut.F4UniformMomentRun

namespace Coconut.F4UniformMomentRun
open FiniteCircuit F4FixedFeedbackSchedule F4FixedFeedbackSchedule.CallerBank
open ScaleBounds (Bounded)
noncomputable section
set_option maxHeartbeats 1000000

open F4ClippedRatio (rounds workBits dyadic)
open F4RealRatioLoop (truncatedStart)
variable {p : ℕ} (F : Layout p)

private theorem bank_at (j : Fin BankWidth) : bank F j = F (.bank j) := rfl

def outside (i : Fin p) : Prop :=
  i ≠ F .x ∧ i ≠ F .y ∧ i ≠ F .run ∧ i ≠ F .retire ∧
    (∀ q, i ≠ F (.pc q)) ∧ ∀ k, bank F k ≠ i

def orbit (F : Layout p) (next : Fin 15) (v : Vec p) (j : ℕ) :=
  (Groups.run (CallerInstall.program F next 1))^[j] v

/-- Only the two binary counters and the current row are supplied.
The guard in the fixed program has radius one, independent of both counters. -/
structure Armed (u L : ℕ) (v : Vec p) : Prop where
  box : Bounded 1 v
  unit : v (F .carrier) = 1
  run : v (F .run) = 1
  retire : v (F .retire) = 1
  x : v (F .x) ∈ Set.Icc 0 1
  y : v (F .y) ∈ Set.Icc 0 1
  uBits : v (F (.bits false)) = EncodedConstantParser.bitStack (ConstantParserPrefixCost.binary u)
  lBits : v (F (.bits true)) = EncodedConstantParser.bitStack (ConstantParserPrefixCost.binary L)

variable (next : Fin 15) (v : Vec p) {u L : ℕ}

/-- In particular, the domain bound for every speculative return mux follows
from the initial state. There is no time-dependent weight or guard budget. -/
theorem arithmetic_bounds (input : Armed F u L v) (j : ℕ) (hj : j ≤ Joined.totalPasses u L) :
    let w := Groups.eval (CallerInstall.copyGroup F) v
    let y := (Groups.run (arithmeticGroups F))^[j] w
    Bounded 1 y ∧ Bounded 1 (CallerProgram.tested F w j) ∧
    (∀ i, i ≠ F .retire → (∀ k, bank F k ≠ i) → y i = v i) := by
  intro w y
  have hinit := CallerInstall.copied_start F v u L input.unit input.uBits input.lBits
  have hx : w (F .x) ∈ Set.Icc 0 1 := by
    rw [show w (F .x) = _ from CallerInstall.copy_port F v .x (by decide) (by simp)]
    exact input.x
  have hy : w (F .y) ∈ Set.Icc 0 1 := by
    rw [show w (F .y) = _ from CallerInstall.copy_port F v .y (by decide) (by simp)]
    exact input.y
  have keep (i : Fin p) (ht : i ≠ F .retire) (hb : ∀ k, bank F k ≠ i) : y i = v i :=
    (arithmetic_preserves F w i j hb).trans (CallerInstall.copy_keeps F v i ht hb)
  have hyb : Bounded 1 y := by
    intro i
    by_cases ib : ∃ k, bank F k = i
    · obtain ⟨k,rfl⟩ := ib
      have eq := arithmetic_restrict F w j
      rw [hinit] at eq
      exact (congrArg abs (congrFun eq k)).trans_le (joined_box u L _ _ hx hy j hj k)
    have hb := not_exists.mp ib
    by_cases ht : i = F .retire
    · subst i
      rw [show y (F .retire) = w (F .retire) from arithmetic_preserves F w _ j hb]
      simp [w]
    exact (congrArg abs (keep i ht hb)).trans_le (input.box i)
  refine ⟨hyb,?_,keep⟩
  intro i
  by_cases eq : i = F .retire
  · subst i
    rw [CallerProgram.tested,retirement_clock F w u L j hx hy hinit hj]
    split <;> norm_num
  rw [CallerProgram.tested,retirement_eval,if_neg eq]
  exact hyb i

private theorem normalized_guard (input : Armed F u L v) :
    ∀ j, 0 < j → j ≤ Joined.totalPasses u L →
      Bounded ((1:ℚ):ℝ) (CallerProgram.tested F (Groups.eval (CallerInstall.copyGroup F) v) j) := by
  intro j _ hj
  rw [Rat.cast_one]
  exact (arithmetic_bounds F v input j hj).2.1

theorem before_return (input : Armed F u L v) (j : ℕ) (hj : j < Joined.totalPasses u L) :
    let z := orbit F next v j
    Bounded 1 z ∧ z (F .carrier) = 1 ∧ z (F .run) = 1 ∧
    ∀ i, i ≠ F .retire → (∀ k, bank F k ≠ i) → z i = v i := by
  intro z
  by_cases hz : j = 0
  · subst j; exact ⟨input.box,input.unit,input.run,fun _ _ _ => rfl⟩
  let w := Groups.eval (CallerInstall.copyGroup F) v
  have eq : z = (Groups.run (arithmeticGroups F))^[j] w := by
    refine (CallerInstall.run_eq F next 1 (by norm_num) v u L input.x input.y input.unit input.retire
      input.uBits input.lBits (normalized_guard F v input) j (by omega) hj.le).trans ?_
    apply CallerProgram.run_before_commit F next 1 (by norm_num) w u L
    · rw [show w (F .x) = _ from CallerInstall.copy_port F v .x (by decide) (by simp)]
      exact input.x
    · rw [show w (F .y) = _ from CallerInstall.copy_port F v .y (by decide) (by simp)]
      exact input.y
    · exact (CallerInstall.copy_port F v .carrier (by decide) (by simp)).trans input.unit
    · exact CallerInstall.copy_clears F v
    · exact CallerInstall.copied_start F v u L input.unit input.uBits input.lBits
    · exact fun i hp hi => normalized_guard F v input i hp hi.le
    · exact hj
  rw [eq]
  obtain ⟨box,_,keep⟩ := arithmetic_bounds F v input j hj.le
  exact ⟨box,(keep _ (by simp [F.injective.eq_iff]) (by simp [bank_at,F.injective.eq_iff])).trans input.unit,
    (keep _ (by simp [F.injective.eq_iff]) (by simp [bank_at,F.injective.eq_iff])).trans input.run,keep⟩

theorem return_exact (input : Armed F u L v) :
    let z := orbit F next v (Joined.totalPasses u L)
    let target := repeatedResult u L (v (F .x)) (v (F .y))
    z (F .x) = target.1 ∧ z (F .y) = target.2 ∧ z (F .run) = 0 ∧ z (F .retire) = 0 ∧
    (∀ q, z (F (.pc q)) = if q = next then 1 else 0) ∧ z (F .carrier) = 1 ∧
    z (F .obsA) = v (F .obsA) ∧ z (F .obsB) = v (F .obsB) ∧
    (∀ i, outside F i → z i = v i) ∧ (∀ i, z (bank F i) = 0) ∧ Bounded 1 z := by
  intro z target
  let j := Joined.totalPasses u L
  let w := Groups.eval (CallerInstall.copyGroup F) v
  have test := normalized_guard F v input
  have eq : z = Groups.eval (returnGroup (r:=0) F next) (CallerProgram.tested F w j) := by
    refine (CallerInstall.run_eq F next 1 (by norm_num) v u L input.x input.y input.unit input.retire
      input.uBits input.lBits test j (by unfold j Joined.totalPasses; omega) le_rfl).trans ?_
    refine CallerProgram.run_commit F next 1 (by norm_num) w u L ?_ ?_ ?_ (CallerInstall.copy_clears F v)
      (CallerInstall.copied_start F v u L input.unit input.uBits input.lBits) test
    · rw [show w (F .x) = _ from CallerInstall.copy_port F v .x (by decide) (by simp)]
      exact input.x
    · rw [show w (F .y) = _ from CallerInstall.copy_port F v .y (by decide) (by simp)]
      exact input.y
    · exact (CallerInstall.copy_port F v .carrier (by decide) (by simp)).trans input.unit
  obtain ⟨ox,oy,off,ret,pcs,car,obsA,obsB⟩ :=
    CallerInstall.run_reads F next 1 (by norm_num) v u L input.x input.y input.unit input.retire
      input.uBits input.lBits test
  obtain ⟨_,box,keep⟩ := arithmetic_bounds F v input j le_rfl
  have saved (i) (h : outside F i) : z i = v i := by
    obtain ⟨hx,hy,hr,ht,hp,hb⟩ := h
    rw [eq,return_keeps _ _ _ _ hx hy hr ht hp (fun k => (hb k).symm),CallerProgram.tested,retirement_eval,if_neg ht]
    exact keep i ht hb
  have clear (i) : z (bank F i) = 0 := by rw [eq,return_clears_bank]
  refine ⟨ox,oy,off,ret,pcs,car,obsA,obsB,saved,clear,?_⟩
  intro i
  by_cases hx : i = F .x
  · subst i; rw [eq,(return_reads F next _).1]; exact box _
  by_cases hy : i = F .y
  · subst i; rw [eq,(return_reads F next _).2.1]; exact box _
  by_cases hr : i = F .run
  · subst i; rw [show z _ = 0 from off]; norm_num
  by_cases ht : i = F .retire
  · subst i; rw [show z _ = 0 from ret]; norm_num
  by_cases hp : ∃ q, i = F (.pc q)
  · obtain ⟨q,rfl⟩ := hp
    rw [show z _ = _ from pcs q]; split <;> norm_num
  by_cases hb : ∃ k, bank F k = i
  · obtain ⟨k,rfl⟩ := hb
    rw [clear]; norm_num
  rw [saved i ⟨hx,hy,hr,ht,not_exists.mp hp,not_exists.mp hb⟩]
  exact input.box i

end
end Coconut.F4UniformMomentRun

namespace Coconut.F4UniformMomentRun
open FiniteCircuit F4FixedFeedbackSchedule F4FixedFeedbackSchedule.CallerBank
open ScaleBounds (Bounded)
noncomputable section
set_option maxHeartbeats 1000000

namespace Load
open F4EncodedPopGate (encode reference)
open F4ReciprocalBitStream (valueLE)
open F4RealRatioLoop (truncatedStart)
open F4ClippedRatio (workBits rounds)
variable {p : ℕ} (F : Layout p)

def pop : F4PopWriteGroup.Layout p where
  tags := ⟨F .carrier,F (.bank 0),F (.bank 1),F (.bank 2),
    by simp [F.injective.eq_iff],by simp [F.injective.eq_iff],by simp [F.injective.eq_iff],
    by simp [F.injective.eq_iff],by simp [F.injective.eq_iff]; omega,by simp [F.injective.eq_iff]⟩
  source := F .obsA
  accum := F .y
  source_unit := by simp [F.injective.eq_iff]
  source_stack := by simp [F.injective.eq_iff]
  source_zero := by simp [F.injective.eq_iff]
  source_one := by simp [F.injective.eq_iff]
  accum_unit := by simp [F.injective.eq_iff]
  accum_stack := by simp [F.injective.eq_iff]
  accum_zero := by simp [F.injective.eq_iff]
  accum_one := by simp [F.injective.eq_iff]
  source_accum := by simp [F.injective.eq_iff]

/-- The first probe carries retire=1. Only an empty *first* probe copies A.
A nonempty probe consumes the mark, even when its popped digit is zero. -/
def armGroup : Groups.Group p 6 where
  A i := if i = F .x then basis (F .carrier) - basis (F .obsB)
    else if i = F .run ∨ i = F .retire then basis (F .carrier) - basis (F (.bank 1))
    else if i = F (.bank 1) ∨ i = F (.bank 2) then 0 else basis i
  C _ := basis (F .obsA) + basis (F .retire) - basis (F (.bank 1)) - basis (F .carrier)
  D i := if i = F .y then basis 0 else 0

def program := F4PopWriteGroup.program (pop F) ++ [armGroup F]

theorem armGroup_eval (v : Vec p) (i : Fin p) :
    Groups.eval (armGroup F) v i =
    (if i = F .x then v (F .carrier) - v (F .obsB)
    else if i = F .run ∨ i = F .retire then v (F .carrier) - v (F (.bank 1))
    else if i = F (.bank 1) ∨ i = F (.bank 2) then 0 else v i) +
    if i = F .y then relu (v (F .obsA) + v (F .retire) - v (F (.bank 1)) - v (F .carrier)) else 0 := by
  change dot ((armGroup F).A i) v + dot ((armGroup F).D i) (fun k => relu (dot ((armGroup F).C k) v)) = _
  simp only [armGroup]
  split_ifs <;> simp [dot_basis,dot_sub,dot_add]

def Keep (i : Fin p) : Prop :=
  i ≠ F .x ∧ i ≠ F .y ∧ i ≠ F .run ∧ i ≠ F .retire ∧ ∀ k, bank F k ≠ i

theorem holds (v : Vec p) (hu : v (F .carrier) = 1) (i : Fin p) (hi : Keep F i) :
    Groups.run (program F) v i = v i := by
  obtain ⟨hx,hy,hr,ht,hb⟩ := hi
  rw [program,Groups.run_append]
  change Groups.eval (armGroup F) _ i = _
  rw [armGroup_eval,if_neg hx,if_neg (not_or.mpr ⟨hr,ht⟩),
    if_neg (not_or.mpr ⟨show i ≠ F (.bank 1) from (hb 1).symm,show i ≠ F (.bank 2) from (hb 2).symm⟩),if_neg hy,add_zero]
  exact F4PopWriteGroup.preserves (pop F) v hu i (hb 0).symm (hb 1).symm (hb 2).symm hy

theorem holds_many (v : Vec p) (hu : v (F .carrier) = 1) (j : ℕ) (i : Fin p) (hi : Keep F i) :
    (Groups.run (program F))^[j] v i = v i := by
  induction j generalizing v with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    exact (ih _ ((holds F v hu _ (by simp [Keep,bank_at,F.injective.eq_iff])).trans hu)).trans (holds F v hu i hi)

structure Row (v : Vec p) (bits : List Bool) (A B y : ℝ) (first : Bool) : Prop where
  box : Bounded 1 v
  unit : v (F .carrier) = 1
  a : v (F .obsA) = A
  b : v (F .obsB) = B
  y0 : v (F .y) = y
  stack : v (F (.bank 0)) = encode bits
  run : v (F .run) = 0
  retire : v (F .retire) = if first then 1 else 0
  mark : first = true → y = 0
  rangeA : A ∈ Set.Icc 0 1
  rangeB : B ∈ Set.Icc 0 1
  rangeY : y ∈ Set.Icc 0 1

variable {v : Vec p} {bits : List Bool} {A B y : ℝ} {first : Bool}

theorem action (h : Row F v bits A B y first) {s d a z : ℝ}
    (hout : F4EncodedPopMargin.run (encode bits) A y = ⟨s,d,a,z⟩)
    (hs : |s| ≤ 1) (ha : a = 0 ∨ a = 1)
    (hz : z + relu (A + (if first then 1 else 0) - a - 1) ∈ Set.Icc 0 1) :
    let w := Groups.run (program F) v
    Bounded 1 w ∧ w (F .x) = 1 - B ∧ w (F .y) = z + relu (A + (if first then 1 else 0) - a - 1) ∧
    w (F .run) = 1-a ∧ w (F .retire) = 1-a ∧ w (F (.bank 0)) = s := by
  intro w
  let t := Groups.run (F4PopWriteGroup.program (pop F)) v
  have eq := F4PopWriteGroup.program_output (pop F) v h.unit
  change F4EncodedPopGate.Output.mk (t (F (.bank 0))) (t (F (.bank 2))) (t (F (.bank 1))) (t (F .y)) =
    F4EncodedPopMargin.run (v (F (.bank 0))) (v (F .obsA)) (v (F .y)) at eq
  rw [h.stack,h.a,h.y0,hout] at eq
  obtain ⟨es,_,ea,ey⟩ := F4EncodedPopGate.Output.mk.inj eq
  have atPort (j : Port) (hj : j ≠ .y) (hb : ∀ k, j ≠ .bank k) : t (F j) = v (F j) :=
    F4PopWriteGroup.preserves (pop F) v h.unit _ (F.injective.ne (hb 0)) (F.injective.ne (hb 1))
      (F.injective.ne (hb 2)) (F.injective.ne hj)
  have hu := (atPort .carrier (by decide) (by simp)).trans h.unit
  have hA := (atPort .obsA (by decide) (by simp)).trans h.a
  have hB := (atPort .obsB (by decide) (by simp)).trans h.b
  have ht := (atPort .retire (by decide) (by simp)).trans h.retire
  have ev : w = Groups.eval (armGroup F) t := rfl
  have ex : w (F .x) = 1-B := by simp [ev,armGroup_eval,F.injective.eq_iff,hu,hB]
  have ez : w (F .y) = z + relu (A + (if first then 1 else 0) - a - 1) := by
    simp [ev,armGroup_eval,F.injective.eq_iff,ey,hA,ht,ea,hu]
  have er : w (F .run) = 1-a := by simp [ev,armGroup_eval,F.injective.eq_iff,hu,ea]
  have et : w (F .retire) = 1-a := by simp [ev,armGroup_eval,F.injective.eq_iff,hu,ea]
  have eb : w (F (.bank 0)) = s := by simp [ev,armGroup_eval,F.injective.eq_iff,es]; omega
  refine ⟨?_,ex,ez,er,et,eb⟩
  intro i
  by_cases hx : i = F .x
  · subst i; rw [ex,abs_of_nonneg (sub_nonneg.mpr h.rangeB.2)]; exact sub_le_self _ h.rangeB.1
  by_cases hy : i = F .y
  · subst i; rw [ez,abs_of_nonneg hz.1]; exact hz.2
  by_cases hr : i = F .run
  · subst i; rw [er]; rcases ha with rfl|rfl <;> norm_num
  by_cases hret : i = F .retire
  · subst i; rw [et]; rcases ha with rfl|rfl <;> norm_num
  by_cases h0 : i = F (.bank 0)
  · subst i; rw [eb]; exact hs
  by_cases h12 : i = F (.bank 1) ∨ i = F (.bank 2)
  · rw [ev,armGroup_eval,if_neg hx,if_neg (not_or.mpr ⟨hr,hret⟩),if_pos h12,if_neg hy]; norm_num
  rw [ev,armGroup_eval,if_neg hx,if_neg (not_or.mpr ⟨hr,hret⟩),if_neg h12,if_neg hy,add_zero]
  rw [show t i = v i from F4PopWriteGroup.preserves (pop F) v h.unit _ h0
    (not_or.mp h12).1 (not_or.mp h12).2 hy]
  exact h.box i

theorem pop_step {b : Bool} (h : Row F v (b::bits) A B y first) :
    Row F (Groups.run (program F) v) bits A B ((y + (if b then A else 0))/2) false := by
  have eq := F4EncodedPopMargin.run_cons b bits h.rangeA h.rangeY.1 (by norm_num : |(0:ℝ)| ≤ 1/180)
  simp only [add_zero,mul_zero] at eq
  have hs : |encode bits| ≤ 1 := by
    obtain ⟨lo,hi⟩ := Stack.encode_bounds (bits.map F4EncodedPopGate.glyph)
    rw [F4EncodedPopGate.encode,abs_of_nonneg lo]
    exact hi.trans ((Stack.cap_lt_half _).le.trans (by norm_num))
  have hz : (y + (if b then A else 0))/2 ∈ Set.Icc 0 1 := by
    constructor <;> split <;> linarith [h.rangeA.1,h.rangeA.2,h.rangeY.1,h.rangeY.2]
  have hr : relu (A + (if first then 1 else 0) - 1 - 1) = 0 := by
    apply max_eq_right
    split <;> linarith [h.rangeA.2]
  obtain ⟨box,_,hy,run,ret,stk⟩ := action F h eq hs (Or.inr rfl) (by rw [hr,add_zero]; exact hz)
  simp only [hr,add_zero,sub_self] at hy run ret
  exact ⟨box,(holds F v h.unit _ (by simp [Keep,bank_at,F.injective.eq_iff])).trans h.unit,
    (holds F v h.unit _ (by simp [Keep,bank_at,F.injective.eq_iff])).trans h.a,
    (holds F v h.unit _ (by simp [Keep,bank_at,F.injective.eq_iff])).trans h.b,
    hy,stk,run,ret,by simp,h.rangeA,h.rangeB,hz⟩

theorem live (h : Row F v bits A B y first) (j : ℕ) (hj : j ≤ bits.length) :
    let w := (Groups.run (program F))^[j] v
    Bounded 1 w ∧ w (F .carrier) = 1 ∧ w (F .run) = 0 := by
  induction j generalizing v bits y first with
  | zero => exact ⟨h.box,h.unit,h.run⟩
  | succ j ih =>
    cases bits with
    | nil => simp at hj
    | cons b bs =>
      rw [Function.iterate_succ_apply]
      exact ih (pop_step F h) (Nat.le_of_succ_le_succ hj)

theorem finish (h : Row F v bits A B y first) :
    let w := (Groups.run (program F))^[bits.length+1] v
    Bounded 1 w ∧ w (F .x) = 1-B ∧
    w (F .y) = (if first ∧ bits = [] then A else reference A bits y) ∧
    w (F .run) = 1 ∧ w (F .retire) = 1 ∧ w (F (.bank 0)) = 0 := by
  induction bits generalizing v y first with
  | nil =>
    have eq := F4EncodedPopMargin.run_empty h.rangeA.2 h.rangeY.2 (by norm_num : |(0:ℝ)| ≤ 1/180)
    simp only [mul_zero,add_zero] at eq
    have hz : y + relu (A + (if first then 1 else 0) - 0 - 1) =
        if first ∧ ([] : List Bool) = [] then A else reference A [] y := by
      cases first with
      | false => simp [reference,relu,sub_nonpos.mpr h.rangeA.2]
      | true => simp [h.mark rfl,relu,h.rangeA.1]
    have hmem : y + relu (A + (if first then 1 else 0) - 0 - 1) ∈ Set.Icc 0 1 := by
      rw [hz]; split
      · exact h.rangeA
      · exact h.rangeY
    simp only [sub_zero] at hz
    simpa only [List.length_nil,Nat.zero_add,Function.iterate_one,hz,sub_zero] using
      action F h eq (by simp) (Or.inl rfl) hmem
  | cons b bs ih =>
    rw [List.length_cons,Function.iterate_succ_apply]
    simpa only [Bool.false_eq_true,false_and,and_false,List.cons_ne_nil,if_false,reference,
      F4EncodedPopGate.bitValue] using ih (pop_step F h)

def Digits (n u : ℕ) (bs : List Bool) : Prop :=
  if n = 1 then bs = [] else bs.length = u ∧ valueLE bs = 2^u / n

theorem result {n b t : ℕ} (h : Row F v bits A B 0 true)
    (hd : Digits n (workBits n b t) bits)
    (hu : v (F (.bits false)) = EncodedConstantParser.bitStack (ConstantParserPrefixCost.binary (workBits n b t)))
    (hl : v (F (.bits true)) = EncodedConstantParser.bitStack (ConstantParserPrefixCost.binary (rounds b t))) :
    let w := (Groups.run (program F))^[bits.length+1] v
    Armed F (workBits n b t) (rounds b t) w ∧ w (F .x) = 1-B ∧
    w (F .y) = truncatedStart n (workBits n b t) A ∧ w (F (.bank 0)) = 0 := by
  intro w
  obtain ⟨box,hx,hy,run,ret,stk⟩ := finish F h
  have keep := holds_many F v h.unit (bits.length+1)
  have hty : w (F .y) = truncatedStart n (workBits n b t) A := by
    rw [show w (F .y) = _ from hy]
    unfold Digits at hd
    by_cases hone : n = 1
    · simp [hone] at hd
      simp [hd,truncatedStart,hone]
    rw [if_neg hone] at hd
    have hpos : 0 < bits.length := by rw [hd.1,workBits]; omega
    have hh := F4EncodedPopGate.amount_consume A bits ⟨0,1,0⟩ (by decide)
    rw [F4HornerReplay.consume_spec] at hh
    simp [F4EncodedPopGate.amount] at hh
    rw [if_neg (by simp [List.ne_nil_of_length_pos hpos]),← hh,hd.1,hd.2,truncatedStart,if_neg hone]
    ring
  have by' : w (F .y) ∈ Set.Icc 0 1 := by
    rw [show w (F .y) = _ from hy]; split
    · exact h.rangeA
    · exact (F4EncodedPopGate.repeat_full bits h.rangeA h.rangeY).2
  exact ⟨⟨box,(keep _ (by simp [Keep,bank_at,F.injective.eq_iff])).trans h.unit,run,ret,
    by rw [show w (F .x) = _ from hx]; exact ⟨sub_nonneg.mpr h.rangeB.2,sub_le_self _ h.rangeB.1⟩,
    by',(keep _ (by simp [Keep,bank_at,F.injective.eq_iff])).trans hu,
    (keep _ (by simp [Keep,bank_at,F.injective.eq_iff])).trans hl⟩,hx,hty,stk⟩

open F4ReciprocalBitStream (Records run framedRecords run_directA run_framed)
open private budget_matches from Coconut.F4RealRatioLoop

/-- The list consumed by the loader is determined by the result of the
framed restoring divider. This does not install that result on a physical tape. -/
theorem from_frames (n b t : List Bool) (tail : Records) (hn : 0 < valueLE n.reverse) :
    let N := valueLE n.reverse
    let u := workBits N (valueLE b.reverse) (valueLE t.reverse)
    ∃ bs, Digits N u bs ∧
      ((N = 1 ∧ bs = [] ∧ run (framedRecords n b t tail) = some .directA) ∨
       (1 < N ∧ ∃ out, run (framedRecords n b t tail) = some (.reciprocal out) ∧
         out.bits = bs ∧ out.unread = tail ∧ out.budget = u)) := by
  dsimp only
  by_cases h : valueLE n.reverse = 1
  · exact ⟨[],by simp [Digits,h],Or.inl ⟨h,rfl,run_directA _ _ _ _ h⟩⟩
  have hlt : 1 < valueLE n.reverse := by omega
  obtain ⟨o,ho,_,hu,len,_,val,_,_,keep⟩ := run_framed n b t tail hlt
  rw [budget_matches] at hu len val
  exact ⟨o.bits,by rw [Digits,if_neg h]; exact ⟨len,val⟩,Or.inr ⟨hlt,o,ho,rfl,keep,hu⟩⟩

end Load

end
end Coconut.F4UniformMomentRun

namespace Coconut.F4UniformMomentRun

open ComputedMomentAccumulator DecodePrecisionSchedule F1ReturnToNextRequest
open F4ReciprocalBitStream (valueLE)
open private magnitude_length magnitude_value from Coconut.F1ReturnToNextRequest

noncomputable section

def width (p N : ℕ) := MomentCoefficientProgram.precision (coefficientTolerance N) + accumulatorBits p N

def tape {n} (p : ℕ) (recs : Records (n+1)) (r : ℕ) :=
  magnitudeBits (width p (n+1)) (coefficientInteger recs r).natAbs

def mag (bits : List Bool) (y : ℝ) : ℝ := y * (valueLE bits : ℝ) / (2:ℝ)^bits.length

def term (bits : List Bool) (neg : Bool) (y : ℝ) : ℝ := if neg then -mag bits y else mag bits y

variable {p n r : ℕ} {recs : Records (n+1)} {x ω : Fin (n+1) → ℝ} {ζ τ : ℝ}

theorem tape_spec (hp : 0 < p) (bounds : RecordBounds p recs x ω ζ τ) (hr : r < n+1) :
    let z := coefficientInteger recs r
    let bs := tape p recs r
    z.natAbs < 2^width p (n+1) ∧ bs.length = width p (n+1) ∧ valueLE bs = z.natAbs := by
  intro z bs
  let e := accumulatorBits p (n+1)
  let k := MomentCoefficientProgram.precision (coefficientTolerance (n+1))
  have hmag := (computedCoeff_spec hp bounds r hr).2
  have hscale := (f5_budget p (n+1) (Nat.succ_pos _)).2.2.2.2.2.2
  have hcoeff : (computedCoeff recs r : ℝ) = (z : ℝ)/(2 : ℝ)^k := by
    exact_mod_cast coefficientInteger_spec recs r
  have hpk : 0 < (2 : ℝ)^k := by positivity
  have hless : (coefficientBound p (n+1) : ℝ) + 1 < (2 : ℝ)^e := by
    have hN : (1 : ℝ) ≤ ((n+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hC : 0 < (coefficientBound p (n+1) : ℝ) + 1 := by positivity
    change 4 * ((n+1 : ℕ) : ℝ) * ((coefficientBound p (n+1) : ℝ) + 1) ≤ (2 : ℝ)^e at hscale
    nlinarith only [hscale, mul_nonneg (sub_nonneg.mpr hN) hC.le, hC]
  have hzR : (z.natAbs : ℝ) < (2 : ℝ)^(k+e) := by
    rw [Nat.cast_natAbs, Int.cast_abs, pow_add]
    rw [hcoeff, abs_div, abs_of_pos hpk] at hmag
    simpa only [mul_comm] using (div_lt_iff₀ hpk).mp (hmag.trans_lt hless)
  have hz : z.natAbs < 2^(k+e) := by exact_mod_cast hzR
  exact ⟨hz,magnitude_length _ _,magnitude_value _ _ hz⟩

theorem pop_exact (bits : List Bool) (y : ℝ) (hy : y ∈ Set.Icc 0 1) :
    F4EncodedPopGate.iterateGate y bits.length (F4EncodedPopGate.encode bits) 0 = (0,mag bits y) := by
  rw [(F4EncodedPopGate.repeat_full bits hy (by norm_num : 0 ≤ (0:ℝ) ∧ (0:ℝ) ≤ 1)).1]
  have h := F4EncodedPopGate.amount_consume y bits ⟨0,1,0⟩ (by decide)
  rw [F4HornerReplay.consume_spec] at h
  have eq : F4EncodedPopGate.reference y bits 0 = mag bits y := by
    simpa [F4EncodedPopGate.amount,mag] using h.symm
  rw [eq]

theorem signed_exact (p : ℕ) (recs : Records (n+1)) (r : ℕ) (z : ℤ) (bits : List Bool)
    (hz : z = coefficientInteger recs r) (len : bits.length = width p (n+1))
    (val : valueLE bits = z.natAbs) (y : ℝ) :
    term bits (decide (z < 0)) y =
      (computedCoeff recs r : ℝ) * y / (2:ℝ)^accumulatorBits p (n+1) := by
  have coeff : (computedCoeff recs r : ℝ) =
      (z : ℝ)/(2:ℝ)^MomentCoefficientProgram.precision (coefficientTolerance (n+1)) := by
    rw [hz]
    exact_mod_cast coefficientInteger_spec recs r
  rw [coeff,term,mag,val,len,width,pow_add,Nat.cast_natAbs,Int.cast_abs]
  by_cases hn : z < 0
  · have hr : (z : ℝ) < 0 := by exact_mod_cast hn
    simp only [hn,decide_true,if_true,abs_of_neg hr]
    ring
  · have hr : (0:ℝ) ≤ z := by exact_mod_cast le_of_not_gt hn
    simp only [hn,decide_false,Bool.false_eq_true,if_false,abs_of_nonneg hr]
    ring

theorem step_spec (hp : 0 < p) (bounds : RecordBounds p recs x ω ζ τ) (hr : r < n+1)
    (ys : ℕ → ℝ) (hy : ∀ j < r+1, ys j ∈ Set.Icc 0 1)
    (s : ℝ) (hs : s = acc p recs ys r) (z : ℤ) (bits : List Bool)
    (hz : z = coefficientInteger recs r) (len : bits.length = width p (n+1))
    (val : valueLE bits = z.natAbs) :
    let next := s + term bits (decide (z < 0)) (ys r)
    next = acc p recs ys (r+1) ∧ |next| ≤ 1/4 ∧
    (2:ℝ)^accumulatorBits p (n+1) * next =
      ∑ j ∈ Finset.range (r+1), (computedCoeff recs j : ℝ) * ys j ∧
    |(computedCoeff recs r : ℝ) - MomentReconstruction.codeCoeff x ω r| <
      precision (coefficientBits (n+1)) := by
  intro next
  have eq : next = acc p recs ys (r+1) := by
    unfold next
    rw [hs,signed_exact p recs r z bits hz len val]
    rfl
  have h := accPrefix_spec hp bounds ys (r+1) hr hy
  rw [eq]
  exact ⟨rfl,h.2,h.1,(computedCoeff_spec hp bounds r hr).1⟩

theorem tape_step (hp : 0 < p) (bounds : RecordBounds p recs x ω ζ τ) (hr : r < n+1)
    (ys : ℕ → ℝ) (hy : ∀ j < r+1, ys j ∈ Set.Icc 0 1) (s : ℝ) (hs : s = acc p recs ys r) :
    let bs := tape p recs r
    let neg := decide (coefficientInteger recs r < 0)
    let next := s + term bs neg (ys r)
    F4EncodedPopGate.iterateGate (ys r) bs.length (F4EncodedPopGate.encode bs) 0 =
      (0,mag bs (ys r)) ∧
    next = acc p recs ys (r+1) ∧ |next| ≤ 1/4 := by
  obtain ⟨_,len,val⟩ := tape_spec hp bounds hr
  have h := step_spec hp bounds hr ys hy s hs _ _ rfl len val
  exact ⟨pop_exact _ _ (hy r (Nat.lt_succ_self r)),h.1,h.2.1⟩

theorem final_spec (hp : 0 < p) (bounds : RecordBounds p recs x ω ζ τ)
    (bits : Fin (n+1) → Bool) (ys : ℕ → ℝ) (hy : ∀ j < n+1, ys j ∈ Set.Icc 0 1)
    (err : ∀ j < n+1,
      |ys j - MomentReconstruction.moment x ω (MomentReconstruction.bitValue bits) j| ≤
        precision (queryBits p (n+1)) + precision (queryBits p (n+1))/16)
    (s : ℝ) (hs : s = acc p recs ys (n+1)) :
    let T := (2:ℝ)^accumulatorBits p (n+1) * s
    |T - BaseFourCodeInit.bitCode bits| ≤ 49 * BaseFourCodeInit.codeTolerance (n+1) / 128 ∧
    |T - BaseFourCodeInit.bitCode bits| < BaseFourCodeInit.codeTolerance (n+1) := by
  rw [hs]
  exact accFinal_spec hp bounds bits ys hy err

theorem generated_bounds (n : ℕ) (L : BosRead.Layout p) (eps K : ℚ)
    (he : 0 < eps) (hk : BosBounds.GainBudget eps K) :
    ∃ ζ τ, RecordBounds p (GeneratedLoaderMomentRecords.records p eps K n)
      (ExponentialMomentNodes.momentNodes p eps K (n+1))
      (ReferenceMomentWeights.momentWeights p eps K (n+1)) ζ τ :=
  ⟨_,_,SourcedReferenceLoader.recordBounds L he hk
    (GeneratedLoaderMomentRecords.generatedEvaluationBounds (n := n) L he hk)⟩


end
end Coconut.F4UniformMomentRun

namespace Coconut.F4UniformMomentRun.Choice
open FiniteCircuit F4FixedFeedbackSchedule NativeLayerPlan SelectGroup GroupBudget ScaleBounds
noncomputable section
set_option maxHeartbeats 800000

variable {p r s t : ℕ}

private def left (p : ℕ) : Fin p ↪ Fin (p+2) :=
  ⟨Fin.castAdd 2, fun _ _ h => Fin.ext (congrArg (@Fin.val (p+2)) h)⟩

private def extra (p : ℕ) (i : Fin 2) : Fin (p+2) := Fin.natAdd p i

private theorem apart (i : Fin 2) (j : Fin p) : left p j ≠ extra p i := by
  intro e
  have h := congrArg Fin.val e
  change j.val = p + i.val at h
  omega

/-- Copy the input selector before either branch can write its two source registers. -/
private def latch (carrier flag : Fin p) : Groups.Group (p+2) r where
  A := Fin.append (fun i => basis (left p i)) ![basis (left p carrier),basis (left p flag)]
  C := 0
  D := 0

private def clear (p : ℕ) : Groups.Group (p+2) r where
  A := Fin.append (fun i => basis (left p i)) (0 : Fin 2 → Fin (p+2) → ℚ)
  C := 0
  D := 0

private def saved (carrier flag : Fin p) (v : Vec p) : Vec (p+2) :=
  Fin.append v ![v carrier,v flag]

private theorem latch_eval (carrier flag : Fin p) (v : Vec p) (w : Vec 2) :
    Groups.eval (latch (r:=r) carrier flag) (Fin.append v w) = saved carrier flag v := by
  funext i
  change dot ((latch (r:=r) carrier flag).A i) (Fin.append v w) + dot (0 : Fin r → ℚ) _ = _
  rw [dot_zero,add_zero]
  refine Fin.addCases (m:=p) (n:=2) ?_ ?_ i
  · intro j
    simp only [latch,saved,Fin.append_left,dot_basis]
    exact Fin.append_left ..
  · intro j
    simp only [latch,saved,Fin.append_right]
    have pick (a : Fin p) : Fin.append v w (left p a) = v a := Fin.append_left v w a
    fin_cases j <;> simp [pick]

private theorem clear_eval (v : Vec (p+2)) :
    Groups.eval (clear (r:=r) p) v = Fin.append (fun i => v (left p i)) (0 : Vec 2) := by
  funext i
  change dot ((clear (r:=r) p).A i) v + dot (0 : Fin r → ℚ) _ = _
  rw [dot_zero,add_zero]
  refine Fin.addCases (m:=p) (n:=2) ?_ ?_ i
  · intro j
    simp only [clear,Fin.append_left,dot_basis]
  · intro j
    simp only [clear,Fin.append_right,Pi.zero_apply,dot_zero]

private theorem saved_box (carrier flag : Fin p) (v : Vec p) (box : Bounded 1 v) :
    WaitClock.Box (saved carrier flag v) := by
  intro i
  apply abs_le.mp
  refine Fin.addCases (m:=p) (n:=2) ?_ ?_ i
  · intro j
    rw [saved, Fin.append_left]
    exact box j
  · intro j
    rw [saved, Fin.append_right]
    fin_cases j
    · exact box carrier
    · exact box flag

private def side (depth : ℕ) (gs : List (Groups.Group p r)) :=
  extendGroups (left p) (Function.Embedding.refl (Fin r)) (padded depth gs)

private theorem side_length (depth : ℕ) (gs : List (Groups.Group p r)) (h : gs.length ≤ depth) :
    (side depth gs).length = depth := by
  simp only [side,extendGroups,List.length_map,padded_length _ _ h]

private theorem side_trace (depth : ℕ) (gs : List (Groups.Group p r)) (carrier flag : Fin p)
    (v : Vec p) (hc : v carrier = 1) (box : Bounded 1 v) (R : ℚ) (hR : radius (side depth gs) ≤ R) :
    Along (port (extra p 0) (extra p 1) R (v flag)) (side depth gs) (saved carrier flag v) := by
  apply trace_of_box _ _ (saved_box carrier flag v box) _ _ _ _ hR
  intro n _
  have keep (j : Fin 2) :
      Groups.run ((side depth gs).take n) (saved carrier flag v) (extra p j) =
        ![v carrier,v flag] j := by
    rw [side,extendGroups,←List.map_take]
    refine (extendGroups_keeps (left p) (Function.Embedding.refl (Fin r))
      ((padded depth gs).take n) _ _ (apart j)).trans ?_
    exact Fin.append_right ..
  exact ⟨(keep 0).trans hc,keep 1⟩

private theorem finish (depth : ℕ) (gs : List (Groups.Group p r)) (carrier flag : Fin p)
    (v : Vec p) :
    Groups.eval (clear (r:=s) p) (Groups.run (side depth gs) (saved carrier flag v)) =
      Fin.append (Groups.run gs v) (0 : Vec 2) := by
  rw [clear_eval,side,extendGroups_reads,padded_run]
  have recover : (fun i => saved carrier flag v (left p i)) = v :=
    funext fun i => Fin.append_left ..
  rw [recover]

private def gate (c f : Fin p) (R : ℚ) (z : Groups.Group p s × Groups.Group p t) :=
  select z.1 z.2 c f (boxBudget z.1 z.2 R)

private theorem project {r : ℕ} (c f : Fin p) (R : ℚ)
    (proj : Groups.Group p s × Groups.Group p t → Groups.Group p r) (bit : ℝ)
    (step : ∀ z v, port c f R bit v → Groups.eval (gate c f R z) v = Groups.eval (proj z) v)
    (zs : List (Groups.Group p s × Groups.Group p t)) (v : Vec p)
    (tr : Along (port c f R bit) (zs.map proj) v) :
    Groups.run (zs.map (gate c f R)) v = Groups.run (zs.map proj) v := by
  induction zs generalizing v with
  | nil => rfl
  | cons z zs ih =>
    obtain ⟨first,rest⟩ := tr
    simp only [List.map_cons,Groups.run,step z v first]
    exact ih _ rest

private def cost (a : List (Groups.Group p s)) (b : List (Groups.Group p t)) : ℚ :=
  max (radius a) (radius b)

private theorem cost_nonneg (a : List (Groups.Group p s)) (b : List (Groups.Group p t)) :
    0 ≤ cost a b :=
  le_trans (by norm_num : (0:ℚ) ≤ 1) ((radius_one a).trans (le_max_left _ _))

private def column (a : List (Groups.Group (p+2) s)) (b : List (Groups.Group (p+2) t)) :=
  (a.zip b).map (gate (extra p 0) (extra p 1) (cost a b))

private theorem column_off (a : List (Groups.Group (p+2) s)) (b : List (Groups.Group (p+2) t))
    (eq : a.length = b.length) (v : Vec (p+2))
    (tr : Along (port (extra p 0) (extra p 1) (cost a b) 0) a v) :
    Groups.run (column a b) v = Groups.run a v := by
  have e : (a.zip b).map Prod.fst = a := List.map_fst_zip eq.le
  exact (project _ _ _ Prod.fst 0 (fun z w h =>
    select_off_box z.1 z.2 _ _ _ (cost_nonneg a b) w h.2.2 h.1 h.2.1) (a.zip b) v (by rw [e]; exact tr)).trans
    (congrArg (fun gs => Groups.run gs v) e)

private theorem column_on (a : List (Groups.Group (p+2) s)) (b : List (Groups.Group (p+2) t))
    (eq : a.length = b.length) (v : Vec (p+2))
    (tr : Along (port (extra p 0) (extra p 1) (cost a b) 1) b v) :
    Groups.run (column a b) v = Groups.run b v := by
  have e : (a.zip b).map Prod.snd = b := List.map_snd_zip eq.ge
  exact (project _ _ _ Prod.snd 1 (fun z w h =>
    select_on_box z.1 z.2 _ _ _ (cost_nonneg a b) w h.2.2 h.1 h.2.1) (a.zip b) v (by rw [e]; exact tr)).trans
    (congrArg (fun gs => Groups.run gs v) e)

variable (carrier flag : Fin p) (off : List (Groups.Group p s)) (on : List (Groups.Group p t))

/-- Two saved registers are local to this pass. The branches may overwrite either input register. -/
def program : List (Groups.Group (p+2) (neurons (p+2) s t)) :=
  let d := max off.length on.length
  latch carrier flag :: (column (side d off) (side d on) ++ [clear p])

theorem program_length :
    (program carrier flag off on).length = max off.length on.length + 2 := by
  simp only [program,column,List.length_cons,List.length_append,List.length_map,List.length_zip,
    side_length _ _ (le_max_left _ _),side_length _ _ (le_max_right _ _),min_self,List.length_nil]

theorem run_off (v : Vec p) (hc : v carrier = 1) (hf : v flag = 0) (box : Bounded 1 v) :
    Groups.run (program carrier flag off on) (Fin.append v (0 : Vec 2)) =
      Fin.append (Groups.run off v) (0 : Vec 2) := by
  let d := max off.length on.length
  have eq := (side_length d off (le_max_left _ _)).trans (side_length d on (le_max_right _ _)).symm
  have trace := side_trace d off carrier flag v hc box (cost (side d off) (side d on)) (le_max_left _ _)
  rw [hf] at trace
  simp only [program,Groups.run,Groups.run_append,latch_eval]
  rw [column_off _ _ eq _ trace]
  exact finish d off carrier flag v

theorem run_on (v : Vec p) (hc : v carrier = 1) (hf : v flag = 1) (box : Bounded 1 v) :
    Groups.run (program carrier flag off on) (Fin.append v (0 : Vec 2)) =
      Fin.append (Groups.run on v) (0 : Vec 2) := by
  let d := max off.length on.length
  have eq := (side_length d off (le_max_left _ _)).trans (side_length d on (le_max_right _ _)).symm
  have trace := side_trace d on carrier flag v hc box (cost (side d off) (side d on)) (le_max_right _ _)
  rw [hf] at trace
  simp only [program,Groups.run,Groups.run_append,latch_eval]
  rw [column_on _ _ eq _ trace]
  exact finish d on carrier flag v

end
end Coconut.F4UniformMomentRun.Choice

namespace Coconut.F4UniformMomentRun.Term
open FiniteCircuit
open F4EncodedPopGate (encode reference)
open F4ReciprocalBitStream (valueLE)
noncomputable section
set_option maxHeartbeats 900000

set_option backward.isDefEq.respectTransparency false in
/-- The two tags are scratch. The carrier is read-only. -/
inductive Port where
  | carrier | stack | active | digit | mag | sign | source | acc | run | done
  deriving DecidableEq, Fintype

abbrev Layout (p : ℕ) := Port ↪ Fin p
variable {p : ℕ} (F : Layout p)

@[simp] theorem loc_eq (j k : Port) : F j = F k ↔ j = k := F.injective.eq_iff

def pop : F4PopWriteGroup.Layout p where
  tags := ⟨F .carrier,F .stack,F .active,F .digit,by simp,by simp,by simp,by simp,by simp,by simp⟩
  source := F .source
  accum := F .mag
  source_unit := by simp
  source_stack := by simp
  source_zero := by simp
  source_one := by simp
  accum_unit := by simp
  accum_stack := by simp
  accum_zero := by simp
  accum_one := by simp
  source_accum := by simp

/-- RuntimeF5's marked accumulator row, indexed by an arbitrary embedding. -/
def mark : Groups.Group p 6 where
  A i := basis i
  C := ![basis (F .mag) + basis (F .run) - basis (F .sign) - basis (F .active) - basis (F .carrier),
    basis (F .mag) + basis (F .run) + basis (F .sign) - basis (F .active) - (2 : ℚ) • basis (F .carrier),
    basis (F .run) - basis (F .active),0,0,0]
  D i := (if i = F .acc then basis 0 - basis 1 else if i = F .run then -basis 2 else 0) +
    if i = F .done then basis 2 else 0

/-- On occupied rows, run = 1 and all three ridges vanish. On the empty probe
the consumed run bit is zero, so each nonnegative input is subtracted once. -/
def clear : Groups.Group p 6 where
  A i := basis i
  C := ![basis (F .mag) - basis (F .run),basis (F .sign) - basis (F .run),
    basis (F .source) - basis (F .run),0,0,0]
  D i := if i = F .mag then -basis 0 else if i = F .sign then -basis 1
    else if i = F .source then -basis 2 else 0

def marked : List (Groups.Group p 6) := F4PopWriteGroup.program (pop F) ++ [mark F]
def program : List (Groups.Group p 6) := marked F ++ [clear F]

theorem length : (program F).length = 4 := rfl

private theorem mark_eval (v : Vec p) (i : Fin p) :
    Groups.eval (mark F) v i = v i +
      ((if i = F .acc then
        relu (v (F .mag) + v (F .run) - v (F .sign) - v (F .active) - v (F .carrier)) -
        relu (v (F .mag) + v (F .run) + v (F .sign) - v (F .active) - 2*v (F .carrier))
      else if i = F .run then -relu (v (F .run) - v (F .active)) else 0) +
      if i = F .done then relu (v (F .run) - v (F .active)) else 0) := by
  change dot (basis i) v + dot ((mark F).D i) (fun k => relu (dot ((mark F).C k) v)) = _
  simp only [dot_basis,mark,dot_add]
  split_ifs <;> simp [dot_basis,dot_sub,dot_smul,dot_add,dot_neg]

private theorem clear_eval (v : Vec p) (i : Fin p) :
    Groups.eval (clear F) v i = v i +
      if i = F .mag then -relu (v (F .mag) - v (F .run))
      else if i = F .sign then -relu (v (F .sign) - v (F .run))
      else if i = F .source then -relu (v (F .source) - v (F .run)) else 0 := by
  change dot (basis i) v + dot ((clear F).D i) (fun k => relu (dot ((clear F).C k) v)) = _
  simp only [dot_basis,clear]
  split_ifs <;> simp [dot_basis,dot_sub,dot_neg]

def outside (i : Fin p) : Prop := ∀ j : Port, j ≠ .carrier → i ≠ F j

theorem carrier_outside : outside F (F .carrier) := by
  intro j hj
  exact F.injective.ne hj.symm

theorem keeps (v : Vec p) (hu : v (F .carrier) = 1) (i : Fin p) (hi : outside F i) :
    Groups.run (program F) v i = v i := by
  rw [program,Groups.run_append,marked,Groups.run_append]
  change Groups.eval (clear F) (Groups.eval (mark F) _) i = _
  rw [clear_eval,if_neg (hi .mag (by decide)),if_neg (hi .sign (by decide)),
    if_neg (hi .source (by decide)),add_zero,mark_eval,if_neg (hi .acc (by decide)),
    if_neg (hi .run (by decide)),if_neg (hi .done (by decide)),add_zero,add_zero]
  exact F4PopWriteGroup.preserves (pop F) v hu _ (hi .stack (by decide))
    (hi .active (by decide)) (hi .digit (by decide)) (hi .mag (by decide))

theorem preserves (v : Vec p) (hu : v (F .carrier) = 1) (n : ℕ) (i : Fin p) (hi : outside F i) :
    (Groups.run (program F))^[n] v i = v i := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact (ih _ ((keeps F v hu _ (carrier_outside F)).trans hu)).trans (keeps F v hu i hi)

structure Row (v : Vec p) (bits : List Bool) (neg : Bool) (y mag acc : ℝ) : Prop where
  carrier : v (F .carrier) = 1
  stack : v (F .stack) = F4EncodedPopGate.encode bits
  sign : v (F .sign) = if neg then 1 else 0
  source : v (F .source) = y
  partialProduct : v (F .mag) = mag
  accumulator : v (F .acc) = acc
  run : v (F .run) = 1
  done : v (F .done) = 0

structure Finished (v : Vec p) (acc : ℝ) : Prop where
  carrier : v (F .carrier) = 1
  stack : v (F .stack) = 0
  active : v (F .active) = 0
  digit : v (F .digit) = 0
  sign : v (F .sign) = 0
  source : v (F .source) = 0
  partialProduct : v (F .mag) = 0
  accumulator : v (F .acc) = acc
  run : v (F .run) = 0
  done : v (F .done) = 1


private structure Switched (v : Vec p) (rest : List Bool) (neg bit : Bool) (y mag acc d : ℝ) : Prop where
  carrier : v (F .carrier) = 1
  stack : v (F .stack) = F4EncodedPopGate.encode rest
  active : v (F .active) = if bit then 1 else 0
  digit : v (F .digit) = d
  sign : v (F .sign) = if neg then 1 else 0
  source : v (F .source) = y
  partialProduct : v (F .mag) = mag
  accumulator : v (F .acc) = acc + (if bit then 0 else if neg then -mag else mag)
  run : v (F .run) = if bit then 1 else 0
  done : v (F .done) = if bit then 0 else 1

private theorem delta (mag : ℝ) (hm : mag ∈ Set.Icc 0 1) (neg bit : Bool) :
    let s : ℝ := if neg then 1 else 0
    let b : ℝ := if bit then 1 else 0
    relu (mag+1-s-b-1) - relu (mag+1+s-b-2*1) =
      (if bit then 0 else if neg then -mag else mag) := by
  rcases hm with ⟨lo,hi⟩
  cases neg <;> cases bit <;> simp only [Bool.false_eq_true,if_true,if_false,relu,max_def] <;>
    split_ifs <;> linarith

private theorem switch (v : Vec p) (old rest : List Bool) (neg bit : Bool) (y mag acc newMag d : ℝ)
    (hv : Row F v old neg y mag acc) (hm : newMag ∈ Set.Icc 0 1)
    (hp : F4EncodedPopMargin.run (F4EncodedPopGate.encode old) y mag =
      ⟨F4EncodedPopGate.encode rest, d, (if bit then 1 else 0), newMag⟩) :
    Switched F (Groups.run (marked F) v) rest neg bit y newMag acc d := by
  let mid := Groups.run (F4PopWriteGroup.program (pop F)) v
  have hg := F4PopWriteGroup.program_output (pop F) v hv.carrier
  change F4PopWriteGroup.decode (pop F) mid =
    F4EncodedPopMargin.run (v (F .stack)) (v (F .source)) (v (F .mag)) at hg
  rw [hv.stack,hv.source,hv.partialProduct,hp] at hg
  have hword : mid (F .stack) = F4EncodedPopGate.encode rest := congrArg F4EncodedPopGate.Output.stack hg
  have hbit : mid (F .active) = (if bit then 1 else 0) := congrArg F4EncodedPopGate.Output.active hg
  have hd : mid (F .digit) = d := congrArg F4EncodedPopGate.Output.digit hg
  have hmag : mid (F .mag) = newMag := congrArg F4EncodedPopGate.Output.accum hg
  have keep (j : Port) (h₁ : j ≠ .stack) (h₂ : j ≠ .active) (h₃ : j ≠ .digit) (h₄ : j ≠ .mag) :
      mid (F j) = v (F j) := F4PopWriteGroup.preserves (pop F) v hv.carrier _
        (F.injective.ne h₁) (F.injective.ne h₂) (F.injective.ne h₃) (F.injective.ne h₄)
  have hu := (keep .carrier (by decide) (by decide) (by decide) (by decide)).trans hv.carrier
  have hs := (keep .sign (by decide) (by decide) (by decide) (by decide)).trans hv.sign
  have hy := (keep .source (by decide) (by decide) (by decide) (by decide)).trans hv.source
  have ha := (keep .acc (by decide) (by decide) (by decide) (by decide)).trans hv.accumulator
  have hr := (keep .run (by decide) (by decide) (by decide) (by decide)).trans hv.run
  have ht := (keep .done (by decide) (by decide) (by decide) (by decide)).trans hv.done
  rw [marked, Groups.run_append]
  change Switched F (Groups.eval (mark F) mid) rest neg bit y newMag acc d
  constructor <;> rw [mark_eval] <;> simp [hu,hword,hbit,hd,hmag,hs,hy,ha,hr,ht]
  · simpa only [mul_one] using delta _ hm neg bit
  · cases bit <;> norm_num [relu]
  · cases bit <;> norm_num [relu]

private theorem hold_clear (v : Vec p) (rest : List Bool) (neg : Bool) (y mag acc d : ℝ)
    (hy : y ∈ Set.Icc 0 1) (hm : mag ∈ Set.Icc 0 1) (hv : Switched F v rest neg true y mag acc d) :
    Row F (Groups.eval (clear F) v) rest neg y mag acc := by
  have sy : relu (y-1) = 0 := max_eq_right (sub_nonpos.mpr hy.2)
  have sm : relu (mag-1) = 0 := max_eq_right (sub_nonpos.mpr hm.2)
  have ss : relu ((if neg then 1 else 0)-1) = 0 := by cases neg <;> norm_num [relu]
  constructor <;> rw [clear_eval] <;> simp [hv.carrier,hv.stack,hv.sign,hv.source,hv.partialProduct,
    hv.accumulator,hv.run,hv.done,sy,sm,ss]

private theorem terminal_clear (v : Vec p) (neg : Bool) (y mag acc : ℝ)
    (hy : y ∈ Set.Icc 0 1) (hm : mag ∈ Set.Icc 0 1) (hv : Switched F v [] neg false y mag acc 0) :
    Finished F (Groups.eval (clear F) v) (acc + if neg then -mag else mag) := by
  have sy : relu y = y := max_eq_left hy.1
  have sm : relu mag = mag := max_eq_left hm.1
  have ss : relu (if neg then 1 else 0) = (if neg then 1 else 0) := by cases neg <;> norm_num [relu]
  have empty : F4EncodedPopGate.encode [] = 0 := rfl
  constructor <;> rw [clear_eval] <;> simp [hv.carrier,hv.stack,hv.sign,hv.source,hv.partialProduct,
    hv.accumulator,hv.run,hv.done,hv.active,hv.digit,sy,sm,ss,empty]


theorem consume (v : Vec p) (b : Bool) (bs : List Bool) (neg : Bool) (y mag acc : ℝ)
    (hy : y ∈ Set.Icc 0 1) (hm : mag ∈ Set.Icc 0 1) (hv : Row F v (b::bs) neg y mag acc) :
    let newMag := (mag + if b then y else 0) / 2
    let w := Groups.run (program F) v
    Row F w bs neg y newMag acc ∧ newMag ∈ Set.Icc 0 1 ∧ w (F .active) = 1 ∧
      w (F .digit) = (if b then 1 else 0) := by
  intro newMag w
  have hbit : (if b then y else 0) ∈ Set.Icc (0 : ℝ) 1 := by cases b <;> simp [hy]
  have hn : newMag ∈ Set.Icc 0 1 :=
    ⟨by dsimp [newMag]; linarith only [hm.1,hbit.1], by dsimp [newMag]; linarith only [hm.2,hbit.2]⟩
  have hp := F4EncodedPopMargin.run_cons b bs hy hm.1 (e := 0) (by norm_num)
  simp only [add_zero,mul_zero] at hp
  have a := switch F v (b::bs) bs neg true y mag acc newMag (if b then 1 else 0) hv hn hp
  have eq : w = Groups.eval (clear F) (Groups.run (marked F) v) := by
    unfold w
    rw [program,Groups.run_append]
    rfl
  rw [eq]
  refine ⟨hold_clear F _ _ _ _ _ _ _ hy hn a,hn,?_,?_⟩ <;> rw [clear_eval] <;> simp [a.active,a.digit]

theorem finish (v : Vec p) (neg : Bool) (y mag acc : ℝ)
    (hy : y ∈ Set.Icc 0 1) (hm : mag ∈ Set.Icc 0 1) (hv : Row F v [] neg y mag acc) :
    Finished F (Groups.run (program F) v) (acc + if neg then -mag else mag) := by
  have hp := F4EncodedPopMargin.run_empty (e := 0) hy.2 hm.2 (by norm_num)
  simp only [add_zero,mul_zero] at hp
  have a := switch F v [] [] neg false y mag acc mag 0 hv hm hp
  rw [program,Groups.run_append]
  exact terminal_clear F _ _ _ _ _ hy hm a

theorem live (v : Vec p) (bits : List Bool) (neg : Bool) (y mag acc : ℝ) (hy : y ∈ Set.Icc 0 1)
    (hm : mag ∈ Set.Icc 0 1) (hv : Row F v bits neg y mag acc) (j : ℕ) (hj : j ≤ bits.length) :
    let m := reference y (bits.take j) mag
    Row F ((Groups.run (program F))^[j] v) (bits.drop j) neg y m acc ∧ m ∈ Set.Icc 0 1 := by
  induction j generalizing v mag bits with
  | zero => exact ⟨hv,hm⟩
  | succ j ih =>
    cases bits with
    | nil => simp at hj
    | cons b bs =>
      obtain ⟨first,h₁,_⟩ := consume F v b bs neg y mag acc hy hm hv
      rw [Function.iterate_succ_apply]
      exact ih _ _ _ h₁ first (by simpa using hj)


/-- Carrier, active PC and full state box on every input row, including
the empty probe and a possibly nonzero initial partial product. -/
theorem live_box (v : Vec p) (bits : List Bool) (neg : Bool) (y mag acc : ℝ) (hy : y ∈ Set.Icc 0 1)
    (hm : mag ∈ Set.Icc 0 1) (hv : Row F v bits neg y mag acc) (box : ScaleBounds.Bounded 1 v)
    (j : ℕ) (hj : j ≤ bits.length) :
    let w := (Groups.run (program F))^[j] v
    w (F .carrier) = 1 ∧ w (F .run) = 1 ∧ ScaleBounds.Bounded 1 w := by
  induction j generalizing v mag bits with
  | zero => exact ⟨hv.carrier,hv.run,box⟩
  | succ j ih =>
    cases bits with
    | nil => simp at hj
    | cons b bs =>
      obtain ⟨row,hn,active,digit⟩ := consume F v b bs neg y mag acc hy hm hv
      have next : ScaleBounds.Bounded 1 (Groups.run (program F) v) := by
        intro i
        by_cases belongs : ∃ k, i = F k
        · obtain ⟨k,rfl⟩ := belongs
          cases k with
          | carrier => rw [row.carrier,abs_one]
          | stack =>
            rw [row.stack,F4EncodedPopGate.encode]
            have enc := Stack.encode_bounds (bs.map F4EncodedPopGate.glyph)
            rw [abs_of_nonneg enc.1]
            exact enc.2.trans ((Stack.cap_lt_half _).le.trans (by norm_num))
          | active => rw [active,abs_one]
          | digit => rw [digit]; cases b <;> norm_num
          | mag => rw [row.partialProduct,abs_of_nonneg hn.1]; exact hn.2
          | sign => rw [row.sign]; cases neg <;> norm_num
          | source => rw [row.source,abs_of_nonneg hy.1]; exact hy.2
          | acc => rw [row.accumulator,←hv.accumulator]; exact box _
          | run => rw [row.run,abs_one]
          | done => rw [row.done]; norm_num
        · rw [keeps F v hv.carrier i (fun k _ e => belongs ⟨k,e⟩)]
          exact box i
      rw [Function.iterate_succ_apply]
      exact ih _ _ _ hn row next (by simpa using hj)

theorem magnitude (y : ℝ) (bits : List Bool) :
    reference y bits 0 = y * (valueLE bits : ℝ)/(2:ℝ)^bits.length := by
  have hr := F4EncodedPopGate.amount_consume y bits ⟨0,1,0⟩ (by decide)
  rw [F4HornerReplay.consume_spec] at hr
  simpa [F4EncodedPopGate.amount] using hr.symm

/-- Little-endian coefficients of arbitrary length use the same four groups.
An empty word takes one pass. No bound on the old or new accumulator is needed. -/
theorem commit (v : Vec p) (bits : List Bool) (neg : Bool) (y acc : ℝ)
    (hy : y ∈ Set.Icc 0 1) (hv : Row F v bits neg y 0 acc) :
    let mag := y * (valueLE bits : ℝ)/(2:ℝ)^bits.length
    let w := (Groups.run (program F))^[bits.length+1] v
    Finished F w (acc + if neg then -mag else mag) ∧ ∀ i, outside F i → w i = v i := by
  intro mag w
  refine ⟨?_,preserves F v hv.carrier _⟩
  have state := live F v bits neg y 0 acc hy (by norm_num) hv bits.length le_rfl
  simp only [List.take_length,List.drop_length,magnitude] at state
  unfold w
  rw [Function.iterate_succ_apply']
  exact finish F _ _ _ _ _ hy state.2 state.1



end
end Coconut.F4UniformMomentRun.Term

/-! Continuations of the fixed computation column. The heads write their own
keys and values, with zero attention output projection in each block. -/
namespace Coconut.F4UniformMomentRun.Physical

open CausalNetwork F4FixedFeedbackSchedule.MultiHeadPhysical
noncomputable section

variable {p H d r t : ℕ}

def scale (eps K : ℚ) (gs : List (Groups.Group p r)) (c : ℝ) (v : Vec p) : ℕ → ℝ
  | 0 => c
  | j+1 => Groups.runScale eps K gs (scale eps K gs c v j) ((Groups.run gs)^[j] v)

theorem born_retained (net : Network p H d r) (s : FeedbackPrefix.State net t)
    (j : ℕ) (i : Fin net.length) (a : Fin H) (l : ℕ) (hl : l < j) :
    cacheAt net (Prefill.continueRun net s j).caches i a ⟨t+l,by omega⟩ =
      bornKV (layerHead net i a)
        (passInput net (Prefill.continueRun net s l).caches (Prefill.continueRun net s l).hidden i) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : l = j
    · subst l
      exact pass_current net (Prefill.continueRun net s j).caches (Prefill.continueRun net s j).hidden i a
    have before : l < j := by omega
    exact (pass_old net (Prefill.continueRun net s j).caches
      (Prefill.continueRun net s j).hidden i a ⟨t+l,by omega⟩).trans (ih before)

variable (hp : 0 < p) (hH : 0 < H) (eps K : ℚ) (he : 0 < eps)
  (heads : Fin H → Head p d)

theorem pass_prefix (gs : List (Groups.Group p r)) (past : Caches (network hp hH eps K he heads gs) t)
    (x : Phys p) (i : Fin (network hp hH eps K he heads gs).length) :
    passInput (network hp hH eps K he heads gs) past x i = Groups.runBlocks eps K (gs.take i.val) x := by
  induction gs generalizing x with
  | nil => exact Fin.elim0 i
  | cons g gs ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · rfl
    · let b := block hp hH eps K he heads g
      have one : (AttentionBlock.step b past.1 x).1 = computationBlock eps K g.A g.C g.D x :=
        pass_output hp hH eps K he heads [g] (t := t) ⟨past.1,PUnit.unit⟩ x
      change passInput (network hp hH eps K he heads gs) past.2 (AttentionBlock.step b past.1 x).1 k =
        Groups.runBlocks eps K ((g :: gs).take (k.val+1)) x
      exact (ih past.2 (AttentionBlock.step b past.1 x).1 k).trans
        (congrArg (Groups.runBlocks eps K (gs.take k.val)) one)

variable (hK : 0 < K) (gs : List (Groups.Group p r))
  (s : FeedbackPrefix.State (network hp hH eps K he heads gs) t) {c : ℝ} (hc : 0 < c) (v : Vec p)
  (hs : s.hidden = c • pair v)
include hK hc hs

theorem hidden_at (j : ℕ) :
    let b := scale eps K gs c v j
    0 < b ∧ (Prefill.continueRun (network hp hH eps K he heads gs) s j).hidden = b • pair ((Groups.run gs)^[j] v) := by
  induction j with
  | zero => exact ⟨hc,hs⟩
  | succ j ih =>
    let prev := Prefill.continueRun (network hp hH eps K he heads gs) s j
    let u := (Groups.run gs)^[j] v
    have state : prev.hidden = scale eps K gs c v j • pair u := ih.2
    refine ⟨Groups.runScale_pos eps K he hK gs ih.1 u,?_⟩
    change (pass (network hp hH eps K he heads gs) prev.caches prev.hidden).1 = _
    rw [state,pass_pair hp hH eps K he heads hK gs _ ih.1 u,Function.iterate_succ_apply']
    rfl

theorem continuation (j : ℕ) :
    let net := network hp hH eps K he heads gs
    let S := Prefill.continueRun net s
    let b := scale eps K gs c v
    let u := fun k : ℕ => (Groups.run gs)^[k] v
    net.length = gs.length ∧ 0 < b j ∧ (S j).hidden = b j • pair (u j) ∧
    ∀ (i : Fin net.length) (a : Fin H),
      (∀ m : Fin t, cacheAt net (S j).caches i a (m.castAdd j) = cacheAt net s.caches i a m) ∧
      (∀ l : Fin j,
        let pre := gs.take i.val
        let β := Groups.runScale eps K pre (b l.val) (u l.val)
        let w := Groups.run pre (u l.val)
        0 < β ∧ passInput net (S l.val).caches (S l.val).hidden i = β • pair w ∧
        cacheAt net (S j).caches i a (l.natAdd t) = bornKV (heads a) (β • pair w)) := by
  intro net S b u
  have out := hidden_at hp hH eps K he heads hK gs s hc v hs j
  refine ⟨network_length hp hH eps K he heads gs,out.1,out.2,fun i a =>
    ⟨(continue_cache hp hH eps K he heads gs s j i a).1,?_⟩⟩
  intro l pre β w
  have row := hidden_at hp hH eps K he heads hK gs s hc v hs l.val
  have input : passInput net (S l.val).caches (S l.val).hidden i = β • pair w := by
    rw [show (S l.val).hidden = b l.val • pair (u l.val) from row.2]
    exact (pass_prefix hp hH eps K he heads gs _ _ i).trans
      (Groups.runBlocks_pair hp eps K he hK pre row.1 _)
  refine ⟨Groups.runScale_pos eps K he hK pre row.1 _,input,?_⟩
  have fresh : cacheAt net (S j).caches i a (l.natAdd t) =
      bornKV (layerHead net i a) (passInput net (S l.val).caches (S l.val).hidden i) :=
    born_retained net s j i a l.val l.isLt
  rw [fresh,input,show layerHead net i a = heads a from layer_head hp hH eps K he heads gs i a]


end
end Coconut.F4UniformMomentRun.Physical

namespace Coconut.F4UniformMomentRun
open FiniteCircuit F4FixedFeedbackSchedule F4FixedFeedbackSchedule.CallerBank
open ScaleBounds (Bounded)
noncomputable section
set_option maxHeartbeats 1000000

namespace Bus

variable {p : ℕ} (F : Layout p) (T : Term.Layout p) (Q : Fin p)

/-- None of the constants below depend on length, precision, observations
or the coefficient. Four private registers are zero at every pass boundary. -/
def extend (v : Vec p) : Vec (p+2) := Fin.append v (0 : Vec 2)
def pack (v : Vec p) : Vec (p+2+2) := extend (extend v)

theorem extend_box {v : Vec p} (h : Bounded 1 v) : Bounded 1 (extend v) := by
  intro i
  refine Fin.addCases (m:=p) (n:=2) ?_ ?_ i
  · intro j
    simpa only [extend,Fin.append_left] using h j
  · intro j
    simp [extend]

theorem packed (v : Vec p) (i : Fin p) :
    pack v (Fin.castAdd 2 (Fin.castAdd 2 i)) = v i := by simp [pack,extend]


def tally (r : ℕ) := Stack.encode (List.replicate r (0 : Fin 4))

theorem tally_bounds (r : ℕ) : tally r ∈ Set.Icc 0 1 := by
  obtain ⟨lo,hi⟩ := Stack.encode_bounds (List.replicate r (0 : Fin 4))
  exact ⟨lo,hi.trans ((Stack.cap_lt_half 4).le.trans (by norm_num))⟩

/-- Driven by the committed PC. Besides clearing x and both positive readings
this group pushes one glyph on a unary round tape. -/
def sweep : Groups.Group p 6 where
  A i := if i = Q then basis i + (1/10:ℚ) • basis (F (.pc 13)) else basis i
  C := ![basis (F .x) + basis (F (.pc 13)) - basis (F .carrier),
    -basis (F .x) + basis (F (.pc 13)) - basis (F .carrier),
    basis (F .obsA) + basis (F (.pc 13)) - basis (F .carrier),
    basis (F .obsB) + basis (F (.pc 13)) - basis (F .carrier),
    basis Q + basis (F (.pc 13)) - basis (F .carrier),0]
  D i := if i = F .x then basis 1 - basis 0 else if i = F .obsA then -basis 2
    else if i = F .obsB then -basis 3 else if i = Q then (-9/10:ℚ) • basis 4 else 0

theorem sweep_eval (v : Vec p) (hc : v (F .carrier) = 1) (i : Fin p) :
    let d := v (F (.pc 13))
    Groups.eval (sweep F Q) v i =
      (if i = Q then v i + (1/10)*d else v i) +
      if i = F .x then relu (-v (F .x) + d - 1) - relu (v (F .x) + d - 1)
      else if i = F .obsA then -relu (v (F .obsA) + d - 1)
      else if i = F .obsB then -relu (v (F .obsB) + d - 1)
      else if i = Q then (-9/10)*relu (v Q + d - 1) else 0 := by
  dsimp only
  change dot ((sweep F Q).A i) v + dot ((sweep F Q).D i) (fun k => relu (dot ((sweep F Q).C k) v)) = _
  simp only [sweep]
  split_ifs <;> simp [dot_smul,hc]

theorem sweep_wait (v : Vec p) (hc : v (F .carrier) = 1) (hd : v (F (.pc 13)) = 0)
    (box : Bounded 1 v) : Groups.eval (sweep F Q) v = v := by
  funext i
  have z (j) : relu (v j - 1) = 0 := max_eq_right (sub_nonpos.mpr (abs_le.mp (box j)).2)
  have z' : relu (-v (F .x) - 1) = 0 := max_eq_right (by linarith [(abs_le.mp (box (F .x))).1])
  rw [sweep_eval]
  · simp [hd,z,z']
  exact hc

def pay := Term.program T ++ [sweep F Q]

def writing := Choice.program (F .carrier) (F (.pc 14)) (Load.program F) (pay F T Q)

def counting := Choice.program (F .carrier) (F .run) ([] : List (Groups.Group p 0))
  (CallerInstall.program F 14 1)

def program := Choice.program (Fin.castAdd 2 (F .carrier)) (Fin.castAdd 2 (F .run))
  (writing F T Q) (counting F)

theorem load_step (v : Vec p) (hc : v (F .carrier) = 1) (hr : v (F .run) = 0)
    (hf : v (F (.pc 14)) = 0) (box : Bounded 1 v) :
    Groups.run (program F T Q) (pack v) = pack (Groups.run (Load.program F) v) := by
  have e := Choice.run_off (Fin.castAdd 2 (F .carrier)) (Fin.castAdd 2 (F .run))
    (writing F T Q) (counting F) (extend v) (by simpa only [extend,Fin.append_left] using hc) (by simpa only [extend,Fin.append_left] using hr) (extend_box box)
  have k : Groups.run (writing F T Q) (extend v) = extend (Groups.run (Load.program F) v) :=
    Choice.run_off _ _ _ _ v hc hf box
  rw [k] at e
  exact e

theorem ratio_step (v : Vec p) (hc : v (F .carrier) = 1) (hr : v (F .run) = 1)
    (box : Bounded 1 v) :
    Groups.run (program F T Q) (pack v) = pack (Groups.run (CallerInstall.program F 14 1) v) := by
  have e := Choice.run_on (Fin.castAdd 2 (F .carrier)) (Fin.castAdd 2 (F .run))
    (writing F T Q) (counting F) (extend v) (by simpa only [extend,Fin.append_left] using hc) (by simpa only [extend,Fin.append_left] using hr) (extend_box box)
  have k : Groups.run (counting F) (extend v) = extend (Groups.run (CallerInstall.program F 14 1) v) :=
    Choice.run_on _ _ _ _ v hc hr box
  rw [k] at e
  exact e

theorem term_step (v : Vec p) (hc : v (F .carrier) = 1) (hr : v (F .run) = 0)
    (hf : v (F (.pc 14)) = 1) (box : Bounded 1 v) :
    Groups.run (program F T Q) (pack v) = pack (Groups.run (pay F T Q) v) := by
  have e := Choice.run_off (Fin.castAdd 2 (F .carrier)) (Fin.castAdd 2 (F .run))
    (writing F T Q) (counting F) (extend v) (by simpa only [extend,Fin.append_left] using hc) (by simpa only [extend,Fin.append_left] using hr) (extend_box box)
  have k : Groups.run (writing F T Q) (extend v) = extend (Groups.run (pay F T Q) v) :=
    Choice.run_on _ _ _ _ v hc hf box
  rw [k] at e
  exact e

def run (v : Vec (p+2+2)) (j : ℕ) := (Groups.run (program F T Q))^[j] v

theorem load_prefix {v : Vec p} {A B : ℝ} {bs : List Bool} (start : Load.Row F v bs A B 0 true)
    (ready : v (F (.pc 14)) = 0) (j : ℕ) (hj : j ≤ bs.length+1) :
    run F T Q (pack v) j = pack ((Groups.run (Load.program F))^[j] v) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    obtain ⟨box,hc,hr⟩ := Load.live F start j (by omega)
    have hf := (Load.holds_many F v start.unit j (F (.pc 14))
      (by simp [Load.Keep,bank_at,F.injective.eq_iff])).trans ready
    unfold run at *
    rw [Function.iterate_succ_apply',ih (by omega),Function.iterate_succ_apply']
    exact load_step F T Q _ hc hr hf box

theorem ratio_prefix {v : Vec p} {u L : ℕ} (start : Armed F u L v)
    (j : ℕ) (hj : j ≤ Joined.totalPasses u L) :
    run F T Q (pack v) j = pack (orbit F 14 v j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    obtain ⟨box,hc,hr,_⟩ := before_return F 14 v start j (by omega)
    unfold run orbit at *
    rw [Function.iterate_succ_apply',ih (by omega),Function.iterate_succ_apply']
    exact ratio_step F T Q _ hc hr box

end Bus

end
end Coconut.F4UniformMomentRun

namespace Coconut.F4UniformMomentRun
open FiniteCircuit F4FixedFeedbackSchedule F4FixedFeedbackSchedule.CallerBank
open ScaleBounds (Bounded)
noncomputable section
set_option maxHeartbeats 1000000
namespace Bus
variable {p : ℕ} (F : Layout p) (T : Term.Layout p) (Q : Fin p)

/-- The coefficient and tally live outside the division layout. The other
term slots are reclaimed from the division bank only after it returns. -/
structure Wiring : Prop where
  unit : T .carrier = F .carrier
  start : T .run = F (.pc 14)
  stop : T .done = F (.pc 13)
  source : T .source = F .y
  mag : T .mag = F (.bank 0)
  active : T .active = F (.bank 1)
  digit : T .digit = F (.bank 2)
  bits : ∀ j, T .stack ≠ F j
  sign : ∀ j, T .sign ≠ F j
  sum : ∀ j, T .acc ≠ F j
  tick : ∀ j, Q ≠ F j
  free : ∀ j, Q ≠ T j

variable {F T Q}

theorem Wiring.kept (W : Wiring F T Q) (j : Port)
    (hy : j ≠ .y) (hs : j ≠ .pc 14) (hd : j ≠ .pc 13) (hb : ∀ i, j ≠ .bank i) :
    Term.outside T (F j) := by
  intro k hk
  cases k with
  | stack => exact (W.bits j).symm
  | sign => exact (W.sign j).symm
  | acc => exact (W.sum j).symm
  | carrier => exact (hk rfl).elim
  | run => rw [W.start]; exact F.injective.ne hs
  | done => rw [W.stop]; exact F.injective.ne hd
  | source => rw [W.source]; exact F.injective.ne hy
  | mag => rw [W.mag]; exact F.injective.ne (hb 0)
  | active => rw [W.active]; exact F.injective.ne (hb 1)
  | digit => rw [W.digit]; exact F.injective.ne (hb 2)

theorem tally_next (r : ℕ) : tally (r+1) = (1+tally r)/10 := by
  norm_num [tally,List.replicate_succ,Stack.encode,Stack.base,Stack.digit]

theorem sweep_done (W : Wiring F T Q) {v : Vec p} {r : ℕ} {a : ℝ}
    (out : Term.Finished T v a) (hA : 0 ≤ v (F .obsA)) (hB : 0 ≤ v (F .obsB)) (ht : v Q = tally r) :
    let w := Groups.eval (sweep F Q) v
    Term.Finished T w a ∧ w (F .x) = 0 ∧ w (F .obsA) = 0 ∧ w (F .obsB) = 0 ∧
      w Q = tally (r+1) ∧ ∀ i, i ≠ F .x → i ≠ F .obsA → i ≠ F .obsB → i ≠ Q → w i = v i := by
  intro w
  have hc : v (F .carrier) = 1 := W.unit ▸ out.carrier
  have hd : v (F (.pc 13)) = 1 := W.stop ▸ out.done
  have keep (i) (hx : i ≠ F .x) (ha : i ≠ F .obsA) (hb : i ≠ F .obsB) (hq : i ≠ Q) :
      w i = v i := by simp [w,sweep_eval F Q v hc,hx,ha,hb,hq]
  have saved (j : Term.Port) : w (T j) = v (T j) := by
    have away (i : Port) (hy : i ≠ .y) (hs : i ≠ .pc 14) (hd : i ≠ .pc 13)
        (hb : ∀ k, i ≠ .bank k) (hc : i ≠ .carrier) : T j ≠ F i := by
      by_cases hu : j = .carrier
      · rw [hu,W.unit]; exact F.injective.ne hc.symm
      exact (W.kept i hy hs hd hb j hu).symm
    exact keep _ (away _ (by decide) (by decide) (by decide) (by simp) (by decide))
      (away _ (by decide) (by decide) (by decide) (by simp) (by decide))
      (away _ (by decide) (by decide) (by decide) (by simp) (by decide)) (W.free j).symm
  refine ⟨⟨(saved _).trans out.carrier,(saved _).trans out.stack,(saved _).trans out.active,
    (saved _).trans out.digit,(saved _).trans out.sign,(saved _).trans out.source,
    (saved _).trans out.partialProduct,(saved _).trans out.accumulator,
    (saved _).trans out.run,(saved _).trans out.done⟩,?_,?_,?_,?_,keep⟩
  · simp [w,sweep_eval F Q v hc,hd,(W.tick .x).symm,relu]
    rcases le_total 0 (v (F .x)) with h|h
    · rw [max_eq_right (neg_nonpos.mpr h),max_eq_left h]; ring
    · rw [max_eq_left (neg_nonneg.mpr h),max_eq_right h]; ring
  · simp [w,sweep_eval F Q v hc,hd,(W.tick .obsA).symm,F.injective.eq_iff,relu,hA]
  · simp [w,sweep_eval F Q v hc,hd,(W.tick .obsB).symm,F.injective.eq_iff,relu,hB]
  · simp [w,sweep_eval F Q v hc,hd,W.tick,ht,relu,(tally_bounds r).1,tally_next]; ring

variable {v : Vec p} {bs : List Bool} {neg : Bool} {y a : ℝ}

theorem term_prefix (W : Wiring F T Q) (row : Term.Row T v bs neg y 0 a)
    (hy : y ∈ Set.Icc 0 1) (off : v (F .run) = 0) (box : Bounded 1 v)
    (j : ℕ) (hj : j ≤ bs.length) :
    run F T Q (pack v) j = pack ((Groups.run (Term.program T))^[j] v) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    obtain ⟨hc,hr,hbox⟩ := Term.live_box T v bs neg y 0 a hy (by norm_num) row box j (by omega)
    have hn := (Term.preserves T v row.carrier j (F .run)
      (W.kept _ (by decide) (by decide) (by decide) (by simp))).trans off
    have hnext := (Term.live T v bs neg y 0 a hy (by norm_num) row (j+1) hj).1
    have hnb := (Term.live_box T v bs neg y 0 a hy (by norm_num) row box (j+1) hj).2.2
    have he := sweep_wait F Q _ (W.unit ▸ hnext.carrier) (W.stop ▸ hnext.done) hnb
    rw [W.unit] at hc
    rw [W.start] at hr
    unfold run at *
    rw [Function.iterate_succ_apply',ih (by omega),term_step F T Q _ hc hn hr hbox,
      pay,Groups.run_append]
    rw [Function.iterate_succ_apply'] at he ⊢
    exact congrArg pack he

def paid (T : Term.Layout p) (v : Vec p) (bs : List Bool) :=
  (Groups.run (Term.program T))^[bs.length+1] v

theorem term_exit (W : Wiring F T Q) (row : Term.Row T v bs neg y 0 a)
    (hy : y ∈ Set.Icc 0 1) (off : v (F .run) = 0) (box : Bounded 1 v) :
    run F T Q (pack v) (bs.length+1) = pack (Groups.eval (sweep F Q) (paid T v bs)) := by
  obtain ⟨hc,hr,hbox⟩ := Term.live_box T v bs neg y 0 a hy (by norm_num) row box bs.length le_rfl
  have hn := (Term.preserves T v row.carrier bs.length (F .run)
    (W.kept _ (by decide) (by decide) (by decide) (by simp))).trans off
  rw [W.unit] at hc
  rw [W.start] at hr
  have prev := term_prefix W row hy off box bs.length le_rfl
  unfold run at *
  rw [Function.iterate_succ_apply',prev,term_step F T Q _ hc hn hr hbox,pay,Groups.run_append,
    paid,Function.iterate_succ_apply']
  rfl

end Bus

end
end Coconut.F4UniformMomentRun

namespace Coconut.F4UniformMomentRun
open FiniteCircuit F4FixedFeedbackSchedule F4FixedFeedbackSchedule.CallerBank
open ScaleBounds (Bounded)
noncomputable section
set_option maxHeartbeats 1000000
namespace Bus
variable {p : ℕ} (F : Layout p) (T : Term.Layout p) (Q : Fin p)

/-- Any disjoint block of four slots suffices for the external coefficient
stack, sign, sum and tally. No multiplication layout oracle is needed. -/
structure Aux (F : Layout p) where
  reg : Fin 4 ↪ Fin p
  apart : ∀ i j, reg i ≠ F j

namespace Aux
variable {F} (E : Aux F)

private def addr : Term.Port → Port ⊕ Fin 4
  | .carrier => .inl .carrier
  | .stack => .inr 0
  | .active => .inl (.bank 1)
  | .digit => .inl (.bank 2)
  | .mag => .inl (.bank 0)
  | .sign => .inr 1
  | .source => .inl .y
  | .acc => .inr 2
  | .run => .inl (.pc 14)
  | .done => .inl (.pc 13)

private theorem addr_inj : Function.Injective addr := by
  intro i j
  cases i <;> cases j <;> simp [addr] <;> omega

private def atReg : Port ⊕ Fin 4 ↪ Fin p where
  toFun := Sum.elim F E.reg
  inj' := by
    intro i j h
    cases i <;> cases j
    · exact congrArg Sum.inl (F.injective h)
    · exact ((E.apart _ _).symm h).elim
    · exact (E.apart _ _ h).elim
    · exact congrArg Sum.inr (E.reg.injective h)

def termSlots : Term.Layout p := Function.Embedding.trans ⟨addr,addr_inj⟩ E.atReg

theorem wiring : Wiring F E.termSlots (E.reg 3) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,E.apart 0,E.apart 1,E.apart 2,E.apart 3,?_⟩
  intro j
  cases j <;> first | exact E.apart _ _ | exact E.reg.injective.ne (by decide)
end Aux

open F4ClippedRatio (workBits rounds dyadic)
open F4RealRatioLoop (truncatedStart)

def ticks (n b t : ℕ) := Joined.totalPasses (workBits n b t) (rounds b t)
def ratio (n b t : ℕ) (A B : ℝ) :=
  (repeatedResult (workBits n b t) (rounds b t) (1-B) (truncatedStart n (workBits n b t) A)).2
def cost (n b t : ℕ) (d bs : List Bool) := d.length+1 + ticks n b t + (bs.length+1)

structure Entry (n b t r : ℕ) (d bs : List Bool) (neg : Bool) (A B a : ℝ) (v : Vec p) : Prop where
  loader : Load.Row F v d A B 0 true
  armPC : v (F (.pc 14)) = 0
  digits : Load.Digits n (workBits n b t) d
  u : v (F (.bits false)) = EncodedConstantParser.bitStack (ConstantParserPrefixCost.binary (workBits n b t))
  l : v (F (.bits true)) = EncodedConstantParser.bitStack (ConstantParserPrefixCost.binary (rounds b t))
  bits : v (T .stack) = F4EncodedPopGate.encode bs
  sign : v (T .sign) = if neg then 1 else 0
  acc : v (T .acc) = a
  round : v Q = tally r

/-- All data paths apart from the three fixed control slots are either
unchanged, explicitly consumed, or part of the cleared scratch bank. -/
structure Output (v w : Vec p) (r : ℕ) (a : ℝ) : Prop where
  done : Term.Finished T w a
  x : w (F .x) = 0
  y : w (F .y) = 0
  clearA : w (F .obsA) = 0
  clearB : w (F .obsB) = 0
  run : w (F .run) = 0
  retire : w (F .retire) = 0
  empty : ∀ k, w (F (.bank k)) = 0
  pc : ∀ q, w (F (.pc q)) = if q = 13 then 1 else 0
  round : w Q = tally (r+1)
  saved : ∀ i, outside F i → Term.outside T i → i ≠ Q →
    i ≠ F .obsA → i ≠ F .obsB → w i = v i

variable {F T Q} {v : Vec p} {n b t r : ℕ} {d bs : List Bool} {neg : Bool} {A B a : ℝ}

theorem Wiring.control (W : Wiring F T Q) {j : Port}
    (hy : j ≠ .y) (hs : j ≠ .pc 14) (hd : j ≠ .pc 13)
    (hb : j ≠ .bank 0) (ha : j ≠ .bank 1) (hg : j ≠ .bank 2) :
    Term.outside T (F j) := by
  intro k hk
  cases k with
  | stack => exact (W.bits j).symm
  | sign => exact (W.sign j).symm
  | acc => exact (W.sum j).symm
  | carrier => exact (hk rfl).elim
  | run => rw [W.start]; exact F.injective.ne hs
  | done => rw [W.stop]; exact F.injective.ne hd
  | source => rw [W.source]; exact F.injective.ne hy
  | mag => rw [W.mag]; exact F.injective.ne hb
  | active => rw [W.active]; exact F.injective.ne ha
  | digit => rw [W.digit]; exact F.injective.ne hg

theorem outside_of_apart {i : Fin p} (h : ∀ j, i ≠ F j) : outside F i :=
  ⟨h _,h _,h _,h _,fun _ => h _,fun _ => (h _).symm⟩

theorem run_add (F : Layout p) (T : Term.Layout p) (Q : Fin p) (v : Vec (p+2+2)) (i j : ℕ) :
    run F T Q v (i+j) = run F T Q (run F T Q v i) j := by
  rw [Nat.add_comm i j]
  exact Function.iterate_add_apply _ _ _ _

end Bus

end
end Coconut.F4UniformMomentRun

namespace Coconut.F4UniformMomentRun
open FiniteCircuit F4FixedFeedbackSchedule F4FixedFeedbackSchedule.CallerBank
open ScaleBounds (Bounded)
noncomputable section
set_option maxHeartbeats 1000000
namespace Bus
variable {p : ℕ} (F : Layout p) (T : Term.Layout p) (Q : Fin p)

open F4ClippedRatio (workBits rounds dyadic)
open F4RealRatioLoop (truncatedStart)

structure Returned (r : ℕ) (bs : List Bool) (neg : Bool) (A B a y : ℝ) (v z : Vec p) : Prop where
  box : Bounded 1 z
  readingA : z (F .obsA) = A
  readingB : z (F .obsB) = B
  off : z (F .run) = 0
  retired : z (F .retire) = 0
  pc : ∀ q, z (F (.pc q)) = if q = 14 then 1 else 0
  bank0 : ∀ k, z (F (.bank k)) = 0
  keep : ∀ i, outside F i → z i = v i
  round : z Q = tally r
  next : Term.Row T z bs neg y 0 a

variable {F T Q} {v z w : Vec p} {n b t r : ℕ} {d bs : List Bool} {neg : Bool} {A B a y : ℝ}

theorem to_ratio (W : Wiring F T Q) (e : Entry F T Q n b t r d bs neg A B a v) :
    ∃ u z, run F T Q (pack v) (d.length+1) = pack u ∧
      Armed F (workBits n b t) (rounds b t) u ∧ u (F .x) = 1-B ∧
      u (F .y) = truncatedStart n (workBits n b t) A ∧
      run F T Q (pack v) (d.length+1 + ticks n b t) = pack z ∧
      Returned F T Q r bs neg A B a (ratio n b t A B) v z := by
  let u := (Groups.run (Load.program F))^[d.length+1] v
  let z := orbit F 14 u (ticks n b t)
  obtain ⟨armed,hx,hy,_⟩ := Load.result F e.loader e.digits e.u e.l
  have load := load_prefix F T Q e.loader e.armPC (d.length+1) le_rfl
  refine ⟨u,z,load,armed,hx,hy,?_,?_⟩
  · rw [run_add,load]
    exact ratio_prefix F T Q armed _ le_rfl
  obtain ⟨_,ys,off,ret,pcs,hu,_,_,saved,clear,box⟩ := return_exact F 14 u armed
  have keep (i) (h : outside F i) : z i = v i :=
    (saved i h).trans (Load.holds_many F v e.loader.unit _ i ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.2⟩)
  have res : z (F .y) = ratio n b t A B := by
    have xe : u (F .x) = 1-B := hx
    have ye : u (F .y) = truncatedStart n (workBits n b t) A := hy
    rw [xe,ye] at ys
    exact ys
  refine ⟨box,(keep _ (by simp [outside,bank_at,F.injective.eq_iff])).trans e.loader.a,
    (keep _ (by simp [outside,bank_at,F.injective.eq_iff])).trans e.loader.b,off,ret,pcs,clear,keep,
    (keep _ (outside_of_apart W.tick)).trans e.round,?_⟩
  exact ⟨W.unit.symm ▸ hu,(keep _ (outside_of_apart W.bits)).trans e.bits,
    (keep _ (outside_of_apart W.sign)).trans e.sign,W.source.symm ▸ res,
    by rw [W.mag]; exact clear 0,(keep _ (outside_of_apart W.sum)).trans e.acc,
    by rw [W.start]; exact (pcs 14).trans (if_pos rfl),
    by rw [W.stop]; exact (pcs 13).trans (if_neg (by decide))⟩

theorem settle (W : Wiring F T Q) (s : Returned F T Q r bs neg A B a y v z)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hy : y ∈ Set.Icc 0 1) :
    ∃ w, run F T Q (pack z) (bs.length+1) = pack w ∧ Output F T Q v w r (a + term bs neg y) := by
  let m := paid T z bs
  let w := Groups.eval (sweep F Q) m
  refine ⟨w,term_exit W s.next hy s.off s.box,?_⟩
  obtain ⟨done,saved⟩ := Term.commit T z bs neg y a hy s.next
  have hread (j : Port) (hj : Term.outside T (F j)) : m (F j) = z (F j) := saved _ hj
  have ha : 0 ≤ m (F .obsA) := by
    rw [hread _ (W.kept _ (by decide) (by decide) (by decide) (by simp)),s.readingA]
    exact hA
  have hb : 0 ≤ m (F .obsB) := by
    rw [hread _ (W.kept _ (by decide) (by decide) (by decide) (by simp)),s.readingB]
    exact hB
  have q : m Q = tally r := (saved Q (fun j _ => W.free j)).trans s.round
  obtain ⟨hd,hx,ca,cb,inc,keep⟩ := sweep_done W (v:=m) done ha hb q
  have more (j : Port) (hx : j ≠ .x) (hA : j ≠ .obsA) (hB : j ≠ .obsB)
      (hs : Term.outside T (F j)) : w (F j) = z (F j) :=
    (keep _ (F.injective.ne hx) (F.injective.ne hA) (F.injective.ne hB) (W.tick j).symm).trans (hread j hs)
  refine ⟨hd,hx,by rw [← W.source]; exact hd.source,ca,cb,
    (more _ (by decide) (by decide) (by decide) (W.kept _ (by decide) (by decide) (by decide)
      (by simp))).trans s.off,
    (more _ (by decide) (by decide) (by decide) (W.kept _ (by decide) (by decide) (by decide)
      (by simp))).trans s.retired,?_,?_,inc,?_⟩
  · intro k
    by_cases k0 : k = 0
    · rw [k0,← W.mag]; exact hd.partialProduct
    by_cases k1 : k = 1
    · rw [k1,← W.active]; exact hd.active
    by_cases k2 : k = 2
    · rw [k2,← W.digit]; exact hd.digit
    apply (more _ (by simp) (by simp) (by simp) _).trans (s.bank0 k)
    exact W.control (by simp) (by simp) (by simp) (by simp [k0]) (by simp [k1]) (by simp [k2])
  · intro j
    by_cases j13 : j = 13
    · rw [if_pos j13,j13,← W.stop]; exact hd.done
    rw [if_neg j13]
    by_cases j14 : j = 14
    · rw [j14,← W.start]; exact hd.run
    exact (more _ (by simp) (by simp) (by simp)
      (W.kept _ (by simp) (by simp [j14]) (by simp [j13]) (by simp))).trans ((s.pc j).trans (if_neg j14))
  · intro i hi ht hq ha hb
    exact (keep _ hi.1 ha hb hq).trans ((saved _ ht).trans (s.keep i hi))

theorem output_box (o : Output F T Q v w r a) (hv : Bounded 1 v) (ha : |a| ≤ 1) : Bounded 1 w := by
  intro i
  by_cases hx : i = F .x
  · rw [hx,o.x]; norm_num
  by_cases hy : i = F .y
  · rw [hy,o.y]; norm_num
  by_cases hr : i = F .run
  · rw [hr,o.run]; norm_num
  by_cases ht : i = F .retire
  · rw [ht,o.retire]; norm_num
  by_cases hpc : ∃ q, i = F (.pc q)
  · obtain ⟨q,hq⟩ := hpc; rw [hq,o.pc]; split <;> norm_num
  by_cases hbank : ∃ k, bank F k = i
  · obtain ⟨k,rfl⟩ := hbank; change |w (F (.bank k))| ≤ 1; rw [o.empty]; norm_num
  by_cases hq : i = Q
  · rw [hq,o.round,abs_of_nonneg (tally_bounds _).1]; exact (tally_bounds _).2
  by_cases hA : i = F .obsA
  · rw [hA,o.clearA]; norm_num
  by_cases hB : i = F .obsB
  · rw [hB,o.clearB]; norm_num
  by_cases hm : ∃ j, i = T j
  · obtain ⟨j,rfl⟩ := hm
    cases j
    all_goals simp only [o.done.carrier,o.done.stack,o.done.active,o.done.digit,o.done.sign,
      o.done.source,o.done.partialProduct,o.done.accumulator,o.done.run,o.done.done]
    all_goals first | exact ha | norm_num
  rw [o.saved i ⟨hx,hy,hr,ht,not_exists.mp hpc,not_exists.mp hbank⟩ (fun j _ => not_exists.mp hm j) hq hA hB]
  exact hv i

end Bus

end
end Coconut.F4UniformMomentRun

namespace Coconut.F4UniformMomentRun
open FiniteCircuit F4FixedFeedbackSchedule F4FixedFeedbackSchedule.CallerBank
open ScaleBounds (Bounded)
noncomputable section
set_option maxHeartbeats 1000000
namespace Bus
variable {p : ℕ} (F : Layout p) (T : Term.Layout p) (Q : Fin p)

open F4ClippedRatio (workBits rounds dyadic)
open F4RealRatioLoop (truncatedStart)
open CaptureAnchorPrecision (anchorBits dyadic_le_capture)
open DecodePrecisionSchedule (queryBits precision accumulatorBits)
open OffGridReferenceCapture (referenceMoment referenceMoment_sub_le)
open ReferenceRawMoments (idealQuery idealQuery_interval)
open private SingleRunMomentLoader.referenceMoment_range from Coconut.SingleRunMomentLoader

def horizon (σ n : ℕ) := 2^σ * (n+2)^9
def budget (P σ n : ℕ) := anchorBits P (horizon σ n)
def sample (P σ n : ℕ) (A B : ℝ) := ratio n (budget P σ n) (queryBits P n) A B

/-- Only the analytic claims needed of the particular E/C.3 capture.
In particular the position is not replaced by a prefill length. -/
structure Read {n : ℕ} (P σ r i : ℕ) (eps K : ℚ) (word : Fin n → Bool) (q A B : ℝ) : Prop where
  pos : 0 < i
  within : i ≤ horizon σ n
  anchor : 1/(48*(P:ℝ)^3*(i:ℝ)^2) ≤ B
  numerator : A/((n:ℝ)*B) = referenceMoment P eps K word q
  side : q ≤ 0
  close : |q - idealQuery n r| < precision (queryBits P n)

variable {F T Q} {v : Vec p} {P σ n b t r i : ℕ} {d bs : List Bool} {neg : Bool} {A B a q : ℝ}
  {eps K : ℚ} {word : Fin n → Bool}

theorem anchor_at (hp : 0 < P) (h : Read P σ r i eps K word q A B) :
    dyadic (budget P σ n) ≤ B := by
  simpa only [budget,dyadic,one_div,zpow_neg,zpow_natCast] using
    dyadic_le_capture hp h.pos h.within h.anchor

theorem reading (L : BosRead.Layout P) (he : 0 < eps) (hk : BosBounds.GainBudget eps K)
    (hr : r < n) (h : Read P σ r i eps K word q A B)
    (hA : A ∈ Set.Icc 0 1) (hB : B ∈ Set.Icc 0 1) :
    let y := sample P σ n A B
    y ∈ Set.Icc 0 1 ∧ |y - A/((n:ℝ)*B)| < precision (queryBits P n) ∧
    |y - MomentReconstruction.moment (ExponentialMomentNodes.momentNodes P eps K n)
      (ReferenceMomentWeights.momentWeights P eps K n) (MomentReconstruction.bitValue word) r| <
      precision (queryBits P n) + precision (queryBits P n)/16 := by
  intro y
  have hp : 0 < P := by have := L.room; omega
  have hn : 0 < n := by omega
  have half : A/((n:ℝ)*B) ∈ Set.Icc 0 (1/2) := by
    rw [h.numerator]
    exact SingleRunMomentLoader.referenceMoment_range L hn he hk.1 word h.side
  obtain ⟨ok,err⟩ := F4RatioReadback.repeatedResult_ratio n (budget P σ n) (queryBits P n)
    A B hn hA hB (anchor_at hp h) half
  have prec : dyadic (queryBits P n) = precision (queryBits P n) := by
    simp only [dyadic,precision,one_div,zpow_neg,zpow_natCast]
  rw [prec] at err
  refine ⟨ok,err,?_⟩
  rw [← SourcedReferenceLoader.idealReadout_eq_moment hp he hk.1 word r]
  refine (abs_sub_le y (A/((n:ℝ)*B)) _).trans_lt (add_lt_add err ?_)
  rw [h.numerator]
  exact (referenceMoment_sub_le L hn he hk word h.side (idealQuery_interval hr).2).trans_lt
    (div_lt_div_of_pos_right h.close (by norm_num))

/-- The same list of rational groups is iterated at all three phases. -/
theorem consume (W : Wiring F T Q) (e : Entry F T Q n b t r d bs neg A B a v)
    (hy : ratio n b t A B ∈ Set.Icc 0 1) :
    ∃ u z w, run F T Q (pack v) (d.length+1) = pack u ∧
      Armed F (workBits n b t) (rounds b t) u ∧ u (F .x) = 1-B ∧
      u (F .y) = truncatedStart n (workBits n b t) A ∧
      run F T Q (pack v) (d.length+1 + ticks n b t) = pack z ∧
      Returned F T Q r bs neg A B a (ratio n b t A B) v z ∧
      run F T Q (pack v) (cost n b t d bs) = pack w ∧
      Output F T Q v w r (a + term bs neg (ratio n b t A B)) := by
  obtain ⟨u,z,load,armed,hx,hu,div,ret⟩ := to_ratio W e
  obtain ⟨w,act,out⟩ := settle W ret e.loader.rangeA.1 e.loader.rangeB.1 hy
  exact ⟨u,z,w,load,armed,hx,hu,div,ret,by rw [cost,run_add,div,act],out⟩

open ComputedMomentAccumulator (Records acc RecordBounds computedCoeff)
open F1ReturnToNextRequest (coefficientInteger)
open F4ReciprocalBitStream (valueLE)

def ReadingError {n : ℕ} (P : ℕ) (eps K : ℚ) (word : Fin n → Bool) (j : ℕ) (y : ℝ) : Prop :=
    |y - MomentReconstruction.moment (ExponentialMomentNodes.momentNodes P eps K n)
      (ReferenceMomentWeights.momentWeights P eps K n) (MomentReconstruction.bitValue word) j| <
        precision (queryBits P n) + precision (queryBits P n)/16

def duration (P σ n : ℕ) (d bs : List Bool) := cost n (budget P σ n) (queryBits P n) d bs

structure Slice (F : Layout p) (T : Term.Layout p) (Q : Fin p) (P σ n r : ℕ)
    (d bs : List Bool) (neg : Bool) (A B a : ℝ) (v u z w : Vec p) : Prop where
  load : run F T Q (pack v) (d.length+1) = pack u
  armed : Armed F (workBits n (budget P σ n) (queryBits P n))
    (rounds (budget P σ n) (queryBits P n)) u
  denominator : u (F .x) = 1-B
  init : u (F .y) = truncatedStart n (workBits n (budget P σ n) (queryBits P n)) A
  div : run F T Q (pack v) (d.length+1 + ticks n (budget P σ n) (queryBits P n)) = pack z
  reads : Returned F T Q r bs neg A B a (sample P σ n A B) v z
  full : run F T Q (pack v) (duration P σ n d bs) = pack w
  out : Output F T Q v w r (a + term bs neg (sample P σ n A B))

theorem post_read (W : Wiring F T Q)
    (L : BosRead.Layout P) (he : 0 < eps) (hk : BosBounds.GainBudget eps K)
    (hr : r < n) (h : Read P σ r i eps K word q A B)
    (e : Entry F T Q n (budget P σ n) (queryBits P n) r d bs neg A B a v) :
    ∃ u z w, Slice F T Q P σ n r d bs neg A B a v u z w ∧
      z (F .y) ∈ Set.Icc 0 1 ∧ |z (F .y) - A/((n:ℝ)*B)| < precision (queryBits P n) ∧
      ReadingError P eps K word r (z (F .y)) := by
  obtain ⟨hy,hdiv,herr⟩ := reading L he hk hr h e.loader.rangeA e.loader.rangeB
  obtain ⟨u,z,w,load,armed,hx,hu,div,ret,act,out⟩ := consume W e hy
  have hz : z (F .y) = sample P σ n A B := by rw [← W.source]; exact ret.next.source
  exact ⟨u,z,w,⟨load,armed,hx,hu,div,ret,act,out⟩,by rw [hz]; exact hy,
    by rw [hz]; exact hdiv,by rw [hz]; exact herr⟩

theorem single_init (W : Wiring F T Q)
    (e : Entry F T Q 1 b t 0 d bs neg A B a v) :
    d = [] ∧ ∃ u, run F T Q (pack v) 1 = pack u ∧ u (F .y) = A ∧ u (F .x) = 1-B ∧
      Armed F (workBits 1 b t) (rounds b t) u := by
  have hd : d = [] := by simpa [Load.Digits] using e.digits
  subst d
  obtain ⟨u,_,load,armed,hx,hu,_⟩ := to_ratio W e
  exact ⟨rfl,u,load,by simpa [truncatedStart] using hu,hx,armed⟩

end Bus

end
end Coconut.F4UniformMomentRun

namespace Coconut.F4UniformMomentRun
open FiniteCircuit F4FixedFeedbackSchedule F4FixedFeedbackSchedule.CallerBank
open ScaleBounds (Bounded)
noncomputable section
set_option maxHeartbeats 1000000
namespace Bus
variable {p : ℕ} (F : Layout p) (T : Term.Layout p) (Q : Fin p)

open ComputedMomentAccumulator (Records acc RecordBounds computedCoeff)
open DecodePrecisionSchedule (queryBits precision accumulatorBits)
open F1ReturnToNextRequest (coefficientInteger)
open F4ReciprocalBitStream (valueLE)
open GeneratedLoaderMomentRecords (records)
open F4ClippedRatio (workBits rounds)
open BaseFourCodeInit (bitCode codeTolerance)

variable {P m r i σ : ℕ} {F T Q} {v : Vec p} {d bs : List Bool}
  {neg : Bool} {A B a q : ℝ} {eps K : ℚ} {word : Fin (m+1) → Bool}

/-- An invariant on the single live accumulator, with only past samples.
No restriction is made on future readings. -/
def PartialSum (P : ℕ) (eps K : ℚ) (word : Fin (m+1) → Bool) (r : ℕ) (a : ℝ) : Prop :=
  ∃ ys : ℕ → ℝ, a = acc P (records P eps K m) ys r ∧
    ∀ j < r, ys j ∈ Set.Icc 0 1 ∧ ReadingError P eps K word j (ys j)

theorem empty_sum : PartialSum P eps K word 0 0 :=
  ⟨fun _ => 0,rfl,by simp⟩

theorem acc_congr (P : ℕ) (R : Records (m+1)) (x y : ℕ → ℝ) (r : ℕ)
    (h : ∀ j < r, x j = y j) : acc P R x r = acc P R y r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change acc P R x r + _ * x r / _ = acc P R y r + _ * y r / _
    rw [ih (fun j hj => h j (by omega)),h r (by omega)]

theorem extend_sum (L : BosRead.Layout P) (he : 0 < eps) (hk : BosBounds.GainBudget eps K)
    (hr : r < m+1) (old : PartialSum P eps K word r a)
    (y : ℝ) (hy : y ∈ Set.Icc 0 1) (error : ReadingError P eps K word r y)
    (sign : neg = decide (coefficientInteger (records P eps K m) r < 0))
    (len : bs.length = width P (m+1)) (val : valueLE bs = (coefficientInteger (records P eps K m) r).natAbs) :
    let a' := a + term bs neg y
    PartialSum P eps K word (r+1) a' ∧ |a'| ≤ 1/4 ∧
    a' = a + (computedCoeff (records P eps K m) r : ℝ) * y / (2:ℝ)^accumulatorBits P (m+1) := by
  subst neg
  intro a'
  obtain ⟨ys,hs,prior⟩ := old
  let x := Function.update ys r y
  have eq : x r = y := Function.update_self ..
  have back (j) (hj : j < r) : ys j = x j := (Function.update_of_ne hj.ne _ _).symm
  have good (j) (hj : j < r+1) : x j ∈ Set.Icc 0 1 ∧ ReadingError P eps K word j (x j) := by
    by_cases e : j = r
    · subst j; rw [eq]; exact ⟨hy,error⟩
    · have lt : j < r := by omega
      rw [← back j lt]
      exact prior j lt
  have hp : 0 < P := by have := L.room; omega
  obtain ⟨_,_,bounds⟩ := generated_bounds m L eps K he hk
  have step := step_spec hp bounds hr x (fun j hj => (good j hj).1) a
    (hs.trans (acc_congr P _ _ _ _ back)) _ bs rfl len val
  rw [eq] at step
  exact ⟨⟨x,step.1,good⟩,step.2.1,congrArg (a + ·) (signed_exact P (records P eps K m) r _ bs rfl len val y)⟩

theorem end_sum (L : BosRead.Layout P) (he : 0 < eps) (hk : BosBounds.GainBudget eps K)
    (h : PartialSum P eps K word (m+1) a) :
    let x := (2:ℝ)^accumulatorBits P (m+1) * a
    |x - bitCode word| ≤ 49 * codeTolerance (m+1) / 128 ∧
    |x - bitCode word| < codeTolerance (m+1) := by
  obtain ⟨ys,hs,ok⟩ := h
  obtain ⟨_,_,bounds⟩ := generated_bounds m L eps K he hk
  exact final_spec (by have := L.room; omega) bounds word ys
    (fun j hj => (ok j hj).1) (fun j hj => le_of_lt (ok j hj).2) a hs

/-- Consume one installed post-return packet. Word length and sign are data,
never tests on the time index or a two-symbol input fingerprint. -/
theorem round_step (W : Wiring F T Q)
    (L : BosRead.Layout P) (he : 0 < eps) (hk : BosBounds.GainBudget eps K)
    (hr : r < m+1) (h : Read P σ r i eps K word q A B)
    (e : Entry F T Q (m+1) (budget P σ (m+1)) (queryBits P (m+1)) r d bs neg A B a v)
    (old : PartialSum P eps K word r a)
    (sign : neg = decide (coefficientInteger (records P eps K m) r < 0))
    (len : bs.length = width P (m+1)) (val : valueLE bs = (coefficientInteger (records P eps K m) r).natAbs) :
    ∃ u z w, Slice F T Q P σ (m+1) r d bs neg A B a v u z w ∧
      z (F .y) ∈ Set.Icc 0 1 ∧ |z (F .y) - A/(((m+1:ℕ):ℝ)*B)| < precision (queryBits P (m+1)) ∧
      ReadingError P eps K word r (z (F .y)) ∧
      w (T .acc) = a + (computedCoeff (records P eps K m) r : ℝ) * z (F .y) /
        (2:ℝ)^accumulatorBits P (m+1) ∧
      PartialSum P eps K word (r+1) (w (T .acc)) ∧ |w (T .acc)| ≤ 1/4 ∧ Bounded 1 w ∧
      (r+1 = m+1 → |(2:ℝ)^accumulatorBits P (m+1) * w (T .acc) - bitCode word| <
        codeTolerance (m+1)) := by
  obtain ⟨u,z,w,path,hy,div,err⟩ := post_read W L he hk hr h e
  have read : z (F .y) = sample P σ (m+1) A B := by rw [← W.source]; exact path.reads.next.source
  have written : w (T .acc) = a + term bs neg (z (F .y)) := by
    rw [read]; exact path.out.done.accumulator
  obtain ⟨next,small,hs⟩ := extend_sum L he hk hr old _ hy err sign len val
  rw [← written] at next small hs
  have box : Bounded 1 w :=
    output_box path.out e.loader.box (by rw [← path.out.done.accumulator]; linarith)
  refine ⟨u,z,w,path,hy,div,err,hs,next,small,box,?_⟩
  intro last
  rw [last] at next
  exact (end_sum L he hk next).2

theorem duration_spec (e : Entry F T Q (m+1) (budget P σ (m+1)) (queryBits P (m+1)) r d bs neg A B a v)
    (len : bs.length = width P (m+1)) :
    let b := budget P σ (m+1)
    let t := queryBits P (m+1)
    duration P σ (m+1) d bs =
      (if m = 0 then 0 else workBits (m+1) b t) + 1 + ticks (m+1) b t + (width P (m+1)+1) := by
  intro b t
  have hd : d.length = if m = 0 then 0 else workBits (m+1) b t := by
    by_cases hm : m = 0
    · subst m
      have nil : d = [] := by simpa [Load.Digits] using e.digits
      simp [nil]
    have g := e.digits
    rw [Load.Digits,if_neg (by omega)] at g
    rw [if_neg hm]
    exact g.1
  rw [duration,cost,hd,len]

end Bus

end
end Coconut.F4UniformMomentRun

namespace Coconut.F4UniformMomentRun
open FiniteCircuit F4FixedFeedbackSchedule F4FixedFeedbackSchedule.CallerBank
open ScaleBounds (Bounded)
noncomputable section
set_option maxHeartbeats 1000000
namespace Bus
variable {p : ℕ} (F : Layout p) (T : Term.Layout p) (Q : Fin p)

open F1ReturnToNextRequest (coefficientInteger magnitudeBits)
open F3CoefficientRun (padStep padTicks ellOf readWord slots)
open F4ReciprocalBitStream (valueLE)
open GeneratedLoaderMomentRecords (records)
open ComputedMomentAccumulator (computedCoeff)
open DecodePrecisionSchedule (accumulatorBits queryBits)
open CausalNetwork MultiHeadPhysical

variable {P m r i σ : ℕ} {F T Q} {v : Vec p} {d bs : List Bool}
  {neg : Bool} {A B a q : ℝ} {eps K : ℚ} {word : Fin (m+1) → Bool}

theorem slots_width (P n : ℕ) : slots P n = width P n := by
  rw [width,F3CoefficientRun.precision_eq,slots]

/-- The first digital return in F.3 determines the subsequent padded word.
The caller still has to install that actual word and sign in the layout. -/
theorem from_coefficient (L : BosRead.Layout P) (he : 0 < eps) (hk : BosBounds.GainBudget eps K)
    (hr : r < m+1) (raw marks : List Bool)
    (norm : raw = [] ∧ neg = false ∨ raw.getLast? = some true)
    (value : readWord (ellOf (m+1)) neg raw = computedCoeff (records P eps K m) r)
    (count : marks.length = slots P (m+1)) :
    ∃ b, padStep^[padTicks marks.length raw.length] (.write marks raw []) = .ready b ∧
      neg = decide (coefficientInteger (records P eps K m) r < 0) ∧
      b.length = width P (m+1) ∧ valueLE b = (coefficientInteger (records P eps K m) r).natAbs := by
  obtain ⟨sg,wordEq⟩ := F3CoefficientRun.to_horner (records P eps K m) r P neg raw marks norm value count
  obtain ⟨_,_,bounds⟩ := generated_bounds m L eps K he hk
  obtain ⟨_,len,val⟩ := tape_spec (by have := L.room; omega) bounds hr
  exact ⟨tape P (records P eps K m) r,wordEq,sg,len,val⟩

/-- The producer's timed_return supplies exactly the two equalities below.
There is no prescribed sample, total iteration count, or array of hidden states. -/
theorem from_padded (L : BosRead.Layout P) (he : 0 < eps) (hk : BosBounds.GainBudget eps K)
    (hr : r < m+1)
    (wordEq : bs = magnitudeBits (slots P (m+1)) (coefficientInteger (records P eps K m) r).natAbs) :
    bs.length = width P (m+1) ∧ valueLE bs = (coefficientInteger (records P eps K m) r).natAbs := by
  rw [slots_width] at wordEq
  subst bs
  obtain ⟨_,_,bounds⟩ := generated_bounds m L eps K he hk
  exact (tape_spec (by have := L.room; omega) bounds hr).2

/-- The two numerical parameters are read-only at arbitrary disjoint
registers. This covers any additional empty reading or backup registers. -/
def Protected (F : Layout p) (T : Term.Layout p) (Q i : Fin p) : Prop :=
  (∀ j, i ≠ F j) ∧ (∀ j, i ≠ T j) ∧ i ≠ Q

theorem Output.preserve {w : Vec p} {j : Fin p} (o : Output F T Q v w r a)
    (h : Protected F T Q j) : w j = v j :=
  o.saved _ (outside_of_apart h.1) (fun k _ => h.2.1 k) h.2.2 (h.1 _) (h.1 _)

theorem Output.counters {w : Vec p} (W : Wiring F T Q) (o : Output F T Q v w r a)
    (j : Bool) : w (F (.bits j)) = v (F (.bits j)) :=
  o.saved _ (by simp [outside,bank_at,F.injective.eq_iff])
    (W.kept _ (by simp) (by simp) (by simp) (by simp))
    (W.tick _).symm (by simp [F.injective.eq_iff]) (by simp [F.injective.eq_iff])

theorem prefix_box (W : Wiring F T Q) {n : ℕ} {u z w : Vec p}
    (e : Entry F T Q n (budget P σ n) (queryBits P n) r d bs neg A B a v)
    (path : Slice F T Q P σ n r d bs neg A B a v u z w)
    (hy : z (F .y) ∈ Set.Icc 0 1)
    (j : ℕ) (hj : j < duration P σ n d bs) :
    ∃ x, run F T Q (pack v) j = pack x ∧ Bounded 1 x ∧ x (F .carrier) = 1 ∧
      ∀ l, Protected F T Q l → x l = v l := by
  let D := d.length+1
  let R := ticks n (budget P σ n) (queryBits P n)
  have saved (l) (hl : Protected F T Q l) : u l = v l := by
    have eq := path.load.symm.trans (load_prefix F T Q e.loader e.armPC D le_rfl)
    have get := congrFun eq (Fin.castAdd 2 (Fin.castAdd 2 l))
    simp only [packed] at get
    exact get.trans (Load.holds_many F v e.loader.unit D l
      ⟨hl.1 _,hl.1 _,hl.1 _,hl.1 _,fun _ => (hl.1 _).symm⟩)
  by_cases h1 : j < D
  · obtain ⟨box,hc,_⟩ := Load.live F e.loader j (by unfold D at h1; omega)
    exact ⟨_,load_prefix F T Q e.loader e.armPC j h1.le,box,hc,fun l hl =>
      Load.holds_many F v e.loader.unit j l ⟨hl.1 _,hl.1 _,hl.1 _,hl.1 _,fun _ => (hl.1 _).symm⟩⟩
  by_cases h2 : j < D + R
  · have h : j-D < R := by omega
    obtain ⟨box,hc,_,keep⟩ := before_return F 14 u path.armed (j-D) h
    refine ⟨orbit F 14 u (j-D),?_,box,hc,fun l hl =>
      (keep l (hl.1 _) (fun _ => (hl.1 _).symm)).trans (saved l hl)⟩
    have t := run_add F T Q (pack v) D (j-D)
    rw [Nat.add_sub_of_le (le_of_not_gt h1)] at t
    exact t.trans ((congrArg (fun a => run F T Q a (j-D)) path.load).trans (ratio_prefix F T Q path.armed _ h.le))
  let k := j-(D+R)
  have hk : k ≤ bs.length := by
    change j < D + R + (bs.length+1) at hj
    unfold k; omega
  have range : sample P σ n A B ∈ Set.Icc 0 1 := by rw [← path.reads.next.source,W.source]; exact hy
  obtain ⟨hc,_,box⟩ := Term.live_box T _ _ _ _ _ _ range (by norm_num) path.reads.next path.reads.box k hk
  rw [W.unit] at hc
  refine ⟨(Groups.run (Term.program T))^[k] z,?_,box,hc,fun l hl =>
    (Term.preserves T _ path.reads.next.carrier k l (fun j _ => hl.2.1 j)).trans
      (path.reads.keep _ (outside_of_apart hl.1))⟩
  have t := run_add F T Q (pack v) (D+R) k
  have hjk : D+R+k = j := Nat.add_sub_of_le (le_of_not_gt h2)
  rw [hjk] at t
  exact t.trans ((congrArg (fun a => run F T Q a k) path.div).trans
    (term_prefix W path.reads.next range path.reads.off path.reads.box k hk))

end Bus

end
end Coconut.F4UniformMomentRun

namespace Coconut.F4UniformMomentRun
open FiniteCircuit F4FixedFeedbackSchedule F4FixedFeedbackSchedule.CallerBank
open ScaleBounds (Bounded)
noncomputable section
set_option maxHeartbeats 1000000
namespace Bus
variable {p : ℕ} (F : Layout p) (T : Term.Layout p) (Q : Fin p)

open CausalNetwork MultiHeadPhysical
open F4ClippedRatio (workBits rounds)
open DecodePrecisionSchedule (queryBits accumulatorBits precision)
open ComputedMomentAccumulator (computedCoeff)
open GeneratedLoaderMomentRecords (records)
open F1ReturnToNextRequest (coefficientInteger)
open F4ReciprocalBitStream (valueLE)
open BaseFourCodeInit (bitCode codeTolerance)

variable {F T Q} {v u z w : Vec p} {n P m i σ r : ℕ} {d bs : List Bool} {neg : Bool}
  {A B q a : ℝ} {eps K : ℚ} {word : Fin (m+1) → Bool}

/-- Physical suffix in the fixed computation column. The vector supplied
to it must be the installed post-read packet. Its arbitrary existing caches
are never reinterpreted as the caches of a different decoder. -/
theorem physical_slice (path : Slice F T Q P σ n r d bs neg A B a v u z w)
    {H D τ : ℕ} (hp : 0 < p+2+2) (hH : 0 < H) (he : 0 < eps) (hk : 0 < K)
    (heads : Fin H → Head (p+2+2) D)
    (s : FeedbackPrefix.State (network hp hH eps K he heads (program F T Q)) τ)
    {c : ℝ} (hc : 0 < c) (hs : s.hidden = c • pair (pack v)) :
    let gs := program F T Q
    let net := network hp hH eps K he heads gs
    let S := Prefill.continueRun net s
    let gain := Physical.scale eps K gs c (pack v)
    let j := d.length+1
    let k := j + ticks n (budget P σ n) (queryBits P n)
    let last := duration P σ n d bs
    (0 < gain j ∧ (S j).hidden = gain j • pair (pack u)) ∧
    (0 < gain k ∧ (S k).hidden = gain k • pair (pack z)) ∧
    (0 < gain last ∧ (S last).hidden = gain last • pair (pack w)) ∧
    ∀ (l : Fin net.length) (h : Fin H),
      (∀ j : Fin τ, cacheAt net (S last).caches l h (j.castAdd last) = cacheAt net s.caches l h j) ∧
      (∀ i : Fin last,
        let pre := gs.take l.val
        let input := run F T Q (pack v) i.val
        let β := Groups.runScale eps K pre (gain i.val) input
        let row := Groups.run pre input
        0 < β ∧ passInput net (S i.val).caches (S i.val).hidden l = β • pair row ∧
        cacheAt net (S last).caches l h (i.natAdd τ) = bornKV (heads h) (β • pair row)) := by
  intro gs net S gain j k last
  have stage (t : ℕ) (x : Vec p) (act : run F T Q (pack v) t = pack x) :
      0 < gain t ∧ (S t).hidden = gain t • pair (pack x) := by
    rw [← act]
    exact Physical.hidden_at hp hH eps K he heads hk gs s hc (pack v) hs t
  exact ⟨stage j u path.load,stage k z path.div,stage last w path.full,
    (Physical.continuation hp hH eps K he heads hk gs s hc (pack v) hs last).2.2.2⟩

/-- In particular the last slice hands the *physical* sum and count to
a reader, with the same carrier and access to every surviving port. -/
theorem final_ports (L : BosRead.Layout P) (he : 0 < eps) (hk : BosBounds.GainBudget eps K)
    (W : Wiring F T Q) (o : Output F T Q v w m a)
    (sum : PartialSum P eps K word (m+1) (w (T .acc)))
    {s : Phys (p+2+2)} {c : ℝ} (hc : 0 < c) (hs : s = c • pair (pack w)) :
    let read := fun j : Fin p => s (.inl (Fin.castAdd 2 (Fin.castAdd 2 j)))
    read (F .carrier) = c ∧ read (F (.pc 13)) = c ∧ read Q / c = tally (m+1) ∧
      read (T .acc) / c = a ∧
      |(2:ℝ)^accumulatorBits P (m+1) * (read (T .acc)/c) - bitCode word| < codeTolerance (m+1) ∧
      ∀ j, read j / c = w j := by
  intro read
  have get (j) : read j = c * w j := by
    simp only [read,hs,Pi.smul_apply,smul_eq_mul,pair_inl,packed]
  have back (j) : read j / c = w j := by rw [get,mul_div_cancel_left₀ _ hc.ne']
  exact ⟨by rw [get,← W.unit,o.done.carrier,mul_one],by rw [get,o.pc,if_pos rfl,mul_one],
    (back _).trans o.round,(back _).trans o.done.accumulator,
    by rw [back]; exact (end_sum L he hk sum).2,back⟩

end Bus

end
end Coconut.F4UniformMomentRun

namespace Coconut.F4UniformMomentRun
open FiniteCircuit F4FixedFeedbackSchedule F4FixedFeedbackSchedule.CallerBank
open ScaleBounds (Bounded)
noncomputable section
set_option maxHeartbeats 1000000
namespace Bus
variable {p : ℕ} (F : Layout p) (T : Term.Layout p) (Q : Fin p)

namespace Wide
variable {q d s : ℕ}

def project (space : Fin p ↪ Fin q) (x : Vec q) : Vec p := fun i => x (space i)

def place (space : Fin p ↪ Fin q) (gs : List (Groups.Group p s)) :=
  extendGroups space (Function.Embedding.refl (Fin s)) gs

theorem project_at (space : Fin p ↪ Fin q) (gs : List (Groups.Group p s)) (x : Vec q) (j : ℕ) :
    project space ((Groups.run (place space gs))^[j] x) =
      (Groups.run gs)^[j] (project space x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',← ih]
    exact extendGroups_reads _ _ _ _

theorem unchanged (space : Fin p ↪ Fin q) (gs : List (Groups.Group p s))
    (x : Vec q) (j : ℕ) (l : Fin q) (hl : ∀ i, space i ≠ l) :
    (Groups.run (place space gs))^[j] x l = x l := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',place,extendGroups_keeps _ _ _ _ _ hl]
    exact ih

/-- The following fields are the logical data needed for idle-reader
continuation. The eight controls are exterior to the arithmetic block.
In particular no local controller is assigned the global READY address. -/
def enable (pc : Fin 9 → Fin q) : Fin q → ℚ :=
  basis (pc 1) + basis (pc 2) + basis (pc 3) + basis (pc 4) +
  basis (pc 5) + basis (pc 6) + basis (pc 7) + basis (pc 8)

structure Idle (L : Initialization.Layout q) (pc : Fin 9 → Fin q) (high : Fin d → Fin q)
    (x : Vec q) : Prop where
  ready : Initialization.Ready L x
  idle : x (Initialization.slot L 9) = 0
  enabled : dot (enable pc) x = 1
  box : Bounded 1 x
  clear : ∀ i, x (high i) = 0

structure Apart (space : Fin p ↪ Fin q) (pc : Fin 9 → Fin q) (high : Fin d → Fin q) : Prop where
  front : ∀ j : Fin q, j.val < 17 → ∀ i, space i ≠ j
  control : ∀ j i, space i ≠ pc j
  back : ∀ j i, space i ≠ high j

theorem idle_of_project (space : Fin p ↪ Fin q) (gs : List (Groups.Group p s)) (x : Vec q)
    {L : Initialization.Layout q} {pc : Fin 9 → Fin q} {high : Fin d → Fin q}
    (sep : Apart space pc high) (input : Idle L pc high x)
    (j : ℕ) (h : Bounded 1 ((Groups.run gs)^[j] (project space x))) :
    Idle L pc high ((Groups.run (place space gs))^[j] x) := by
  let y := (Groups.run (place space gs))^[j] x
  have low (l : Fin q) (hl : l.val < 17) : y l = x l := unchanged _ _ _ j l (sep.front l hl)
  have pcEq (k : Fin 9) : y (pc k) = x (pc k) := unchanged _ _ _ j _ (sep.control k)
  change Idle _ _ _ y
  refine ⟨⟨fun i hi => (low _ (by omega)).trans (input.ready.1 i hi),?_⟩,
    (low _ (show (9:ℕ) < 17 by decide)).trans input.idle,?_,?_,
    fun k => (unchanged _ _ _ j _ (sep.back k)).trans (input.clear k)⟩
  · rw [low (Initialization.slot L 6) (show (6:ℕ) < 17 by decide),
      low (Initialization.slot L 0) (show (0:ℕ) < 17 by decide)]
    exact input.ready.2
  · have eq := input.enabled
    simpa only [enable,dot_add,dot_basis,pcEq] using eq
  · intro i
    by_cases hi : ∃ k, space k = i
    · obtain ⟨k,rfl⟩ := hi
      rw [← project_at] at h
      exact h k
    exact (congrArg abs (unchanged space gs x j i (not_exists.mp hi))).trans_le (input.box i)

end Wide
open Wide
open DecodePrecisionSchedule (queryBits)
variable {F T Q} {P σ n r : ℕ} {d bs : List Bool} {A B a : ℝ} {neg : Bool} {v u z w : Vec p}

theorem embedded_slice (W : Wiring F T Q)
    (e : Entry F T Q n (budget P σ n) (queryBits P n) r d bs neg A B a v)
    (path : Slice F T Q P σ n r d bs neg A B a v u z w)
    (hy : z (F .y) ∈ Set.Icc 0 1)
    {q h : ℕ} {L : Initialization.Layout q} {pc : Fin 9 → Fin q} {high : Fin h → Fin q}
    (space : Fin (p+2+2) ↪ Fin q) (sep : Apart space pc high) (x : Vec q)
    (origin : Idle L pc high x) (read : project space x = pack v) :
    let program' := place space (program F T Q)
    let rows := fun j : ℕ => (Groups.run program')^[j] x
    (∀ j < duration P σ n d bs, Idle L pc high (rows j)) ∧
    project space (rows (duration P σ n d bs)) = pack w ∧
    ∀ j i, (∀ k, space k ≠ i) → rows j i = x i := by
  intro program' rows
  refine ⟨?_,?_,fun j i hi => unchanged _ _ _ j i hi⟩
  · intro j hj
    apply idle_of_project _ _ _ sep origin
    obtain ⟨y,eq,box,_⟩ := prefix_box W e path hy j hj
    rw [read]
    change Bounded 1 (run F T Q (pack v) j)
    rw [eq]
    exact extend_box (extend_box box)
  · exact (project_at space (program F T Q) x _).trans
      ((congrArg ((Groups.run (program F T Q))^[duration P σ n d bs]) read).trans path.full)

end Bus

end
end Coconut.F4UniformMomentRun

namespace Coconut.F4UniformMomentRun.Capture
open Initialization CausalNetwork F4FixedFeedbackSchedule.MultiHeadPhysical
noncomputable section
set_option maxHeartbeats 800000

variable {p t : ℕ} (L : NoPELayout.Layout p)

/-- These are the two shared E.2 clock blocks between the reader and
the ordinary groups, not a prefix to install inside the caller. -/
def clocks := [BootTransition.clock12Group L,BootTransition.clockVGroup L]

def Clear (v : Vec p) : Prop :=
  ∀ j : Fin 17, 10 ≤ j.val → j.val ≤ 14 → v (slot L.base j) = 0

theorem clocks_idle (v : Vec p) (h : Clear L v) : Groups.run (clocks L) v = v := by
  have zero (j : Fin 17) (a : 10 ≤ j.val) (b : j.val ≤ 14) :
      v (BootTransition.reg L j) = 0 := h j a b
  have e : BootTransition.clock12 L v = v := by
    funext j
    rw [BootTransition.clock12]
    split_ifs with h1 h2
    · subst j
      norm_num [zero 10 (by decide) (by decide),zero 11 (by decide) (by decide),
        zero 12 (by decide) (by decide),relu]
    · subst j
      norm_num [zero 10 (by decide) (by decide),zero 11 (by decide) (by decide),
        zero 13 (by decide) (by decide),relu]
    · rfl
  simp only [clocks,Groups.run,BootTransition.clock12_eval,BootTransition.clockV_eval,e]
  funext j
  rw [BootTransition.clockV]
  split_ifs with h1
  · subst j
    norm_num [zero 11 (by decide) (by decide),zero 12 (by decide) (by decide),
      zero 13 (by decide) (by decide),zero 14 (by decide) (by decide),relu]
  · rfl

def observed (v : Vec p) (heads : Fin 2 → Vec p) := v + EosRead.observations L.base.reader heads

theorem kept (v : Vec p) (heads : Fin 2 → Vec p) (j : Fin p)
    (ha : j.val ≠ 15) (hb : j.val ≠ 16) : observed L v heads j = v j := by
  rw [observed,Pi.add_apply,InitProtocol.observations_outside L.base _ _ ha hb,add_zero]

theorem clocks_after_read (v : Vec p) (heads : Fin 2 → Vec p) (h : Clear L v) :
    Groups.run (clocks L) (observed L v heads) = observed L v heads := by
  apply clocks_idle
  intro j lo hi
  rw [kept L v heads _ (show j.val ≠ 15 by omega) (show j.val ≠ 16 by omega)]
  exact h j lo hi

/-- The input half-vector includes the actual incoming scale of L₂. Thus the
new logical readings are the two head differences divided by its carrier.
No idle-reader condition is used. The three layers have separate histories. -/
theorem through_clocks (eps K c : ℚ) (he : 0 < eps) (hK : 0 < K)
    (hp : 0 < p) (ch : Fin 2 → Head p p)
    (past : AttentionBlock.History 2 t p)
    (clockPast : Caches (network hp (by decide : 0 < 2) eps K he ch (clocks L)) t)
    (v : Vec p) (ready : Ready L.base v) (clear : Clear L v)
    (ha : v (slot L.base 15) = 0) (hb : v (slot L.base 16) = 0) :
    let block := parameters L.base eps K c he
    let x := pair v
    let a : Fin 2 → Vec p := fun j => attention (block.heads j) (past j) x
    let w := observed L v a
    let reader := AttentionBlock.step block past x
    let net := network hp (by decide : 0 < 2) eps K he ch (clocks L)
    let y := pass net clockPast reader.1
    let s := nextScale eps K (matrix L.base c) (0 : Matrix (Fin 0) (Fin p) ℚ) 0 1 w
    let b := Groups.runScale eps K (clocks L) s w
    0 < s ∧ reader.1 = s • pair w ∧ 0 < b ∧ y.1 = b • pair w ∧
    Ready L.base w ∧ w (slot L.base 0) = v (slot L.base 0) ∧
    w (slot L.base 15) = a 0 (slot L.base 0) - a 1 (slot L.base 0) ∧
    w (slot L.base 16) = a 0 (slot L.base 1) - a 1 (slot L.base 1) ∧
    (∀ h, (∀ j : Fin t, reader.2 h j.castSucc = past h j) ∧
      reader.2 h (Fin.last t) = bornKV (block.heads h) x) ∧
    (∀ i h, (∀ j : Fin t, cacheAt net y.2 i h j.castSucc = cacheAt net clockPast i h j) ∧
      cacheAt net y.2 i h (Fin.last t) =
        bornKV (layerHead net i h) (passInput net clockPast reader.1 i)) := by
  intro block x a w reader net y s b
  have hs : 0 < s := nextScale_pos he hK _ _ _ (by norm_num) w
  have out : reader.1 = s • pair w := InitProtocol.finish_initialized L.base eps K c he hK v ready a
  refine ⟨hs,out,Groups.runScale_pos eps K he hK _ hs w,?_,
    InitProtocol.ready_add_observations L.base v ready a,
    kept L v a _ (show (0:ℕ) ≠ 15 by decide) (show (0:ℕ) ≠ 16 by decide),?_,?_,fun h =>
      ⟨AttentionBlock.step_old block past x h,AttentionBlock.step_current block past x h⟩,
    fun i h => ⟨pass_old net clockPast reader.1 i h,pass_current net clockPast reader.1 i h⟩⟩
  · unfold y
    rw [out,pass_pair hp (by decide : 0 < 2) eps K he ch hK (clocks L) clockPast hs w]
    exact congrArg (fun z => b • pair z) (clocks_after_read L v a clear)
  · rw [show w = v + EosRead.observations L.base.reader a from rfl,Pi.add_apply,ha,zero_add]
    simp [EosRead.observations,BosRead.unit,slot,Fin.ext_iff,EosRead.slot,Fin.coe_ofNat_eq_mod]
  · rw [show w = v + EosRead.observations L.base.reader a from rfl,Pi.add_apply,hb,zero_add]
    simp [EosRead.observations,BosRead.unit,slot,Fin.ext_iff,EosRead.slot,Fin.coe_ofNat_eq_mod]

end
end Coconut.F4UniformMomentRun.Capture

namespace Coconut.F4UniformMomentRun
open FiniteCircuit F4FixedFeedbackSchedule F4FixedFeedbackSchedule.CallerBank
open ScaleBounds (Bounded)
noncomputable section
set_option maxHeartbeats 1000000
namespace Bus
variable {p : ℕ} (F : Layout p) (T : Term.Layout p) (Q : Fin p)

open DecodePrecisionSchedule (queryBits)
variable {P n σ r : ℕ} {F T Q} {v u z w : Vec p} {d bs : List Bool}
  {neg : Bool} {A B a : ℝ}

def index (j : Fin p) := Fin.castAdd 2 (Fin.castAdd 2 j)

theorem no_early_stop (W : Wiring F T Q)
    (e : Entry F T Q n (budget P σ n) (queryBits P n) r d bs neg A B a v)
    (start : v (F (.pc 13)) = 0)
    (path : Slice F T Q P σ n r d bs neg A B a v u z w)
    (hy : z (F .y) ∈ Set.Icc 0 1)
    (j : ℕ) (hj : j < duration P σ n d bs) :
    run F T Q (pack v) j (index (F (.pc 13))) = 0 := by
  let D := d.length+1
  let R := ticks n (budget P σ n) (queryBits P n)
  have notDone (k) (hk : k ≤ D) :
      run F T Q (pack v) k (index (F (.pc 13))) = 0 := by
    rw [load_prefix F T Q e.loader e.armPC k hk,index,packed]
    exact (Load.holds_many F v e.loader.unit k _ (by simp [Load.Keep,bank_at,F.injective.eq_iff])).trans start
  by_cases h1 : j < D
  · exact notDone _ h1.le
  by_cases h2 : j < D + R
  · have h : j-D < R := by omega
    obtain ⟨_,_,_,keep⟩ := before_return F 14 u path.armed (j-D) h
    have t := run_add F T Q (pack v) D (j-D)
    rw [Nat.add_sub_of_le (le_of_not_gt h1)] at t
    have early := notDone D le_rfl
    rw [show run F T Q (pack v) D = _ from path.load,index,packed] at early
    rw [t,show run F T Q (pack v) D = _ from path.load,ratio_prefix F T Q path.armed (j-D) h.le,index,packed]
    exact (keep _ (by simp [F.injective.eq_iff]) (by simp [bank_at,F.injective.eq_iff])).trans early
  let k := j-(D+R)
  have hk : k ≤ bs.length := by
    change j < D + R + (bs.length+1) at hj
    unfold k; omega
  have range : sample P σ n A B ∈ Set.Icc 0 1 := by rw [← path.reads.next.source,W.source]; exact hy
  have t := run_add F T Q (pack v) (D+R) k
  have hjk : D+R+k = j := Nat.add_sub_of_le (le_of_not_gt h2)
  rw [hjk] at t
  rw [t,show run F T Q (pack v) (D+R) = _ from path.div,
    term_prefix W path.reads.next range path.reads.off path.reads.box k hk,index,packed,← W.stop]
  exact (Term.live T _ _ _ _ _ _ range (by norm_num) path.reads.next k hk).1.done

end Bus

end
end Coconut.F4UniformMomentRun

namespace Coconut.F4UniformMomentRun.Deployed
noncomputable section
open C7R9Network (Live stored HighRow)
open C7R9Tap (base)
open C7R9ReadyLayout (control)
open C7SameNetworkBoot
open C7DeployedLayout (History Fits move push)
open G2DeployedParameters (rows LowIdle)
open Bus.Wide
open ScaleBounds (Bounded)
set_option maxHeartbeats 1100000
set_option maxRecDepth 6200

variable {p d r s n : ℕ} {L : NoPELayout.Layout p} (fit : Fits d L)
  (M : C7R9Network.Program d r s) (eps K : ℚ) (hp : 0 < eps) (fs : List (List Bool))
  (seed : Phys p) (raw : Fin n → Bool)

local notation "go" => C7DeployedLayout.run L (rows fit M) eps K hp fs seed raw

/-- Only the G+5 decoder occurs in this condition. Earlier L₂ captures
are permitted, so one need not pretend the entire history was idle. -/
def At (j : ℕ) (x : Vec (base d)) : Prop :=
  ∃ a : ℝ, 0 < a ∧ (go j).hidden = a • pair (push (move fit) (stored d x 0))

local notation "atRow" => At fit M eps K hp fs seed raw

theorem ordinary (hK : 0 < K) (high : HighRow M) (j : ℕ) (x : Vec (base d))
    (here : atRow j x) (live : Live d x) (clk : LowIdle d x) :
    atRow (j+1) (Groups.run M.next x) := by
  have q := C7DeployedLayout.quiet_stored d x 0 live.ready live.idle
  obtain ⟨ready,zero⟩ := C7DeployedLayout.idle fit (stored d x 0) q.1 q.2
  have act := C7DeployedLayout.physical_step L (rows fit M) eps K hp fs seed raw hK j
    (push (move fit) (stored d x 0)) here ready zero
  have slot : Groups.run (C7R9Network.rows M) (stored d x 0) = stored d (Groups.run M.next x) 0 :=
    C7R9Join.active _ _ _ _ _ _ _ _ live.pc (by simpa using live.box) (high x live.clear)
  erw [G2DeployedParameters.rows_idle fit M _
    ((G2DeployedParameters.low_stored_iff d x 0).mpr clk),slot] at act
  exact act

def tailIndex (d : ℕ) (j : Fin d) : Fin (base d) := Fin.natAdd (readerWidth d) j

theorem as_idle {x : Vec (base d)} (h : Live d x) :
    Idle (C7SameNetworkBoot.layout d).base (control d) (tailIndex d) x :=
  ⟨h.ready,h.idle,h.pc,h.box,h.clear⟩

theorem as_live {x : Vec (base d)}
    (h : Idle (C7SameNetworkBoot.layout d).base (control d) (tailIndex d) x) : Live d x :=
  ⟨h.ready,h.idle,h.enabled,h.box,h.clear⟩

variable {a g : ℕ}

/-- A one-pass local instruction law. In particular the clock or the
network's prefix is not part of the law. The active region may stop
immediately on the last row. -/
def Executes (M : C7R9Network.Program d r s) (space : Fin a ↪ Fin (base d))
    (gs : List (Groups.Group a g)) (select : Fin (base d)) (stop : Fin a) : Prop :=
  ∀ x, Live d x → LowIdle d x → x select = 1 → x (space stop) = 0 →
    Groups.run M.next x = Groups.run (place space gs) x

theorem local_steps (hK : 0 < K) (high : HighRow M)
    (space : Fin a ↪ Fin (base d)) (sep : Apart space (control d) (tailIndex d))
    (gs : List (Groups.Group a g)) (select : Fin (base d)) (stop : Fin a)
    (external : ∀ k, space k ≠ select)
    (inst : Executes M space gs select stop)
    (j : ℕ) (x : Vec (base d)) (here : atRow j x) (live : Live d x)
    (clk : LowIdle d x) (on : x select = 1)
    (k : ℕ) (valid : ∀ i < k, let y := (Groups.run gs)^[i] (project space x)
      Bounded 1 y ∧ y stop = 0) :
    atRow (j+k) ((Groups.run (place space gs))^[k] x) := by
  induction k with
  | zero => exact here
  | succ k ih =>
    let y := (Groups.run (place space gs))^[k] x
    have h := valid k (Nat.lt_succ_self _)
    have l : Live d y := as_live (idle_of_project space gs x sep (as_idle live) k h.1)
    have c : LowIdle d y := by
      intro i lo hi
      let z := Initialization.slot (C7SameNetworkBoot.layout d).base i
      have front : z.val < 17 := i.isLt
      exact (unchanged space gs x k z (sep.front _ front)).trans (clk i lo hi)
    have act : y select = 1 := (unchanged space gs x k select external).trans on
    have wait : y (space stop) = 0 := (congrFun (project_at space gs x k) stop).trans h.2
    have prev := ih (fun i hi => valid i (by omega))
    have step := ordinary fit M eps K hp fs seed raw hK high (j+k) y prev l c
    rw [inst y l c act wait] at step
    rw [Function.iterate_succ_apply']
    exact step

end
end Coconut.F4UniformMomentRun.Deployed

namespace Coconut.F4UniformMomentRun.Deployed
noncomputable section
open C7R9Network (Live stored HighRow)
open C7R9Tap (base)
open C7R9ReadyLayout (control)
open C7SameNetworkBoot
open C7DeployedLayout (History Fits move push)
open G2DeployedParameters (rows LowIdle)
open Bus.Wide
open ScaleBounds (Bounded)
set_option maxHeartbeats 1100000
set_option maxRecDepth 6200

variable {p d r s n : ℕ} {L : NoPELayout.Layout p} (fit : Fits d L)
  (M : C7R9Network.Program d r s) (eps K : ℚ) (hp : 0 < eps) (fs : List (List Bool))
  (seed : Phys p) (raw : Fin n → Bool)

local notation "go" => C7DeployedLayout.run L (rows fit M) eps K hp fs seed raw

local notation "atRow" => At fit M eps K hp fs seed raw


variable {a : ℕ}

theorem actual_slots (j : ℕ) (x : Vec (base d)) (h : atRow j x) :
    ∃ b : ℝ, 0 < b ∧ ∀ i, (go j).hidden (.inl (C7DeployedLayout.callerAt fit i)) = b * x i := by
  obtain ⟨b,pos,entry⟩ := h
  refine ⟨b,pos,fun i => ?_⟩
  simp only [entry,Pi.smul_apply,smul_eq_mul,pair_inl,C7DeployedLayout.callerAt,
    C7DeployedLayout.push_image]
  exact congrArg (b * ·) (C7R9Network.lower x 0 i)

open F3CoefficientRun (Delivered Request)
open F3CoefficientRun.Install (Bank)

/-- Run the five upstream installation groups in the G+5 deployment.
The source input is the unpadded word and its sign, not Ω4 or Ω8.
The emitted word is tied to the same terminal digital transition. -/
theorem install (hK : 0 < K) (high : HighRow M)
    (l : Bank a) (space : Fin a ↪ Fin (base d))
    (sep : Apart space (control d) (tailIndex d)) (select : Fin (base d))
    (external : ∀ k, space k ≠ select)
    (inst : Executes M space (F3CoefficientRun.Install.groups l) select (l 13))
    (j : ℕ) (x : Vec (base d)) (here : atRow j x) (live : Live d x)
    (clk : LowIdle d x) (on : x select = 1)
    {α : Type} {fetch : α → Request α} {u v : α} {w marks src : List Bool}
    {time pad : ℕ} {neg : Bool} (trace : Delivered fetch u v marks time pad neg src w)
    (inlet : F3CoefficientRun.Install.Entry l (project space x) marks src neg) :
    let k := F3CoefficientRun.Install.ticks marks.length src.length
    let gs := F3CoefficientRun.Install.groups l
    let y := (Groups.run (place space gs))^[k] x
    k < pad ∧ atRow (j+k) y ∧ F3CoefficientRun.Install.Output l (project space y) w neg ∧
    (∃ b : ℝ, 0 < b ∧
      (go (j+k)).hidden (.inl (C7DeployedLayout.callerAt fit (space (l 4)))) =
        b * F4EncodedPopGate.encode w ∧
      (go (j+k)).hidden (.inl (C7DeployedLayout.callerAt fit (space (l 12)))) =
        b * (if neg then 1 else 0)) ∧
    (∀ i, (∀ h, space h ≠ i) → y i = x i) ∧
    History L (rows fit M) eps K hp fs seed raw := by
  intro k gs y
  obtain ⟨hlt,eq⟩ := F3CoefficientRun.Install.word_unique trace.2
  obtain ⟨done,wait⟩ := F3CoefficientRun.Install.install inlet.input
  have box : Bounded 1 (project space x) := fun i => live.box (space i)
  have step : atRow (j+k) y := by
    apply local_steps fit M eps K hp fs seed raw hK high space sep gs select (l 13) external inst
      j x here live clk on k
    intro i hi
    refine ⟨F3CoefficientRun.Install.bounded (le_refl _) box inlet i hi.le,?_⟩
    cases i with
    | zero => exact inlet.flag
    | succ m => exact wait m hi
  have out : F3CoefficientRun.Install.Output l (project space y) w neg := by
    unfold y
    rw [project_at,eq]
    exact done
  obtain ⟨b,hb,ports⟩ := actual_slots fit M eps K hp fs seed raw _ _ step
  have sign := out.1.sign
  rw [out.2.1 _ ⟨11,by decide,by decide,rfl⟩,add_zero] at sign
  refine ⟨hlt,step,out,⟨b,hb,?_,?_⟩,fun i hi => unchanged space gs x k i hi,
    C7DeployedLayout.history _ _ _ _ _ _ _ _⟩
  · exact (ports _).trans (congrArg (b * ·) out.1.dst)
  · exact (ports _).trans (congrArg (b * ·) sign)

end
end Coconut.F4UniformMomentRun.Deployed

namespace Coconut.F4UniformMomentRun.Deployed
noncomputable section
open C7R9Network (Live stored HighRow)
open C7R9Tap (base)
open C7R9ReadyLayout (control)
open C7SameNetworkBoot
open C7DeployedLayout (History Fits move push)
open G2DeployedParameters (rows LowIdle)
open Bus.Wide
open ScaleBounds (Bounded)
set_option maxHeartbeats 1100000
set_option maxRecDepth 6200

variable {p d r s n : ℕ} {L : NoPELayout.Layout p} (fit : Fits d L)
  (M : C7R9Network.Program d r s) (eps K : ℚ) (hp : 0 < eps) (fs : List (List Bool))
  (seed : Phys p) (raw : Fin n → Bool)

local notation "go" => C7DeployedLayout.run L (rows fit M) eps K hp fs seed raw

local notation "atRow" => At fit M eps K hp fs seed raw



open DecodePrecisionSchedule (queryBits)
open GeneratedLoaderMomentRecords (records)
open F1ReturnToNextRequest (magnitudeBits coefficientInteger)
open ComputedMomentAccumulator (computedCoeff)
open F4ReciprocalBitStream (valueLE)

variable {a : ℕ} {F : F4FixedFeedbackSchedule.CallerBank.Layout a} {T : Term.Layout a} {Q : Fin a}
  {v u z w : Vec a} {σ R : ℕ} {digits bs : List Bool} {neg : Bool} {A B acc : ℝ}

theorem segment (hK : 0 < K) (high : HighRow M) (W : Bus.Wiring F T Q)
    (space : Fin (a+2+2) ↪ Fin (base d)) (sep : Apart space (control d) (tailIndex d))
    (select : Fin (base d)) (external : ∀ k, space k ≠ select)
    (inst : Executes M space (Bus.program F T Q) select (Bus.index (F (.pc 13))))
    (j : ℕ) (x : Vec (base d)) (here : atRow j x) (live : Live d x)
    (clk : LowIdle d x) (on : x select = 1)
    (proj : project space x = Bus.pack v)
    (e : Bus.Entry F T Q n (Bus.budget p σ n) (queryBits p n) R digits bs neg A B acc v)
    (start : v (F (.pc 13)) = 0)
    (path : Bus.Slice F T Q p σ n R digits bs neg A B acc v u z w)
    (hy : z (F .y) ∈ Set.Icc 0 1) :
    let k := Bus.duration p σ n digits bs
    let Y := fun i : ℕ => (Groups.run (place space (Bus.program F T Q)))^[i] x
    (∀ i ≤ k, atRow (j+i) (Y i) ∧ project space (Y i) = Bus.run F T Q (Bus.pack v) i) ∧
    project space (Y k) = Bus.pack w ∧
    (∀ i, (∀ h, space h ≠ i) → Y k i = x i) ∧
    History L (rows fit M) eps K hp fs seed raw := by
  intro k Y
  have proj' (i) : project space (Y i) = Bus.run F T Q (Bus.pack v) i := by
    unfold Y Bus.run
    rw [project_at,proj]
  refine ⟨fun i hi => ⟨?_,proj' i⟩,(proj' k).trans path.full,
    fun i hi => unchanged _ _ _ k i hi,C7DeployedLayout.history _ _ _ _ _ _ _ _⟩
  apply local_steps fit M eps K hp fs seed raw hK high space sep (Bus.program F T Q)
    select _ external inst j x here live clk on i
  intro l hl
  have ht : l < k := lt_of_lt_of_le hl hi
  obtain ⟨y,eq,bound,_⟩ := Bus.prefix_box W e path hy l ht
  rw [proj]
  refine ⟨?_,Bus.no_early_stop W e start path hy _ ht⟩
  change Bounded 1 (Bus.run F T Q (Bus.pack v) l)
  rw [eq]
  exact Bus.extend_box (Bus.extend_box bound)


end
end Coconut.F4UniformMomentRun.Deployed

namespace Coconut.F4UniformMomentRun.Deployed
noncomputable section
open C7R9Network (Live stored HighRow)
open C7R9Tap (base)
open C7R9ReadyLayout (control)
open C7SameNetworkBoot
open C7DeployedLayout (History Fits move push)
open G2DeployedParameters (rows LowIdle)
open Bus.Wide
open ScaleBounds (Bounded)
set_option maxHeartbeats 1100000
set_option maxRecDepth 6200

variable {p d r s n : ℕ} {L : NoPELayout.Layout p} (fit : Fits d L)
  (M : C7R9Network.Program d r s) (eps K : ℚ) (hp : 0 < eps) (fs : List (List Bool))
  (seed : Phys p) {m : ℕ} (raw : Fin (m+1) → Bool)

local notation "go" => C7DeployedLayout.run L (rows fit M) eps K hp fs seed raw

local notation "atRow" => At fit M eps K hp fs seed raw



open DecodePrecisionSchedule (queryBits)
open GeneratedLoaderMomentRecords (records)
open F1ReturnToNextRequest (magnitudeBits coefficientInteger)
open ComputedMomentAccumulator (computedCoeff)
open F4ReciprocalBitStream (valueLE)

variable {a : ℕ} {F : F4FixedFeedbackSchedule.CallerBank.Layout a} {T : Term.Layout a} {Q : Fin a}
  {v u z w : Vec a} {σ R : ℕ} {digits bs : List Bool} {neg : Bool} {A B acc : ℝ}


/-- One arbitrary round on the actual deployed network, starting at the
returned caller row. No trajectory, intermediate box, or reference
network cache is an argument. The conclusion stops at the done PC. -/
theorem deployed_round (hK : BosBounds.GainBudget eps K) (high : HighRow M)
    (W : Bus.Wiring F T Q)
    (space : Fin (a+2+2) ↪ Fin (base d)) (sep : Apart space (control d) (tailIndex d))
    (select : Fin (base d)) (external : ∀ k, space k ≠ select)
    (inst : Executes M space (Bus.program F T Q) select (Bus.index (F (.pc 13))))
    (j : ℕ) (x : Vec (base d)) (here : atRow j x) (live : Live d x)
    (clk : LowIdle d x) (on : x select = 1)
    (proj : project space x = Bus.pack v) (start : v (F (.pc 13)) = 0)
    {i : ℕ} {q : ℝ} (hr : R < m+1)
    (read : Bus.Read p σ R i eps K raw q A B)
    (e : Bus.Entry F T Q (m+1) (Bus.budget p σ (m+1)) (queryBits p (m+1)) R digits bs neg A B acc v)
    (old : Bus.PartialSum p eps K raw R acc)
    (sg : neg = decide (coefficientInteger (records p eps K m) R < 0))
    (tape : bs = magnitudeBits (F3CoefficientRun.slots p (m+1)) (coefficientInteger (records p eps K m) R).natAbs) :
    let k := Bus.duration p σ (m+1) digits bs
    let Y := fun t : ℕ => (Groups.run (place space (Bus.program F T Q)))^[t] x
    let port := fun l => C7DeployedLayout.callerAt fit (space (Bus.index l))
    let S := (go (j+k)).hidden
    ∃ u z w, Bus.Slice F T Q p σ (m+1) R digits bs neg A B acc v u z w ∧
      (∀ t ≤ k, atRow (j+t) (Y t) ∧ project space (Y t) = Bus.run F T Q (Bus.pack v) t) ∧
      History L (rows fit M) eps K hp fs seed raw ∧
      (∀ l, (∀ h, space h ≠ l) → Y k l = x l) ∧
      Bus.ReadingError p eps K raw R (z (F .y)) ∧
      w (T .acc) = acc + (computedCoeff (records p eps K m) R : ℝ) * z (F .y) /
        (2:ℝ)^DecodePrecisionSchedule.accumulatorBits p (m+1) ∧
      Bounded 1 w ∧
      ∃ b : ℝ, 0 < b ∧ S (.inl (port (F .carrier))) = b ∧
        (∀ l, S (.inl (port l)) / b = w l) ∧
        S (.inl (port Q)) / b = Bus.tally (R+1) ∧
        Bus.PartialSum p eps K raw (R+1) (S (.inl (port (T .acc))) / b) ∧
        |S (.inl (port (T .acc))) / b| ≤ 1/4 ∧
        (R+1 = m+1 →
          |(2:ℝ)^DecodePrecisionSchedule.accumulatorBits p (m+1) * (S (.inl (port (T .acc))) / b) -
            BaseFourCodeInit.bitCode raw| < BaseFourCodeInit.codeTolerance (m+1)) := by
  intro k Y port S
  obtain ⟨len,val⟩ := Bus.from_padded L.base.reader.base hp hK hr tape
  obtain ⟨u,z,w,path,range,_,err,written,partialSum,small,box,last⟩ :=
    Bus.round_step W L.base.reader.base hp hK hr read e old sg len val
  obtain ⟨prefixes,final,keep,history⟩ :=
    segment fit M eps K hp fs seed raw hK.1 high W space sep select external inst j x here live clk on
      proj e start path range
  obtain ⟨b,pos,readback⟩ := actual_slots fit M eps K hp fs seed raw _ _ (prefixes k le_rfl).1
  have phys (l : Fin a) : S (.inl (port l)) = b * w l := by
    have scalar := congrFun final (Bus.index l)
    rw [Bus.index,Bus.packed] at scalar
    exact (readback _).trans (congrArg (b * ·) scalar)
  have slot (l) : S (.inl (port l)) / b = w l := by rw [phys,mul_div_cancel_left₀ _ pos.ne']
  refine ⟨u,z,w,path,prefixes,history,keep,err,written,box,b,pos,?_,slot,
    (slot _).trans path.out.round,?_,?_,?_⟩
  · rw [phys,← W.unit,path.out.done.carrier,mul_one]
  · rw [slot]; exact partialSum
  · rw [slot]; exact small
  · rw [slot]; exact last

end
end Coconut.F4UniformMomentRun.Deployed

namespace Coconut.F4UniformMomentRun.Deployed
noncomputable section
open C7R9Network (Live stored HighRow)
open C7R9Tap (base)
open C7R9ReadyLayout (control)
open C7SameNetworkBoot
open C7DeployedLayout (History Fits move push)
open G2DeployedParameters (rows LowIdle)
open Bus.Wide
open ScaleBounds (Bounded)
set_option maxHeartbeats 1100000
set_option maxRecDepth 6200

variable {p d r s n : ℕ} {L : NoPELayout.Layout p} (fit : Fits d L)
  (M : C7R9Network.Program d r s) (eps K : ℚ) (hp : 0 < eps) (fs : List (List Bool))
  (seed : Phys p) (raw : Fin n → Bool)

local notation "go" => C7DeployedLayout.run L (rows fit M) eps K hp fs seed raw

local notation "atRow" => At fit M eps K hp fs seed raw


open CausalNetwork
open C7R3ReaderPrefix (net compute EqualHeads)
open private C7R3ReaderPrefix.tail_pass from Coconut.C7FixedTrialToRecords

/-- A real L₂ step of this very deployment. Both histories are taken from
the actual state. Unlike idle_tail, the control lane may be positive. -/
theorem nonidle {g t : ℕ} (L : NoPELayout.Layout p) (c : ℚ) (hK : 0 < K)
    (gs : List (Groups.Group p g)) (cs : Caches (net L eps K c hp gs) t) (hh : EqualHeads cs)
    (v : Vec p) (hr : Initialization.Ready L.base v) {a : ℝ} (ha : 0 < a) :
    let u := BosProtocol.gainScale eps K a v
    let I := u • pair v
    let block := ReaderPadding.initial (r:=g) L.base eps K c hp
    let read : Fin 2 → Vec p := fun h => attention (block.heads h) (cs.2.1 h) I
    let w := v + u⁻¹ • EosRead.observations L.base.reader read
    0 < u ∧ (AttentionBlock.step (BosRead.parameters (r:=g) L.base.reader.base eps K hp)
      cs.1 (a • pair v)).1 = I ∧
    ∃ b : ℝ, 0 < b ∧ (pass (net L eps K c hp gs) cs (a • pair v)).1 =
      b • pair (Groups.run gs w) := by
  intro u I block read w
  have hraw : BosRead.raw L.base.reader.base (a • pair v) = 0 := by
    rw [← pair_smul]
    exact ReadoutFeedback.ready_raw L.base _ (Initialization.ready_smul L.base _ _ hr)
  have pos : 0 < u := BosProtocol.gainScale_pos hp hK ha v
  have first : (AttentionBlock.step (BosRead.parameters (r:=g) L.base.reader.base eps K hp)
      cs.1 (a • pair v)).1 = I := BosProtocol.inactive_paired _ eps K hp hK _ ha _ hh.1.symm hraw
  let z := u • v + EosRead.observations L.base.reader read
  let α := nextScale eps K (Initialization.matrix L.base c) (0 : Matrix (Fin 0) (Fin p) ℚ) 0 1 z
  have hα : 0 < α := nextScale_pos hp hK _ _ _ (by norm_num) _
  have input : I = pair (u • v) := (pair_smul _ _).symm
  have second : (AttentionBlock.step block cs.2.1 I).1 = (α*u) • pair w := by
    have hs : (AttentionBlock.step block cs.2.1 I).1 = α • pair z := by
      change AttentionBlock.finish block I read = _
      rw [ReaderPadding.initial_finish_zero,input]
      exact InitProtocol.finish_initialized L.base eps K c hp hK _ (Initialization.ready_smul _ _ _ hr) read
    have hz : z = u • w := by simp only [w,z,smul_add,smul_inv_smul₀ pos.ne']
    rw [hs,hz,pair_smul,smul_smul]
  refine ⟨pos,first,_,Groups.runScale_pos eps K hp hK gs (mul_pos hα pos) w,?_⟩
  change (pass (gs.map (compute L eps K hp)) cs.2.2
    (AttentionBlock.step block cs.2.1
      (AttentionBlock.step (BosRead.parameters (r:=g) L.base.reader.base eps K hp)
        cs.1 (a • pair v)).1).1).1 = _
  rw [first,second,C7R3ReaderPrefix.tail_pass,Groups.runBlocks_pair
    (by have := L.base.room; omega) eps K hp hK gs (mul_pos hα pos) w]

theorem capture (hK : 0 < K) (j : ℕ) (v : Vec p)
    (hr : Initialization.Ready L.base v) (clear : Capture.Clear L v)
    {a : ℝ} (ha : 0 < a) (at_j : (go j).hidden = a • pair v)
    (ha0 : v (Initialization.slot L.base 15) = 0) (hb0 : v (Initialization.slot L.base 16) = 0) :
    let gs := rows fit M
    let u := BosProtocol.gainScale eps K a v
    let I := u • pair v
    let block := ReaderPadding.initial (r:=2+G2DeployedParameters.hidden d r s) L.base eps K (constant fs) hp
    let read : Fin 2 → Vec p := fun h => attention (block.heads h) ((go j).caches.2.1 h) I
    let w := v + u⁻¹ • EosRead.observations L.base.reader read
    let i := Initialization.slot L.base
    0 < u ∧ (AttentionBlock.step (BosRead.parameters (r:=2+G2DeployedParameters.hidden d r s)
        L.base.reader.base eps K hp) (go j).caches.1 (go j).hidden).1 = I ∧
    w (i 15) = u⁻¹ * (read 0 (i 0) - read 1 (i 0)) ∧
    w (i 16) = u⁻¹ * (read 0 (i 1) - read 1 (i 1)) ∧
    (∀ l : Fin p, l.val ≠ 15 → l.val ≠ 16 → w l = v l) ∧
    G2DeployedParameters.Dormant L w ∧
    (∃ b : ℝ, 0 < b ∧ (go (j+1)).hidden = b • pair (Groups.run gs w)) ∧
    History L gs eps K hp fs seed raw := by
  intro gs u I block read w i
  have eq := C7R3ReaderPrefix.real_heads L eps K (constant fs) hp gs seed (C7DeployedLayout.word L raw) j
  obtain ⟨pos,first,b,hb,last⟩ := nonidle eps K hp L (constant fs) hK gs (go j).caches eq v hr ha
  have same (l : Fin p) (hx : l.val ≠ 15) (hy : l.val ≠ 16) : w l = v l := by
    simp only [w,Pi.add_apply,Pi.smul_apply,smul_eq_mul,InitProtocol.observations_outside L.base _ l hx hy,
      mul_zero,add_zero]
  refine ⟨pos,by rw [at_j]; exact first,?_,?_,same,?_,⟨b,hb,?_⟩,C7DeployedLayout.history _ _ _ _ _ _ _ _⟩
  · unfold w i
    rw [Pi.add_apply,ha0,zero_add]
    simp [EosRead.observations,BosRead.unit,Initialization.slot,Fin.ext_iff,EosRead.slot,Fin.coe_ofNat_eq_mod]
  · unfold w i
    rw [Pi.add_apply,hb0,zero_add]
    simp [EosRead.observations,BosRead.unit,Initialization.slot,Fin.ext_iff,EosRead.slot,Fin.coe_ofNat_eq_mod]
  · intro l lo hi
    exact (same _ (show l.val ≠ 15 by omega) (show l.val ≠ 16 by omega)).trans (clear _ lo hi)
  · refine (C7DeployedLayout.feedback L gs eps K hp fs seed raw j).trans ?_
    rw [at_j]
    exact last

end
end Coconut.F4UniformMomentRun.Deployed

namespace Coconut.F4UniformMomentRun.Deployed
open C7DeployedLayout (Fits History)
open C7R9Tap (base data)
open C7R7BinaryPublish (rawWidth nativeBody radius)
open C7R6ThresholdProgram (Q K program)
open C7R7ThresholdNative (entry inputPort outputPort)
open C7R6Recirculate (ports)
open C7R7Loader (publicationCoefficient)
open G2DeployedParameters (groups gain rows config Frozen Costs Execution)
open ConstantParserPrefixCost (parserTicks)
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 1800000
set_option quotPrecheck false

open C7R6StackTable (Program)
variable {q k : ℕ} (prog : Program q 2 k) (st : Fin q) (pin pout : Fin k)
local notation "body" => nativeBody prog st pin pout
local notation "work" => C7R8Retire.rows body radius

/-- Freeze the complete caller before prefill. The deployed state is taken
from Execution itself, never from its reference cache. The first next row
is included to make the connection to the actual setup code explicit. -/
def Source : Prop := ∀ (m s : ℕ) (next : List (Groups.Group (base (rawWidth q k m+4)) s))
    {p : ℕ} (L : NoPELayout.Layout p) (fit : Fits (rawWidth q k m+4) L)
    (eps : ℚ) (hp : 0 < eps) (costs : Costs),
    let d := rawWidth q k m+4
    let M := C7R9Handoff.program (ports body) work m next
    let P := config costs p (groups M) eps
    let G : ℚ := gain eps
    Frozen fit M eps hp costs ∧ C7R9Network.HighRow M ∧
    ∀ (seed : Phys p) (n : ℕ) (raw : Fin n → Bool),
      ∃ t b c v z,
        let values := data n P.payloads rfl b v (c::z)
        let x := C7R9ReadyLayout.packet d values
        Execution (ports body) work m next fit eps G hp P.payloads 0 seed raw rfl
          publicationCoefficient t b c v z ∧
        History L (rows fit M) eps G hp P.payloads seed raw ∧
        At fit M eps G hp P.payloads seed raw (t+2) x ∧
        At fit M eps G hp P.payloads seed raw (t+3) (Groups.run next x) ∧
        G2DeployedParameters.LowIdle d x ∧
        F4ReciprocalBitStream.valueLE (c::z).reverse = n ∧
        (n ≤ 1 → t = parserTicks P.payloads)

theorem source_of (checked : G2DeployedParameters.CallerDispatch prog st pin pout) :
    Source prog st pin pout := by
  intro m s next p L fit eps hp costs d M P G
  have h := checked m s next L fit eps hp costs
  refine ⟨h.1,C7R9Handoff.high (ports body) work m next,?_⟩
  intro seed n raw
  obtain ⟨t,b,c,v,z,ex,_,short,_⟩ := h.2 0 seed n raw
  exact ⟨t,b,c,v,z,ex,ex.history,ex.released.2,ex.first.2,G2DeployedParameters.low_packet _ _,
    ex.length,short⟩

theorem from_raw : Source program entry inputPort outputPort :=
  source_of program entry inputPort outputPort G2DeployedParameters.from_empty_kv_with

end
end Coconut.F4UniformMomentRun.Deployed

namespace Coconut.F4UniformMomentRun.Router
open FiniteCircuit F4FixedFeedbackSchedule NativeLayerPlan SelectGroup GroupBudget ScaleBounds
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1100000

variable {p r s : ℕ} (c f : Fin p)

/-- Only the inputs of actual groups have to see the selector. The
last group may set a different phase for the next physical pass. -/
def Seen (b : ℝ) (gs : List (Groups.Group p r)) (x : Vec p) : Prop :=
  ∀ i < gs.length, let y := Groups.run (gs.take i) x
    y c = 1 ∧ y f = b

private theorem seen_padded (b : ℝ) (gs : List (Groups.Group p r)) (x : Vec p)
    (hc : x c = 1) (hf : x f = b) (hs : Seen c f b gs x) (m : ℕ) :
    Seen c f b (List.replicate m (idle p r) ++ gs) x := by
  induction m with
  | zero => exact hs
  | succ m ih =>
    intro j hj
    rw [List.replicate_succ,List.cons_append,List.length_cons] at hj
    cases j with
    | zero => exact ⟨hc,hf⟩
    | succ j =>
      rw [List.replicate_succ,List.cons_append,List.take_succ_cons,Groups.run,idle_eval]
      exact ih j (Nat.lt_of_succ_lt_succ hj)

private theorem trace (b : ℝ) (gs : List (Groups.Group p r)) (x : Vec p)
    (hc : x c = 1) (hf : x f = b) (box : Bounded 1 x) (hs : Seen c f b gs x)
    (n : ℕ) (R : ℚ) (hr : radius (padded n gs) ≤ R) :
    Along (port c f R b) (padded n gs) x := by
  apply trace_of_box _ _ (fun i => abs_le.mp (box i)) _ _ _ _ hr
  intro i hi
  exact seen_padded c f b gs x hc hf hs (n - gs.length) i hi

variable (a : List (Groups.Group p r)) (b : List (Groups.Group p s))

def combine : List (Groups.Group p (neurons p r s)) :=
  let aa := padded (max a.length b.length) a
  let bb := padded (max a.length b.length) b
  (aa.zip bb).map (Choice.gate c f (Choice.cost aa bb))

theorem depth : (combine c f a b).length = max a.length b.length := by
  simp only [combine,List.length_map,List.length_zip,padded_length _ _ (le_max_left _ _),
    padded_length _ _ (le_max_right _ _),min_self]

theorem before (x : Vec p) (hc : x c = 1) (hf : x f = 0)
    (box : Bounded 1 x) (seen : Seen c f 0 a x) :
    Groups.run (combine c f a b) x = Groups.run a x := by
  let d := max a.length b.length
  let aa := padded d a
  let bb := padded d b
  have eq := (padded_length d a (le_max_left _ _)).trans (padded_length d b (le_max_right _ _)).symm
  have e : (aa.zip bb).map Prod.fst = aa := List.map_fst_zip eq.le
  have tr := trace c f 0 a x hc hf box seen d (Choice.cost aa bb) (le_max_left _ _)
  exact (Choice.project _ _ _ Prod.fst 0 (fun z w h =>
    select_off_box z.1 z.2 _ _ _ (Choice.cost_nonneg aa bb) w h.2.2 h.1 h.2.1)
    (aa.zip bb) x (by rw [e]; exact tr)).trans ((congrArg (fun gs => Groups.run gs x) e).trans
      (padded_run d a x))

theorem after (x : Vec p) (hc : x c = 1) (hf : x f = 1)
    (box : Bounded 1 x) (seen : Seen c f 1 b x) :
    Groups.run (combine c f a b) x = Groups.run b x := by
  let d := max a.length b.length
  let aa := padded d a
  let bb := padded d b
  have eq := (padded_length d a (le_max_left _ _)).trans (padded_length d b (le_max_right _ _)).symm
  have e : (aa.zip bb).map Prod.snd = bb := List.map_snd_zip eq.ge
  have tr := trace c f 1 b x hc hf box seen d (Choice.cost aa bb) (le_max_right _ _)
  exact (Choice.project _ _ _ Prod.snd 1 (fun z w h =>
    select_on_box z.1 z.2 _ _ _ (Choice.cost_nonneg aa bb) w h.2.2 h.1 h.2.1)
    (aa.zip bb) x (by rw [e]; exact tr)).trans ((congrArg (fun gs => Groups.run gs x) e).trans
      (padded_run d b x))

end
end Coconut.F4UniformMomentRun.Router


namespace Coconut.F4UniformMomentRun.Router
open FiniteCircuit F4FixedFeedbackSchedule NativeLayerPlan SelectGroup GroupBudget ScaleBounds
noncomputable section
set_option maxHeartbeats 1000000
variable {p r s t : ℕ}

private theorem earlier (c f : Fin p) (R : ℚ)
    (proj : Groups.Group p r × Groups.Group p s → Groups.Group p t) (bit : ℝ)
    (step : ∀ z v, port c f R bit v → Groups.eval (Choice.gate c f R z) v = Groups.eval (proj z) v)
    (zs : List (Groups.Group p r × Groups.Group p s)) (v : Vec p)
    (tr : Along (port c f R bit) (zs.map proj) v) (i : ℕ) :
    Groups.run ((zs.map (Choice.gate c f R)).take i) v = Groups.run ((zs.map proj).take i) v := by
  induction zs generalizing v i with
  | nil => simp [Groups.run]
  | cons z zs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      obtain ⟨first,rest⟩ := tr
      simp only [List.map_cons,List.take_succ_cons,Groups.run,step z v first]
      exact ih _ rest i

theorem held_bit {bit : ℝ} (c f flag : Fin p) (a : List (Groups.Group p r)) (b : List (Groups.Group p s))
    (x : Vec p) (hc : x c = 1) (hf : x f = bit) (hflag : x flag = 0)
    (box : Bounded 1 x) (seen : Seen c flag 0 a x) (same : Seen c f bit a x) :
    Seen c f bit (combine c flag a b) x := by
  let d := max a.length b.length
  let aa := padded d a
  let bb := padded d b
  have h : aa.length=d := padded_length d a (le_max_left _ _)
  have eq : aa.length = bb.length := h.trans (padded_length d b (le_max_right _ _)).symm
  have e : (aa.zip bb).map Prod.fst = aa := List.map_fst_zip eq.le
  have tr := trace c flag 0 a x hc hflag box seen d (Choice.cost aa bb) (le_max_left _ _)
  intro i hi
  have u := earlier _ _ _ Prod.fst 0 (fun z w h =>
    select_off_box z.1 z.2 _ _ _ (Choice.cost_nonneg aa bb) w h.2.2 h.1 h.2.1)
    (aa.zip bb) x (by rw [e]; exact tr) i
  rw [e] at u
  rw [depth] at hi
  change Groups.run (((aa.zip bb).map (Choice.gate c flag (Choice.cost aa bb))).take i) x c = 1 ∧
    Groups.run (((aa.zip bb).map (Choice.gate c flag (Choice.cost aa bb))).take i) x f = bit
  rw [u]
  exact seen_padded c f bit a x hc hf same (d-a.length) i (show i < aa.length by rw [h]; exact hi)

theorem held_next_bit {bit : ℝ} (c f flag : Fin p) (a : List (Groups.Group p r)) (b : List (Groups.Group p s))
    (x : Vec p) (hc : x c = 1) (hf : x f = bit) (hflag : x flag = 1)
    (box : Bounded 1 x) (seen : Seen c flag 1 b x) (same : Seen c f bit b x) :
    Seen c f bit (combine c flag a b) x := by
  let d := max a.length b.length
  let aa := padded d a
  let bb := padded d b
  have h : bb.length=d := padded_length d b (le_max_right _ _)
  have eq : aa.length = bb.length := (padded_length d a (le_max_left _ _)).trans h.symm
  have e : (aa.zip bb).map Prod.snd = bb := List.map_snd_zip eq.ge
  have tr := trace c flag 1 b x hc hflag box seen d (Choice.cost aa bb) (le_max_right _ _)
  intro i hi
  have u := earlier _ _ _ Prod.snd 1 (fun z w h =>
    select_on_box z.1 z.2 _ _ _ (Choice.cost_nonneg aa bb) w h.2.2 h.1 h.2.1)
    (aa.zip bb) x (by rw [e]; exact tr) i
  rw [e] at u
  rw [depth] at hi
  change Groups.run (((aa.zip bb).map (Choice.gate c flag (Choice.cost aa bb))).take i) x c = 1 ∧
    Groups.run (((aa.zip bb).map (Choice.gate c flag (Choice.cost aa bb))).take i) x f = bit
  rw [u]
  exact seen_padded c f bit b x hc hf same (d-b.length) i (show i < bb.length by rw [h]; exact hi)

theorem held (c f flag : Fin p) (a : List (Groups.Group p r)) (b : List (Groups.Group p s))
    (x : Vec p) (hc : x c = 1) (hf : x f = 1) (hflag : x flag = 0)
    (box : Bounded 1 x) (seen : Seen c flag 0 a x) (same : Seen c f 1 a x) :
    Seen c f 1 (combine c flag a b) x :=
  held_bit c f flag a b x hc hf hflag box seen same

theorem held_next (c f flag : Fin p) (a : List (Groups.Group p r)) (b : List (Groups.Group p s))
    (x : Vec p) (hc : x c = 1) (hf : x f = 1) (hflag : x flag = 1)
    (box : Bounded 1 x) (seen : Seen c flag 1 b x) (same : Seen c f 1 b x) :
    Seen c f 1 (combine c flag a b) x :=
  held_next_bit c f flag a b x hc hf hflag box seen same

end
end Coconut.F4UniformMomentRun.Router

namespace Coconut.F4UniformMomentRun.Successor
noncomputable section
open C7SameNetworkBoot C7R9ReadyLayout
open C7R9Tap (base)
open C7R9Network (Live HighRow)
open PostC7BudgetSetup.BudgetTape (W)
open F3CoefficientRun.SharedLength
open F4ReciprocalBitStream (frame valueLE)
open C7DeployedLayout (History Fits)
open G2DeployedParameters (LowIdle rows)
open ScaleBounds (Bounded)
open Deployed (At)
set_option maxHeartbeats 900000
set_option maxRecDepth 7000
set_option quotPrecheck false
variable {d a s : ℕ}

/-- The slots after the budget and the complete G.3 projection. The
same upper bound keeps these cells out of the high search bank. -/
def B := 206 + W + 3
def C (a : ℕ) := B + 2 + a
def Room (d a : ℕ) := C a + 2 ≤ readerWidth d

variable (room : Room d a)
def lane (room : Room d a) : Bank (base d) where
  toFun i := ⟨![6,56,C a,C a+1] i, by
    have h := room
    unfold Room at h
    have low : 206 ≤ C a := by unfold C B; omega
    unfold base
    fin_cases i <;> simp <;> omega⟩
  inj' := by
    intro i j h
    have low : 206 ≤ C a := by unfold C B; omega
    have hz : ![6,56,C a,C a+1] i = ![6,56,C a,C a+1] j := congrArg Fin.val h
    fin_cases i <;> fin_cases j <;> first | rfl | simp at hz <;> omega

include room in
theorem positions :
    lane room 0 = fixedSlot d 6 ∧ lane room 1 = NoPELayout.digital (C7R9ReadyLayout.layout d) (22 : Fin 35) ∧
    (lane room 2).val = C a ∧ (lane room 3).val = C a+1 := ⟨rfl,rfl,rfl,rfl⟩

def tag (room : Room d a) : Fin (base d) :=
  ⟨206+W+1,by have h := room;unfold Room C B at h;unfold base;omega⟩
def ready (room : Room d a) : Fin (base d) :=
  ⟨B+1,by have h := room;unfold Room C at h;unfold base;omega⟩
def exitCell (d : ℕ) : Fin (base d) :=
  ⟨205,by have := reader_room d;unfold base;omega⟩

local notation "l" => lane room
local notation "src" => groups l
variable (later : List (Groups.Group (base d) s))

/-- This is the B+1=1 branch only. G.5 owns all outer dispatch. -/
def table := Router.combine (l 0) (l 3) src later

theorem depth : (table room later).length = max 1 later.length :=
  Router.depth _ _ _ _

structure Enabled (x : Vec (base d)) : Prop where
  one : x (l 0) = 1
  active : x (tag room) = 1
  setup : x (ready room) = 1
  quiet : x (exitCell d) = 0

def Stable {h : ℕ} (gs : List (Groups.Group (base d) h)) (x : Vec (base d)) :=
  Router.Seen (l 0) (tag room) 1 gs x ∧ Router.Seen (l 0) (ready room) 1 gs x

variable {x : Vec (base d)}
theorem copying (h : Enabled room x) (box : Bounded 1 x) (off : x (l 3)=0) :
    Stable room (table room later) x ∧
    Groups.run (table room later) x = pass l x := by
  have see (f : Fin (base d)) (r : ℝ) (eq : x f = r) : Router.Seen (l 0) f r src x := by
    intro j hj
    have h0 : j=0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (show j < 1 from hj))
    subst j
    exact ⟨h.one,eq⟩
  have hf := see _ _ off
  refine ⟨⟨?_,?_⟩,Router.before _ _ _ _ _ h.one off box hf⟩
  · exact Router.held _ _ _ _ _ _ h.one h.active off box hf (see _ _ h.active)
  · exact Router.held _ _ _ _ _ _ h.one h.setup off box hf (see _ _ h.setup)

theorem dispatch (h : Enabled room x) (box : Bounded 1 x) (on : x (l 3)=1)
    (seen : Router.Seen (l 0) (l 3) 1 later x) (stable : Stable room later x) :
    Stable room (table room later) x ∧
    Groups.run (table room later) x = Groups.run later x := by
  exact ⟨⟨Router.held_next _ _ _ _ _ _ h.one h.active on box seen stable.1,
    Router.held_next _ _ _ _ _ _ h.one h.setup on box seen stable.2⟩,
    Router.after _ _ _ _ _ h.one on box seen⟩

end
end Coconut.F4UniformMomentRun.Successor

namespace Coconut.F4UniformMomentRun.Successor
noncomputable section
open C7SameNetworkBoot C7R9ReadyLayout
open C7R9Tap (base)
open C7R9Network (Live HighRow)
open PostC7BudgetSetup.BudgetTape (W)
open F3CoefficientRun.SharedLength
open F4ReciprocalBitStream (frame valueLE)
open C7DeployedLayout (History Fits)
open G2DeployedParameters (LowIdle rows)
open ScaleBounds (Bounded)
open Deployed (At)
set_option maxHeartbeats 900000
set_option maxRecDepth 7000
set_option quotPrecheck false
variable {d a s : ℕ}

open Bus.Wide (enable)
open FiniteCircuit (dot_add dot_basis)
variable (room : Room d a) (later : List (Groups.Group (base d) s))
local notation "l" => lane room
local notation "src" => groups l

variable {x : Vec (base d)}
local notation "X" => (fun i => (pass l)^[i] x)

theorem preserve (init : Enabled room x) (live : Live d x) (idle : LowIdle d x)
    (j : ℕ) (box : Bounded 1 (X j)) :
    Enabled room (X j) ∧ Live d (X j) ∧ LowIdle d (X j) := by
  have same (i : Fin (base d)) (hi : i.val < C a ∨ C a+1 < i.val) : X j i = x i := by
    have lo := (positions room).2.2
    exact keep l x j i (by intro eq;rw [eq] at hi; omega) (by intro eq;rw [eq] at hi; omega)
  have low (i : Fin (base d)) (hi : i.val ≤ 205) : X j i = x i :=
    same i (Or.inl (by unfold C B;omega))
  have pc (i) : X j (control d i) = x (control d i) :=
    low _ (by change 25+i.val ≤ 205; omega)
  have front (i : Fin 17) : X j (Initialization.slot (C7SameNetworkBoot.layout d).base i) =
      x (Initialization.slot (C7SameNetworkBoot.layout d).base i) :=
    low _ (by change i.val ≤ 205;omega)
  refine ⟨⟨(low _ (show (6:ℕ) ≤ 205 by decide)).trans init.one,
    (same _ (Or.inl ?_)).trans init.active,(same _ (Or.inl ?_)).trans init.setup,
    (low _ (show (205:ℕ) ≤ 205 by decide)).trans init.quiet⟩,
    Deployed.as_live ?_,fun i hi hu => (front i).trans (idle i hi hu)⟩
  · change 206+W+1 < C a; unfold C B;omega
  · change B+1 < C a; unfold C;omega
  · have prev := Deployed.as_idle live
    refine ⟨⟨fun i hi => (low i (by omega)).trans (prev.ready.1 i hi),?_⟩,
      (front _).trans prev.idle,?_,box,?_⟩
    · rw [front,front,prev.ready.2]
    · simpa only [enable,dot_add,dot_basis,pc] using prev.enabled
    · intro i
      apply Eq.trans _ (prev.clear i)
      apply same
      right
      change C a+1 < readerWidth d + i.val
      unfold Room at room
      omega

variable {p n r h : ℕ} {L : NoPELayout.Layout p} (fit : Fits d L)
  (M : C7R9Network.Program d r h) (eps K : ℚ) (hp : 0 < eps) (fs : List (List Bool))
  (seed : Phys p) (raw : Fin n → Bool)
local notation "atRow" => At fit M eps K hp fs seed raw

/-- A single-step contract for the outer selector. Only the selected
strict prefixes are inspected. It is not a premise about a run. -/
def Installed (M : C7R9Network.Program d r h) :=
  ∀ x, Live d x → LowIdle d x → Enabled room x → Stable room (table room later) x →
    Groups.run M.next x = Groups.run (table room later) x

theorem copy_length (hk : 0<K) (high : HighRow M) (inst : Installed room later M)
    {j : ℕ} (here : atRow j x) (init : Enabled room x) (live : Live d x) (idle : LowIdle d x)
    {z : List Bool} (hz : valueLE z.reverse=n)
    (rec18 : x (NoPELayout.digital (C7R9ReadyLayout.layout d) (18 : Fin 35)) = Stack.encode (frame z))
    (cur : x (l 1) = Stack.encode (F3CoefficientRun.Inlet.digits z))
    (zero : x (l 2)=0) (off : x (l 3)=0) :
    let k := ticks z
    let w := X k
    k ≤ z.length+2 ∧ k ≤ F3CoefficientRun.Inlet.pre z ∧
    (∀ i ≤ k, atRow (j+i) (X i) ∧ Enabled room (X i) ∧ Live d (X i) ∧ LowIdle d (X i)) ∧
    (∀ i < k, X i (l 3)=0) ∧ State l w z (frame n.bits.reverse) 1 ∧
    (∀ i, i ≠ l 2 → i ≠ l 3 → w i = x i) ∧
    w (NoPELayout.digital (C7R9ReadyLayout.layout d) (18 : Fin 35)) = Stack.encode (frame z) ∧
    History L (rows fit M) eps K hp fs seed raw ∧
    (Router.Seen (l 0) (l 3) 1 later w → Stable room later w →
      atRow (j+k+1) (Groups.run later w)) := by
  intro k w
  have entry : Entry l x z := ⟨init.one,cur,zero,off⟩
  obtain ⟨valid,box,out,_,len,time⟩ := F3CoefficientRun.SharedLength.run entry live.box hz
  have safe (i : ℕ) (hi : i≤k) := preserve room init live idle i (by
    rcases hi.eq_or_lt with e|e
    · subst i; exact box
    exact (valid i e).1)
  have trace (i : ℕ) (hi : i≤k) : atRow (j+i) (X i) := by
    induction i with
    | zero => exact here
    | succ i ih =>
      have le : i ≤ k := by omega
      obtain ⟨ok,hx,lo⟩ := safe i le
      obtain ⟨st,eq⟩ := copying room later ok hx.box (valid i hi).2
      have step := Deployed.ordinary fit M eps K hp fs seed raw hk high _ _ (ih le) hx lo
      rw [inst _ hx lo ok st,eq] at step
      change atRow (j+(i+1)) ((pass l)^[i+1] x)
      rw [Function.iterate_succ_apply']
      exact step
  refine ⟨len,time,fun i hi => ⟨trace i hi,safe i hi⟩,fun i hi => (valid i hi).2,
    out,keep _ _ _,?_,C7DeployedLayout.history _ _ _ _ _ _ _ _,?_⟩
  · have low : 52 < C a := by unfold C B; omega
    have p2 := (positions room).2.2
    apply Eq.trans _ rec18
    apply keep
    all_goals intro he; have hv := congrArg Fin.val he; change 52 = _ at hv; omega
  · intro seen stable
    obtain ⟨ok,hx,lo⟩ := safe k le_rfl
    obtain ⟨st,eq⟩ := dispatch room later ok hx.box out.stop seen stable
    have step := Deployed.ordinary fit M eps K hp fs seed raw hk high _ _ (trace k le_rfl) hx lo
    rw [inst _ hx lo ok st,eq] at step
    exact step

end
end Coconut.F4UniformMomentRun.Successor

namespace Coconut.F4UniformMomentRun.Successor
noncomputable section
open C7SameNetworkBoot C7R9ReadyLayout
open C7R9Tap (base)
open C7R9Network (Live HighRow)
open PostC7BudgetSetup.BudgetTape (W)
open F3CoefficientRun.SharedLength
open F4ReciprocalBitStream (frame valueLE)
open C7DeployedLayout (History Fits)
open G2DeployedParameters (LowIdle rows)
open ScaleBounds (Bounded)
open Deployed (At)
set_option maxHeartbeats 900000
set_option maxRecDepth 7000
set_option quotPrecheck false
variable {d a s : ℕ}

open FiniteCircuit F4FixedFeedbackSchedule
open Bus.Wide (place project Apart unchanged project_at)
variable (room : Room d a)
local notation "l" => lane room
variable {m f : ℕ} (space : Fin m ↪ Fin (base d))
  (core : List (Groups.Group m f)) (stop : Fin m) (other : List (Groups.Group (base d) s))
  (active next : Fin (base d))

/-- Last group of the selected arithmetic column. The old selection
is valid right through the final input, including when PC13 goes high
inside the local table. -/
def commit (active next done : Fin m) : Groups.Group m f where
  A i := if i=active then basis active - basis done else if i=next then basis done else basis i
  C _ := 0
  D _ := 0

def finish := place space core ++ [commit active next (space stop)]

def fork := Router.combine (l 0) active other (finish space core stop active next)

structure Separate (space : Fin m ↪ Fin (base d)) (active next : Fin (base d)) : Prop where
  sep : Apart space (control d) (Deployed.tailIndex d)
  disjoint : active ≠ next
  start : ∀ i, space i ≠ active
  done : ∀ i, space i ≠ next
  enabled : ∀ i, space i ≠ tag room
  setup : ∀ i, space i ≠ ready room
  exit : ∀ i, space i ≠ exitCell d
  copy : ∀ i, space i ≠ l 3

structure On (room : Room d a) (active next : Fin (base d)) (x : Vec (base d)) : Prop where
  en : Enabled room x
  shared : x ((lane room) 3) = 1
  yes : x active=1
  no : x next=0

variable {x : Vec (base d)}
theorem strict (c i : Fin (base d)) (hc : ∀ j, space j ≠ c) (hi : ∀ j, space j ≠ i)
    (one : x c = 1) (on : x i = 1) :
    Router.Seen c i 1 (finish space core stop active next) x := by
  intro j hj
  have ht : j ≤ (place space core).length := by
    simp only [finish,List.length_append,List.length_cons,List.length_nil] at hj
    omega
  have eq : ((finish space core stop active next).take j) = place space (core.take j) := by
    rw [finish,List.take_append_of_le_length ht]
    simp only [place,extendGroups,List.map_take]
  rw [eq]
  exact ⟨(unchanged space (core.take j) x 1 _ hc).trans one,
    (unchanged space (core.take j) x 1 _ hi).trans on⟩

theorem selected (sep : Separate room space active next) (on : On room active next x)
    (box : Bounded 1 x) :
    let rest := fork room space core stop other active next
    Stable room (table room rest) x ∧
      Groups.run (table room rest) x = Groups.run (finish space core stop active next) x := by
  intro rest
  have ss (i) (hi : ∀ j, space j ≠ i) (flag : x i=1) :=
    strict space core stop active next (l 0) i (sep.sep.front _ (show (6:ℕ)<17 by decide))
      hi on.en.one flag
  have activeSeen := ss _ sep.start on.yes
  have outer (i) (hi : ∀ j, space j ≠ i) (flag : x i=1) : Router.Seen (l 0) i 1 rest x :=
    Router.held_next _ _ _ _ _ _ on.en.one flag on.yes box activeSeen (ss i hi flag)
  obtain ⟨st,eq⟩ := dispatch room rest on.en box on.shared (outer _ sep.copy on.shared)
    ⟨outer _ sep.enabled on.en.active,outer _ sep.setup on.en.setup⟩
  exact ⟨st,eq.trans (Router.after _ _ _ _ _ on.en.one on.yes box activeSeen)⟩

def update (active next done : Fin m) (v : Vec m) : Vec m :=
  fun i => if i=active then v active - v done else if i=next then v done else v i

theorem committed (x : Vec (base d)) :
    Groups.run (finish space core stop active next) x =
      update active next (space stop) (Groups.run (place space core) x) := by
  rw [finish,Groups.run_append]
  generalize Groups.run (place space core) x = y
  funext i
  change dot ((commit (f:=f) active next (space stop)).A i) y +
    dot (0 : Fin f → ℚ) _ = _
  simp only [commit,update,dot_zero,add_zero]
  split_ifs <;> simp

theorem keep_high {x : Vec m} (start done endp : Fin m)
    (base : x endp = 0) (low : x done = 0) : update start endp done x = x := by
  funext i
  unfold update
  split_ifs <;> simp_all

end
end Coconut.F4UniformMomentRun.Successor

namespace Coconut.F4UniformMomentRun.Successor
noncomputable section
open C7SameNetworkBoot C7R9ReadyLayout
open C7R9Tap (base)
open C7R9Network (Live HighRow)
open PostC7BudgetSetup.BudgetTape (W)
open F3CoefficientRun.SharedLength
open F4ReciprocalBitStream (frame valueLE)
open C7DeployedLayout (History Fits)
open G2DeployedParameters (LowIdle rows)
open ScaleBounds (Bounded)
open Deployed (At)
set_option maxHeartbeats 900000
set_option maxRecDepth 7000
set_option quotPrecheck false
variable {d a s : ℕ}

open FiniteCircuit F4FixedFeedbackSchedule
open Bus.Wide (place project Apart unchanged project_at)
variable (room : Room d a)
local notation "l" => lane room
variable {m f : ℕ} (space : Fin m ↪ Fin (base d))
  (core : List (Groups.Group m f)) (stop : Fin m) (other : List (Groups.Group (base d) s))
  (active next : Fin (base d))


variable {p n r h : ℕ} {L : NoPELayout.Layout p} (fit : Fits d L)
  (M : C7R9Network.Program d r h) (eps K : ℚ) (hp : 0 < eps) (fs : List (List Bool))
  (seed : Phys p) (raw : Fin n → Bool)
local notation "atRow" => At fit M eps K hp fs seed raw
local notation "rest" => fork room space core stop other active next
variable {x : Vec (base d)}
local notation "Y" => (fun j => (Groups.run (place space core))^[j] x)
local notation "result" => update active next (space stop)

/-- The general transport lemma needs only a predicate on the *local*
instruction sequence, proved below from the start records. The outer
selection and all physical rows follow by induction. -/
theorem execute (hk : 0<K) (high : HighRow M) (inst : Installed room rest M)
    (sep : Separate room space active next)
    {j : ℕ} (here : atRow j x) (on : On room active next x) (live : Live d x) (idle : LowIdle d x)
    {k : ℕ} (nz : 0<k)
    (valid : ∀ i < k, let y := (Groups.run core)^[i] (project space x)
      Bounded 1 y ∧ y stop = 0)
    (done : (Groups.run core)^[k] (project space x) stop = 1) :
    let w := result (Y k)
    (∀ i < k, atRow (j+i) (Y i)) ∧ atRow (j+k) w ∧
    project space w = (Groups.run core)^[k] (project space x) ∧
    w active = 0 ∧ w next = 1 ∧
    (∀ t, (∀ i, space i ≠ t) → t ≠ active → t ≠ next → w t = x t) ∧
    History L (rows fit M) eps K hp fs seed raw := by
  intro w
  have step (i) (hi : i < k) (prev : atRow (j+i) (Y i)) :
      atRow (j+(i+1)) (result (Y (i+1))) := by
    have lve := Deployed.as_live (Bus.Wide.idle_of_project space core x sep.sep
      (Deployed.as_idle live) i (valid i hi).1)
    have clk : LowIdle d (Y i) := by
      intro q lo hu
      exact (unchanged space core x i _ (sep.sep.front _ q.isLt)).trans (idle q lo hu)
    have still : On room active next (Y i) :=
      ⟨⟨(unchanged space core x i _ (sep.sep.front _ (show (6:ℕ)<17 by decide))).trans on.en.one,
          (unchanged space core x i _ sep.enabled).trans on.en.active,
          (unchanged space core x i _ sep.setup).trans on.en.setup,
          (unchanged space core x i _ sep.exit).trans on.en.quiet⟩,
        (unchanged space core x i _ sep.copy).trans on.shared,
        (unchanged space core x i _ sep.start).trans on.yes,
        (unchanged space core x i _ sep.done).trans on.no⟩
    obtain ⟨stable,eq⟩ := selected room space core stop other active next sep still lve.box
    have action := Deployed.ordinary fit M eps K hp fs seed raw hk high _ _ prev lve clk
    rw [inst _ lve clk still.en stable,eq,committed] at action
    have inc : Y (i+1) = Groups.run (place space core) (Y i) :=
      Function.iterate_succ_apply' (Groups.run (place space core)) i x
    rw [inc]
    exact action
  have trace (i) (hi : i<k) : atRow (j+i) (Y i) := by
    induction i with
    | zero => exact here
    | succ i ih =>
      have hm : i < k := by omega
      have cur := step i hm (ih hm)
      have wait : Y (i+1) (space stop) = 0 :=
        (congrFun (project_at space core x (i+1)) stop).trans (valid _ hi).2
      rw [keep_high active (space stop) next ((unchanged space core x (i+1) _ sep.done).trans on.no) wait] at cur
      exact cur
  have last : Y k (space stop) = 1 := (congrFun (project_at space core x k) stop).trans done
  have saved (t) (ha : t ≠ active) (hn : t ≠ next) : w t = Y k t := by
    simp only [w,update,if_neg ha,if_neg hn]
  refine ⟨trace,?_,?_,?_,?_,fun t hs ha hn => (saved t ha hn).trans
    (unchanged space core x k t hs),C7DeployedLayout.history _ _ _ _ _ _ _ _⟩
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero nz.ne'
    exact step i (by omega) (trace i (by omega))
  · apply Eq.trans _ (project_at space core x k)
    funext i
    exact saved _ (sep.start i) (sep.done i)
  · have eq : Y k active = 1 := (unchanged space core x k _ sep.start).trans on.yes
    simp [w,update,eq,last]
  · simp [w,update,sep.disjoint.symm,last]

end
end Coconut.F4UniformMomentRun.Successor

namespace Coconut.F4UniformMomentRun.Reciprocal
noncomputable section
open F4FixedFeedbackSchedule F4FixedFeedbackSchedule.CallerBank
open F4ClippedRatio (workBits rounds)
open ScaleBounds (Bounded)
open DecodePrecisionSchedule (queryBits)
open G5SharpLoadTime (ratioBits ratioRounds)
open F4ReciprocalTape (Sources Fresh digits prepare release orbit released Result)
open FiniteCircuit (basis dot)
set_option maxRecDepth 8000
set_option maxHeartbeats 1700000
variable {a : ℕ} {e : F4ReciprocalTape.Layout a}
  {F : Layout a} {T : Term.Layout a} {Q g : Fin a} {s : Sources e}
  {v : Vec a} {n b t r k : ℕ} {bs : List Bool} {neg : Bool} {A B acc : ℝ}

/-- Only the output stack and the unit are shared inside the division
bank. The precision is read in place, and g is a sticky handoff bit. -/
structure Pins (s : Sources e) (F : Layout a) (T : Term.Layout a) (Q g : Fin a) : Prop where
  source : s.prec = F (.bits false)
  unit : e .h = F .carrier
  dest : e (.data .out) = F (.bank 0)
  side : ∀ i, i ≠ .carrier → i ≠ .bank 0 → F i ∉ Set.range e
  stack : T .stack ∉ Set.range e
  sign : T .sign ∉ Set.range e
  sum : T .acc ∉ Set.range e
  count : Q ∉ Set.range e
  ext : g ∉ Set.range e
  privateBit : Bus.Protected F T Q g
  len : s.len ≠ F .retire
  lenBit : s.len ≠ g

/-- Input immediately after restoration. No precomputed reciprocal,
installed quotient digits or number of division steps is requested. -/
structure Input (s : Sources e) (F : Layout a) (T : Term.Layout a) (Q g : Fin a)
    (n b t r : ℕ) (bs : List Bool) (neg : Bool) (A B acc : ℝ) (v : Vec a) : Prop where
  fresh : Fresh s n (workBits n b t) v
  clear : v g = 0
  obsA : v (F .obsA) = A
  obsB : v (F .obsB) = B
  rangeA : A ∈ Set.Icc 0 1
  rangeB : B ∈ Set.Icc 0 1
  y : v (F .y) = 0
  run : v (F .run) = 0
  retire : v (F .retire) = 0
  arm : v (F (.pc 14)) = 0
  stop : v (F (.pc 13)) = 0
  l : v (F (.bits true)) = EncodedConstantParser.bitStack (ConstantParserPrefixCost.binary (rounds b t))
  bits : v (T .stack) = F4EncodedPopGate.encode bs
  sign : v (T .sign) = if neg then 1 else 0
  sum : v (T .acc) = acc
  round : v Q = Bus.tally r

def mark (i : Fin a) (v : Vec a) := Function.update v i (1:ℝ)
def beginAt (s : Sources e) (F : Layout a) (v : Vec a) :=
  Groups.eval (prepare s) (mark (F .retire) v)
def deliver (s : Sources e) (F : Layout a) (g : Fin a) (v : Vec a) (k : ℕ) :=
  mark g (released s (mark (F .retire) v) k)

theorem mark_box (i : Fin a) (h : Bounded 1 v) : Bounded 1 (mark i v) := by
  intro j
  by_cases he : j=i
  · subst j; simp [mark]
  simpa [mark,he] using h j

theorem prepared (P : Pins s F T Q g) (h : Input s F T Q g n b t r bs neg A B acc v) :
    Fresh s n (workBits n b t) (mark (F .retire) v) := by
  have keep (j) : mark (F .retire) v (e j) = v (e j) :=
    Function.update_of_ne (fun he => P.side _ (by decide) (by simp) ⟨j,he⟩) _ _
  refine ⟨mark_box _ h.fresh.box,(keep _).trans h.fresh.carrier,
    fun q => (keep _).trans (h.fresh.control q),?_,?_,
    fun i => (keep _).trans (h.fresh.empty i),fun i j => (keep _).trans (h.fresh.tags i j)⟩
  · simpa only [mark,Function.update_of_ne P.len] using h.fresh.len
  · have ne : s.prec ≠ F .retire := by rw [P.source]; exact F.injective.ne (by decide)
    exact (Function.update_of_ne ne _ _).trans h.fresh.prec

structure Transfer (s : Sources e) (F : Layout a) (T : Term.Layout a) (Q g : Fin a)
    (n b t r : ℕ) (bs : List Bool) (neg : Bool) (A B acc : ℝ) (v : Vec a) (k : ℕ) : Prop where
  loop : Result e n (workBits n b t) (beginAt s F v) k
  entry : Bus.Entry F T Q n b t r (digits n (workBits n b t)) bs neg A B acc (deliver s F g v k)
  ready : deliver s F g v k g = 1
  stop : deliver s F g v k (F (.pc 13)) = 0
  len : deliver s F g v k s.len = v s.len
  clean : ∀ j, j ≠ F4ReciprocalTape.Reg.out → deliver s F g v k (e (.data j)) = 0
  outside : ∀ j, j ∉ Set.range e → j ≠ F .retire → j ≠ g → deliver s F g v k j = v j

theorem transfer (P : Pins s F T Q g) (W : Bus.Wiring F T Q) (hn : 0<n)
    (h : Input s F T Q g n b t r bs neg A B acc v) :
    ∃ k, Transfer s F T Q g n b t r bs neg A B acc v k := by
  obtain ⟨k,R,_,_,box,keep,unit,_,_,clean,out⟩ :=
    F4ReciprocalTape.readonly_spec s hn (prepared P h)
  let y := deliver s F g v k
  have read (i) : y (e i) = released s (mark (F .retire) v) k (e i) :=
    Function.update_of_ne (fun he => P.ext ⟨i,he⟩) _ _
  have save (i) (hi : i ∉ Set.range e) (ne : i ≠ g) : y i = mark (F .retire) v i :=
    (Function.update_of_ne ne _ _).trans (keep _ hi)
  have free (i) (hi : i ∉ Set.range e) (a : i ≠ F .retire) (d : i ≠ g) : y i = v i :=
    (save _ hi d).trans (Function.update_of_ne a _ _)
  have atF (i) (hi : i ≠ CallerBank.Port.carrier) (hj : i ≠ .bank 0) (hl : i ≠ .retire) :
      y (F i) = v (F i) :=
    free _ (P.side _ hi hj) (F.injective.ne hl) (P.privateBit.1 _).symm
  have hc : y (F .carrier) = 1 := by rw [← P.unit,read,unit]
  have ho : y (F (.bank 0)) = F4EncodedPopGate.encode (digits n (workBits n b t)) := by rw [← P.dest,read,out]
  have hr : y (F .retire) = 1 := by
    rw [save _ (P.side _ (by decide) (by simp)) (P.privateBit.1 _).symm,mark,Function.update_self]
  refine ⟨k,R,?_,Function.update_self _ _ _,(atF _ (by decide) (by simp) (by decide)).trans h.stop,
    free _ s.len_ext P.len P.lenBit,fun i hi => (read _).trans (clean i hi),free⟩
  refine ⟨⟨mark_box g box,hc,?_,?_,?_,ho,?_,hr,fun _ => rfl,h.rangeA,h.rangeB,by simp⟩,
    ?_,R.spec,?_,?_,?_,?_,?_,?_⟩
  · exact (atF _ (by decide) (by simp) (by decide)).trans h.obsA
  · exact (atF _ (by decide) (by simp) (by decide)).trans h.obsB
  · exact (atF _ (by decide) (by simp) (by decide)).trans h.y
  · exact (atF _ (by decide) (by simp) (by decide)).trans h.run
  · exact (atF _ (by decide) (by simp) (by decide)).trans h.arm
  · exact (atF _ (by decide) (by simp) (by decide)).trans (P.source ▸ h.fresh.prec)
  · exact (atF _ (by decide) (by simp) (by decide)).trans h.l
  · exact (free _ P.stack (W.bits _) (P.privateBit.2.1 _).symm).trans h.bits
  · exact (free _ P.sign (W.sign _) (P.privateBit.2.1 _).symm).trans h.sign
  · exact (free _ P.sum (W.sum _) (P.privateBit.2.1 _).symm).trans h.sum
  · exact (free _ P.count (W.tick _) P.privateBit.2.2.symm).trans h.round

end
end Coconut.F4UniformMomentRun.Reciprocal

namespace Coconut.F4UniformMomentRun.Reciprocal
noncomputable section
open F4FixedFeedbackSchedule F4FixedFeedbackSchedule.CallerBank
open F4ClippedRatio (workBits rounds)
open ScaleBounds (Bounded)
open DecodePrecisionSchedule (queryBits)
open G5SharpLoadTime (ratioBits ratioRounds)
open F4ReciprocalTape (Sources Fresh digits prepare release orbit released Result)
open FiniteCircuit (basis dot)
set_option maxRecDepth 8000
set_option maxHeartbeats 1700000
variable {a : ℕ} {e : F4ReciprocalTape.Layout a}
  {F : Layout a} {T : Term.Layout a} {Q g : Fin a} {s : Sources e}
  {v : Vec a} {n b t r k : ℕ} {bs : List Bool} {neg : Bool} {A B acc : ℝ}

open Bus (pack packed extend extend_box index)
open F4ReciprocalTape (widthFF)

/-- Both latches change only after the last input of the previous phase.
The first one reuses retire, which must be high at the loader input. -/
def setBit (c i : Fin a) : Groups.Group a widthFF where
  A j := if j=i then basis c else basis j
  C _ := 0
  D _ := 0

theorem setBit_eval (c i : Fin a) (hc : v c = 1) :
    Groups.eval (setBit c i) v = mark i v := by
  funext j
  change dot (if j=i then basis c else basis j) v + dot (0 : Fin widthFF → ℚ) _ = _
  by_cases h : j=i
  · subst j; simp [hc,mark]
  simp [h,mark]

def launch (s : Sources e) (F : Layout a) :=
  Choice.program (e .h) (e .h) ([] : List (Groups.Group a 0))
    [setBit (e .h) (F .retire), prepare s]

def advance (e : F4ReciprocalTape.Layout a) (g : Fin a) :=
  Choice.program (e .h) (e (.pc .done)) (F4ReciprocalTape.program e)
    [release e, setBit (e .h) g]

def division (s : Sources e) (F : Layout a) (g : Fin a) :=
  Choice.program (Fin.castAdd 2 (e .h)) (Fin.castAdd 2 (F .retire)) (launch s F) (advance e g)

/-- One list is used from the copy of n and u through the last term bit.
Only the layout enters the weights, never n, b, t, the inputs or the term. -/
def table (s : Sources e) (F : Layout a) (T : Term.Layout a) (Q g : Fin a) :=
  Choice.program (index (e .h)) (index g) (division s F g) (Bus.program F T Q)

def wrap (v : Vec a) := extend (pack v)
def run (s : Sources e) (F : Layout a) (T : Term.Layout a) (Q g : Fin a) (v : Vec a) (i : ℕ) :=
  (Groups.run (table s F T Q g))^[i] (wrap v)

theorem wrap_box (h : Bounded 1 v) : Bounded 1 (wrap v) :=
  extend_box (extend_box (extend_box h))

private theorem before (s : Sources e) (F : Layout a) (T : Term.Layout a) (Q g : Fin a)
    (unit : v (e .h) = 1) (off : v g = 0) (box : Bounded 1 v) :
    Groups.run (table s F T Q g) (wrap v) =
      extend (Groups.run (division s F g) (pack v)) :=
  Choice.run_off _ _ _ _ (pack v) ((packed _ _).trans unit) ((packed _ _).trans off)
    (extend_box (extend_box box))

theorem start_step (h : Input s F T Q g n b t r bs neg A B acc v) :
    Groups.run (table s F T Q g) (wrap v) = wrap (beginAt s F v) := by
  have unit := h.fresh.carrier
  have box := h.fresh.box
  have x : Groups.run (division s F g) (pack v) = extend (Groups.run (launch s F) (extend v)) :=
    Choice.run_off _ _ _ _ (extend v) (by simpa only [extend,Fin.append_left] using unit)
      (by simpa only [extend,Fin.append_left] using h.retire) (extend_box box)
  have y : Groups.run (launch s F) (extend v) =
      extend (Groups.run [setBit (e .h) (F .retire), prepare s] v) :=
    Choice.run_on _ _ _ _ v unit unit box
  rw [before s F T Q g unit h.clear box,x,y,Groups.run,setBit_eval _ _ unit]
  rfl

theorem loop_step (s : Sources e) (F : Layout a) (T : Term.Layout a) (Q g : Fin a)
    (unit : v (e .h) = 1) (off : v g = 0) (armed : v (F .retire) = 1)
    (box : Bounded 1 v) (more : v (e (.pc .done)) = 0) :
    Groups.run (table s F T Q g) (wrap v) = wrap (Groups.run (F4ReciprocalTape.program e) v) := by
  have x : Groups.run (division s F g) (pack v) = extend (Groups.run (advance e g) (extend v)) :=
    Choice.run_on _ _ _ _ (extend v) (by simpa only [extend,Fin.append_left] using unit)
      (by simpa only [extend,Fin.append_left] using armed) (extend_box box)
  have y : Groups.run (advance e g) (extend v) = extend (Groups.run (F4ReciprocalTape.program e) v) :=
    Choice.run_off _ _ _ _ v unit more box
  rw [before s F T Q g unit off box,x,y]
  rfl

theorem last_step (s : Sources e) (F : Layout a) (T : Term.Layout a) (Q g : Fin a)
    (unit : v (e .h) = 1) (off : v g = 0) (armed : v (F .retire) = 1)
    (box : Bounded 1 v) (stop : v (e (.pc .done)) = 1) :
    Groups.run (table s F T Q g) (wrap v) = wrap (mark g (Groups.eval (release e) v)) := by
  have x : Groups.run (division s F g) (pack v) = extend (Groups.run (advance e g) (extend v)) :=
    Choice.run_on _ _ _ _ (extend v) (by simpa only [extend,Fin.append_left] using unit)
      (by simpa only [extend,Fin.append_left] using armed) (extend_box box)
  have y : Groups.run (advance e g) (extend v) =
      extend (Groups.run [release e,setBit (e .h) g] v) :=
    Choice.run_on _ _ _ _ v unit stop box
  have hc : Groups.eval (release e) v (e .h) = 1 := by
    simp [release,F4ReciprocalTape.ports_eq,e.injective.eq_iff,unit]
  rw [before s F T Q g unit off box,x,y,Groups.run,Groups.run,setBit_eval _ _ hc]
  rfl

theorem after (s : Sources e) (F : Layout a) (T : Term.Layout a) (Q g : Fin a)
    (unit : v (e .h) = 1) (on : v g = 1) (box : Bounded 1 v) :
    Groups.run (table s F T Q g) (wrap v) =
      extend (Groups.run (Bus.program F T Q) (pack v)) :=
  Choice.run_on _ _ _ _ (pack v) ((packed _ _).trans unit) ((packed _ _).trans on)
    (extend_box (extend_box box))

end
end Coconut.F4UniformMomentRun.Reciprocal

namespace Coconut.F4UniformMomentRun.Reciprocal
noncomputable section
open F4FixedFeedbackSchedule F4FixedFeedbackSchedule.CallerBank
open F4ClippedRatio (workBits rounds)
open ScaleBounds (Bounded)
open DecodePrecisionSchedule (queryBits)
open G5SharpLoadTime (ratioBits ratioRounds)
open F4ReciprocalTape (Sources Fresh digits prepare release orbit released Result)
open FiniteCircuit (basis dot)
set_option quotPrecheck false
set_option maxRecDepth 8000
set_option maxHeartbeats 360000
variable {a : ℕ} {e : F4ReciprocalTape.Layout a}
  {F : Layout a} {T : Term.Layout a} {Q g : Fin a} {s : Sources e}
  {v : Vec a} {n b t r k : ℕ} {bs : List Bool} {neg : Bool} {A B acc : ℝ}

open Bus (pack packed extend extend_box index)
open F4ReciprocalTape (widthFF)
local notation "steps" => run s F T Q g v
local notation "stage" => F4ReciprocalTape.orbit e (beginAt s F v)
local notation "start" => deliver s F g v k

theorem run_zero (s : Sources e) (F : Layout a) (T : Term.Layout a) (Q g : Fin a) (v : Vec a) :
    run s F T Q g v 0 = wrap v := rfl

theorem run_step (s : Sources e) (F : Layout a) (T : Term.Layout a) (Q g : Fin a) (v : Vec a) (j : ℕ) :
    run s F T Q g v (j+1) = Groups.run (table s F T Q g) (run s F T Q g v j) := by
  unfold run
  rw [Function.iterate_succ_apply']

theorem division_trace (P : Pins s F T Q g)
    (h : Input s F T Q g n b t r bs neg A B acc v)
    (tr : Transfer s F T Q g n b t r bs neg A B acc v k) :
    (∀ j ≤ k, steps (j+1) = wrap (stage j)) ∧
    steps (k+2) = wrap start ∧
    ∀ j < k+2, Bounded 1 (steps j) ∧ steps j (Fin.castAdd 2 (index (F (.pc 13)))) = 0 := by
  have save (j) (hj : j ≤ k) (i) (hi : i ∉ Set.range e) :
      stage j i = mark (F .retire) v i :=
    ((tr.loop.trace j hj).2.2.1 _ hi).trans (F4ReciprocalTape.ports_out _ _ _ _ hi)
  have off (j) (hj : j ≤ k) : stage j g = 0 :=
    (save j hj _ P.ext).trans ((Function.update_of_ne (P.privateBit.1 _) _ _).trans h.clear)
  have armed (j) (hj : j ≤ k) : stage j (F .retire) = 1 :=
    (save j hj _ (P.side _ (by decide) (by simp))).trans (Function.update_self _ _ _)
  have trace (j) (hj : j ≤ k) : steps (j+1) = wrap (stage j) := by
    induction j with
    | zero =>
      exact (run_step s F T Q g v 0).trans ((congrArg (Groups.run (table s F T Q g)) (run_zero s F T Q g v)).trans (start_step h))
    | succ j ih =>
      have hb : j < k := hj
      obtain ⟨box,unit,_,low⟩ := tr.loop.trace j hb.le
      refine (run_step s F T Q g v (j+1)).trans ((congrArg (Groups.run (table s F T Q g))
        (ih hb.le)).trans ((loop_step s F T Q g unit (off _ hb.le) (armed _ hb.le) box (low hb)).trans ?_))
      exact congrArg wrap (Function.iterate_succ_apply' (Groups.run (F4ReciprocalTape.program e)) j (beginAt s F v)).symm
  refine ⟨trace,?_,?_⟩
  · obtain ⟨box,unit,_⟩ := tr.loop.trace k le_rfl
    exact (run_step s F T Q g v (k+1)).trans ((congrArg (Groups.run (table s F T Q g))
      (trace k le_rfl)).trans (last_step s F T Q g unit (off _ le_rfl) (armed _ le_rfl) box tr.loop.done))
  · rintro (_|j) hj
    · rw [run_zero]
      exact ⟨wrap_box h.fresh.box,by
        simpa only [wrap,extend,Fin.append_left,index,pack] using h.stop⟩
    have hb : j≤k := by omega
    rw [trace j hb]
    refine ⟨wrap_box (tr.loop.trace j hb).1,?_⟩
    simp only [wrap,extend,Fin.append_left,index,pack]
    exact (save _ hb _ (P.side _ (by decide) (by simp))).trans
      ((Function.update_of_ne (F.injective.ne (by decide)) _ _).trans h.stop)

end
end Coconut.F4UniformMomentRun.Reciprocal

namespace Coconut.F4UniformMomentRun.Reciprocal
noncomputable section
open F4FixedFeedbackSchedule F4FixedFeedbackSchedule.CallerBank
open F4ClippedRatio (workBits rounds)
open ScaleBounds (Bounded)
open DecodePrecisionSchedule (queryBits)
open G5SharpLoadTime (ratioBits ratioRounds)
open F4ReciprocalTape (Sources Fresh digits prepare release orbit released Result)
open FiniteCircuit (basis dot)
set_option quotPrecheck false
set_option maxRecDepth 8000
set_option maxHeartbeats 390000
variable {a : ℕ} {e : F4ReciprocalTape.Layout a}
  {F : Layout a} {T : Term.Layout a} {Q g : Fin a} {s : Sources e}
  {v : Vec a} {n b t r k : ℕ} {bs : List Bool} {neg : Bool} {A B acc : ℝ}

open Bus (pack packed extend extend_box index)
open F4ReciprocalTape (widthFF)
local notation "steps" => run s F T Q g v
local notation "stage" => F4ReciprocalTape.orbit e (beginAt s F v)
local notation "start" => deliver s F g v k

/-- The loader's empty stack takes the direct path. The same table
still enters the ordinary ratio loop with its true clocks. -/
theorem single (P : Pins s F T Q g) (W : Bus.Wiring F T Q)
    (h : Input s F T Q g 1 b t 0 bs neg A B acc v) :
    ∃ k u, Transfer s F T Q g 1 b t 0 bs neg A B acc v k ∧
      digits 1 (workBits 1 b t) = [] ∧ steps (k+2+1) = wrap u ∧
      u (F .y) = A ∧ u (F .x) = 1-B ∧ Armed F (workBits 1 b t) (rounds b t) u := by
  obtain ⟨l,tr⟩ := transfer P W (by decide) h
  obtain ⟨empty,u,run1,done⟩ := Bus.single_init W tr.entry
  refine ⟨l,u,tr,empty,?_,done⟩
  have hc : deliver s F g v l (e .h) = 1 := by rw [P.unit];exact tr.entry.loader.unit
  have step := after s F T Q g hc tr.ready tr.entry.loader.box
  have one : Groups.run (Bus.program F T Q) (pack (deliver s F g v l)) = pack u := by
    unfold Bus.run at run1
    rw [Function.iterate_one] at run1
    exact run1
  exact (run_step s F T Q g v (l+2)).trans
    ((congrArg (Groups.run (table s F T Q g)) (division_trace P h tr).2.1).trans
      (step.trans (congrArg extend one)))

variable {p σ : ℕ} {u z w : Vec a}
local notation "ds" => digits n (ratioBits p σ n)
local notation "cost" => Bus.duration p σ n ds bs
local notation "tailRun" => Bus.run F T Q (pack start)

theorem continuation (P : Pins s F T Q g) (W : Bus.Wiring F T Q)
    (h : Input s F T Q g n (Bus.budget p σ n) (queryBits p n) r bs neg A B acc v)
    (tr : Transfer s F T Q g n (Bus.budget p σ n) (queryBits p n) r bs neg A B acc v k)
    (path : Bus.Slice F T Q p σ n r ds bs neg A B acc start u z w)
    (hy : z (F .y) ∈ Set.Icc 0 1) :
    (∀ j ≤ cost, steps (k+2+j) = extend (tailRun j)) ∧
    steps (k+2+cost) = wrap w ∧
    ∀ j < k+2+cost, Bounded 1 (steps j) ∧ steps j (Fin.castAdd 2 (index (F (.pc 13)))) = 0 := by
  have trace (j) (hj : j ≤ cost) : steps (k+2+j) = extend (tailRun j) := by
    induction j with
    | zero => exact (division_trace P h tr).2.1
    | succ j ih =>
      obtain ⟨x,ex,box,unit,save⟩ := Bus.prefix_box W tr.entry path hy j hj
      have later : tailRun (j+1) = Groups.run (Bus.program F T Q) (tailRun j) :=
        by unfold Bus.run; rw [Function.iterate_succ_apply']
      rw [show steps (k+2+j.succ) = _ from run_step s F T Q g v (k+2+j),ih (Nat.le_of_lt hj),later,ex]
      exact after s F T Q g (by rw [P.unit]; exact unit) ((save g P.privateBit).trans tr.ready) box
  refine ⟨trace,(trace _ le_rfl).trans (congrArg extend path.full),?_⟩
  intro j hj
  by_cases early : j < k+2
  · exact (division_trace P h tr).2.2 _ early
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt early)
  have hi : i < cost := by omega
  obtain ⟨x,ex,box,_⟩ := Bus.prefix_box W tr.entry path hy i hi
  rw [trace i hi.le]
  refine ⟨?_,?_⟩
  · rw [ex]; exact wrap_box box
  · rw [extend,Fin.append_left]
    exact Bus.no_early_stop W tr.entry tr.stop path hy _ hi

end
end Coconut.F4UniformMomentRun.Reciprocal

namespace Coconut.F4UniformMomentRun.Reciprocal
noncomputable section
open F4FixedFeedbackSchedule F4FixedFeedbackSchedule.CallerBank
open F4ClippedRatio (workBits rounds)
open ScaleBounds (Bounded)
open DecodePrecisionSchedule (queryBits)
open G5SharpLoadTime (ratioBits ratioRounds)
open F4ReciprocalTape (Sources Fresh digits prepare release orbit released Result)
open FiniteCircuit (basis dot)
set_option quotPrecheck false
set_option maxRecDepth 8000
set_option maxHeartbeats 650000
variable {a : ℕ} {e : F4ReciprocalTape.Layout a}
  {F : Layout a} {T : Term.Layout a} {Q g : Fin a} {s : Sources e}
  {v : Vec a} {n b t r k : ℕ} {bs : List Bool} {neg : Bool} {A B acc : ℝ}

open DecodePrecisionSchedule (accumulatorBits)
open ComputedMomentAccumulator (computedCoeff)
open GeneratedLoaderMomentRecords (records)
open F1ReturnToNextRequest (coefficientInteger magnitudeBits)
open BaseFourCodeInit (bitCode codeTolerance)
open G5SharpLoadTime (scan)
variable {p σ m : ℕ} {eps K : ℚ} {raw : Fin (m+1) → Bool}
local notation "N" => (m+1)
local notation "b₀" => Bus.budget p σ N
local notation "t₀" => queryBits p N
local notation "u₀" => ratioBits p σ N
local notation "ds" => digits N u₀
local notation "total" => Bus.duration p σ N ds bs
local notation "src" => deliver s F g v k
local notation "steps" => run s F T Q g v

def addr (i : Fin a) := Fin.castAdd 2 (Bus.index i)

theorem wrap_read (v : Vec a) (i : Fin a) : wrap v (addr i) = v i := by
  rw [wrap,addr,Bus.extend,Fin.append_left,Bus.index,Bus.packed]

/-- The exponent record is fixed by setup. The additional two passes
are included before the Horner pops and all L ratio iterations. -/
theorem clock (P : G5SharpLoadTime.Program) (hr : F4ReciprocalTape.rate p P.sigma ≤ P.rate)
    (eq : P.sigma = σ)
    (tr : Transfer s F T Q g N b₀ t₀ r bs neg A B acc v k) :
    let L := ratioRounds p σ N
    ∃ overhead, k+2+total = overhead + Joined.totalPasses u₀ L + (bs.length+1) ∧
      overhead ≤ (L+1)*(u₀+1)*scan P N := by
  subst σ
  obtain ⟨j,hj,bound⟩ := F4ReciprocalTape.division_clock P p N (k+2) (by omega) hr tr.loop.reserve
  refine ⟨j,?_,bound⟩
  rw [← hj]
  simp only [Bus.duration,Bus.cost,Bus.ticks,Nat.add_assoc]
  rfl

theorem round (P : Pins s F T Q g) (W : Bus.Wiring F T Q)
    (L : BosRead.Layout p) (he : 0 < eps) (hk : BosBounds.GainBudget eps K)
    (h : Input s F T Q g N b₀ t₀ r bs neg A B acc v)
    {i : ℕ} {q : ℝ} (hr : r < N) (read : Bus.Read p σ r i eps K raw q A B)
    (old : Bus.PartialSum p eps K raw r acc)
    (sg : neg = decide (coefficientInteger (records p eps K m) r < 0))
    (tape : bs = magnitudeBits (F3CoefficientRun.slots p N) (coefficientInteger (records p eps K m) r).natAbs) :
    ∃ k u z w,
      Transfer s F T Q g N b₀ t₀ r bs neg A B acc v k ∧
      Bus.Slice F T Q p σ N r ds bs neg A B acc (deliver s F g v k) u z w ∧
      (∀ l < k+2+total, Bounded 1 (steps l) ∧ steps l (addr (F (.pc 13))) = 0) ∧
      steps (k+2+total) = wrap w ∧
      steps (k+2+total) (addr (F (.pc 13))) = 1 ∧
      (∀ j ≤ total, steps (k+2+j) = Bus.extend (Bus.run F T Q (Bus.pack (deliver s F g v k)) j)) ∧
      Bounded 1 w ∧ Bus.ReadingError p eps K raw r (z (F .y)) ∧
      w (T .acc) = acc + (computedCoeff (records p eps K m) r : ℝ) * z (F .y) /
        (2:ℝ)^accumulatorBits p N ∧
      Bus.PartialSum p eps K raw (r+1) (w (T .acc)) ∧ |w (T .acc)| ≤ 1/4 ∧
      (r+1 = N → |(2:ℝ)^accumulatorBits p N * w (T .acc) - bitCode raw| < codeTolerance N) := by
  obtain ⟨k,tr⟩ := transfer P W (by omega) h
  obtain ⟨len,val⟩ := Bus.from_padded L he hk hr tape
  obtain ⟨u,z,w,path,range,_,err,written,partialSum,small,box,last⟩ :=
    Bus.round_step W L he hk hr read tr.entry old sg len val
  obtain ⟨late,endp,early⟩ := continuation P W h tr path range
  refine ⟨k,u,z,w,tr,path,early,endp,?_,late,box,err,written,partialSum,small,last⟩
  rw [endp,wrap_read,path.out.pc,if_pos rfl]

end
end Coconut.F4UniformMomentRun.Reciprocal

namespace Coconut.F4UniformMomentRun.Reciprocal
noncomputable section
open F4FixedFeedbackSchedule F4FixedFeedbackSchedule.CallerBank
open F4ClippedRatio (workBits rounds)
open ScaleBounds (Bounded)
open DecodePrecisionSchedule (queryBits)
open G5SharpLoadTime (ratioBits ratioRounds)
open F4ReciprocalTape (Sources Fresh digits prepare release orbit released Result)
open FiniteCircuit (basis dot)
set_option quotPrecheck false
set_option maxRecDepth 8000
set_option maxHeartbeats 650000
variable {a : ℕ} {e : F4ReciprocalTape.Layout a}
  {F : Layout a} {T : Term.Layout a} {Q g : Fin a} {s : Sources e}
  {v : Vec a} {n b t r k : ℕ} {bs : List Bool} {neg : Bool} {A B acc : ℝ}

open DecodePrecisionSchedule (accumulatorBits)
open ComputedMomentAccumulator (computedCoeff)
open GeneratedLoaderMomentRecords (records)
open F1ReturnToNextRequest (coefficientInteger magnitudeBits)
open BaseFourCodeInit (bitCode codeTolerance)
open G5SharpLoadTime (scan)
variable {p σ m : ℕ}
local notation "N" => (m+1)
local notation "b₀" => Bus.budget p σ N
local notation "t₀" => queryBits p N
local notation "u₀" => ratioBits p σ N
local notation "ds" => digits N u₀
local notation "total" => Bus.duration p σ N ds bs
local notation "src" => deliver s F g v k
local notation "steps" => run s F T Q g v

open C7R9Tap (base)
open C7R9Network (Live HighRow)
open C7DeployedLayout (History Fits)
open G2DeployedParameters (LowIdle rows)
open Bus.Wide (place project)
open Successor (Room Separate Installed On fork update)
open Deployed (At)
open F4ReciprocalBitStream (frame)
open ConstantParserPrefixCost (binary)

variable {d h f w₀ outWidth : ℕ} {L : NoPELayout.Layout p} (fit : Fits d L)
  (M : C7R9Network.Program d f h) (eps K : ℚ) (hp : 0 < eps) (fs : List (List Bool))
  (seed : Phys p) (raw : Fin (m+1) → Bool)
  (room : Room d w₀) (space : Fin (a+2+2+2) ↪ Fin (base d))
  (other : List (Groups.Group (base d) outWidth)) (active next : Fin (base d))

local notation "atRow" => At fit M eps K hp fs seed raw
local notation "gs" => table s F T Q g
local notation "done" => addr (F (.pc 13))
local notation "later" => fork room space gs done other active next
local notation "go" => C7DeployedLayout.run L (rows fit M) eps K hp fs seed raw
local notation "slot" => (fun i => space (addr i))
local notation "κ₀" => accumulatorBits p N

/-- Conditional on a restored row and its one observation, execute the
same finite post-return program under the shared-length router. The
external exponent is the original, framed G.3 output. The only changes
outside the embedded bank are the two phase cells at the last commit. -/
theorem deployed (hk : BosBounds.GainBudget eps K) (high : HighRow M)
    (P : Pins s F T Q g) (W : Bus.Wiring F T Q)
    (inst : Installed room later M) (sep : Separate room space active next)
    {j : ℕ} {x : Vec (base d)} (here : atRow j x) (on : On room active next x)
    (live : Live d x) (idle : LowIdle d x) (proj : project space x = wrap v)
    (lenAt : slot s.len = Successor.lane room 2) (lenSafe : Bus.Protected F T Q s.len)
    (accAt : (slot (T .acc)).val = 187)
    (ks : Fin (base d)) (kaddr : ks.val = Successor.B+2+12)
    (apart : ∀ l, space l ≠ ks) (ka : ks ≠ active) (kn : ks ≠ next)
    (kw : x ks = Stack.encode (frame (binary κ₀)))
    (h₀ : Input s F T Q g N b₀ t₀ r bs neg A B acc v)
    {i : ℕ} {q : ℝ} (hr : r < N) (read : Bus.Read p σ r i eps K raw q A B)
    (old : Bus.PartialSum p eps K raw r acc)
    (sg : neg = decide (coefficientInteger (records p eps K m) r < 0))
    (tape : bs = magnitudeBits (F3CoefficientRun.slots p N) (coefficientInteger (records p eps K m) r).natAbs) :
    ∃ k z y,
      let τ := k+2+total
      let accPort := slot (T .acc)
      Transfer s F T Q g N b₀ t₀ r bs neg A B acc v k ∧
      (∀ i < τ, atRow (j+i) ((Groups.run (place space gs))^[i] x)) ∧
      atRow (j+τ) y ∧ History L (rows fit M) eps K hp fs seed raw ∧
      y active = 0 ∧ y next = 1 ∧ y (slot (F (.pc 13))) = 1 ∧
      (∀ l, (∀ h, space h ≠ l) → l ≠ active → l ≠ next → y l = x l) ∧
      ks.val=Successor.B+2+12 ∧ y ks=Stack.encode (frame (binary κ₀)) ∧
      y (Successor.lane room 2)=Stack.encode (frame (m+1).bits.reverse) ∧
      y (slot Q)=Bus.tally (r+1) ∧ accPort.val=187 ∧
      Bus.ReadingError p eps K raw r z ∧
      y accPort = acc + (computedCoeff (records p eps K m) r : ℝ) * z / (2:ℝ)^κ₀ ∧
      Bus.PartialSum p eps K raw (r+1) (y accPort) ∧ |y accPort| ≤ 1/4 ∧
      (r+1=N → |(2:ℝ)^κ₀ * y accPort - bitCode raw| < codeTolerance N) ∧
      ∃ c : ℝ, 0<c ∧ ∀ l, (go (j+τ)).hidden (.inl (C7DeployedLayout.callerAt fit l)) = c*y l := by
  obtain ⟨k,u,z,w,tr,path,early,last,exit,_,_,err,written,part,small,bound⟩ :=
    round P W L.base.reader.base hp hk h₀ hr read old sg tape
  let τ := k+2+total
  have nz : 0<τ := by unfold τ; omega
  have val (l) (hl : l<τ) : Bounded 1 ((Groups.run gs)^[l] (project space x)) ∧
      ((Groups.run gs)^[l] (project space x)) done = 0 := by
    rw [proj]
    exact early l hl
  have top : ((Groups.run gs)^[τ] (project space x)) done = 1 := by
    rw [proj]
    exact exit
  let y := update active next (space done) ((Groups.run (place space gs))^[τ] x)
  obtain ⟨prefixes,endp,eq,off,armed,keep,hist⟩ := Successor.execute room space gs done other
    active next fit M eps K hp fs seed raw hk.1 high inst sep here on live idle nz val top
  have image : project space y = wrap w := by
    apply eq.trans
    rw [proj]
    exact last
  have get (l) : y (slot l) = w l := (congrFun image (addr l)).trans (wrap_read w l)
  refine ⟨k,z (F .y),y,tr,prefixes,endp,hist,off,armed,?_,keep,kaddr,
    (keep _ apart ka kn).trans kw,?_,(get Q).trans path.out.round,accAt,err,?_,?_,?_,?_,
    Deployed.actual_slots fit M eps K hp fs seed raw _ _ endp⟩
  · exact (get _).trans ((path.out.pc _).trans (if_pos rfl))
  · rw [← lenAt,get]
    exact (path.out.preserve lenSafe).trans (tr.len.trans h₀.fresh.len)
  · exact (get _).trans written
  · rw [get]; exact part
  · rw [get]; exact small
  · rw [get]; exact bound

end
end Coconut.F4UniformMomentRun.Reciprocal

namespace Coconut.F4UniformMomentRun.Successor
noncomputable section
open C7SameNetworkBoot C7R9ReadyLayout
open C7R9Tap (base data)
open C7R9Network (Live HighRow)
open F3CoefficientRun.SharedLength (ticks State pass)
open F4ReciprocalBitStream (frame valueLE)
open C7DeployedLayout (History Fits)
open G2DeployedParameters (LowIdle rows Execution)
open ScaleBounds (Bounded)
open Deployed (At)
open ConstantParserPrefixCost (sixPayloads)
open C7RecoveredLengthRecords (payload)
open G5DeployedSetup (Space Reserved fullTable localAt digit)
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
set_option quotPrecheck false


variable {d a r g s h : ℕ} (room : Room d a)
    (stop : Fin a) (core : List (Groups.Group a g)) (later : List (Groups.Group (base d) r))

theorem capacity (room : Room d a) : Space d a :=
  (show C a ≤ C a+2 by omega).trans room

theorem reserve {x : Vec (base d)} (e : Enabled room x) : Reserved x := by
  intro i hi
  rcases hi with h | h
  · have hx : i=lane room 0 := Fin.ext h
    rw [if_pos h,hx,e.one]
  · have hx : i=exitCell d := Fin.ext h
    rw [if_neg (by omega : i.val ≠ 6),hx,e.quiet]

/-- Exact installation of the post-B+1 branch of e125448. The
tag=0 and B+1=0 regions are excluded on every effective step. -/
theorem installed (M : C7R9Network.Program d h s)
    (eq : ∀ x, Groups.run M.next x =
      Groups.run (fullTable (capacity room) stop core (table room later)) x) :
    Installed room later M := by
  intro x live _ en st
  rw [eq x]
  exact G5DeployedSetup.hand_over (capacity room)
    (G5DeployedSetup.arithmetic (capacity room) stop core) (table room later)
    x live (reserve room en) en.active en.setup st.1 st.2

end
end Coconut.F4UniformMomentRun.Successor

namespace Coconut.F4UniformMomentRun.Successor
noncomputable section
open C7SameNetworkBoot C7R9ReadyLayout
open C7R9Tap (base data)
open C7R9Network (Live HighRow)
open F3CoefficientRun.SharedLength (ticks State pass)
open F4ReciprocalBitStream (frame valueLE)
open C7DeployedLayout (History Fits)
open G2DeployedParameters (LowIdle rows Execution)
open ScaleBounds (Bounded)
open Deployed (At)
open ConstantParserPrefixCost (sixPayloads)
open C7RecoveredLengthRecords (payload)
open G5DeployedSetup (Space Reserved fullTable localAt digit)
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
set_option quotPrecheck false

variable {d a r g s : ℕ} (room : Room d a) (stop : Fin a)
  (core : List (Groups.Group a g)) (later : List (Groups.Group (base d) r))
local notation "l" => lane room
open C7FixedTrialToRecords
open G5DeployedSetup (RunOK Outside)
open F3CoefficientRun.SharedLength (groups keep_step)

theorem outside (x : Vec (base d)) : Outside d x (Groups.run (groups l) x) := by
  intro i hi
  have bounds : i.val < C a ∨ C a + 1 < i.val := by
    change i.val < B ∨ readerWidth d ≤ i.val at hi
    have h := room
    unfold Room at h
    unfold C at *
    omega
  have u := (positions room).2.2
  exact keep_step l x i (by intro eq; rw [eq] at bounds;omega)
    (by intro eq; rw [eq] at bounds;omega)

/-- Extend the logical orbit and the exit-safe prefix at once. No
additional assumption on the complex unselected branch is needed. -/
theorem advance (code : List (Groups.Group (base d) s))
    (eq : ∀ x, Groups.run code x =
      Groups.run (fullTable (capacity room) stop core (table room later)) x)
    (v : Vec (base d)) (j : ℕ)
    (ok : RunOK d (Coupled.logical code v) j)
    (en : Enabled room (Coupled.logical code v j))
    {z : List Bool} {n : ℕ} (hz : valueLE z.reverse=n)
    (entry : F3CoefficientRun.SharedLength.Entry l (Coupled.logical code v j) z) :
    let X := Coupled.logical code v
    let k := ticks z
    RunOK d X (j+k) ∧ ∀ i ≤ k, X (j+i) = (pass l)^[i] (X j) := by
  intro X k
  have init := ok.1 j le_rfl
  obtain ⟨valid,box,_,_,_,_⟩ := F3CoefficientRun.SharedLength.run entry init.1.box hz
  have bound (i) (hi : i ≤ k) : Bounded 1 ((pass l)^[i] (X j)) := by
    rcases hi.eq_or_lt with e|e
    · subst i; exact box
    exact (valid i e).1
  have path (i) (hi : i ≤ k) : RunOK d X (j+i) ∧ X (j+i) = (pass l)^[i] (X j) := by
    induction i with
    | zero => exact ⟨ok,rfl⟩
    | succ i ih =>
      have lo : i < k := hi
      obtain ⟨pre,same⟩ := ih lo.le
      obtain ⟨sel,live,_⟩ := preserve room en init.1 init.2.1 i (bound _ lo.le)
      obtain ⟨st,write⟩ := copying room later sel live.box (valid i lo).2
      have act : X (j+(i+1)) = Groups.run (groups l) (X (j+i)) := by
        change Groups.run code (X (j+i)) = _
        rw [same,eq]
        exact (G5DeployedSetup.hand_over (capacity room)
          (G5DeployedSetup.arithmetic (capacity room) stop core) (table room later)
          _ live (reserve room sel) sel.active sel.setup st.1 st.2).trans write
      have out : X (j+(i+1)) = (pass l)^[i+1] (X j) := by
        rw [act,same,Function.iterate_succ_apply']
        rfl
      exact ⟨G5DeployedSetup.extend_ok pre (groups l) act (outside room)
        (show Bounded 1 (X (j+(i+1))) by rw [out];exact bound _ hi),out⟩
  exact ⟨(path k le_rfl).1,fun i hi => (path i hi).2⟩

end
end Coconut.F4UniformMomentRun.Successor

namespace Coconut.F4UniformMomentRun.Successor
noncomputable section
open C7SameNetworkBoot C7R9ReadyLayout
open C7R9Tap (base data)
open C7R9Network (Live HighRow)
open F3CoefficientRun.SharedLength (ticks State pass)
open F4ReciprocalBitStream (frame valueLE)
open C7DeployedLayout (History Fits)
open G2DeployedParameters (LowIdle rows Execution)
open ScaleBounds (Bounded)
open Deployed (At)
open ConstantParserPrefixCost (sixPayloads)
open C7RecoveredLengthRecords (payload)
open G5DeployedSetup (Space Reserved fullTable localAt digit)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
set_option quotPrecheck false

open G2TerminalTransport (BeforeExit Primed)
open C7FixedTrialToRecords
variable {p q h n s : ℕ} {L : NoPELayout.Layout p}
    {D : C7R6SearchBank.Ports q} {work : List (Groups.Group q h)} {m : ℕ}
local notation "d" => (C7R4CommonRead.w m q+4)
variable {code : List (Groups.Group (base (C7R4CommonRead.w m q+4)) s)}
    {fit : Fits (C7R4CommonRead.w m q+4) L}
    {eps K : ℚ} {hp : 0 < eps} (fields : ConstantParserPrefixCost.FixedFields) (σ : ℕ)
    {old : Phys (C7R9Network.width (C7R4CommonRead.w m q+4))} {seed : Phys p} {raw : Fin n → Bool}
    {J t : ℕ} {b c : Bool} {v z : List Bool}
local notation "fs" => sixPayloads fields σ
local notation "net" => C7R9Handoff.program D work m code
local notation "gs" => G2DeployedParameters.rows fit net
local notation "go" => C7DeployedLayout.run L gs eps K hp fs seed raw
local notation "ex" => Execution D work m code fit eps K hp fs old seed raw rfl J t b c v z
local notation "vals" => data n fs rfl b v (c::z)
local notation "X" => Coupled.logical code (packet d vals)
variable {a g r : ℕ} (room : Room (C7R4CommonRead.w m q+4) a)
    (stop : Fin a) (core : List (Groups.Group a g))
    (later : List (Groups.Group (base (C7R4CommonRead.w m q+4)) r))
local notation "cap" => capacity room
local notation "l" => lane room
local notation "after" => table room later
local notation "spec" => (∀ x, Groups.run code x=Groups.run (fullTable cap stop core after) x)
local notation "atRow" => At fit (net) eps K hp fs seed raw


/-- Restrict the G.3 obligation to the native table on the five actual
source words. All selections, idle rows, repeated applications of the
length group and their absolute deployed times are determined here. -/
theorem through (eq : spec) (hk : 0<K) (e : ex) (hn : 0<n) :
    Installed room later (net) ∧ History L gs eps K hp fs seed raw ∧
    ∃ k y, k+1 ≤ 6000*(σ+G5SharpLoadTime.logN n+2)^2 ∧
      valueLE (true::y).reverse = Bus.horizon σ n ∧ valueLE (c::z).reverse=n ∧
      let u := Coupled.logical core (G5DeployedSetup.seed a fields.width σ (c::z)
        (true::y) (payload (n+2)))
      ∀ T : ℕ, 0<T → (∀ i < T, u i stop=0) → u T stop=1 → (∀ i ≤ T, Bounded 1 (u i)) →
        let j := k+3+T
        let τ := ticks (c::z)
        let w := X (j+τ)
        τ ≤ (c::z).length+2 ∧ τ ≤ F3CoefficientRun.Inlet.pre (c::z) ∧
        G5DeployedSetup.RunOK d X (j+τ) ∧
        BeforeExit fit (net) eps K hp fs seed raw (t+2+(j+τ)) ∧
        Primed L (go (t+2+(j+τ))).hidden ∧
        (∀ i ≤ τ, atRow (t+2+j+i) (X (j+i)) ∧ Enabled room (X (j+i)) ∧
          Live d (X (j+i)) ∧ LowIdle d (X (j+i))) ∧
        (∀ i < τ, X (j+i) (l 3)=0) ∧ State l w (c::z) (frame n.bits.reverse) 1 ∧
        w (digit d 18)=Stack.encode (frame (c::z)) ∧
        w (digit d 24)=Stack.encode (frame (true::y)) ∧ w (digit d 26)=Stack.encode (frame []) ∧
        w ∘ localAt cap = u T ∧
        (∀ i : Fin (base d), C a+2 ≤ i.val → w i=0) ∧
        (Router.Seen (l 0) (l 3) 1 later w → Stable room later w →
          atRow (t+2+j+τ+1) (Groups.run later w)) := by
  have inst : Installed room later (net) := installed room stop core later (net) eq
  obtain ⟨hist,k,y,time,V,N,put,throughLocal⟩ :=
    G5DeployedSetup.through_local fields σ cap stop core after eq hk e hn
  refine ⟨inst,hist,k,y,time,V,N,?_⟩
  intro u T pos zero yes box j τ w
  obtain ⟨ok,_,_,same,gate,_,sent,unchanged,tape,_⟩ := throughLocal T pos zero yes box
  obtain ⟨clear,_,signed,cur,budget,round0,_⟩ :=
    G5DeployedSetup.handoff_view cap put unchanged
  obtain ⟨live,low,res⟩ := ok.1 j le_rfl
  have en : Enabled room (X j) := ⟨res _ (Or.inl rfl),gate,sent,res _ (Or.inr rfl)⟩
  have fresh : F3CoefficientRun.SharedLength.Entry l (X j) (c::z) :=
    ⟨en.one,cur,clear _ (show C a ≤ C a from le_rfl),clear _ (show C a ≤ C a+1 by omega)⟩
  obtain ⟨path,steps⟩ := advance room stop core later code eq (packet d vals) j ok en N fresh
  obtain ⟨cert,primed⟩ := G2TerminalTransport.before_caller hk e (j+τ)
    (fun i hi => (path.1 i hi).1) path.2
  obtain ⟨size,charge,trace,early,out,keep,word,_,next⟩ := copy_length room later fit (net)
    eps K hp fs seed raw hk (C7R9Handoff.high D work m code) inst (j:=t+2+j)
    (same j le_rfl).2 en live low N signed fresh.cursor fresh.shared fresh.stop
  have tail : w = (pass l)^[τ] (X j) := steps _ le_rfl
  have saved (i : Fin (base d)) (hi : i.val<C a ∨ C a+1 < i.val) : w i=X j i := by
    have idx := (positions room).2.2
    rw [tail]
    exact keep i (by intro h; rw [h] at hi;omega) (by intro h; rw [h] at hi;omega)
  refine ⟨size,charge,path,cert,primed,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    rw [steps i hi]
    exact trace i hi
  · intro i hi
    rw [steps i hi.le]
    exact early i hi
  · rw [tail];exact out
  · rw [tail];exact word
  · exact (saved _ (Or.inl (by change 58<C a;unfold C B;omega))).trans budget
  · exact (saved _ (Or.inl (by change 60<C a;unfold C B;omega))).trans round0
  · apply Eq.trans _ (tape T le_rfl)
    funext i
    exact saved (localAt cap i) (Or.inl (by change B+2+i.val < B+2+a;omega))
  · intro i hi
    exact (saved i (Or.inr (by omega))).trans (clear i (show C a ≤ i.val by omega))
  · rw [tail];exact next

end
end Coconut.F4UniformMomentRun.Successor

namespace Coconut.F4UniformMomentRun.Successor
noncomputable section
open C7SameNetworkBoot C7R9ReadyLayout
open C7R9Tap (base data)
open C7R9Network (Live HighRow)
open F3CoefficientRun.SharedLength (ticks State pass)
open F4ReciprocalBitStream (frame valueLE)
open C7DeployedLayout (History Fits)
open G2DeployedParameters (LowIdle rows Execution)
open ScaleBounds (Bounded)
open Deployed (At)
open ConstantParserPrefixCost (sixPayloads)
open C7RecoveredLengthRecords (payload)
open G5DeployedSetup (Space Reserved fullTable localAt digit)
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
set_option quotPrecheck false

open C7DeployedLayout (move push callerAt push_off push_image)
open C7R9Network (stored)
open G5DeployedSetup (RunOK)
variable {d p h s : ℕ} {L : NoPELayout.Layout p}
  (fit : Fits d L) (M : C7R9Network.Program d h s)

def physical (x : Vec (base d)) := push (move fit) (stored d x 0)

theorem unit_at (x : Vec (base d)) (i : Fin 17) :
    physical fit x (Initialization.slot L.base i) =
      x (Initialization.slot (C7SameNetworkBoot.layout d).base i) := by
  let q := Initialization.slot (C7SameNetworkBoot.layout d).base i
  have e : callerAt fit q = Initialization.slot L.base i := by
    apply Fin.ext
    rw [C7DeployedLayout.callerAt_val]
    change C7DeployedLayout.address L i.val=i.val
    rw [C7DeployedLayout.address,if_pos (by omega)]
  rw [physical,←e,callerAt,push_image]
  exact C7R9Network.lower x 0 q

theorem physical_box {x : Vec (base d)} (box : Bounded 1 x) :
    Bounded 1 (physical fit x) := by
  intro j
  by_cases h : ∃ i, move fit i=j
  · obtain ⟨i,rfl⟩ := h
    rw [physical,push_image,C7R9Network.no_scratch]
    refine Fin.addCases (m:=base d) (n:=base d+(base d+C7R9Outer.pad (base d))) ?_ ?_ i
    · intro l
      rw [Fin.append_left]
      exact box l
    intro l
    simp
  rw [physical,push_off _ _ _ h]
  norm_num

def Frame (x : Vec (base d)) :=
  Initialization.Ready L.base (physical fit x) ∧
    physical fit x (Initialization.slot L.base 0) = 1 ∧
    Bounded 1 (physical fit x) ∧ physical fit x (Initialization.slot L.base 9) = 0

theorem frame_of {x : Vec (base d)} (live : Live d x) (res : Reserved x) :
    Frame fit x := by
  have q := C7DeployedLayout.quiet_stored d x 0 live.ready live.idle
  have hidden := C7DeployedLayout.idle fit (stored d x 0) q.1 q.2
  refine ⟨hidden.1,?_,physical_box fit live.box,hidden.2⟩
  rw [unit_at,←live.ready.2]
  exact res _ (Or.inl rfl)

/-- On ordinary rows, the logical norm and unit bound are prior to any
output-layer rescaling. The full G+5 list maps the unit to the unit. -/
theorem frame_step (high : HighRow M) {x y : Vec (base d)}
    (live : Live d x) (idle : LowIdle d x) (res : Reserved x)
    (eq : Groups.run M.next x=y) (out : Live d y) (keep : Reserved y) :
    Frame fit x ∧ Frame fit y ∧
    Groups.run (rows fit M) (physical fit x) = physical fit y ∧
    Groups.run (rows fit M) (physical fit x) (Initialization.slot L.base 0)=1 := by
  have action : Groups.run (C7R9Network.rows M) (stored d x 0) = stored d y 0 := by
    rw [←eq]
    exact C7R9Join.active _ _ _ _ _ _ _ _ live.pc (by simpa using live.box) (high x live.clear)
  have e : Groups.run (rows fit M) (physical fit x) = physical fit y := by
    erw [physical,physical,G2DeployedParameters.rows_idle fit M _
      ((G2DeployedParameters.low_stored_iff d x 0).mpr idle),action]
  exact ⟨frame_of fit live res,frame_of fit out keep,e,
    (congrFun e _).trans (frame_of fit out keep).2.1⟩

open G2TargetPrefix (fullRows)
variable (H : ℕ) {n : ℕ} (eps K : ℚ) (hp : 0<eps) (fs : List (List Bool)) (seed : Phys p)
    (raw : Fin n → Bool)

/-- Always refer to the run with its reserved groups and its own KV. -/
def AtH (j : ℕ) (x : Vec (base d)) :=
  ∃ c : ℝ, 0<c ∧
    (C7DeployedLayout.run L (fullRows H fit M) eps K hp fs seed raw j).hidden =
      c • pair (physical fit x)

theorem ordinaryH (hk : 0<K) (high : HighRow M) {j : ℕ} {x : Vec (base d)}
    (here : AtH fit M H eps K hp fs seed raw j x)
    (live : Live d x) (idle : LowIdle d x) :
    AtH fit M H eps K hp fs seed raw (j+1) (Groups.run M.next x) := by
  have q := C7DeployedLayout.quiet_stored d x 0 live.ready live.idle
  obtain ⟨ready,zero⟩ := C7DeployedLayout.idle fit (stored d x 0) q.1 q.2
  have act := C7DeployedLayout.physical_step L (fullRows H fit M) eps K hp fs seed raw hk j
    (physical fit x) here ready zero
  have action : Groups.run (C7R9Network.rows M) (stored d x 0) = stored d (Groups.run M.next x) 0 :=
    C7R9Join.active _ _ _ _ _ _ _ _ live.pc (by simpa using live.box) (high x live.clear)
  erw [G2TargetPrefix.full_run,physical,G2DeployedParameters.rows_idle fit M _
    ((G2DeployedParameters.low_stored_iff d x 0).mpr idle),action] at act
  exact act

end
end Coconut.F4UniformMomentRun.Successor

namespace Coconut.F4UniformMomentRun.Successor
noncomputable section
open C7SameNetworkBoot C7R9ReadyLayout
open C7R9Tap (base data)
open C7R9Network (Live HighRow)
open F3CoefficientRun.SharedLength (ticks State pass)
open F4ReciprocalBitStream (frame valueLE)
open C7DeployedLayout (History Fits)
open G2DeployedParameters (LowIdle rows Execution)
open ScaleBounds (Bounded)
open Deployed (At)
open ConstantParserPrefixCost (sixPayloads)
open C7RecoveredLengthRecords (payload)
open G5DeployedSetup (Space Reserved fullTable localAt digit)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
set_option quotPrecheck false

open G2TerminalTransport (BeforeExit Primed)
open C7FixedTrialToRecords
variable {p q h n s : ℕ} {L : NoPELayout.Layout p}
    {D : C7R6SearchBank.Ports q} {work : List (Groups.Group q h)} {m : ℕ}
local notation "d" => (C7R4CommonRead.w m q+4)
variable {code : List (Groups.Group (base (C7R4CommonRead.w m q+4)) s)}
    {fit : Fits (C7R4CommonRead.w m q+4) L}
    {eps K : ℚ} {hp : 0 < eps} (fields : ConstantParserPrefixCost.FixedFields) (σ : ℕ)
    {old : Phys (C7R9Network.width (C7R4CommonRead.w m q+4))} {seed : Phys p} {raw : Fin n → Bool}
    {J t : ℕ} {b c : Bool} {v z : List Bool}
local notation "fs" => sixPayloads fields σ
local notation "net" => C7R9Handoff.program D work m code
local notation "gs" => G2DeployedParameters.rows fit net
local notation "go" => C7DeployedLayout.run L gs eps K hp fs seed raw
local notation "ex" => Execution D work m code fit eps K hp fs old seed raw rfl J t b c v z
local notation "vals" => data n fs rfl b v (c::z)
local notation "X" => Coupled.logical code (packet d vals)
variable {a g r : ℕ} (room : Room (C7R4CommonRead.w m q+4) a)
    (stop : Fin a) (core : List (Groups.Group a g))
    (later : List (Groups.Group (base (C7R4CommonRead.w m q+4)) r))
local notation "cap" => capacity room
local notation "l" => lane room
local notation "after" => table room later
local notation "spec" => (∀ x, Groups.run code x=Groups.run (fullTable cap stop core after) x)
local notation "atRow" => At fit (net) eps K hp fs seed raw

open G2TargetPrefix (Before fullRows Publication)
variable (H : ℕ)

theorem target (eq : spec) (hk : 0<K)
    (e : Publication H D work m code fit eps K hp fs old seed raw rfl J t b c v z)
    (hn : 0<n) :
    ∃ k y, k+1 ≤ 6000*(σ+G5SharpLoadTime.logN n+2)^2 ∧
      valueLE (true::y).reverse = Bus.horizon σ n ∧ valueLE (c::z).reverse=n ∧
      let u := Coupled.logical core (G5DeployedSetup.seed a fields.width σ (c::z)
        (true::y) (payload (n+2)))
      ∀ T : ℕ, 0<T → (∀ i < T, u i stop=0) → u T stop=1 → (∀ i ≤ T, Bounded 1 (u i)) →
        let j := k+3+T
        let τ := ticks (c::z)
        let w := X (j+τ)
        τ ≤ F3CoefficientRun.Inlet.pre (c::z) ∧
        Before H fit (net) eps K hp fs seed raw (t+2+(j+τ)) ∧
        (∀ i ≤ τ, AtH fit (net) H eps K hp fs seed raw (t+2+j+i) (X (j+i)) ∧
          Frame fit (X (j+i)) ∧ Enabled room (X (j+i)) ∧ Live d (X (j+i)) ∧ LowIdle d (X (j+i))) ∧
        State l w (c::z) (frame n.bits.reverse) 1 ∧
        w (digit d 18)=Stack.encode (frame (c::z)) ∧
        w (digit d 24)=Stack.encode (frame (true::y)) ∧ w (digit d 26)=Stack.encode (frame []) ∧
        w ∘ localAt cap = u T ∧
        (∀ i : Fin (base d), C a+2 ≤ i.val → w i=0) ∧
        (Router.Seen (l 0) (l 3) 1 later w → Stable room later w →
          AtH fit (net) H eps K hp fs seed raw (t+2+j+τ+1) (Groups.run later w)) := by
  have reference : ex := G2DeployedParameters.execute D work m code fit eps K hp fs old seed raw
    rfl J t b c v z hk e.reference
  obtain ⟨inst,_,k,y,limit,V,N,walk⟩ := through fields σ room stop core later eq hk reference hn
  refine ⟨k,y,limit,V,N,?_⟩
  intro u T pos zero yes box j τ w
  obtain ⟨_,len,path,_,_,trace,_,record,word,budget,round0,tape,clear,_⟩ := walk T pos zero yes box
  have ready := fun i hi => (path.1 i hi).1
  have pre := (G2TargetPrefix.continue_caller H hk reference (j+τ) ready path.2).1
  have window := G2TargetPrefix.caller_path hk reference (j+τ) ready path.2
  have actual (i : ℕ) (hi : i≤τ) : AtH fit (net) H eps K hp fs seed raw (t+2+j+i) (X (j+i)) :=
    (G2TargetPrefix.mirror_on H fit (net) eps K hp fs seed raw hk window (t+2+j+i)
      (by omega)).transfer (trace i hi).1
  refine ⟨len,pre,?_,record,word,budget,round0,tape,clear,?_⟩
  · intro i hi
    obtain ⟨_,on,live,idle⟩ := trace i hi
    exact ⟨actual i hi,frame_of fit live (reserve room on),on,live,idle⟩
  · intro seen stable
    obtain ⟨_,on,live,idle⟩ := trace τ le_rfl
    obtain ⟨st,action⟩ := dispatch room later on live.box record.stop seen stable
    have move := ordinaryH fit (net) H eps K hp fs seed raw hk (C7R9Handoff.high D work m code)
      (actual τ le_rfl) live idle
    rw [inst _ live idle on st,action] at move
    exact move

end
end Coconut.F4UniformMomentRun.Successor

namespace Coconut.F4UniformMomentRun.Successor
noncomputable section
open C7SameNetworkBoot C7R9ReadyLayout
open C7R9Tap (base data)
open C7R9Network (Live HighRow)
open F3CoefficientRun.SharedLength (ticks State pass)
open F4ReciprocalBitStream (frame valueLE)
open C7DeployedLayout (History Fits)
open G2DeployedParameters (LowIdle rows Execution)
open ScaleBounds (Bounded)
open Deployed (At)
open ConstantParserPrefixCost (sixPayloads)
open C7RecoveredLengthRecords (payload)
open G5DeployedSetup (Space Reserved fullTable localAt digit)
set_option maxHeartbeats 670000
set_option maxRecDepth 8000
set_option quotPrecheck false

open G2TargetPrefix (Before Fixed WithPrefix Publication fullRows)
open C7R7BinaryPublish (rawWidth nativeBody radius)
open C7R6ThresholdProgram (program)
open C7R7ThresholdNative (entry inputPort outputPort)
open C7R6Recirculate (ports)
open C7R7Loader (publicationCoefficient)
open G2DeployedParameters (groups gain config Frozen Costs)
open ConstantParserPrefixCost (parserTicks)
open C7R6StackTable (Program)
open C7FixedTrialToRecords
open G2TerminalTransport (BeforeExit Primed)
variable {q k : ℕ} (prog : Program q 2 k) (st : Fin q) (pin pout : Fin k)
local notation "body" => nativeBody prog st pin pout
local notation "work" => C7R8Retire.rows body radius

/-- G.3's remaining interface is an ordinary finite-table theorem on
its own local bank. No post-prefill trace or global selector is supplied.
The table and both widths are chosen before the raw input. -/
def Source : Prop := ∀ (H m a g r s : ℕ) (room : Room (rawWidth q k m+4) a)
    (stop : Fin a) (core : List (Groups.Group a g))
    (later : List (Groups.Group (base (rawWidth q k m+4)) r))
    (code : List (Groups.Group (base (rawWidth q k m+4)) s))
    (_ : ∀ x, Groups.run code x=Groups.run (fullTable (capacity room) stop core (table room later)) x)
    {p : ℕ} (L : NoPELayout.Layout p) (fit : Fits (rawWidth q k m+4) L)
    (eps : ℚ) (hp : 0 < eps) (costs : Costs),
    let d := rawWidth q k m+4
    let M := C7R9Handoff.program (ports body) work m code
    let P := config costs p (H+groups M) eps
    let G : ℚ := gain eps
    Fixed H fit M eps hp costs ∧ HighRow M ∧ BosBounds.GainBudget eps G ∧ Installed room later M ∧
    ∀ (seed : Phys p) (n : ℕ) (raw : Fin n → Bool), 0<n →
      ∃ t b c v z j y,
        let values := data n P.payloads rfl b v (c::z)
        let X := Coupled.logical code (packet d values)
        let u := Coupled.logical core (G5DeployedSetup.seed a P.fields.width P.sigma
          (c::z) (true::y) (payload (n+2)))
        Publication H (ports body) work m code fit eps G hp P.payloads 0 seed raw rfl
          publicationCoefficient t b c v z ∧
        History L (fullRows H fit M) eps G hp P.payloads seed raw ∧
        valueLE (c::z).reverse = n ∧ valueLE (true::y).reverse = Bus.horizon P.sigma n ∧
        (n=1 → t=parserTicks P.payloads) ∧
        j+1 ≤ 6000*(P.sigma+G5SharpLoadTime.logN n+2)^2 ∧
        ∀ T : ℕ, 0<T → (∀ i < T, u i stop=0) → u T stop=1 → (∀ i≤T, Bounded 1 (u i)) →
          let τ := ticks (c::z)
          let h := j+3+T
          let w := X (h+τ)
          let f := t+2+(h+τ)
          τ ≤ F3CoefficientRun.Inlet.pre (c::z) ∧
          Before H fit M eps G hp P.payloads seed raw f ∧
          Frame fit w ∧
          AtH fit M H eps G hp P.payloads seed raw f w ∧
          Enabled room w ∧ Live d w ∧ LowIdle d w ∧
          State (lane room) w (c::z) (frame n.bits.reverse) 1 ∧
          w (digit d 18)=Stack.encode (frame (c::z)) ∧
          w (digit d 24)=Stack.encode (frame (true::y)) ∧ w (digit d 26)=Stack.encode (frame []) ∧
          w ∘ localAt (capacity room) = u T ∧
          (∀ i : Fin (base d), C a+2 ≤ i.val → w i=0) ∧
          (Router.Seen (lane room 0) (lane room 3) 1 later w → Stable room later w →
            AtH fit M H eps G hp P.payloads seed raw (f+1) (Groups.run later w))

theorem source_of (root : WithPrefix prog st pin pout) : Source prog st pin pout := by
  intro H m a g r s room stop core later code eqCode p L fit eps hp costs d M P G
  obtain ⟨frozen,receipt⟩ := root H m s code L fit eps hp costs
  have high : HighRow M := C7R9Handoff.high (ports body) work m code
  have good := G2DeployedParameters.gain_bos eps hp
  refine ⟨frozen,high,good,installed room stop core later M eqCode,?_⟩
  intro seed n raw hn
  obtain ⟨t,b,c,v,z,ex,_,_,_,short,_⟩ := receipt 0 seed n raw
  obtain ⟨j,y,time,V,N,run⟩ :=
    target P.fields P.sigma room stop core later H eqCode good.1 ex hn
  refine ⟨t,b,c,v,z,j,y,ex,ex.history,N,V,fun one => short one.le,time,?_⟩
  intro T pos off on box τ h w f
  obtain ⟨clock,pre,trace,shared,word,budget,round0,tape,zero,follow⟩ :=
    run T pos off on box
  obtain ⟨atW,primed,enabled,live,idle⟩ := trace τ le_rfl
  have eq : f=t+2+h+τ := (Nat.add_assoc _ _ _).symm
  refine ⟨clock,pre,primed,?_,enabled,live,idle,shared,word,budget,round0,tape,zero,?_⟩
  · rw [eq]; exact atW
  · rw [eq]; exact follow

theorem from_raw : Source program entry inputPort outputPort :=
  source_of program entry inputPort outputPort G2TargetPrefix.from_empty_kv_with

end
end Coconut.F4UniformMomentRun.Successor

namespace Coconut.F4UniformMomentRun.Successor
noncomputable section
open C7SameNetworkBoot C7R9ReadyLayout
open C7R9Tap (base)
open C7R9Network (Live HighRow)
open PostC7BudgetSetup.BudgetTape (W)
open F3CoefficientRun.SharedLength
open F4ReciprocalBitStream (frame valueLE)
open C7DeployedLayout (History Fits)
open G2DeployedParameters (LowIdle rows)
open ScaleBounds (Bounded)
open Deployed (At)
set_option maxHeartbeats 900000
set_option maxRecDepth 7000
set_option quotPrecheck false
variable {d a s : ℕ}

open FiniteCircuit F4FixedFeedbackSchedule
open Bus.Wide (place project Apart unchanged project_at)
variable (room : Room d a)
local notation "l" => lane room
variable {m f : ℕ} (space : Fin m ↪ Fin (base d))
  (core : List (Groups.Group m f)) (stop : Fin m) (other : List (Groups.Group (base d) s))
  (active next : Fin (base d))



open Bus.Wide (enable)
structure Phase (a : ℕ) (i : Fin (base d)) : Prop where
  lo : C a + 2 ≤ i.val
  hi : i.val < readerWidth d

/-- State *after* the selection changes. The marker cells lie above
the length copy, distinct from the control and the search bank. -/
theorem resume {x y : Vec (base d)} (u : Phase a active) (v : Phase a next)
    (prev : On room active next x) (live : Live d x) (idle : LowIdle d x)
    (off : y active = 0) (on : y next = 1)
    (save : ∀ i, i ≠ active → i ≠ next → y i = x i) :
    Enabled room y ∧ y (l 3) = 1 ∧ Live d y ∧ LowIdle d y := by
  have same (i : Fin (base d)) (hi : i.val ≤ C a+1 ∨ readerWidth d ≤ i.val) :
      y i = x i := by
    have ua := u.lo
    have ub := u.hi
    have va := v.lo
    have vb := v.hi
    exact save i (by intro e;rw [e] at hi;omega) (by intro e;rw [e] at hi;omega)
  have low (i : Fin (base d)) (hi : i.val ≤ 205) : y i = x i :=
    same i (Or.inl (by unfold C B;omega))
  have pc (i) : y (control d i) = x (control d i) :=
    low _ (by change 25+i.val ≤ 205; omega)
  have front (i : Fin 17) : y (Initialization.slot (C7SameNetworkBoot.layout d).base i) =
      x (Initialization.slot (C7SameNetworkBoot.layout d).base i) :=
    low _ (by change i.val ≤ 205;omega)
  refine ⟨⟨(low _ (show (6:ℕ) ≤ 205 by decide)).trans prev.en.one,
    (same _ (Or.inl ?_)).trans prev.en.active,(same _ (Or.inl ?_)).trans prev.en.setup,
    (low _ (show (205:ℕ) ≤ 205 by decide)).trans prev.en.quiet⟩,
    (same _ (Or.inl (show C a+1 ≤ C a+1 from le_rfl))).trans prev.shared,
    Deployed.as_live ?_,fun i hi hu => (front i).trans (idle i hi hu)⟩
  · change 206+W+1 ≤ C a+1; unfold C B;omega
  · change B+1 ≤ C a+1; unfold C;omega
  · have z := Deployed.as_idle live
    refine ⟨⟨fun i hi => (low i (by omega)).trans (z.ready.1 i hi),?_⟩,
      (front _).trans z.idle,?_,?_,?_⟩
    · rw [front,front,z.ready.2]
    · simpa only [enable,dot_add,dot_basis,pc] using z.enabled
    · intro i
      by_cases ha : i=active
      · rw [ha,off];norm_num
      by_cases hb : i=next
      · rw [hb,on];norm_num
      rw [save i ha hb]
      exact z.box i
    · intro i
      exact (same _ (Or.inr (by change readerWidth d ≤ readerWidth d + i.val;omega))).trans (z.clear i)

end
end Coconut.F4UniformMomentRun.Successor

namespace Coconut.F4UniformMomentRun.Successor
noncomputable section
open C7SameNetworkBoot C7R9ReadyLayout
open C7R9Tap (base)
open C7R9Network (Live HighRow)
open PostC7BudgetSetup.BudgetTape (W)
open F3CoefficientRun.SharedLength
open F4ReciprocalBitStream (frame valueLE)
open C7DeployedLayout (History Fits)
open G2DeployedParameters (LowIdle rows)
open ScaleBounds (Bounded)
open Deployed (At)
set_option maxHeartbeats 900000
set_option maxRecDepth 7000
set_option quotPrecheck false
variable {d a s : ℕ}

open FiniteCircuit F4FixedFeedbackSchedule
open Bus.Wide (place project Apart unchanged project_at)
variable (room : Room d a)
local notation "l" => lane room
variable {m f : ℕ} (space : Fin m ↪ Fin (base d))
  (core : List (Groups.Group m f)) (stop : Fin m) (other : List (Groups.Group (base d) s))
  (active next : Fin (base d))


variable {p n r h : ℕ} {L : NoPELayout.Layout p} (H : ℕ) (fit : Fits d L)
  (M : C7R9Network.Program d r h) (eps K : ℚ) (hp : 0 < eps) (fs : List (List Bool))
  (seed : Phys p) (raw : Fin n → Bool)
local notation "atRow" => AtH fit M H eps K hp fs seed raw
local notation "rest" => fork room space core stop other active next
variable {x : Vec (base d)}
local notation "Y" => (fun j => (Groups.run (place space core))^[j] x)
local notation "result" => update active next (space stop)

theorem actualH {j : ℕ} (here : atRow j x) :
    ∃ b : ℝ, 0 < b ∧ ∀ i,
      (C7DeployedLayout.run L (G2TargetPrefix.fullRows H fit M) eps K hp fs seed raw j).hidden
        (.inl (C7DeployedLayout.callerAt fit i)) = b * x i := by
  obtain ⟨b,pos,entry⟩ := here
  refine ⟨b,pos,fun i => ?_⟩
  simp only [entry,Pi.smul_apply,smul_eq_mul,pair_inl,physical,C7DeployedLayout.callerAt,
    C7DeployedLayout.push_image]
  exact congrArg (b * ·) (C7R9Network.lower x 0 i)

def Regular (x : Vec (base d)) :=
  Frame fit x ∧ Enabled room x ∧ x (l 3) = 1 ∧ Live d x ∧ LowIdle d x

/-- The general transport lemma needs only a predicate on the *local*
instruction sequence, proved below from the start records. The outer
selection and all physical rows follow by induction. -/
theorem executeH (hk : 0<K) (high : HighRow M) (inst : Installed room rest M)
    (sep : Separate room space active next) (A : Phase a active) (N : Phase a next)
    {j : ℕ} (here : atRow j x) (on : On room active next x) (live : Live d x) (idle : LowIdle d x)
    {k : ℕ} (nz : 0<k)
    (valid : ∀ i < k, let y := (Groups.run core)^[i] (project space x)
      Bounded 1 y ∧ y stop = 0)
    (box : Bounded 1 ((Groups.run core)^[k] (project space x)))
    (done : (Groups.run core)^[k] (project space x) stop = 1) :
    let w := result (Y k)
    (∀ i < k, atRow (j+i) (Y i) ∧ Regular room fit (Y i) ∧
      Groups.run (G2TargetPrefix.fullRows H fit M) (physical fit (Y i))
        (Initialization.slot L.base 0)=1) ∧
    atRow (j+k) w ∧ Regular room fit w ∧
    project space w = (Groups.run core)^[k] (project space x) ∧
    w active = 0 ∧ w next = 1 ∧
    (∀ t, (∀ i, space i ≠ t) → t ≠ active → t ≠ next → w t = x t) ∧
    History L (G2TargetPrefix.fullRows H fit M) eps K hp fs seed raw := by
  intro w
  have validRow (i) (hi : i ≤ k) : Live d (Y i) ∧ LowIdle d (Y i) ∧ On room active next (Y i) := by
    have bounded : Bounded 1 ((Groups.run core)^[i] (project space x)) := by
      rcases hi.eq_or_lt with e|e
      · subst i;exact box
      exact (valid i e).1
    have lve := Deployed.as_live (Bus.Wide.idle_of_project space core x sep.sep
      (Deployed.as_idle live) i bounded)
    have clk : LowIdle d (Y i) := by
      intro q lo hu
      exact (unchanged space core x i _ (sep.sep.front _ q.isLt)).trans (idle q lo hu)
    have still : On room active next (Y i) :=
      ⟨⟨(unchanged space core x i _ (sep.sep.front _ (show (6:ℕ)<17 by decide))).trans on.en.one,
          (unchanged space core x i _ sep.enabled).trans on.en.active,
          (unchanged space core x i _ sep.setup).trans on.en.setup,
          (unchanged space core x i _ sep.exit).trans on.en.quiet⟩,
        (unchanged space core x i _ sep.copy).trans on.shared,
        (unchanged space core x i _ sep.start).trans on.yes,
        (unchanged space core x i _ sep.done).trans on.no⟩
    exact ⟨lve,clk,still⟩
  have changeRow (i) (hi : i<k) : Groups.run M.next (Y i)=result (Y (i+1)) := by
    obtain ⟨lve,clk,still⟩ := validRow i hi.le
    obtain ⟨stable,eq⟩ := selected room space core stop other active next sep still lve.box
    have inc : Y (i+1) = Groups.run (place space core) (Y i) :=
      Function.iterate_succ_apply' (Groups.run (place space core)) i x
    rw [inst _ lve clk still.en stable,eq,committed,inc]
  have step (i) (hi : i < k) (prev : atRow (j+i) (Y i)) :
      atRow (j+(i+1)) (result (Y (i+1))) := by
    obtain ⟨lve,clk,_⟩ := validRow i hi.le
    rw [←changeRow i hi]
    exact ordinaryH fit M H eps K hp fs seed raw hk high prev lve clk
  have trace (i) (hi : i<k) : atRow (j+i) (Y i) := by
    induction i with
    | zero => exact here
    | succ i ih =>
      have hm : i < k := by omega
      have cur := step i hm (ih hm)
      have wait : Y (i+1) (space stop) = 0 :=
        (congrFun (project_at space core x (i+1)) stop).trans (valid _ hi).2
      rw [keep_high active (space stop) next ((unchanged space core x (i+1) _ sep.done).trans on.no) wait] at cur
      exact cur
  have last : Y k (space stop) = 1 := (congrFun (project_at space core x k) stop).trans done
  have saved (t) (ha : t ≠ active) (hn : t ≠ next) : w t = Y k t := by
    simp only [w,update,if_neg ha,if_neg hn]
  have down : w active=0 := by
    have eq : Y k active = 1 := (unchanged space core x k _ sep.start).trans on.yes
    simp [w,update,eq,last]
  have up : w next=1 := by simp [w,update,sep.disjoint.symm,last]
  obtain ⟨fin,idle',switch⟩ := validRow k le_rfl
  obtain ⟨en,shared,final,quiet⟩ := resume room active next A N switch fin idle' down up saved
  refine ⟨?_,?_,⟨frame_of fit final (reserve room en),en,shared,final,quiet⟩,?_,down,up,
    fun t hs ha hn => (saved t ha hn).trans (unchanged space core x k t hs),
    C7DeployedLayout.history _ _ _ _ _ _ _ _⟩
  · intro i hi
    obtain ⟨lve,clk,still⟩ := validRow i hi.le
    refine ⟨trace i hi,⟨frame_of fit lve (reserve room still.en),still.en,still.shared,lve,clk⟩,?_⟩
    rw [G2TargetPrefix.full_run]
    have out : Live d (result (Y (i+1))) ∧ Enabled room (result (Y (i+1))) := by
      rcases (show i+1 ≤ k from hi).eq_or_lt with e|e
      · rw [e]
        exact ⟨final,en⟩
      have wait : Y (i+1) (space stop) = 0 :=
        (congrFun (project_at space core x (i+1)) stop).trans (valid _ e).2
      obtain ⟨v,_,ctrl⟩ := validRow _ e.le
      rw [keep_high active (space stop) next ctrl.no wait]
      exact ⟨v,ctrl.en⟩
    exact (frame_step fit M high lve clk (reserve room still.en) (changeRow i hi)
      out.1 (reserve room out.2)).2.2.2
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero nz.ne'
    exact step i (by omega) (trace i (by omega))
  · apply Eq.trans _ (project_at space core x k)
    funext i
    exact saved _ (sep.start i) (sep.done i)

end
end Coconut.F4UniformMomentRun.Successor

namespace Coconut.F4UniformMomentRun.Reciprocal
noncomputable section
open F4FixedFeedbackSchedule F4FixedFeedbackSchedule.CallerBank
open F4ClippedRatio (workBits rounds)
open ScaleBounds (Bounded)
open DecodePrecisionSchedule (queryBits)
open G5SharpLoadTime (ratioBits ratioRounds)
open F4ReciprocalTape (Sources Fresh digits prepare release orbit released Result)
open FiniteCircuit (basis dot)
set_option quotPrecheck false
set_option maxRecDepth 8000
set_option maxHeartbeats 650000
variable {a : ℕ} {e : F4ReciprocalTape.Layout a}
  {F : Layout a} {T : Term.Layout a} {Q g : Fin a} {s : Sources e}
  {v : Vec a} {n b t r k : ℕ} {bs : List Bool} {neg : Bool} {A B acc : ℝ}

open DecodePrecisionSchedule (accumulatorBits)
open ComputedMomentAccumulator (computedCoeff)
open GeneratedLoaderMomentRecords (records)
open F1ReturnToNextRequest (coefficientInteger magnitudeBits)
open BaseFourCodeInit (bitCode codeTolerance)
open G5SharpLoadTime (scan)
variable {p σ m : ℕ}
local notation "N" => (m+1)
local notation "b₀" => Bus.budget p σ N
local notation "t₀" => queryBits p N
local notation "u₀" => ratioBits p σ N
local notation "ds" => digits N u₀
local notation "total" => Bus.duration p σ N ds bs
local notation "src" => deliver s F g v k
local notation "steps" => run s F T Q g v

open C7R9Tap (base)
open C7R9Network (Live HighRow)
open C7DeployedLayout (History Fits)
open G2DeployedParameters (LowIdle rows)
open Bus.Wide (place project)
open Successor (Room Separate Installed On fork update)
open Deployed (At)
open F4ReciprocalBitStream (frame)
open ConstantParserPrefixCost (binary)

variable {d h f w₀ outWidth : ℕ} {L : NoPELayout.Layout p} (H : ℕ) (fit : Fits d L)
  (M : C7R9Network.Program d f h) (eps K : ℚ) (hp : 0 < eps) (fs : List (List Bool))
  (seed : Phys p) (raw : Fin (m+1) → Bool)
  (room : Room d w₀) (space : Fin (a+2+2+2) ↪ Fin (base d))
  (other : List (Groups.Group (base d) outWidth)) (active next : Fin (base d))

local notation "atRow" => Successor.AtH fit M H eps K hp fs seed raw
local notation "gs" => table s F T Q g
local notation "done" => addr (F (.pc 13))
local notation "later" => fork room space gs done other active next
local notation "go" => C7DeployedLayout.run L (G2TargetPrefix.fullRows H fit M) eps K hp fs seed raw
local notation "slot" => (fun i => space (addr i))
local notation "κ₀" => accumulatorBits p N

/-- Conditional on a restored row and its one observation, execute the
same finite post-return program under the shared-length router. The
external exponent is the original, framed G.3 output. The only changes
outside the embedded bank are the two phase cells at the last commit. -/
theorem deployedH (hk : BosBounds.GainBudget eps K) (high : HighRow M)
    (P : Pins s F T Q g) (W : Bus.Wiring F T Q)
    (inst : Installed room later M) (sep : Separate room space active next)
    (act : Successor.Phase w₀ active) (nxt : Successor.Phase w₀ next)
    {j : ℕ} {x : Vec (base d)} (here : atRow j x) (on : On room active next x)
    (live : Live d x) (idle : LowIdle d x) (proj : project space x = wrap v)
    (lenAt : slot s.len = Successor.lane room 2) (lenSafe : Bus.Protected F T Q s.len)
    (accAt : (slot (T .acc)).val = 187)
    (ks : Fin (base d)) (kaddr : ks.val = Successor.B+2+12)
    (apart : ∀ l, space l ≠ ks) (ka : ks ≠ active) (kn : ks ≠ next)
    (kw : x ks = Stack.encode (frame (binary κ₀)))
    (h₀ : Input s F T Q g N b₀ t₀ r bs neg A B acc v)
    {i : ℕ} {q : ℝ} (hr : r < N) (read : Bus.Read p σ r i eps K raw q A B)
    (old : Bus.PartialSum p eps K raw r acc)
    (sg : neg = decide (coefficientInteger (records p eps K m) r < 0))
    (tape : bs = magnitudeBits (F3CoefficientRun.slots p N) (coefficientInteger (records p eps K m) r).natAbs) :
    ∃ k z y,
      let τ := k+2+total
      let accPort := slot (T .acc)
      Transfer s F T Q g N b₀ t₀ r bs neg A B acc v k ∧
      (∀ i < τ, let w := (Groups.run (place space gs))^[i] x
        atRow (j+i) w ∧ Successor.Regular room fit w ∧
        Groups.run (G2TargetPrefix.fullRows H fit M) (Successor.physical fit w)
          (Initialization.slot L.base 0) = 1) ∧
      atRow (j+τ) y ∧ Successor.Regular room fit y ∧ History L (G2TargetPrefix.fullRows H fit M) eps K hp fs seed raw ∧
      y active = 0 ∧ y next = 1 ∧ y (slot (F (.pc 13))) = 1 ∧
      (∀ l, (∀ h, space h ≠ l) → l ≠ active → l ≠ next → y l = x l) ∧
      ks.val=Successor.B+2+12 ∧ y ks=Stack.encode (frame (binary κ₀)) ∧
      y (Successor.lane room 2)=Stack.encode (frame (m+1).bits.reverse) ∧
      y (slot Q)=Bus.tally (r+1) ∧ accPort.val=187 ∧
      Bus.ReadingError p eps K raw r z ∧
      y accPort = acc + (computedCoeff (records p eps K m) r : ℝ) * z / (2:ℝ)^κ₀ ∧
      Bus.PartialSum p eps K raw (r+1) (y accPort) ∧ |y accPort| ≤ 1/4 ∧
      (r+1=N → |(2:ℝ)^κ₀ * y accPort - bitCode raw| < codeTolerance N) ∧
      ∃ c : ℝ, 0<c ∧ ∀ l, (go (j+τ)).hidden (.inl (C7DeployedLayout.callerAt fit l)) = c*y l := by
  obtain ⟨k,u,z,w,tr,path,early,last,exit,_,box,err,written,part,small,bound⟩ :=
    round P W L.base.reader.base hp hk h₀ hr read old sg tape
  let τ := k+2+total
  have nz : 0<τ := by unfold τ; omega
  have val (l) (hl : l<τ) : Bounded 1 ((Groups.run gs)^[l] (project space x)) ∧
      ((Groups.run gs)^[l] (project space x)) done = 0 := by
    rw [proj]
    exact early l hl
  have top : ((Groups.run gs)^[τ] (project space x)) done = 1 := by
    rw [proj]
    exact exit
  have endBox : Bounded 1 ((Groups.run gs)^[τ] (project space x)) := by
    rw [proj]
    change Bounded 1 (steps τ)
    rw [last]
    exact wrap_box box
  let y := update active next (space done) ((Groups.run (place space gs))^[τ] x)
  obtain ⟨prefixes,endp,final,eq,off,armed,keep,hist⟩ := Successor.executeH room space gs done other
    active next H fit M eps K hp fs seed raw hk.1 high inst sep act nxt here on live idle nz val endBox top
  have image : project space y = wrap w := by
    apply eq.trans
    rw [proj]
    exact last
  have get (l) : y (slot l) = w l := (congrFun image (addr l)).trans (wrap_read w l)
  refine ⟨k,z (F .y),y,tr,prefixes,endp,final,hist,off,armed,?_,keep,kaddr,
    (keep _ apart ka kn).trans kw,?_,(get Q).trans path.out.round,accAt,err,?_,?_,?_,?_,
    Successor.actualH H fit M eps K hp fs seed raw endp⟩
  · exact (get _).trans ((path.out.pc _).trans (if_pos rfl))
  · rw [← lenAt,get]
    exact (path.out.preserve lenSafe).trans (tr.len.trans h₀.fresh.len)
  · exact (get _).trans written
  · rw [get]; exact part
  · rw [get]; exact small
  · rw [get]; exact bound

end
end Coconut.F4UniformMomentRun.Reciprocal

namespace Coconut.F4UniformMomentRun.Successor
noncomputable section
open C7SameNetworkBoot C7R9ReadyLayout
open C7R9Tap (base data)
open C7R9Network (Live HighRow)
open F3CoefficientRun.SharedLength (ticks State pass)
open F4ReciprocalBitStream (frame valueLE)
open C7DeployedLayout (History Fits)
open G2DeployedParameters (LowIdle rows Execution)
open ScaleBounds (Bounded)
open Deployed (At)
open ConstantParserPrefixCost (sixPayloads)
open C7RecoveredLengthRecords (payload)
open G5DeployedSetup (Space Reserved fullTable localAt digit)
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
set_option quotPrecheck false



open D3MomentRecordTape (terminal)
open D3MomentRecordTape.Configured (Inputs Tape Bank pinStep pinEntry pinView pinDone chunks chunkRate mixedTicks)
open ParameterEvaluationPrecision (nodeBits weightBits)
open ExponentialMomentNodes (queryGrid)
open DecodePrecisionSchedule (accumulatorBits)
open ConstantParserPrefixCost (binary)
variable {d a p h s m : ℕ} {L : NoPELayout.Layout p}
    (H : ℕ) (fit : Fits d L) (M : C7R9Network.Program d h s)
    (eps K : ℚ) (hp : 0<eps) (fs : List (List Bool)) (seed : Phys p) (raw : Fin (m+1) → Bool)
    (room : Room d a) (ha : 16 ≤ a)

def sourceAt (i : Fin 16) := localAt (capacity room) (i.castLE ha)

theorem source_index (i : Fin 16) : (sourceAt room ha i).val = B+2+i.val := rfl

local notation "go" => C7DeployedLayout.run L (G2TargetPrefix.fullRows H fit M) eps K hp fs seed raw
local notation "l" => lane room
local notation "slot" => sourceAt room ha
local notation "addr" => C7DeployedLayout.callerAt fit

/-- The shared length, saved exponent and all three precision words at
a *single* deployed time. Only G.3's four local writes are needed.
The final conjunct belongs to D.3's mixed interpreter. -/
theorem records {j : ℕ} {w : Vec (base d)} {u : Vec a} {z : List Bool}
    (here : AtH fit M H eps K hp fs seed raw j w)
    (shared : State l w z (frame (m+1).bits.reverse) 1)
    (saved : w ∘ localAt (capacity room) = u)
    (k : u ((12 : Fin 16).castLE ha) = Stack.encode (frame (binary (accumulatorBits p (m+1)))))
    (b : u ((13 : Fin 16).castLE ha) = Stack.encode (frame (binary (nodeBits p (m+1)))))
    (r : u ((14 : Fin 16).castLE ha) = Stack.encode (frame (binary (weightBits p (m+1)))))
    (g : u ((15 : Fin 16).castLE ha) = Stack.encode (frame (binary (queryGrid (m+1))))) :
    let Y := fun i => (go j).hidden (.inl (addr i))
    let c := Y (l 0)
    let dst := fun i => Y (slot i)
    0<c ∧ Y (l 2) = c * Stack.encode (frame (m+1).bits.reverse) ∧
    w (slot 12) = Stack.encode (frame (binary (accumulatorBits p (m+1)))) ∧
    dst 12 = c * Stack.encode (frame (binary (accumulatorBits p (m+1)))) ∧
    dst 13 = c * Stack.encode (frame (binary (nodeBits p (m+1)))) ∧
    dst 14 = c * Stack.encode (frame (binary (weightBits p (m+1)))) ∧
    dst 15 = c * Stack.encode (frame (binary (queryGrid (m+1)))) ∧
    ∃ bank : Bank, Inputs bank p (m+1) ∧ Y (l 2) = c * Stack.encode bank.c0 ∧
      (∀ i : Fin 16, 13 ≤ i.val → dst i = c * Stack.encode (bank.setup i)) ∧
      let ts := chunks p eps K m
      let start := pinEntry bank.setup bank.c0
      let f := pinStep p eps K
      (∀ i < ts.sum, pinDone (f^[i] start) = false) ∧
      pinDone (f^[ts.sum] start) = true ∧
      pinView (f^[ts.sum] start) = terminal p eps K (m+1) bank.c0 ∧
      ts.sum = mixedTicks p eps K (m+1) := by
  intro Y c dst
  obtain ⟨a₀,pos,eq⟩ := actualH H fit M eps K hp fs seed raw here
  have ce : c=a₀ := (eq (l 0)).trans (by rw [shared.unit,mul_one])
  have one : 0<c := by rw [ce];exact pos
  have row (i : Fin 16) : dst i = c*u (i.castLE ha) := by
    rw [ce,←saved]
    exact eq (slot i)
  have len : Y (l 2) = c * Stack.encode (frame (m+1).bits.reverse) := by
    rw [ce,←shared.shared];exact eq (l 2)
  have hb := (row 13).trans (congrArg (c*·) b)
  have hw := (row 14).trans (congrArg (c*·) r)
  have hg := (row 15).trans (congrArg (c*·) g)
  let bank : Bank := ⟨frame (m+1).bits.reverse,fun i =>
    if i=13 then frame (binary (nodeBits p (m+1))) else
    if i=14 then frame (binary (weightBits p (m+1))) else frame (binary (queryGrid (m+1)))⟩
  have ports (i : Fin 16) (hi : 13 ≤ i.val) : dst i = c * Stack.encode (bank.setup i) := by
    have choices : i=13 ∨ i=14 ∨ i=15 := by omega
    rcases choices with rfl|rfl|rfl
    · exact hb
    · exact hw
    · exact hg
  have input := D3MomentRecordTape.Configured.of_lanes (a:=bank) (p:=p) (n:=m+1)
    (c:=Y (l 2)) (v:=dst) one len ports len hb hw hg
  obtain ⟨_,_,early,done,final,clock⟩ := D3MomentRecordTape.Configured.pins_spec input eps K
  exact ⟨one,len,(congrFun saved ((12 : Fin 16).castLE ha)).trans k,
    (row 12).trans (congrArg (c*·) k),hb,hw,hg,bank,input,len,ports,early,done,final,clock⟩

end
end Coconut.F4UniformMomentRun.Successor

namespace Coconut.F4UniformMomentRun.Successor
noncomputable section
open C7SameNetworkBoot C7R9ReadyLayout
open C7R9Tap (base data)
open C7R9Network (Live HighRow)
open F3CoefficientRun.SharedLength (ticks State pass)
open F4ReciprocalBitStream (frame valueLE)
open C7DeployedLayout (History Fits)
open G2DeployedParameters (LowIdle rows Execution)
open ScaleBounds (Bounded)
open Deployed (At)
open ConstantParserPrefixCost (sixPayloads)
open C7RecoveredLengthRecords (payload)
open G5DeployedSetup (Space Reserved fullTable localAt digit)
set_option maxHeartbeats 670000
set_option maxRecDepth 8000
set_option quotPrecheck false

open G2TargetPrefix (Before Fixed WithPrefix Publication fullRows)
open C7R7BinaryPublish (rawWidth nativeBody radius)
open C7R6ThresholdProgram (program)
open C7R7ThresholdNative (entry inputPort outputPort)
open C7R6Recirculate (ports)
open C7R7Loader (publicationCoefficient)
open G2DeployedParameters (groups gain config Frozen Costs)
open ConstantParserPrefixCost (parserTicks)
open C7R6StackTable (Program)
open C7FixedTrialToRecords
open G2TerminalTransport (BeforeExit Primed)
variable {q k : ℕ} (prog : Program q 2 k) (st : Fin q) (pin pout : Fin k)
local notation "body" => nativeBody prog st pin pout
local notation "work" => C7R8Retire.rows body radius


open G3SetupTape (stopPort resultPort output width_min)
open ConstantParserPrefixCost (binary)
local notation "A" => G3SetupTape.a
local notation "setup" => G3SetupTape.rows

/-- Freeze the table before the word. The release time, G.3 clock,
all eight framed outputs, the canonical shared copy and its own
positive carrier and history follow without a local execution oracle. -/
def Setup : Prop := ∀ (H m r s : ℕ) (room : Room (rawWidth q k m+4) A)
    (later : List (Groups.Group (base (rawWidth q k m+4)) r))
    (code : List (Groups.Group (base (rawWidth q k m+4)) s))
    (_ : ∀ x, Groups.run code x=Groups.run (fullTable (capacity room) stopPort setup (table room later)) x)
    {p : ℕ} (L : NoPELayout.Layout p) (fit : Fits (rawWidth q k m+4) L)
    (eps : ℚ) (hp : 0 < eps) (costs : Costs),
    let d := rawWidth q k m+4
    let M := C7R9Handoff.program (ports body) work m code
    let P := config costs p (H+groups M) eps
    let G : ℚ := gain eps
    Fixed H fit M eps hp costs ∧ HighRow M ∧ BosBounds.GainBudget eps G ∧ Installed room later M ∧
    ∀ (seed : Phys p) (n : ℕ) (raw : Fin n → Bool), 0<n →
      ∃ t b c v z j y,
        let values := data n P.payloads rfl b v (c::z)
        let X := Coupled.logical code (packet d values)
        let u := Coupled.logical setup (G5DeployedSetup.seed A p P.sigma
          (c::z) (true::y) (payload (n+2)))
        Publication H (ports body) work m code fit eps G hp P.payloads 0 seed raw rfl
          publicationCoefficient t b c v z ∧
        History L (fullRows H fit M) eps G hp P.payloads seed raw ∧
        valueLE (c::z).reverse = n ∧ valueLE (true::y).reverse = Bus.horizon P.sigma n ∧
        (n=1 → t=parserTicks P.payloads) ∧
        j+1 ≤ 6000*(P.sigma+G5SharpLoadTime.logN n+2)^2 ∧
        ∃ T : ℕ, 0<T ∧ (∀ i < T, u i stopPort=0) ∧ u T stopPort=1 ∧
          T ≤ G3SetupTape.fixedFactor p P.sigma * (n+2)^6 * G5SharpLoadTime.logN n ∧
          let τ := ticks (c::z)
          let h := j+3+T
          let w := X (h+τ)
          let f := t+2+(h+τ)
          τ ≤ F3CoefficientRun.Inlet.pre (c::z) ∧
          Before H fit M eps G hp P.payloads seed raw f ∧
          Frame fit w ∧
          AtH fit M H eps G hp P.payloads seed raw f w ∧
          Enabled room w ∧ Live d w ∧ LowIdle d w ∧
          State (lane room) w (c::z) (frame n.bits.reverse) 1 ∧
          w (digit d 18)=Stack.encode (frame (c::z)) ∧
          w (digit d 24)=Stack.encode (frame (true::y)) ∧ w (digit d 26)=Stack.encode (frame []) ∧
          w ∘ localAt (capacity room) = u T ∧
          (∀ i : Fin 8, w (localAt (capacity room) (resultPort i)) =
            Stack.encode (frame (binary (output p n P.sigma i)))) ∧
          (∀ i : Fin (base d), C A+2 ≤ i.val → w i=0) ∧
          (Router.Seen (lane room 0) (lane room 3) 1 later w → Stable room later w →
            AtH fit M H eps G hp P.payloads seed raw (f+1) (Groups.run later w))


theorem setup_of (root : Source prog st pin pout) : Setup prog st pin pout := by
  intro H m r s room later code eq p L fit eps hp costs d M P G
  obtain ⟨fixed,high,gainOK,inst,receive⟩ :=
    root H m A G3SetupTape.g r s room stopPort setup later code eq L fit eps hp costs
  refine ⟨fixed,high,gainOK,inst,?_⟩
  intro seed n raw hn
  obtain ⟨t,b,c,v,z,j,y,pub,hist,N,V,short,time,walk⟩ := receive seed n raw hn
  have pos : 0<p := by have := L.base.room;omega
  obtain ⟨T,nz,early,flag,box,_,out,_,_,clock⟩ :=
    G3SetupTape.local_ready p n P.sigma c z y pos hn N V
  obtain ⟨τ,pre,dom,atW,on,live,low,shared,full,bd,rd,bank,free,follow⟩ :=
    walk T nz early flag box
  refine ⟨t,b,c,v,z,j,y,pub,hist,N,V,short,time,T,nz,early,flag,clock,
    τ,pre,dom,atW,on,live,low,shared,full,bd,rd,bank,?_,free,follow⟩
  intro i
  exact (congrFun bank (resultPort i)).trans (out i)

theorem raw_setup : Setup program entry inputPort outputPort :=
  setup_of program entry inputPort outputPort from_raw

end
end Coconut.F4UniformMomentRun.Successor

namespace Coconut.F4UniformMomentRun.Sample
noncomputable section
open C7DeployedLayout (run network)
open C7SameNetworkBoot (constant)
open C7R3ReaderPrefix (net)
set_option maxHeartbeats 900000
set_option maxRecDepth 7000
set_option quotPrecheck false
variable {p n r : ℕ} (L : NoPELayout.Layout p) (eps K : ℚ) (he : 0 < eps)
  (fs : List (List Bool)) (gs : List (Groups.Group p r)) (seed : Phys p) (word : Fin n → Bool)

local notation "N" => network L gs eps K he fs
local notation "S" => run L gs eps K he fs seed word
local notation "tok" => BootSampleInput.prompt word
local notation "X" => Prefill.combined N seed (C7DeployedLayout.word L word)
/-- The BOS-output stream and the two actual reader heads, with the
same raw prefix, full deployed table and arbitrary admissible gain. -/
def inputs : AttentionPrefix.Stream p := AttentionBlock.full (BosRead.parameters (r := r) L.base.reader.base eps K he) X
local notation "V" => inputs L eps K he fs gs seed word
def readInput (k : ℕ) := (AttentionBlock.step (BosRead.parameters (r := r) L.base.reader.base eps K he)
  (S k).caches.1 (S k).hidden).1
local notation "I" => readInput L eps K he fs gs seed word
def outputs (k : ℕ) : Fin 2 → Vec p := fun h => attention
  ((Initialization.parameters L.base eps K (constant fs) he).heads h) ((S k).caches.2.1 h) (I k)
local notation "O" => outputs L eps K he fs gs seed word
include he

theorem current (k : ℕ) : I k = V (n+2+k) := by
  unfold readInput run
  dsimp only
  rw [Prefill.continue_caches,← Prefill.combined_generated]
  change (AttentionBlock.step _ (AttentionBlock.history _ _ _) _).1 = _
  rw [AttentionBlock.step_history]
  rfl

theorem raw (hk : 0<K) (j : Fin (n+2)) : V j.val =
    BosBounds.kappa p eps K j.val • pair (BosBounds.profile L.base.reader.base (tok j) j.val) := by
  have same : V j.val = AttentionBlock.full (BosRead.parameters (r := r) L.base.reader.base eps K he)
      (AttentionPrefix.extend (C7DeployedLayout.word L word)) j.val := by
    apply AttentionBlock.full_causal
    intro i hi
    have h := lt_of_le_of_lt hi j.isLt
    simp [Prefill.combined,AttentionPrefix.extend,h]
  rw [same, ReaderPadding.bos_full_extra (s := 0)]
  exact ReadoutFeedback.first_full_raw_at L.base eps K he hk tok
    (BootSampleInput.prompt_bos word) j

theorem outputs_full (k : ℕ) : O k =
    fun h => AttentionPrefix.full ((Initialization.parameters L.base eps K (constant fs) he).heads h) V (n+2+k) := by
  funext h
  unfold outputs
  rw [current]
  have cs : (S k).caches.2.1 = AttentionBlock.history (ReaderPadding.initial (r := r) L.base eps K (constant fs) he) V (n+2+k) := by
    unfold run
    dsimp only
    rw [Prefill.continue_caches]
    rfl
  rw [cs]
  exact AttentionPrefix.attention_full _ _ _

theorem capture_input (hk : 0<K) (k : ℕ) (v : Vec p) {a : ℝ} (ha : 0 < a)
    (hv : (S k).hidden = a • pair v) (ready : Initialization.Ready L.base v) :
    I k = BosProtocol.gainScale eps K a v • pair v := by
  have heads := C7R3ReaderPrefix.real_heads L eps K (constant fs) he gs seed (C7DeployedLayout.word L word) k
  have nz : BosRead.raw L.base.reader.base (a • pair v) = 0 := by
    rw [← pair_smul]
    exact ReadoutFeedback.ready_raw _ _ (Initialization.ready_smul _ a v ready)
  unfold readInput
  rw [hv]
  exact BosProtocol.inactive_paired L.base.reader.base eps K he hk _ ha v heads.1.symm nz

def Clean (k : ℕ) := ∀ j ≤ k, ∃ (a : ℝ) (v : Vec p), 0 < a ∧
  (S j).hidden = a • pair v ∧ Initialization.Ready L.base v
local notation "Path" => Clean L eps K he fs gs seed word

variable (hk : 0<K)
include hk

theorem generated_ready (k j : ℕ) (path : Path k) (hj : j ≤ k) :
    ∃ w, Initialization.Ready L.base w ∧ V (n+2+j) = pair w := by
  obtain ⟨a,v,ha,hv,ready⟩ := path j hj
  refine ⟨BosProtocol.gainScale eps K a v • v,Initialization.ready_smul _ _ _ ready,?_⟩
  rw [← current, capture_input L eps K he fs gs seed word hk j v ha hv ready,pair_smul]

theorem generated_coordinate (k : ℕ) (path : Path k) (j : ℕ) (hj : n+2 ≤ j)
    (hjk : j ≤ n+2+k) (i : Fin 17) (hi : 1 ≤ i.val ∧ i.val ≤ 5) :
    V j (EosRead.pos L.base.reader i) = 0 := by
  obtain ⟨w,hw,eq⟩ := generated_ready L eps K he fs gs seed word hk k (j-(n+2)) path (by omega)
  rw [show n+2+(j-(n+2))=j from by omega] at eq
  rw [eq]
  exact hw.1 _ hi

theorem raw_values (j : Fin (n+2)) :
    V j.val (EosRead.pos L.base.reader 1) = (if j.val = 0 then BosBounds.kappa p eps K j.val else 0) ∧
    V j.val (EosRead.pos L.base.reader 3) = (if tok j = .bit1 then BosBounds.kappa p eps K j.val else 0) ∧
    V j.val (EosRead.pos L.base.reader 4) = (if j.val = n+1 then BosBounds.kappa p eps K j.val else 0) ∧
    V j.val (EosRead.pos L.base.reader 5) = BosBounds.kappa p eps K j.val * BosRead.fingerprint j.val := by
  simp only [raw L eps K he fs gs seed word hk,← BootSampleInput.prompt_bos word j,← BootSampleInput.prompt_eos word j]
  cases tok j <;> simp [BosBounds.profile,BosProtocol.half,BosProtocol.tag,
    BosRead.unit,EosRead.pos,EosRead.slot,BosRead.slot,pair,Fin.coe_ofNat_eq_mod]

local notation "eos" => ReturnMarkers.eosIndex (Fin.last (n+1))
local notation "bos" => ReturnMarkers.bosIndex (n+1)

theorem unique_eos (k : ℕ) (path : Path k) :
    EosProtocol.UniqueEOS L.base.reader V (n+2+k) (eos k) := by
  intro j
  by_cases hi : j.val < n+2
  · rw [(raw_values L eps K he fs gs seed word hk ⟨j.val,hi⟩).2.2.1]
    by_cases eq : j.val = n+1
    · have h : j = eos k := Fin.ext eq
      rw [if_pos h,← h]
      exact (raw_values L eps K he fs gs seed word hk ⟨j.val,hi⟩).2.2.1.symm
    · simp [Fin.ext_iff,ReturnMarkers.eosIndex,eq]
  · rw [generated_coordinate L eps K he fs gs seed word hk k path j.val (by omega) (by omega) 4 (by decide)]
    simp [Fin.ext_iff,ReturnMarkers.eosIndex,show j.val ≠ n+1 from by omega]

theorem anchor (k : ℕ) (path : Path k) :
    SoftmaxBoost.numerator (EosProtocol.baseScores L.base.reader V (n+2+k)) (EosProtocol.valueB L.base.reader V (n+2+k)) =
      BosBounds.kappa p eps K 0 / p := by
  have b : V 0 (EosRead.pos L.base.reader 1) = BosBounds.kappa p eps K 0 :=
    (raw_values L eps K he fs gs seed word hk ⟨0,by omega⟩).1.trans (if_pos rfl)
  have z : V 0 (EosRead.pos L.base.reader 5) = 0 := by
    rw [(raw_values L eps K he fs gs seed word hk ⟨0,by omega⟩).2.2.2]
    simp [BosRead.fingerprint_zero]
  rw [EosProtocol.anchor_numerator L.base.reader V _ (bos k) _ z]
  · exact congrArg (· / (p : ℝ)) b
  intro j
  by_cases hj : j.val < n+2
  · rw [(raw_values L eps K he fs gs seed word hk ⟨j.val,hj⟩).1]
    by_cases eq : j.val = 0 <;> simp [Fin.ext_iff,ReturnMarkers.bosIndex,eq,b]
  · rw [generated_coordinate L eps K he fs gs seed word hk k path j.val (by omega) (by omega) 1 (by decide)]
    simp [Fin.ext_iff,ReturnMarkers.bosIndex,show j.val ≠ 0 from by omega]

theorem raw_score (k : ℕ) (j : Fin (n+2)) :
    EosProtocol.baseScores L.base.reader V (n+2+k) (j.castAdd (k+1)) =
      I k (EosRead.pos L.base.reader 8) * BosBounds.positionKey p eps K j.val := by
  unfold EosProtocol.baseScores
  simp only [Fin.val_castAdd]
  rw [(raw_values L eps K he fs gs seed word hk j).2.2.2,current]
  rfl

theorem numerator_formula (k : ℕ) (path : Path k) :
    SoftmaxBoost.numerator (EosProtocol.baseScores L.base.reader V (n+2+k)) (EosProtocol.valueA L.base.reader V (n+2+k)) =
      SeedPartition.rawNumerator (p := p) eps K (I k (EosRead.pos L.base.reader 8)) tok := by
  have hz (j : Fin (k+1)) : EosProtocol.valueA L.base.reader V (n+2+k) (j.natAdd (n+2)) = 0 := by
    unfold EosProtocol.valueA
    rw [generated_coordinate L eps K he fs gs seed word hk k path _ (by simp) (by simp; omega) 3 (by decide),zero_div]
  unfold SoftmaxBoost.numerator
  erw [Fin.sum_univ_add (a := n+2) (b := k+1) (fun j => Real.exp
    (EosProtocol.baseScores L.base.reader V (n+2+k) j) * EosProtocol.valueA L.base.reader V (n+2+k) j)]
  simp only [hz,mul_zero,Finset.sum_const_zero,add_zero,SeedPartition.rawNumerator]
  apply Finset.sum_congr rfl
  intro j _
  rw [raw_score L eps K he fs gs seed word hk k j]
  congr 1
  unfold EosProtocol.valueA
  simp only [Fin.val_castAdd]
  rw [(raw_values L eps K he fs gs seed word hk j).2.1]
  split_ifs <;> simp

def readings (k : ℕ) : ℝ × ℝ :=
  (O k 0 (EosRead.slot L.base.reader 0) - O k 1 (EosRead.slot L.base.reader 0),
   O k 0 (EosRead.slot L.base.reader 1) - O k 1 (EosRead.slot L.base.reader 1))
local notation "AB" => readings L eps K he fs gs seed word

theorem observation (k : ℕ) (path : Path k) :
    AB k = (EosProtocol.observationA L.base.reader V (n+2+k) (eos k),
            EosProtocol.observationB L.base.reader V (n+2+k) (eos k)) := by
  have hf := raw_values L eps K he fs gs seed word hk (Fin.last (n+1))
  have hA : V (Fin.last (n+1)).val (EosRead.pos L.base.reader 3) = 0 := by
    rw [hf.2.1,(BootSampleInput.prompt_eos word _).2 rfl]
    simp
  have hB : V (Fin.last (n+1)).val (EosRead.pos L.base.reader 1) = 0 := by
    rw [hf.1]
    simp
  have eq : EosRead.observations L.base.reader (O k) =
      EosProtocol.observationVector L.base.reader V (n+2+k) (eos k) := by
    rw [outputs_full]
    exact EosProtocol.observations_formula _ eps K he _ _ _ _ _ _
      (unique_eos L eps K he fs gs seed word hk k path) hA hB
  have hr : AB k = (EosRead.observations L.base.reader (O k) (EosRead.slot L.base.reader 15),
        EosRead.observations L.base.reader (O k) (EosRead.slot L.base.reader 16)) := by
    norm_num [readings,EosRead.observations,BosRead.unit,EosRead.slot,Fin.ext_iff,Fin.coe_ofNat_eq_mod]
  rw [hr,eq]
  norm_num [EosProtocol.observationVector,BosRead.unit,EosRead.slot,Fin.ext_iff,Fin.coe_ofNat_eq_mod]

/-- Both heads use the actual prefix and the same physical query. Generated
positions retain their softmax mass and add zero to both numerators. -/
theorem readings_exact (k : ℕ) (path : Path k) (control : 0 < I k (EosRead.pos L.base.reader 9)) :
    let scale := SoftmaxBoost.gamma (EosProtocol.baseScores L.base.reader V (n+2+k)) (eos k)
      (EosProtocol.boost L.base.reader V (n+2+k) (eos k))
    let q := I k (EosRead.pos L.base.reader 8)
    let ab := AB k
    0 < scale ∧ ab.1 = scale * SeedPartition.rawNumerator (p := p) eps K q tok ∧
      ab.2 = scale * (BosBounds.kappa p eps K 0 / p) ∧ 0 < ab.2 ∧
      ab.1 / ((n:ℝ) * ab.2) = OffGridReferenceCapture.referenceMoment p eps K word q := by
  have pos : 0 < V (Fin.last (n+1)).val (EosRead.pos L.base.reader 4) := by
    rw [(raw_values L eps K he fs gs seed word hk (Fin.last (n+1))).2.2.1,Fin.val_last,if_pos rfl]
    exact BosBounds.kappa_pos he hk _
  rw [current] at control
  have hp : 0 < p := by have := L.base.reader.room; omega
  have boostPos := SoftmaxBoost.gamma_pos (EosProtocol.baseScores L.base.reader V (n+2+k)) (eos k)
    (EosProtocol.positive_boost L.base.reader V _ (eos k) control pos)
  dsimp only
  rw [observation L eps K he fs gs seed word hk k path]
  dsimp only
  have ha := numerator_formula L eps K he fs gs seed word hk k path
  have hb := anchor L eps K he fs gs seed word hk k path
  refine ⟨boostPos,?_,?_,?_,?_⟩
  · rw [EosProtocol.observationA,ha]
  · rw [EosProtocol.observationB,hb]
  · rw [EosProtocol.observationB,hb]
    exact mul_pos boostPos (div_pos (BosBounds.kappa_pos he hk 0) (by exact_mod_cast hp))
  · rw [mul_comm (n:ℝ),← div_div,EosProtocol.observations_ratio _ _ _ (eos k) control pos,ha,hb,div_div]
    unfold OffGridReferenceCapture.referenceMoment
    rw [mul_comm (n : ℝ)]


end
end Coconut.F4UniformMomentRun.Sample

namespace Coconut.F4UniformMomentRun.Sample
noncomputable section
open C7DeployedLayout (run network)
open C7SameNetworkBoot (constant)
open C7R3ReaderPrefix (net)
set_option maxHeartbeats 900000
set_option maxRecDepth 7000
set_option quotPrecheck false
variable {p n r : ℕ} (L : NoPELayout.Layout p) (eps K : ℚ) (he : 0 < eps)
  (fs : List (List Bool)) (gs : List (Groups.Group p r)) (seed : Phys p) (word : Fin n → Bool)


open SoftmaxBoost
local notation "V" => inputs L eps K he fs gs seed word
local notation "I" => readInput L eps K he fs gs seed word
local notation "AB" => readings L eps K he fs gs seed word
local notation "eos" => ReturnMarkers.eosIndex (Fin.last (n+1))
/-- Multiplying the EOS coefficient by the original partition cancels
its common normalization. This estimate includes every generated token. -/
theorem boost_mass_le {t : ℕ} (s : Fin (t+1) → ℝ) (e : Fin (t+1)) (d : ℝ) (hd : 0 ≤ d) :
    gamma s e d * partition s ≤ d := by
  have hZ := partition_pos s
  have hB := partition_pos (boosted s e d)
  have bound : Real.exp (-d) * partition (boosted s e d) ≤ partition s := by
    unfold partition
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [← Real.exp_add,Real.exp_le_exp]
    unfold boosted
    split <;> linarith
  have low : Real.exp (-d) ≤ partition s / partition (boosted s e d) :=
    (le_div_iff₀ hB).mpr bound
  rw [gamma,← partition_boosted,sub_mul,one_div,inv_mul_cancel₀ hZ.ne',
    one_div,inv_mul_eq_div]
  linarith [Real.add_one_le_exp (-d)]

theorem normalized_numerator_le {t : ℕ} (s v : Fin (t+1) → ℝ) (e : Fin (t+1))
    (d u M : ℝ) (hu : 0 < u) (hd : 0 < d) (hle : d ≤ u/2) (hM : 0 ≤ M)
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ M) :
    |gamma s e d * numerator s v / u| ≤ M/2 := by
  have pos := gamma_pos s e hd
  have nz : 0 ≤ numerator s v := Finset.sum_nonneg (fun j _ =>
    mul_nonneg (Real.exp_pos _).le (hv j).1)
  have bound : numerator s v ≤ partition s * M := by
    unfold numerator partition
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hv j).2 (Real.exp_pos _).le)
  rw [abs_of_nonneg (div_nonneg (mul_nonneg pos.le nz) hu.le),div_le_iff₀ hu]
  calc
    _ ≤ gamma s e d * (partition s * M) := mul_le_mul_of_nonneg_left bound pos.le
    _ = gamma s e d * partition s * M := (mul_assoc _ _ _).symm
    _ ≤ u / 2 * M := mul_le_mul_of_nonneg_right ((boost_mass_le s e d hd.le).trans hle) hM
    _ = M / 2 * u := by ring

private theorem gamma_lower {t : ℕ} (s : Fin (t+1) → ℝ) (e : Fin (t+1)) (d δ : ℝ)
    (nonpos : ∀ i, s i ≤ 0) (small : δ ∈ Set.Icc 0 1)
    (inc : δ ≤ increment s e d) :
    δ / (2*((t+1:ℕ):ℝ)^2) ≤ gamma s e d := by
  let z := partition s
  let N := ((t+1:ℕ):ℝ)
  have zpos : 0 < z := partition_pos s
  have count : 1 ≤ N := by unfold N; exact_mod_cast (show 1 ≤ t+1 by omega)
  have upper : z ≤ N := by
    have h (i : Fin (t+1)) : Real.exp (s i) ≤ 1 := Real.exp_le_one_iff.mpr (nonpos i)
    simpa [z,N,partition] using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i))
  have zn : 0 < z + δ := add_pos_of_pos_of_nonneg zpos small.1
  have den : z * (z+δ) ≤ 2*N^2 := by
    have h := mul_le_mul upper (add_le_add upper (small.2.trans count)) zn.le (zpos.le.trans upper)
    linarith only [h]
  have hi := one_div_le_one_div_of_le zn
    (show z+δ ≤ z+increment s e d from add_le_add le_rfl inc)
  calc
    _ ≤ δ/(z*(z+δ)) := div_le_div_of_nonneg_left small.1 (mul_pos zpos zn) den
    _ = 1/z-1/(z+δ) := by field_simp; ring
    _ ≤ _ := sub_le_sub_left hi _

private theorem gain_coordinate {a : ℝ} {e G : ℚ} (he' : 0 < e) (hk : 0 < G)
    (ha : 0 < a) (v : Vec p) (i : Fin p) :
    BosProtocol.gainScale e G a v * v i ≤ (p:ℝ) := by
  let b := BosProtocol.gainScale e G a v
  have hp : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p from Nat.zero_lt_of_lt i.isLt)
  have hp' : (0:ℝ) < p := zero_lt_one.trans_le hp
  have pos : 0 < b := BosProtocol.gainScale_pos he' hk ha v
  have en : Coconut.energy v ≤ b⁻¹ ^ 2 := by
    have t : 0 < scale e a v * (G:ℝ) := mul_pos (Coconut.scale_pos he' ha v) (by exact_mod_cast hk)
    have ep : (0:ℝ) < e := by exact_mod_cast he'
    unfold b BosProtocol.gainScale
    rw [scale_inverse_square he' t]
    exact le_add_of_nonneg_right (mul_nonneg ep.le (sq_nonneg _))
  have single : v i ^ 2 ≤ ∑ j, v j ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
  have cmp : v i ^ 2 ≤ b⁻¹ ^ 2 * (p:ℝ) := single.trans ((div_le_iff₀ hp').mp en)
  have h : (b * v i) ^ 2 ≤ (p:ℝ) := by
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left cmp (sq_nonneg b)).trans ?_
    rw [←mul_assoc,←mul_pow,mul_inv_cancel₀ pos.ne',one_pow,one_mul]
  change b * v i ≤ (p:ℝ)
  nlinarith only [h,hp,hp'.le]


variable (gain : BosBounds.GainBudget eps K)
include he gain

theorem read_sharp (k : ℕ) (u : ℝ) (path : Clean L eps K he fs gs seed word k)
    (hu : 0 < u) (control : I k (EosRead.pos L.base.reader 9) = u) :
    |(AB k).1 / u| ≤ 1/8 ∧ |(AB k).2 / u| ≤ 1/4 := by
  let s := EosProtocol.baseScores L.base.reader V (n+2+k)
  let d := EosProtocol.boost L.base.reader V (n+2+k) (eos k)
  let a := EosProtocol.valueA L.base.reader V (n+2+k)
  let b := EosProtocol.valueB L.base.reader V (n+2+k)
  have hp : (0 : ℝ) < p := by
    exact_mod_cast (show 0 < p by have := L.base.room; omega)
  have hk (j : ℕ) : 0 ≤ BosBounds.kappa p eps K j ∧ BosBounds.kappa p eps K j ≤ (p:ℝ)/2 :=
    by
      have two : (2:ℝ) ≤ p := by exact_mod_cast (show 2≤p by have := L.base.room; omega)
      have κ := BosBounds.kappa_interval L.base.reader.base he gain j
      exact ⟨by linarith [κ.1],κ.2.trans (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩)⟩
  have eq : d = u * (BosBounds.kappa p eps K (n+1) / p) := by
    unfold d EosProtocol.boost
    rw [← current,control]
    change u * (V (Fin.last (n+1)).val (EosRead.pos L.base.reader 4) / p) = _
    rw [(raw_values L eps K he fs gs seed word gain.1 (Fin.last (n+1))).2.2.1,
      Fin.val_last,if_pos rfl]
  have hd : 0 < d := by
    rw [eq]
    exact mul_pos hu (div_pos (BosBounds.kappa_pos he
      gain.1 _) hp)
  have hle : d ≤ u/2 := by
    rw [eq]
    have h : BosBounds.kappa p eps K (n+1) / p ≤ 1/2 :=
      (div_le_iff₀ hp).mpr (by linarith [(hk (n+1)).2])
    exact (mul_le_mul_of_nonneg_left h hu.le).trans (by linarith)
  have ha (j) : 0 ≤ a j ∧ a j ≤ 1/4 := by
    unfold a EosProtocol.valueA
    by_cases hj : j.val < n+2
    · rw [(raw_values L eps K he fs gs seed word gain.1 ⟨j.val,hj⟩).2.1]
      split
      · exact ⟨div_nonneg (hk j.val).1 (by positivity),
          (div_le_iff₀ (by positivity)).mpr (by linarith [(hk j.val).2])⟩
      norm_num
    rw [generated_coordinate L eps K he fs gs seed word gain.1 k path j.val (by omega) (by omega) 3 (by decide)]
    norm_num
  have hb (j) : 0 ≤ b j ∧ b j ≤ 1/2 := by
    unfold b EosProtocol.valueB
    by_cases hj : j.val < n+2
    · rw [(raw_values L eps K he fs gs seed word gain.1 ⟨j.val,hj⟩).1]
      split
      · exact ⟨div_nonneg (hk j.val).1 hp.le,(div_le_iff₀ hp).mpr (by linarith [(hk j.val).2])⟩
      norm_num
    rw [generated_coordinate L eps K he fs gs seed word gain.1 k path j.val (by omega) (by omega) 1 (by decide)]
    norm_num
  obtain ⟨_,ea,eb,_,_⟩ := readings_exact L eps K he fs gs seed word gain.1 k path (control.symm ▸ hu)
  rw [ea,eb,← numerator_formula L eps K he fs gs seed word gain.1 k path,← anchor L eps K he fs gs seed word gain.1 k path]
  constructor
  · exact (normalized_numerator_le s a (eos k) d u (1/4) hu hd hle (by norm_num) ha).trans
      (by norm_num)
  · exact (normalized_numerator_le s b (eos k) d u (1/2) hu hd hle (by norm_num) hb).trans
      (by norm_num)

theorem anchor_lower (k : ℕ) (u : ℝ) (path : Clean L eps K he fs gs seed word k)
    (hu : 0 < u) (control : I k (EosRead.pos L.base.reader 9) = u)
    (neg : I k (EosRead.pos L.base.reader 8) ≤ 0)
    (lo : -(1/2:ℝ) ≤ I k (EosRead.pos L.base.reader 8)) :
    (48*(p:ℝ)^3*((n+2+k:ℕ):ℝ)^2)⁻¹ ≤ (AB k).2/u := by
  let s := EosProtocol.baseScores L.base.reader V (n+2+k)
  let d := EosProtocol.boost L.base.reader V (n+2+k) (eos k)
  let q := I k (EosRead.pos L.base.reader 8)
  let F := L.base.reader.base
  let N := ((n+2+k+1:ℕ):ℝ)
  have hp : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by have := F.room; omega)
  have hp' : (0:ℝ) < p := zero_lt_one.trans_le hp
  have hn : 0 < N := by unfold N; positivity
  have hk := gain
  have hκ (n : ℕ) : 1 ≤ BosBounds.kappa p eps K n :=
    (BosBounds.kappa_interval F he hk n).1.le
  have up : u ≤ (p:ℝ) := by
    obtain ⟨a,v,ha,hv,hr⟩ := path k le_rfl
    rw [←control,capture_input L eps K he fs gs seed word gain.1 k v ha hv hr]
    exact gain_coordinate he hk.1 ha v (EosRead.slot L.base.reader 9)
  have score (j : Fin (n+2+k+1)) (hj : j.val < n+2) :
      s j = q * BosBounds.positionKey p eps K j.val := by
    unfold s EosProtocol.baseScores
    rw [←current,(raw_values L eps K he fs gs seed word gain.1 ⟨j.val,hj⟩).2.2.2]
    rfl
  have nonpos (j) : s j ≤ 0 := by
    by_cases hj : j.val < n+2
    · rw [score j hj]
      exact mul_nonpos_of_nonpos_of_nonneg neg (BosBounds.positionKey_interval F he hk _).1
    unfold s EosProtocol.baseScores
    rw [generated_coordinate L eps K he fs gs seed word gain.1 k path j.val (by omega) (by omega) 5 (by decide)]
    simp
  have es : 1/2 ≤ Real.exp (s (eos k)) := by
    rw [score _ (by change (n+1:ℕ)<n+2; omega)]
    have key := BosBounds.positionKey_interval F he hk (eos k).val
    have small : BosBounds.positionKey p eps K (eos k).val ≤ 1 :=
      (key.2.1.trans key.2.2).trans (by norm_num)
    have h := mul_le_mul_of_nonpos_left small (show q ≤ 0 from neg)
    apply le_trans _ (Real.add_one_le_exp _)
    change -(1/2:ℝ) ≤ q at lo
    linarith only [h,lo]
  have hd : u / (p:ℝ) ≤ d := by
    unfold d EosProtocol.boost
    rw [← current,control]
    change _ ≤ u * (V (Fin.last (n+1)).val (EosRead.pos L.base.reader 4) / p)
    rw [(raw_values L eps K he fs gs seed word gain.1 (Fin.last (n+1))).2.2.1,
      Fin.val_last,if_pos rfl,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hu.le (hκ _)) hp'.le
  let δ := u / (2*(p:ℝ))
  have delta : δ ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by unfold δ; positivity,(div_le_iff₀ (by positivity)).mpr (by linarith only [up,hp])⟩
  have inc : δ ≤ increment s (eos k) d := by
    have h : u / (p:ℝ) ≤ Real.exp d - 1 := by linarith only [hd,Real.add_one_le_exp d]
    have t := mul_le_mul es h (by positivity) (Real.exp_pos _).le
    calc
      δ = 1/2 * (u / (p:ℝ)) := by unfold δ; ring
      _ ≤ _ := t
  have low := gamma_lower s (eos k) d δ nonpos delta inc
  have b := div_le_div_of_nonneg_right (hκ 0) hp'.le
  obtain ⟨pos,_,eq,_,_⟩ := readings_exact L eps K he fs gs seed word gain.1 k path (control.symm ▸ hu)
  rw [eq]
  calc
    _ ≤ 1 / (4*(p:ℝ)^2*N^2) := by
      rw [←one_div]
      apply one_div_le_one_div_of_le (by positivity)
      let j := ((n+2+k:ℕ):ℝ)
      have le : N ≤ 2*j := by unfold N j;push_cast;linarith [Nat.cast_nonneg (α:=ℝ) n,Nat.cast_nonneg (α:=ℝ) k]
      change 4*(p:ℝ)^2*N^2 ≤ 48*(p:ℝ)^3*j^2
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn.le le 2) (by positivity : 0 ≤ 4*(p:ℝ)^2)).trans ?_
      rw [mul_pow,←mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      nlinarith only [mul_le_mul_of_nonneg_left hp (sq_nonneg (p:ℝ)),sq_nonneg (p:ℝ)]
    _ = δ/(2*N^2) * (1/(p:ℝ)) / u := by unfold δ; field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul low b (by positivity) pos.le) hu.le

end
end Coconut.F4UniformMomentRun.Sample

namespace Coconut.F4UniformMomentRun.Sample
noncomputable section
open C7DeployedLayout (run network)
open C7SameNetworkBoot (constant)
open C7R3ReaderPrefix (net)
set_option maxHeartbeats 900000
set_option maxRecDepth 7000
set_option quotPrecheck false
variable {p n r : ℕ} (L : NoPELayout.Layout p) (eps K : ℚ) (he : 0 < eps)
  (fs : List (List Bool)) (gs : List (Groups.Group p r)) (seed : Phys p) (word : Fin n → Bool)


open SoftmaxBoost
local notation "V" => inputs L eps K he fs gs seed word
local notation "I" => readInput L eps K he fs gs seed word
local notation "AB" => readings L eps K he fs gs seed word
local notation "eos" => ReturnMarkers.eosIndex (Fin.last (n+1))

open ScaleBounds (Bounded)
open DecodePrecisionSchedule (queryBits precision)
open ReferenceRawMoments (idealQuery)
open private SingleRunMomentLoader.referenceMoment_range from Coconut.SingleRunMomentLoader
local notation "R" => L.base.reader
local notation "i" => Initialization.slot L.base
local notation "live" => run L gs eps K he fs seed word
local notation "heads" => outputs L eps K he fs gs seed word
local notation "sample" => Clean L eps K he fs gs seed word
variable (gain : BosBounds.GainBudget eps K)
include gain he

/-- A post-read bound from the two actual softmax differences. The
position budget is deliberately used *after* the capture. -/
theorem active {k : ℕ} {x : Vec p} {a : ℝ} (positive : 0<a)
    (here : (live k).hidden = a • pair x) (path : sample k)
    (ready : Initialization.Ready L.base x) (box : Bounded 1 x)
    (ctrl : x (i 9)=1) (left : x (i 15)=0) (right : x (i 16)=0) :
    let u := BosProtocol.gainScale eps K a x
    let y := x + u⁻¹ • EosRead.observations R (heads k)
    let q := I k (EosRead.pos R 8)
    let A := y (i 15)
    let B := y (i 16)
    0<u ∧ I k=u • pair x ∧ q = u*x (i 8) ∧
    A=(AB k).1/u ∧ B=(AB k).2/u ∧
    |A|≤1/8 ∧ |B|≤1/4 ∧ 0<B ∧ Bounded 1 y ∧
    (∀ t : Fin p, t.val ≠ 15 → t.val ≠ 16 → y t=x t) ∧
    (∃ b : ℝ, 0<b ∧ (live (k+1)).hidden=b • pair (Groups.run gs y)) ∧
    C7DeployedLayout.History L gs eps K he fs seed word ∧
    (0<n → -(1/2:ℝ) ≤ q → q ≤ 0 →
      A ∈ Set.Icc 0 1 ∧ B ∈ Set.Icc 0 1 ∧
      ∀ (σ r : ℕ), n+2+k ≤ Bus.horizon σ n →
        |q-idealQuery n r| < precision (queryBits p n) →
        Bus.Read p σ r (n+2+k) eps K word q A B) := by
  intro u y q A B
  have hu : 0<u := BosProtocol.gainScale_pos he gain.1 positive _
  have entry := capture_input L eps K he fs gs seed word gain.1 k x positive here ready
  have control : I k (EosRead.pos R 9) = u := by
    rw [entry]
    change u * x (i 9)=u
    rw [ctrl,mul_one]
  have eqA : A = (AB k).1/u := by
    unfold A y
    rw [Pi.add_apply,left,zero_add,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]
    simp [readings,EosRead.observations,BosRead.unit,Initialization.slot,Fin.ext_iff,EosRead.slot,Fin.coe_ofNat_eq_mod]
  have eqB : B = (AB k).2/u := by
    unfold B y
    rw [Pi.add_apply,right,zero_add,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]
    simp [readings,EosRead.observations,BosRead.unit,Initialization.slot,Fin.ext_iff,EosRead.slot,Fin.coe_ofNat_eq_mod]
  obtain ⟨_,_,_,pos,ratio⟩ := readings_exact L eps K he fs gs seed word gain.1 k path (control.symm ▸ hu)
  obtain ⟨smallA,smallB⟩ := read_sharp L eps K he fs gs seed word gain k u path hu control
  rw [←eqA] at smallA
  rw [←eqB] at smallB
  have same (t : Fin p) (ha : t.val≠15) (hb : t.val≠16) : y t=x t := by
    simp only [y,Pi.add_apply,Pi.smul_apply,smul_eq_mul,InitProtocol.observations_outside L.base _ t ha hb,
      mul_zero,add_zero]
  have pb : 0<B := eqB.symm ▸ div_pos pos hu
  have hiA : |A|≤1 := smallA.trans (by norm_num)
  have hiB : |B|≤1 := smallB.trans (by norm_num)
  refine ⟨hu,entry,?_,eqA,eqB,smallA,smallB,pb,?_,same,?_,C7DeployedLayout.history _ _ _ _ _ _ _ _,?_⟩
  · unfold q;rw [entry]; rfl
  · intro t
    by_cases ha : t.val=15
    · rw [show t=i 15 from Fin.ext ha];exact hiA
    by_cases hb : t.val=16
    · rw [show t=i 16 from Fin.ext hb];exact hiB
    rw [same t ha hb];exact box t
  · have headsEq := C7R3ReaderPrefix.real_heads L eps K (constant fs) he gs seed (C7DeployedLayout.word L word) k
    obtain ⟨_,_,b,hb,step⟩ := Deployed.nonidle eps K he L (constant fs) gain.1 gs (live k).caches headsEq x ready positive
    refine ⟨b,hb,?_⟩
    rw [C7DeployedLayout.feedback,here]
    unfold y outputs
    rw [entry]
    exact step
  · intro hn low neg
    have rr : A/((n:ℝ)*B)=OffGridReferenceCapture.referenceMoment p eps K word q := by
      rw [eqA,eqB,←mul_div_assoc,div_div_div_cancel_right₀ hu.ne']
      exact ratio
    have h := SingleRunMomentLoader.referenceMoment_range L.base.reader.base hn he gain.1 word neg
    have pa : 0≤A := by
      have hh := h.1
      rw [←rr] at hh
      simpa only [zero_mul] using (le_div_iff₀ (mul_pos (by exact_mod_cast hn : 0<(n:ℝ)) pb)).mp hh
    refine ⟨⟨pa,(le_abs_self _).trans hiA⟩,⟨pb.le,(le_abs_self _).trans hiB⟩,?_⟩
    intro σ r within close
    refine ⟨by omega,within,?_,rr,neg,close⟩
    rw [eqB,one_div]
    exact anchor_lower L eps K he fs gs seed word gain k u path hu control neg low

end
end Coconut.F4UniformMomentRun.Sample

namespace Coconut.F4UniformMomentRun.Sample
noncomputable section
open C7DeployedLayout (run network)
open C7SameNetworkBoot (constant)
open C7R3ReaderPrefix (net)
set_option maxHeartbeats 900000
set_option maxRecDepth 7000
set_option quotPrecheck false
variable {p n r : ℕ} (L : NoPELayout.Layout p) (eps K : ℚ) (he : 0 < eps)
  (fs : List (List Bool)) (gs : List (Groups.Group p r)) (seed : Phys p) (word : Fin n → Bool)



open ScaleBounds (Bounded)
open G2ExitCarrierBound (Legal logicalRead observed)
variable (g : Groups.Group p r)
local notation "allRows" => (gs++[g])
local notation "i" => Initialization.slot L.base
local notation "live" => run L allRows eps K he fs seed word
local notation "heads" => outputs L eps K he fs allRows seed word
local notation "readAt" => logicalRead L gs g eps K he fs seed word
local notation "domain" => Legal L gs g eps K he fs seed word
local notation "sample" => Clean L eps K he fs allRows seed word

theorem stored_read {k : ℕ} {x : Vec p} {a : ℝ} (hk : 0<K) (positive : 0<a)
    (here : (live k).hidden=a • pair x) (ready : Initialization.Ready L.base x) :
    readAt k a x = x + (BosProtocol.gainScale eps K a x)⁻¹ •
      EosRead.observations L.base.reader (heads k) := by
  unfold outputs
  rw [capture_input L eps K he fs allRows seed word hk k x positive here ready]
  unfold logicalRead observed run network net
  rw [List.map_append]
  rfl

theorem legal {k : ℕ} {x : Vec p} {a B : ℝ}
    (gain : BosBounds.GainBudget eps K) (hb : 1≤B) (positive : 0<a)
    (here : (live k).hidden=a • pair x) (path : sample k)
    (ready : Initialization.Ready L.base x) (box : Bounded 1 x)
    (unit : x (i 0)=1) (ctrl : x (i 9)=1) (left : x (i 15)=0) (right : x (i 16)=0)
    (keep : Groups.run allRows (readAt k a x) (i 0)=1) :
    domain B k := by
  have saved := stored_read L eps K he fs gs seed word g gain.1 positive here ready
  have out := active L eps K he fs allRows seed word gain positive here path ready box ctrl left right
  obtain ⟨_,_,_,_,_,_,_,_,bounds,_⟩ := out
  have eq : C7DeployedLayout.network L allRows eps K he fs =
      C7DeployedLayout.network L gs eps K he fs ++ [C7R3ReaderPrefix.compute L eps K he g] := by
    simp [network,net]
  unfold run at here
  rw [eq] at here
  refine ⟨a,x,positive,here,unit,ready,fun l => (box l).trans hb,?_,keep⟩
  rw [saved]
  exact fun l => (bounds l).trans hb

end
end Coconut.F4UniformMomentRun.Sample

namespace Coconut.F4UniformMomentRun.Sample
noncomputable section
open C7DeployedLayout (run History)
open ReadySlots (Shadow qprep)
open SampleSlots (reg)
open ScaleBounds (Bounded)
open G2ExitCarrierBound (Legal)
open DecodePrecisionSchedule (queryBits precision)
open ReferenceRawMoments (idealQuery)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000
set_option quotPrecheck false

variable {p n r m : ℕ} (R : ReadySlots.Layout p) (eps K : ℚ) (he : 0<eps)
    (fs : List (List Bool)) (gs : List (Groups.Group p r)) (seed : Phys p) (word : Fin n → Bool)
local notation "L" => R.base.base
local notation "W" => R.base
local notation "live" => run L gs eps K he fs seed word
local notation "I" => readInput L eps K he fs gs seed word
local notation "heads" => outputs L eps K he fs gs seed word
local notation "path" => Clean L eps K he fs gs seed word

/-- One local law on the compiled table. It is independent of the
initial amplitude, clock, length, word and generated history. -/
def WaitLaw :=
  ∀ (l : ℕ) (x : Vec p), WaitState.Waiting W l x → Groups.run gs x=WaitClock.step W x

theorem fixed_lane (v : Vec p) (j : ℕ) (i : Fin 17) (hi : i.val=8 ∨ 15 ≤ i.val) :
    WaitFeedback.run W (ReadyReset.reset R v) j (reg W i) =
      if i=8 then -v (qprep R) else 0 := by
  induction j with
  | zero =>
    rw [WaitFeedback.run,ReadyReset.reset_reg,if_neg (by omega)]
    split_ifs <;> first | rfl | omega
  | succ j ih =>
    rw [WaitFeedback.run,WaitClock.step_reg,if_neg (by omega),if_neg (by omega),
      if_neg (by omega),if_neg (by omega)]
    exact ih

theorem retain (v : Vec p) (j : ℕ) (i : Fin p) (hi : Shadow R i) :
    WaitFeedback.run W (ReadyReset.reset R v) j i = v i := by
  have bounds := ReadySlots.bounds R
  have lo := ReadySlots.shadow_before R i hi
  rw [WaitFeedback.run_high _ _ _ _ _ lo,ReadyReset.reset_shadow R v i hi]
  have := R.base.base.base.room
  unfold Shadow at hi
  omega

variable (gain : BosBounds.GainBudget eps K) (law : WaitLaw R gs)
    (t : ℕ) (v : Vec p) (prep : ReadyNetwork.Prepared R m v)
local notation "w" => WaitFeedback.run W (ReadyReset.reset R v)
include gain law prep

theorem wait {a : ℝ} (pos : 0<a) (reset : (live t).hidden = a • pair (ReadyReset.reset R v))
    (clean : path t) :
    path (t+(m+1)) ∧
    (∀ j ≤ m+1, ∃ b : ℝ, 0<b ∧ (live (t+j)).hidden=b • pair (w j)) ∧
    (∀ j ≤ m, Initialization.Ready R.base.base.base (w j) ∧ w j (reg W 0)=1 ∧
      Bounded 1 (w j) ∧ w j (reg W 9)=0 ∧
      Groups.run gs (w j) (reg W 0)=1) := by
  have waitAt (j : ℕ) (hj : j≤m) : WaitState.Waiting W (m-j) (w j) :=
    WaitFeedback.run_wait W (m-j) j _ (by
      rw [Nat.sub_add_cancel hj];exact ReadyNetwork.prepared_waiting R m v prep)
  have done := WaitFeedback.run_terminal W m _ (ReadyNetwork.prepared_waiting R m v prep)
  have yes (j : ℕ) (hj : j≤m+1) : Initialization.Ready R.base.base.base (w j) ∧ w j (reg W 0)=1 := by
    rcases hj.eq_or_lt with e|e
    · subst j;exact ⟨done.ready,done.carrier⟩
    exact ⟨(waitAt j (by omega)).ready,(waitAt j (by omega)).carrier⟩
  have reach (j : ℕ) (hj : j≤m+1) : ∃ b : ℝ, 0<b ∧ (live (t+j)).hidden=b • pair (w j) := by
    induction j with
    | zero => exact ⟨a,pos,reset⟩
    | succ j ih =>
      have h := waitAt j (by omega)
      rw [WaitFeedback.run,←law (m-j) _ h]
      exact C7DeployedLayout.physical_step L gs eps K he fs seed word gain.1 (t+j) _
        (ih (by omega)) h.ready h.capture
  refine ⟨?_,reach,?_⟩
  · intro i hi
    by_cases hl : i≤t
    · exact clean i hl
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hl)
    obtain ⟨b,gt,eq⟩ := reach j (by omega)
    exact ⟨b,w j,gt,eq,(yes j (by omega)).1⟩
  · intro j hj
    have h := waitAt j hj
    refine ⟨h.ready,h.carrier,fun i => abs_le.mpr (h.box i),h.capture,?_⟩
    rw [law _ _ h]
    exact (yes (j+1) (by omega)).2

end
end Coconut.F4UniformMomentRun.Sample

namespace Coconut.F4UniformMomentRun.Sample
noncomputable section
open C7DeployedLayout (run History)
open ReadySlots (Shadow qprep)
open SampleSlots (reg)
open ScaleBounds (Bounded)
open G2ExitCarrierBound (Legal)
open DecodePrecisionSchedule (queryBits precision)
open ReferenceRawMoments (idealQuery)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000
set_option quotPrecheck false

variable {p n r m : ℕ} (R : ReadySlots.Layout p) (eps K : ℚ) (he : 0<eps)
    (fs : List (List Bool)) (gs : List (Groups.Group p r)) (seed : Phys p) (word : Fin n → Bool)
local notation "L" => R.base.base
local notation "W" => R.base
local notation "live" => run L gs eps K he fs seed word
local notation "I" => readInput L eps K he fs gs seed word
local notation "heads" => outputs L eps K he fs gs seed word
local notation "path" => Clean L eps K he fs gs seed word

local notation "w" => WaitFeedback.run W
local notation "r₀" => reg W
local notation "ab" => readings L eps K he fs gs seed word
variable (gain : BosBounds.GainBudget eps K) (law : WaitLaw R gs)
    (t : ℕ) (v : Vec p) (prep : ReadyNetwork.Prepared R m v)
include gain law prep

/-- Only RESET is a physical entry. No intermediate WAIT vector or
CACHE, observation or final amplitude is an argument. The position is
zero-based; the two attention sums include their current token. -/
theorem wait_capture {a : ℝ} (pos : 0<a) (reset : (live t).hidden = a • pair (ReadyReset.reset R v))
    (clean : path t) :
    let k := t+(m+1)
    let x := w (ReadyReset.reset R v) (m+1)
    let q := I k (EosRead.pos R.base.base.base.reader 8)
    path k ∧ (∀ j ≤ m, Initialization.Ready R.base.base.base (w (ReadyReset.reset R v) j) ∧
      w (ReadyReset.reset R v) j (r₀ 0)=1 ∧ Bounded 1 (w (ReadyReset.reset R v) j) ∧
      w (ReadyReset.reset R v) j (r₀ 9)=0 ∧ Groups.run gs (w (ReadyReset.reset R v) j) (r₀ 0)=1) ∧
    ∃ b : ℝ, 0<b ∧ (live k).hidden = b • pair x ∧ WaitState.CaptureReady W x ∧
      let u := BosProtocol.gainScale eps K b x
      let y := x + u⁻¹ • EosRead.observations R.base.base.base.reader (heads k)
      let A := y (r₀ 15)
      let B := y (r₀ 16)
      0<u ∧ I k=u • pair x ∧ q = -u*v (qprep R) ∧
      q ≤ 0 ∧ (0<v (qprep R) → q<0) ∧ (v (qprep R)=0 → q=0) ∧
      A=(ab k).1/u ∧ B=(ab k).2/u ∧ |A|≤1/8 ∧ |B|≤1/4 ∧ 0<B ∧ Bounded 1 y ∧
      (∀ i, Shadow R i → y i = v i) ∧
      (∃ c : ℝ, 0<c ∧ (live (k+1)).hidden=c • pair (Groups.run gs y)) ∧
      History L gs eps K he fs seed word ∧
      (0<n → -(1/2:ℝ) ≤ q → A ∈ Set.Icc 0 1 ∧ B ∈ Set.Icc 0 1 ∧
        ∀ (σ j : ℕ), n+2+k ≤ Bus.horizon σ n →
          |q-idealQuery n j| < precision (queryBits p n) →
          Bus.Read p σ j (n+2+k) eps K word q A B) := by
  intro k x q
  obtain ⟨valid,trace,rows⟩ := wait R eps K he fs gs seed word gain law t v prep pos reset clean
  obtain ⟨b,hb,actual⟩ := trace (m+1) le_rfl
  have cap := WaitFeedback.run_terminal W m _ (ReadyNetwork.prepared_waiting R m v prep)
  have zero (i : Fin 17) (hi : 15 ≤ i.val) : x (r₀ i) = 0 :=
    (fixed_lane R v (m+1) i (Or.inr hi)).trans (if_neg (by omega))
  have xm : x (r₀ 8) = -v (qprep R) :=
    (fixed_lane R v (m+1) 8 (by decide)).trans (if_pos rfl)
  refine ⟨valid,rows,b,hb,actual,cap,?_⟩
  intro u y A B
  obtain ⟨hu,read,query,ha,hb',la,lb,pb,box,same,out,hist,budget⟩ :=
    active L eps K he fs gs seed word gain hb actual valid cap.ready
      (fun i => abs_le.mpr (cap.box i)) cap.capture (zero 15 (by decide)) (zero 16 (by decide))
  have eq : q = -u * v (qprep R) := query.trans (by change u*x (r₀ 8)=_;rw [xm,mul_neg,neg_mul])
  have sign : q≤0 := eq.symm ▸ mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu.le) prep.query.1
  refine ⟨hu,read,eq,sign,?_,?_,ha,hb',la,lb,pb,box,?_,out,hist,fun hn lo => budget hn lo sign⟩
  · intro gt;rw [eq];exact mul_neg_of_neg_of_pos (neg_neg_of_pos hu) gt
  · intro h;rw [eq,h,mul_zero]
  · intro i hi
    have lo : 17 ≤ i.val := by
      have bounds := ReadySlots.bounds R
      have := R.base.base.base.room
      unfold Shadow at hi
      omega
    exact (same i (by omega) (by omega)).trans (retain R v _ i hi)

end
end Coconut.F4UniformMomentRun.Sample

namespace Coconut.F4UniformMomentRun.Sample
noncomputable section
open C7DeployedLayout FiniteCircuit C7FixedTrialToRecords
open C7R9Network (Program width stored)
open C7R9Tap (base)
open G2TerminalTransport (baseCommit commit rawCommit)
open G2DeployedParameters (widen_eval)
open private Coconut.C7R9Merge.padFront Coconut.C7R9Merge.combine
  Coconut.C7R9Merge.padFront_eval Coconut.C7R9Merge.combine_eval from Coconut.C7FixedTrialToRecords

set_option maxHeartbeats 800000
set_option maxRecDepth 8000
set_option quotPrecheck false
variable {p d r s m : ℕ} (R : ReadySlots.Layout p) (fit : Fits d R.base.base) (pr : Program d r s)
local notation "b" => base d
local notation "pad" => C7R9Outer.pad (base d)
local notation "S" => R.base

/-- The split C.7 merge only adds the other two banks to the first.
In particular it fixes a clean one-bank input regardless of next. -/
theorem merge_identity (x : Vec (base d)) :
    Groups.eval (baseCommit pr) (stored d x 0) = stored d x 0 := by
  let z := Coconut.C7R9Merge.padFront (C7R9Guard.H b)
    (Coconut.C7R9Merge.combine pad (2+r+s) pr.release)
  have split : ∃ xs, C7R9Network.rows pr=xs++[z] := by
    unfold C7R9Network.rows C7R9Join.rows Coconut.C7R9Merge.rowsPadded Coconut.C7R9Merge.rows
    rw [List.map_append,List.map_singleton,←List.cons_append]
    exact ⟨_,rfl⟩
  have last : baseCommit pr=z := by
    obtain ⟨xs,h⟩ := split
    exact (show ∀ (l : List _) (ne : l≠[]), l=xs++[z] → l.getLast ne=z by
      intro l ne eq;subst l;simp) _ _ h
  have eq : stored d x 0 =
      Fin.append x (Fin.append (0:Vec b) (Fin.append (0:Vec b) (0:Vec pad))) := by
    simp only [stored,C7R9Guard.embed,ite_self];rfl
  rw [last,eq]
  unfold z
  erw [Coconut.C7R9Merge.padFront_eval,Coconut.C7R9Merge.combine_eval]
  have zero : qmul pr.release (0:Vec b)=0 := by
    funext i;simp [qmul]
  rw [zero,add_zero,add_zero]

theorem clean_commit {x : Vec p} (clear : WaitClock.Clean S x) :
    Groups.eval (commit fit pr) x=x := by
  have top (i : Fin (C7R9Network.width d)) (hi : b ≤ i.val) : x (move fit i)=0 := by
    apply clear
    rw [move_val,address]
    have big : 205 ≤ b := (show 205≤C7SameNetworkBoot.readerWidth d by
      have := C7R9ReadyLayout.reader_room d;omega).trans (Nat.le_add_right _ _)
    split_ifs <;> omega
  let v := fun i => x (callerAt fit i)
  have eq : x ∘ move fit=stored d v 0 := by
    rw [C7R9Network.no_scratch]
    funext i
    refine Fin.addCases (m:=base d) (n:=base d+(base d+pad)) ?_ ?_ i
    · intro l
      rw [Fin.append_left];rfl
    · intro l
      rw [Fin.append_right]
      exact top _ (Nat.le_add_right _ _)
  rw [commit,widen_eval,rawCommit]
  funext i
  by_cases h : ∃ j, move fit j=i
  · obtain ⟨j,rfl⟩ := h
    rw [compile_on,eq,merge_identity,←eq]
    rfl
  exact compile_off _ _ _ _ h

/-- At the final WAIT input the capture register must change from zero
to one. The deployed merge alone cannot do so with all scratch zero. -/
theorem wait_obstruction (v : Vec p) (prep : ReadyNetwork.Prepared R m v) :
    ¬ G2TargetPrefix.WaitSteps R fit pr v m := by
  intro w
  let x := ReadyReset.reset R v
  let z := WaitFeedback.run S x m
  have initial := ReadyNetwork.prepared_waiting R m v prep
  have old : WaitState.Waiting S 0 z :=
    WaitFeedback.run_wait S 0 m x (by simpa [x] using initial)
  have fin := WaitFeedback.run_terminal S m x initial
  have step : Groups.eval (commit fit pr) (WaitClock.clocked S z) = WaitClock.step S z :=
    w.commit_step m le_rfl
  rw [clean_commit R fit pr (WaitClock.clocked_clean S z old.clean)] at step
  have captured : WaitClock.step S z (SampleSlots.reg S 9)=1 := fin.capture
  rw [←step,WaitClock.clocked_reg] at captured
  change z (SampleSlots.reg S 9)=1 at captured
  exact zero_ne_one (old.capture.symm.trans captured)

end
end Coconut.F4UniformMomentRun.Sample

namespace Coconut.F4UniformMomentRun.Caller
noncomputable section
open C7SameNetworkBoot (readerWidth)
open C7R9Tap (base)
open C7R9ReadyLayout (control fixedSlot reader_room)
open C7DeployedLayout (Fits callerAt)
open Successor (B C Room)
open FiniteCircuit (basis dot dot_zero dot_basis)
open ScaleBounds (Bounded)
set_option maxRecDepth 6000
set_option maxHeartbeats 700000
set_option quotPrecheck false
variable {d a : ℕ}

/-- Z is the first word of the contiguous private tapes still live
when a coefficient is delivered. Only their complete stack words
cross the call. Temporary query state has no address here. -/
structure Plan (d a : ℕ) where
  Z : ℕ
  extra : ℕ
  lo : 16 ≤ a
  separate : C a + 30 ≤ Z
  high : Z + extra ≤ readerWidth d
  budget : 26 + extra ≤ 96

variable (P : Plan d a)
abbrev Idx (P : Plan d a) := Fin (26+P.extra)

/-- Six digital frames, Ω22, thirteen G.3 cells, canonical length,
round, u, L, coefficient magnitude and sign, then private stacks. -/
def index (j : ℕ) : ℕ :=
  if j<2 then 34+j else
  if j<3 then 52 else
  if j<4 then 56 else
  if j<5 then 58 else
  if j<6 then 60 else
  if j<7 then 187 else
  if j<20 then B+2+(j-4) else
  if j<21 then C a else
  if j<24 then C a+10+(j-21) else
  if j<25 then C a+20 else
  if j<26 then C a+28 else P.Z+(j-26)

theorem ordered : StrictMono (index P) := by
  apply strictMono_nat_of_lt_succ
  intro j
  have u := P.lo
  have v := P.separate
  have first : 206≤B := by unfold B;omega
  unfold C at v
  by_cases hj : j<26
  · interval_cases j <;> norm_num [index,C] <;> omega
  simp (disch := omega) only [index, if_neg]; omega

theorem extent (i : Idx P) :
    34 ≤ index P i ∧ (index P i<69 ∨ 165 ≤ index P i) ∧ index P i < readerWidth d := by
  have low : index P 0=34 := rfl
  have high : index P (26+P.extra)=P.Z+P.extra := by
    simp (disch := omega) only [index, if_neg]; omega
  refine ⟨low.ge.trans ((ordered P).monotone (Nat.zero_le _)),?_,
    ((ordered P i.isLt).trans_eq high).trans_le P.high⟩
  by_cases h : i.val<6
  · exact Or.inl (((ordered P).monotone (show i.val≤5 by omega)).trans_lt
      (show index P 5 < 69 by change 60<69;omega))
  exact Or.inr ((show 165 ≤ index P 6 by change 165≤187;omega).trans
    ((ordered P).monotone (by omega)))

def source : Idx P ↪ Fin (base d) where
  toFun i := ⟨index P i.val,(extent P i).2.2.trans_le (Nat.le_add_right _ _)⟩
  inj' _ _ h := Fin.ext ((ordered P).injective (congrArg Fin.val h))

def backup : Idx P ↪ Fin (base d) where
  toFun i := ⟨69+i.val,by
    have := P.budget
    have := reader_room d
    unfold base;omega⟩
  inj' _ _ h := Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

theorem disjoint (i j : Idx P) : source P i ≠ backup P j := by
  intro e
  have h : index P i=69+j.val := congrArg Fin.val e
  have := (extent P i).2.1
  have := P.budget
  omega

theorem physical_backup {p : ℕ} (R : ReadySlots.Layout p) (fit : Fits d R.base.base) (i : Idx P) :
    ReadySlots.Shadow R (callerAt fit (backup P i)) := by
  have e : callerAt fit (backup P i) =
      NoPELayout.shadow R.base.base ((i.castLE P.budget).castLE fit.shadow) :=
    C7DeployedLayout.move_shadow fit (i.castLE P.budget)
  rw [e]
  unfold ReadySlots.Shadow NoPELayout.shadow NoPELayout.analogStart
  have := P.budget
  have := fit.shadow
  change _ ≤ NoPELayout.shadowStart R.base.base+i.val ∧
    NoPELayout.shadowStart R.base.base+i.val < NoPELayout.shadowStart R.base.base+R.base.base.shadowCount
  omega

end
end Coconut.F4UniformMomentRun.Caller

namespace Coconut.F4UniformMomentRun.Caller
noncomputable section
open C7SameNetworkBoot (readerWidth)
open C7R9Tap (base)
open C7R9ReadyLayout (control fixedSlot reader_room)
open C7DeployedLayout (Fits callerAt)
open Successor (B C Room)
open FiniteCircuit (basis dot dot_zero dot_basis)
open ScaleBounds (Bounded)
set_option maxRecDepth 6000
set_option maxHeartbeats 700000
set_option quotPrecheck false
variable {d a : ℕ}


variable (P : Plan d a)
local notation "src" => source P
local notation "bak" => backup P

/-- One homogeneous rational copy group on the caller side of the mux. -/
def save : Groups.Group (base d) 0 where
  A l := if h : ∃ i, bak i=l then basis (src h.choose) else basis l
  C := 0
  D := 0

/-- CAPTURE stores the two observations in slots 17 and 18 (zero
based) and enters RETURN. Slot 6 and the shadow are the only other
data forwarded alongside the unit. -/
def buffer (d : ℕ) : Groups.Group (base d) 0 where
  A l :=
    if l.val=0 ∨ (69≤l.val ∧ l.val<165) then basis l
    else if l.val=6 ∨ l.val=28 then basis (fixedSlot d 0)
    else if l.val=17 then basis (fixedSlot d 15)
    else if l.val=18 then basis (fixedSlot d 16) else 0
  C := 0
  D := 0

/-- One simultaneous restore; all shadow inputs and buffer values
are consumed before the writes, and no query scratch survives. -/
def restore : Groups.Group (base d) 0 where
  A l :=
    if h : ∃ i, src i=l then basis (bak h.choose)
    else if l.val=0 ∨ l.val=6 ∨ l.val=29 then basis (fixedSlot d 0)
    else if l.val=19 then basis (fixedSlot d 17)
    else if l.val=20 then basis (fixedSlot d 18) else 0
  C := 0
  D := 0

theorem linear (g : Groups.Group (base d) 0) (v : Vec (base d)) (l : Fin (base d)) :
    Groups.eval g v l = dot (g.A l) v := by
  change dot (g.A l) v + dot (g.D l) _ = _
  have zero : g.D l=0 := by funext i;exact Fin.elim0 i
  rw [zero,dot_zero,add_zero]

theorem saved (v : Vec (base d)) (i : Idx P) :
    Groups.eval (save P) v (bak i) = v (src i) := by
  have h : ∃ j, bak j=bak i := ⟨i,rfl⟩
  simp only [linear,save,dif_pos h,(bak).injective h.choose_spec,dot_basis]

theorem original (v : Vec (base d)) (i : Idx P) :
    Groups.eval (save P) v (src i) = v (src i) := by
  have h : ¬∃ j, bak j=src i := fun ⟨j,e⟩ => disjoint P i j e.symm
  simp only [linear,save,dif_neg h,dot_basis]

theorem shadow (v : Vec (base d)) (i : Idx P) :
    Groups.eval (buffer d) v (bak i) = v (bak i) := by
  have h : 69≤(bak i).val ∧ (bak i).val<165 := by
    change 69≤69+i.val ∧ 69+i.val<165
    have := P.budget;omega
  rw [linear]
  simp [buffer,h]

theorem restored (v : Vec (base d)) (i : Idx P) :
    Groups.eval (restore P) v (src i) = v (bak i) := by
  have h : ∃ j, src j=src i := ⟨i,rfl⟩
  simp only [linear,restore,dif_pos h,(src).injective h.choose_spec,dot_basis]

theorem exposed (j : Fin (base d)) (hj : j.val<34 ∨ (69≤j.val ∧ j.val<165)) :
    ¬∃ i, src i=j := by
  rintro ⟨i,rfl⟩
  have := extent P i
  change index P i < 34 ∨ (69 ≤ index P i ∧ index P i<165) at hj
  omega

theorem erased (v : Vec (base d)) (i : Idx P) :
    Groups.eval (restore P) v (bak i) = 0 := by
  have h : ¬∃ j, src j=bak i := fun ⟨j,e⟩ => disjoint P j i e
  have lo : 69 ≤ (bak i).val := Nat.le_add_right _ _
  simp only [linear,restore,dif_neg h]
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),dot_zero]

end
end Coconut.F4UniformMomentRun.Caller

namespace Coconut.F4UniformMomentRun.Caller
noncomputable section
open C7SameNetworkBoot (readerWidth)
open C7R9Tap (base)
open C7R9ReadyLayout (control fixedSlot reader_room)
open C7DeployedLayout (Fits callerAt)
open Successor (B C Room)
open FiniteCircuit (basis dot dot_zero dot_basis)
open ScaleBounds (Bounded)
set_option maxRecDepth 6000
set_option maxHeartbeats 700000
set_option quotPrecheck false
variable {d a : ℕ}


variable (P : Plan d a)
local notation "src" => source P
local notation "bak" => backup P


open SampleSlots (reg)
variable {p : ℕ} (R : ReadySlots.Layout p) (fit : Fits d R.base.base)

def pull (v : Vec p) : Vec (base d) := v ∘ callerAt fit

def Held (v : Vec p) (x : Vec (base d)) : Prop :=
  ∀ i, pull R fit v (bak i)=x (src i)

/-- Only the backup is read across the reset and the whole clock. -/
theorem reset_holds {v : Vec p} {x : Vec (base d)} (saved : Held P R fit v x) (j : ℕ) :
    Held P R fit (WaitFeedback.run R.base (ReadyReset.reset R v) j) x := by
  intro i
  exact (Sample.retain R v j _ (physical_backup P R fit i)).trans (saved i)

theorem saved_held (x : Vec (base d)) :
    Held P R fit (Successor.physical fit (Groups.eval (save P) x)) x := by
  intro i
  unfold pull
  rw [Function.comp_apply,Successor.physical,callerAt,C7DeployedLayout.push_image]
  exact (C7R9Network.lower _ 0 _).trans (saved P x i)

theorem acc_address :
    (src (⟨6,by omega⟩ : Idx P)).val=187 ∧ (bak (⟨6,by omega⟩ : Idx P)).val=75 := ⟨rfl,rfl⟩

theorem writeback (y : Vec (base d)) :
    let z := Groups.eval (buffer d) y
    let out := Groups.eval (restore P) z
    z (fixedSlot d 17)=y (fixedSlot d 15) ∧ z (fixedSlot d 18)=y (fixedSlot d 16) ∧
    z (control d 3)=y (fixedSlot d 0) ∧ z (fixedSlot d 9)=0 ∧
    out (fixedSlot d 19)=y (fixedSlot d 15) ∧ out (fixedSlot d 20)=y (fixedSlot d 16) ∧
    out (control d 4)=y (fixedSlot d 0) ∧ out (fixedSlot d 17)=0 ∧ out (fixedSlot d 18)=0 ∧
    (∀ i, out (src i)=y (bak i)) ∧ (∀ i, out (bak i)=0) := by
  intro z out
  have read (i : Fin 25) : ¬∃ k, src k=fixedSlot d i :=
    exposed P _ (Or.inl (show i.val < 34 by omega))
  have rd : ¬∃ k, src k=control d 4 := exposed P _ (Or.inl (by change 29<34;decide))
  have hA : z (fixedSlot d 17)=y (fixedSlot d 15) := by
    simp only [z,linear];norm_num [buffer,fixedSlot,Fin.coe_ofNat_eq_mod]
  have hB : z (fixedSlot d 18)=y (fixedSlot d 16) := by
    simp only [z,linear];norm_num [buffer,fixedSlot,Fin.coe_ofNat_eq_mod]
  have hu : z (fixedSlot d 0)=y (fixedSlot d 0) := by
    simp only [z,linear];norm_num [buffer,fixedSlot,Fin.coe_ofNat_eq_mod]
  refine ⟨hA,hB,?_,?_,?_,?_,?_,?_,?_,
    fun i => (restored P z i).trans (shadow P y i),erased P z⟩
  · simp only [z,linear];norm_num [buffer,C7R9ReadyLayout.control,Fin.coe_ofNat_eq_mod]
  · simp only [z,linear];norm_num [buffer,fixedSlot,Fin.coe_ofNat_eq_mod]
  · simp only [out,linear,restore,dif_neg (read _)]
    norm_num [fixedSlot,Fin.coe_ofNat_eq_mod] at hA ⊢
    exact hA
  · simp only [out,linear,restore,dif_neg (read _)]
    norm_num [fixedSlot,Fin.coe_ofNat_eq_mod] at hB ⊢
    exact hB
  · simp only [out,linear,restore,dif_neg rd]
    norm_num [C7R9ReadyLayout.control,Fin.coe_ofNat_eq_mod];exact hu
  · simp only [out,linear,restore,dif_neg (read _)];norm_num [fixedSlot,Fin.coe_ofNat_eq_mod]
  · simp only [out,linear,restore,dif_neg (read _)];norm_num [fixedSlot,Fin.coe_ofNat_eq_mod]

end
end Coconut.F4UniformMomentRun.Caller

namespace Coconut.F4UniformMomentRun.Caller
noncomputable section
open C7SameNetworkBoot (readerWidth)
open C7R9Tap (base)
open C7R9ReadyLayout (control fixedSlot reader_room)
open C7DeployedLayout (Fits callerAt)
open Successor (B C Room)
open FiniteCircuit (basis dot dot_zero dot_basis)
open ScaleBounds (Bounded)
set_option maxRecDepth 6000
set_option maxHeartbeats 700000
set_option quotPrecheck false
variable {d a : ℕ}


variable (P : Plan d a)
local notation "src" => source P
local notation "bak" => backup P


open SampleSlots (reg)
variable {p : ℕ} (R : ReadySlots.Layout p) (fit : Fits d R.base.base)


open ReadySlots (Shadow)
open SampleSlots (reg)
open ScaleBounds (Bounded)
open DecodePrecisionSchedule (queryBits precision)
open ReferenceRawMoments (idealQuery)
variable {n r m : ℕ} (eps K : ℚ) (he : 0<eps)
    (fs : List (List Bool)) (gs : List (Groups.Group p r)) (seed : Phys p) (word : Fin n → Bool)
local notation "L" => R.base.base
local notation "W" => R.base
local notation "live" => C7DeployedLayout.run L gs eps K he fs seed word
local notation "I" => Sample.readInput L eps K he fs gs seed word
local notation "heads" => Sample.outputs L eps K he fs gs seed word
local notation "path" => Sample.Clean L eps K he fs gs seed word
local notation "addr" => callerAt fit
local notation "ab" => Sample.readings L eps K he fs gs seed word

theorem front (x : Vec p) (i : Fin 17) :
    pull R fit x (fixedSlot d (i.castLE (show 17≤25 by decide))) = x (reg W i) := by
  have eq : addr (fixedSlot d (i.castLE (show 17≤25 by decide))) = reg W i := by
    apply Fin.ext
    rw [C7DeployedLayout.callerAt_val]
    change C7DeployedLayout.address L i.val=i.val
    rw [C7DeployedLayout.address,if_pos (by omega)]
  exact congrArg x eq

/-- Local physical instruction laws, only at the two relevant inputs.
Both are equalities of *full* runs, including the clocks and commit.
No hypothesis is made about arbitrary garbage caller registers. -/
def Writes (y : Vec p) :=
  let z := Groups.eval (buffer d) (pull R fit y)
  Groups.run gs y = Successor.physical fit z ∧
  Groups.run gs (Successor.physical fit z) = Successor.physical fit (Groups.eval (restore P) z)

def Location (j : ℕ) (x : Vec (base d)) :=
  ∃ c : ℝ, 0<c ∧ (live j).hidden = c • pair (Successor.physical fit x)

theorem buffer_ready (x : Vec (base d)) :
    let z := Successor.physical fit (Groups.eval (buffer d) x)
    Initialization.Ready R.base.base.base z ∧ z (reg W 9)=0 := by
  intro z
  have low (i : Fin 17) : z (reg W i) =
      Groups.eval (buffer d) x (fixedSlot d (i.castLE (show 17≤25 by decide))) := by
    rw [←front R fit z i]
    unfold z pull
    rw [Function.comp_apply,Successor.physical,callerAt,C7DeployedLayout.push_image]
    exact C7R9Network.lower _ _ _
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i hi
    let j : Fin 17 := ⟨i.val,by omega⟩
    have eq : i=reg W j := Fin.ext rfl
    rw [eq,low,linear]
    have lo : 1 ≤ j.val ∧ j.val≤5 := hi
    have h0 : ¬(j.val = 0 ∨ 69 ≤ j.val ∧ j.val < 165) := by omega
    have h1 : ¬(j.val = 6 ∨ j.val=28) := by omega
    have h2 : j.val ≠ 17 := by omega
    have h3 : j.val ≠ 18 := by omega
    simp only [buffer,Fin.castLE,fixedSlot,Fin.val_mk,if_neg h0,if_neg h1,if_neg h2,if_neg h3,dot_zero]
  · change z (reg W 6) = z (reg W 0)
    rw [low,low,linear,linear]
    norm_num [buffer,Fin.castLE,fixedSlot,Fin.coe_ofNat_eq_mod]
  · rw [low,linear]
    norm_num [buffer,Fin.castLE,fixedSlot,Fin.coe_ofNat_eq_mod]

end
end Coconut.F4UniformMomentRun.Caller

namespace Coconut.F4UniformMomentRun.Caller
noncomputable section
open C7SameNetworkBoot (readerWidth)
open C7R9Tap (base)
open C7R9ReadyLayout (control fixedSlot reader_room)
open C7DeployedLayout (Fits callerAt)
open Successor (B C Room)
open FiniteCircuit (basis dot dot_zero dot_basis)
open ScaleBounds (Bounded)
set_option maxRecDepth 6000
set_option maxHeartbeats 700000
set_option quotPrecheck false
variable {d a : ℕ}


variable (P : Plan d a)
local notation "src" => source P
local notation "bak" => backup P


open SampleSlots (reg)
variable {p : ℕ} (R : ReadySlots.Layout p) (fit : Fits d R.base.base)


open ReadySlots (Shadow)
open SampleSlots (reg)
open ScaleBounds (Bounded)
open DecodePrecisionSchedule (queryBits precision)
open ReferenceRawMoments (idealQuery)
variable {n r m : ℕ} (eps K : ℚ) (he : 0<eps)
    (fs : List (List Bool)) (gs : List (Groups.Group p r)) (seed : Phys p) (word : Fin n → Bool)
local notation "L" => R.base.base
local notation "W" => R.base
local notation "live" => C7DeployedLayout.run L gs eps K he fs seed word
local notation "I" => Sample.readInput L eps K he fs gs seed word
local notation "heads" => Sample.outputs L eps K he fs gs seed word
local notation "path" => Sample.Clean L eps K he fs gs seed word
local notation "addr" => callerAt fit
local notation "ab" => Sample.readings L eps K he fs gs seed word


/-- One reached RESET plus two local instruction equalities on its
actual CAPTURE and RETURN inputs. All saved values, including Ω22,
are traced to the same original narrow row. -/
theorem returned (gain : BosBounds.GainBudget eps K) (law : Sample.WaitLaw R gs)
    (t : ℕ) (v : Vec p) (prep : ReadyNetwork.Prepared R m v)
    {b : ℝ} (pos : 0<b) (reset : (live t).hidden=b • pair (ReadyReset.reset R v))
    (clean : path t) (x : Vec (base d)) (held : Held P R fit v x) :
    let k := t+(m+1)
    let query := I k (EosRead.pos R.base.base.base.reader 8)
    let terminal := WaitFeedback.run W (ReadyReset.reset R v) (m+1)
    ∃ u : ℝ, 0<u ∧ I k=u • pair terminal ∧ query= -u * v (ReadySlots.qprep R) ∧
      (0<v (ReadySlots.qprep R) → query<0) ∧
      let y := terminal + u⁻¹ • EosRead.observations R.base.base.base.reader (heads k)
      let z := Groups.eval (buffer d) (pull R fit y)
      let out := Groups.eval (restore P) z
      let A := out (fixedSlot d 19)
      let B' := out (fixedSlot d 20)
      (∀ i, y (addr (bak i))=x (src i)) ∧
      (∀ i, out (src i)=x (src i)) ∧ (∀ i, out (bak i)=0) ∧
      A=(ab k).1/u ∧ B'=(ab k).2/u ∧ |A|≤1/8 ∧ 0<B' ∧ B'≤1/4 ∧
      z (control d 3)=1 ∧ out (control d 4)=1 ∧
      (0<n → -(1/2:ℝ) ≤ query →
        ∀ σ j, n+2+k ≤ Bus.horizon σ n →
          |query-idealQuery n j| < precision (queryBits p n) →
          Bus.Read p σ j (n+2+k) eps K word query A B') ∧
      (Writes P R fit gs y →
        Location R fit eps K he fs gs seed word (k+1) z ∧
        Location R fit eps K he fs gs seed word (k+2) out ∧
        C7DeployedLayout.History L gs eps K he fs seed word) := by
  intro k query terminal
  obtain ⟨_,_,c,_,_,cap,hu,first,q,_,strict,_,A,B',ha,hb,pb,_,keep,real,hist,valid⟩ :=
    Sample.wait_capture R eps K he fs gs seed word gain law t v prep pos reset clean
  let u := BosProtocol.gainScale eps K c terminal
  refine ⟨u,hu,first,q,strict,?_⟩
  intro y z out left right
  obtain ⟨_,_,pc,_,la,lb,ret,_,_,restoreAll,zero⟩ := writeback P (pull R fit y)
  have pairL : left=y (reg W 15) := la.trans (front R fit y 15)
  have pairR : right=y (reg W 16) := lb.trans (front R fit y 16)
  have eq (i) : y (addr (bak i))=x (src i) :=
    (keep _ (physical_backup P R fit i)).trans (held i)
  have carrier : pull R fit y (fixedSlot d 0)=1 := by
    rw [show pull R fit y (fixedSlot d 0)=y (reg W 0) from front R fit y 0]
    simp only [y,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      InitProtocol.observations_outside R.base.base.base _ (reg W 0) (show (0:ℕ) ≠ 15 by decide) (show (0:ℕ) ≠ 16 by decide),
      mul_zero,add_zero]
    exact cap.carrier
  refine ⟨eq,fun i => (restoreAll i).trans (eq i),zero,pairL.trans A,pairR.trans B',
    by rw [pairL];exact ha,by rw [pairR];exact pb,by rw [pairR];exact (le_abs_self _).trans hb,
    pc.trans carrier,ret.trans carrier,?_,?_⟩
  · intro hn lo σ j within accurate
    rw [pairL,pairR]
    exact (valid hn lo).2.2 _ _ within accurate
  · intro writes
    rw [writes.1] at real
    obtain ⟨ready,off⟩ := buffer_ready R fit (pull R fit y)
    have step := C7DeployedLayout.physical_step L gs eps K he fs seed word gain.1 (k+1) _
      real ready off
    rw [writes.2] at step
    exact ⟨real,step,hist⟩
end
end Coconut.F4UniformMomentRun.Caller

namespace Coconut.F4UniformMomentRun.Caller
noncomputable section
open C7SameNetworkBoot (readerWidth)
open C7R9Tap (base)
open C7R9ReadyLayout (control fixedSlot reader_room)
open C7DeployedLayout (Fits callerAt)
open Successor (B C Room)
open FiniteCircuit (basis dot dot_zero dot_basis)
open ScaleBounds (Bounded)
set_option maxRecDepth 6000
set_option maxHeartbeats 700000
set_option quotPrecheck false
variable {d a : ℕ}


open C7R9Network (Live)
open G2DeployedParameters (LowIdle)
open Bus.Wide (enable)
open Successor (On lane ready tag exitCell)
open PostC7BudgetSetup.BudgetTape (W)
variable (P : Plan d a)

local notation "ret" => (source P ⟨1,by omega⟩)
local notation "hu" => (fixedSlot d 0)
local notation "src" => source P
local notation "bak" => backup P

include P in
theorem capacity : C a+30 ≤ readerWidth d := P.separate.trans ((Nat.le_add_right _ _).trans P.high)

theorem space (P : Plan d a) : Room d a := by
  unfold Room
  have := capacity P
  omega

def phase (P : Plan d a) (i : Fin 8) : Fin (base d) :=
  ⟨C a+2+i.val, by have := capacity P;unfold base;omega⟩

theorem phase_ok (i : Fin 8) : Successor.Phase a (phase P i) :=
  ⟨Nat.le_add_right _ _,by change C a+2+i.val < readerWidth d; have := capacity P;omega⟩

def switch (a : ℕ) (i : Fin 8) (k : ℕ) : Prop :=
  k=33 ∨ k=206+W+1 ∨ k=B+1 ∨ k=C a+1 ∨ k=C a+2+i.val

open Classical in
/-- Dret is the actual saved caller cell. The loading query has a
single continuation. Its Fin 4 digit 3 is the *largest* digit, so
two ReLUs suffice to detect it for every stack tail. Only this
continuation raises the new phase and the reserved caller tags. -/
def jump (i : Fin 8) : Groups.Group (base d) 2 where
  A j := if j.val=35 then (10:ℚ) • basis ret - (4:ℚ) • basis hu
    else if j.val=29 ∨ switch a i j.val then 0 else basis j
  C k := (20:ℚ) • basis ret - (if k=0 then (7:ℚ) else 8) • basis hu
  D j := if switch a i j.val then basis 0 - basis 1 else 0

def signal (x z : ℝ) := relu (20*x-7*z) - relu (20*x-8*z)

theorem detect (ds : List (Fin 4)) :
    signal (Stack.encode ds) 1 = if Stack.top ds=4 then 1 else 0 := by
  cases ds with
  | nil => norm_num [signal,Stack.top,Stack.encode,relu]
  | cons k ds =>
    have hlo := (Stack.encode_bounds ds).1
    have hhi := (Stack.encode_bounds ds).2.trans_lt (Stack.cap_lt_half _)
    have eq := Stack.pop_cons k ds
    norm_num [Stack.base,Stack.digit] at eq
    by_cases hit : k.val+1=4
    · have h : (k.val:ℝ)+1=4 := by exact_mod_cast hit
      rw [Stack.top,if_pos hit,signal,relu,relu]
      rw [max_eq_left (by linarith),max_eq_left (by linarith)]
      ring
    have lo : (k.val:ℝ)+1 ≤ 3 := by exact_mod_cast (show k.val+1≤3 by omega)
    rw [Stack.top,if_neg hit,signal,relu,relu]
    rw [max_eq_right (by linarith),max_eq_right (by linarith),sub_zero]

open Classical in
theorem jump_eval (i : Fin 8) (x : Vec (base d)) (j : Fin (base d)) :
    Groups.eval (jump P i) x j =
      if j.val=35 then 10*x ret - 4*x hu
      else if switch a i j.val then signal (x ret) (x hu)
      else if j.val=29 then 0 else x j := by
  have big : 206 ≤ B := by unfold B; omega
  have hc : 206 ≤ C a := by unfold C;omega
  have off : j.val=35 → ¬switch a i j.val := by unfold switch;omega
  change dot ((jump P i).A j) x + dot ((jump P i).D j) (fun k => relu (dot ((jump P i).C k) x)) = _
  by_cases hj : j.val=35
  · have no : ¬switch a i 35 := by unfold switch;omega
    simp [jump,hj,no]
  by_cases hs : switch a i j.val
  · norm_num [jump,hj,hs,signal]
  simp [jump,hj,hs]
  split <;> simp

end
end Coconut.F4UniformMomentRun.Caller

namespace Coconut.F4UniformMomentRun.Caller
noncomputable section
open C7SameNetworkBoot (readerWidth)
open C7R9Tap (base)
open C7R9ReadyLayout (control fixedSlot reader_room)
open C7DeployedLayout (Fits callerAt)
open Successor (B C Room)
open FiniteCircuit (basis dot dot_zero dot_basis)
open ScaleBounds (Bounded)
set_option maxRecDepth 6000
set_option maxHeartbeats 700000
set_option quotPrecheck false
variable {d a : ℕ}


open C7R9Network (Live)
open G2DeployedParameters (LowIdle)
open Bus.Wide (enable)
open Successor (On lane ready tag exitCell)
open PostC7BudgetSetup.BudgetTape (W)
variable (P : Plan d a)

local notation "ret" => (source P ⟨1,by omega⟩)
local notation "hu" => (fixedSlot d 0)
local notation "src" => source P
local notation "bak" => backup P

local notation "clock" => Initialization.slot (C7SameNetworkBoot.layout d).base
local notation "caps" => C a

theorem partition (l : Idx P) :
    let j := (src l).val
    j ≤ 60 ∨ j=187 ∨ (B+5 ≤ j ∧ j < caps+1) ∨ caps+10 ≤ j := by
  intro j
  by_cases hl : l.val ≤ 6
  · rcases hl.eq_or_lt with h|h
    · right;left;change index P l.val=187;rw [h];rfl
    · left;exact (ordered P).monotone (show l.val≤5 by omega) |>.trans (le_refl (index P 5))
  by_cases h₁ : l.val ≤ 20
  · have lower : index P 7 ≤ j := (ordered P).monotone (by omega)
    have upper : j ≤ index P 20 := (ordered P).monotone h₁
    change B+5 ≤ j at lower
    change j ≤ caps at upper
    omega
  have lower : index P 21 ≤ j := (ordered P).monotone (by omega)
  change caps+10 ≤ j at lower
  exact Or.inr (Or.inr (Or.inr lower))

theorem kept (i : Fin 8) (x : Vec (base d)) (l : Idx P) (hl : l.val≠1) :
    Groups.eval (jump P i) x (src l) = x (src l) := by
  have lo : 34 ≤ (src l).val := (extent P l).1
  have ny : (src l).val ≠ 35 := by
    intro h
    have eq : src l=ret := Fin.ext h
    exact hl (congrArg Fin.val ((src).injective eq))
  have off : ¬switch a i (src l).val := by
    have hl' := partition P l
    dsimp only at hl'
    unfold switch
    unfold C B at *
    omega
  rw [jump_eval,if_neg ny,if_neg off,if_neg (by omega)]

theorem restored_zero (v : Vec (base d)) (j : Fin (base d))
    (outside : (j.val=205 ∨ (caps+1 ≤ j.val ∧ j.val < caps+10)) ∨ readerWidth d ≤ j.val) :
    Groups.eval (restore P) v j = 0 := by
  have large : 206 ≤ B := by unfold B;omega
  have cap : 206 ≤ caps := by unfold C;omega
  have size := capacity P
  have off : ¬∃ l, src l=j := by
    rintro ⟨l,rfl⟩
    have split := partition P l
    dsimp only at split
    have high : (src l).val < readerWidth d := (extent P l).2.2
    omega
  rw [linear]
  simp only [restore,dif_neg off,if_neg (show ¬(j.val=0 ∨ j.val=6 ∨ j.val=29) by omega),
    if_neg (show j.val≠19 by omega),if_neg (show j.val≠20 by omega),dot_zero]

theorem restored_low (v : Vec (base d)) (j : Fin (base d)) (hj : j.val<34) :
    Groups.eval (restore P) v j =
      if j.val=0 ∨ j.val=6 ∨ j.val=29 then v hu
      else if j.val=19 then v (fixedSlot d 17)
      else if j.val=20 then v (fixedSlot d 18) else 0 := by
  rw [linear]
  simp only [restore,dif_neg (exposed P j (Or.inl hj))]
  split_ifs <;> simp

theorem restored_box {v : Vec (base d)} (b : Bounded 1 v) :
    Bounded 1 (Groups.eval (restore P) v) := by
  intro j
  rw [linear]
  simp only [restore]
  split_ifs <;> simp only [dot_basis,dot_zero] <;> first | exact b _ | norm_num

theorem buffer_box {v : Vec (base d)} (b : Bounded 1 v) :
    Bounded 1 (Groups.eval (buffer d) v) := by
  intro j
  rw [linear]
  simp only [buffer]
  split_ifs <;> simp only [dot_basis,dot_zero] <;> first | exact b _ | norm_num

end
end Coconut.F4UniformMomentRun.Caller

namespace Coconut.F4UniformMomentRun.Caller
noncomputable section
open C7SameNetworkBoot (readerWidth)
open C7R9Tap (base)
open C7R9ReadyLayout (control fixedSlot reader_room)
open C7DeployedLayout (Fits callerAt)
open Successor (B C Room)
open FiniteCircuit (basis dot dot_zero dot_basis)
open ScaleBounds (Bounded)
set_option maxRecDepth 6000
set_option maxHeartbeats 700000
set_option quotPrecheck false
variable {d a : ℕ}


open C7R9Network (Live)
open G2DeployedParameters (LowIdle)
open Bus.Wide (enable)
open Successor (On lane ready tag exitCell)
open PostC7BudgetSetup.BudgetTape (W)
variable (P : Plan d a)

local notation "ret" => (source P ⟨1,by omega⟩)
local notation "hu" => (fixedSlot d 0)
local notation "src" => source P
local notation "bak" => backup P

local notation "clock" => Initialization.slot (C7SameNetworkBoot.layout d).base
local notation "caps" => C a

theorem valid (x : Vec (base d)) (b : Bounded 1 x)
    (pc : ℕ) (hp : pc=29 ∨ pc=33)
    (low : ∀ j : Fin (base d), j.val<34 → j.val≠19 → j.val≠20 →
      x j=if j.val=0 ∨ j.val=6 ∨ j.val=pc then 1 else 0)
    (clear : ∀ j : Fin (base d), readerWidth d ≤ j.val → x j=0) :
    Live d x ∧ LowIdle d x := by
  have c (j : Fin 9) : x (control d j)=if 25+j.val=pc then 1 else 0 := by
    have h : (control d j).val=25+j.val := rfl
    rw [low _ (by omega) (by omega) (by omega),h]
    split_ifs <;> first | rfl | omega
  have mid (j : Fin 17) (hj : 9 ≤ j.val) : x (clock j)=0 := by
    have h : (clock j).val=j.val := rfl
    rw [low _ (by omega) (by omega) (by omega),if_neg (by omega)]
  refine ⟨Deployed.as_live ⟨⟨?_,?_⟩,mid 9 (by decide),?_,b,?_⟩,fun j hj _ => mid j (by omega)⟩
  · intro j h
    rw [low j (by omega) (by omega) (by omega),if_neg (by omega)]
  · rw [low (clock 6) (by change 6<34;decide) (by change 6≠19;decide) (by change 6≠20;decide),
      low (clock 0) (by change 0<34;decide) (by change 0≠19;decide) (by change 0≠20;decide)]
    rw [if_pos (.inr (.inl rfl)),if_pos (.inl rfl)]
  · rcases hp with rfl|rfl <;> norm_num [enable,FiniteCircuit.dot_add,c,Fin.coe_ofNat_eq_mod]
  · intro i
    exact clear _ (by change readerWidth d ≤ readerWidth d+i.val;omega)

theorem valid_return {v : Vec (base d)} (b : Bounded 1 v) (one : v hu=1) :
    Live d (Groups.eval (restore P) v) ∧ LowIdle d (Groups.eval (restore P) v) := by
  refine valid _ (restored_box P b) 29 (.inl rfl) (fun j lo n m => ?_)
    (fun j high => restored_zero P v j (.inr high))
  rw [restored_low P v j lo,one,if_neg n,if_neg m]

/-- DISPATCH raises precisely the continuation for the ratio engine.
The moment counter and sum are in saved work and analog slots,
respectively. Neither is cleared with the ordinary query scratch. -/
theorem dispatched (i : Fin 8) (ds : List (Fin 4)) {v : Vec (base d)}
    (b : Bounded 1 v) (one : v hu=1)
    (stack : v (bak ⟨1,by omega⟩)=Stack.encode (3::ds)) :
    let x := Groups.eval (restore P) v
    let y := Groups.eval (jump P i) x
    Live d x ∧ LowIdle d x ∧ x (control d 4)=1 ∧
    Live d y ∧ LowIdle d y ∧ y (control d 8)=1 ∧
    y hu=1 ∧ y ret=Stack.encode ds ∧
    y (fixedSlot d 19)=v (fixedSlot d 17) ∧ y (fixedSlot d 20)=v (fixedSlot d 18) ∧
    (∀ j, j ≠ i → On (space P) (phase P i) (phase P j) y) ∧
    (∀ j : Idx P, j.val≠1 → y (src j)=v (bak j)) := by
  intro x y
  have lg : 206 ≤ B := by unfold B;omega
  have cg : B+2 ≤ caps := Nat.le_add_right _ _
  have eqB : B=206+W+3 := rfl
  have enough := capacity P
  have low (j : Fin (base d)) (hj : j.val<34) (n : j.val≠19) (m : j.val≠20) :
      x j=if j.val=0 ∨ j.val=6 ∨ j.val=29 then 1 else 0 := by
    rw [show x j=_ from restored_low P v j hj,one,if_neg n,if_neg m]
  have unit : x hu=1 := (low hu (by change 0<34;decide) (by change 0≠19;decide) (by change 0≠20;decide)).trans (if_pos (.inl rfl))
  have top : x ret=Stack.encode (3::ds) := (restored P v _).trans stack
  have select : signal (x ret) (x hu)=1 := by
    rw [top,unit,detect,if_pos (by rfl)]
  have pop : y ret=Stack.encode ds := by
    have eq := Stack.pop_cons (3 : Fin 4) ds
    norm_num [Stack.base,Stack.digit,Fin.coe_ofNat_eq_mod] at eq
    rw [show y ret=_ from jump_eval P i x ret]
    change 10*x ret - 4*x hu = _
    rw [top,unit,mul_one]
    exact eq
  have flip (j : Fin (base d)) (hj : switch a i j.val) : y j=1 := by
    rw [show y j=_ from jump_eval P i x j,if_neg (by unfold switch at hj;omega),if_pos hj,select]
  have same (j : Fin (base d)) (h : ¬switch a i j.val) (no : j.val≠35) (pc : j.val≠29) :
      y j=x j := by rw [show y j=_ from jump_eval P i x j,if_neg no,if_neg h,if_neg pc]
  have after (j : Fin (base d)) (hj : j.val<34) (n : j.val≠19) (m : j.val≠20) :
      y j=if j.val=0 ∨ j.val=6 ∨ j.val=33 then 1 else 0 := by
    rw [show y j=_ from jump_eval P i x j,if_neg (by omega),select,low j hj n m]
    unfold switch
    split_ifs <;> first | rfl | omega
  have bounds : Bounded 1 y := by
    intro j
    by_cases hd : j.val=35
    · rw [show j=ret from Fin.ext hd,pop,abs_of_nonneg (Stack.encode_bounds ds).1]
      exact (Stack.encode_bounds ds).2.trans ((Stack.cap_lt_half _).le.trans (by norm_num))
    by_cases sw : switch a i j.val
    · rw [flip _ sw];norm_num
    by_cases old : j.val=29
    · rw [show y j=_ from jump_eval P i x j,if_neg hd,if_neg sw,if_pos old];norm_num
    rw [same _ sw hd old]
    exact restored_box P b j
  have safe := valid_return P b one
  have now := valid y bounds 33 (.inr rfl) after (fun j h => by
    rw [same _ (by unfold switch;omega) (by omega) (by omega)]
    exact restored_zero P v j (.inr h))
  have eq (j : Fin 25) : y (fixedSlot d j)=x (fixedSlot d j) := by
    have h : (fixedSlot d j).val = j.val := rfl
    apply same
    · unfold switch;omega
    · omega
    · omega
  refine ⟨safe.1,safe.2,(low (control d 4) (by change 29<34;decide) (by change 29≠19;decide) (by change 29≠20;decide)).trans (if_pos (.inr (.inr rfl))),
    now.1,now.2,flip _ (.inl rfl),
    (after hu (by change 0<34;decide) (by change 0≠19;decide) (by change 0≠20;decide)).trans (if_pos (.inl rfl)),pop,?_,?_,?_,
    fun j hj => (kept P i x j hj).trans (restored P v j)⟩
  · rw [eq 19,show x _=_ from restored_low P v (fixedSlot d 19) (by norm_num [fixedSlot,Fin.coe_ofNat_eq_mod])]
    norm_num [fixedSlot,Fin.coe_ofNat_eq_mod]
  · rw [eq 20,show x _=_ from restored_low P v (fixedSlot d 20) (by norm_num [fixedSlot,Fin.coe_ofNat_eq_mod])]
    norm_num [fixedSlot,Fin.coe_ofNat_eq_mod]
  intro j hj
  have pj : (phase P j).val=caps+2+j.val := rfl
  have diff : j.val ≠ i.val := fun h => hj (Fin.ext h)
  have ex : (exitCell d).val = 205 := rfl
  refine ⟨⟨(after (lane (space P) 0) (by change 6<34;decide) (by change 6≠19;decide) (by change 6≠20;decide)).trans (if_pos (.inr (.inl rfl))),
    flip _ (.inr (.inl rfl)),flip _ (.inr (.inr (.inl rfl))),?_⟩,
    flip _ (.inr (.inr (.inr (.inl rfl)))),flip _ (.inr (.inr (.inr (.inr rfl)))),?_⟩
  · rw [same _ (by unfold switch;omega) (by omega) (by omega)]
    exact restored_zero P v _ (.inl (.inl rfl))
  · rw [same _ (by unfold switch;omega) (by omega) (by omega)]
    exact restored_zero P v _ (.inl (.inr (by omega)))

end
end Coconut.F4UniformMomentRun.Caller

namespace Coconut.F4UniformMomentRun.Caller
noncomputable section
open C7SameNetworkBoot (readerWidth)
open C7R9Tap (base)
open C7R9ReadyLayout (control fixedSlot reader_room)
open C7DeployedLayout (Fits callerAt)
open Successor (B C Room)
open FiniteCircuit (basis dot dot_zero dot_basis)
open ScaleBounds (Bounded)
set_option maxRecDepth 6000
set_option maxHeartbeats 700000
set_option quotPrecheck false
variable {d a : ℕ}


open C7R9Network (Live)
open G2DeployedParameters (LowIdle)
open Bus.Wide (enable)
open Successor (On lane ready tag exitCell)
open Successor (physical Frame)
open C7DeployedLayout (History run network)
open G2ExitCarrierBound (Legal)
open C7R3ReaderPrefix (net)
variable (P : Plan d a)

local notation "ret" => (source P ⟨1,by omega⟩)
local notation "hu" => (fixedSlot d 0)
local notation "src" => source P
local notation "bak" => backup P

variable {p n r m : ℕ} (R : ReadySlots.Layout p) (fit : Fits d R.base.base)
    (eps K : ℚ) (he : 0<eps) (fs : List (List Bool)) (gs : List (Groups.Group p r))
    (g : Groups.Group p r) (seed : Phys p) (word : Fin n → Bool)
local notation "L" => R.base.base
local notation "W" => R.base
local notation "row" => gs++[g]
local notation "live" => run L (row) eps K he fs seed word
local notation "path" => Sample.Clean L eps K he fs (row) seed word
local notation "reg" => SampleSlots.reg W
local notation "here" => Location R fit eps K he fs (row) seed word
local notation "domain" => Legal L gs g eps K he fs seed word
local notation "I" => Sample.readInput L eps K he fs (row) seed word
local notation "heads" => Sample.outputs L eps K he fs (row) seed word
local notation "ab" => Sample.readings L eps K he fs (row) seed word

theorem quiet_legal {B b : ℝ} {j : ℕ} {x : Vec p} (hb : 1≤B)
    (pos : 0<b) (reached : (live j).hidden=b • pair x)
    (ready : Initialization.Ready R.base.base.base x) (unit : x (reg 0)=1)
    (box : Bounded 1 x) (off : x (reg 9)=0) (carry : Groups.run (row) x (reg 0)=1) :
    domain B j := by
  have eq : network L (row) eps K he fs =
      network L gs eps K he fs ++ [C7R3ReaderPrefix.compute L eps K he g] := by
    simp [network,net]
  unfold run at reached
  rw [eq] at reached
  exact G2ExitCarrierBound.idle_legal L gs g eps K he fs seed word pos reached unit ready
    (fun l => (box l).trans hb) off carry

theorem legal_wait {B b : ℝ} (hb : 1≤B) (gain : BosBounds.GainBudget eps K)
    (law : Sample.WaitLaw R (row)) (t : ℕ) (v : Vec p) (prep : ReadyNetwork.Prepared R m v)
    (pos : 0<b) (reset : (live t).hidden=b • pair (ReadyReset.reset R v)) (clean : path t) :
    ∀ i ≤ m, domain B (t+i) := by
  obtain ⟨_,reach,steps⟩ := Sample.wait R eps K he fs (row) seed word gain law t v prep pos reset clean
  intro i hi
  obtain ⟨c,hc,atRow⟩ := reach i (by omega)
  obtain ⟨ready,unit,box,off,carry⟩ := steps i hi
  exact quiet_legal R eps K he fs gs g seed word hb hc atRow ready unit box off carry

theorem next_clean {j : ℕ} {v : Vec (base d)} (prev : path j)
    (next : here (j+1) v) (f : Frame fit v) : path (j+1) := by
  intro k hk
  rcases hk.eq_or_lt with e|e
  · obtain ⟨c,hc,atRow⟩ := next
    subst k
    exact ⟨c,_,hc,atRow,f.1⟩
  exact prev k (by omega)

theorem idle_step {B : ℝ} (hb : 1≤B) (hk : 0<K) {j : ℕ} {x y : Vec (base d)}
    (reached : here j x) (input : Frame fit x) (output : Frame fit y)
    (law : Groups.run (row) (physical fit x) = physical fit y) :
    domain B j ∧ here (j+1) y := by
  have unit : Groups.run (row) (physical fit x) (reg 0)=1 := by rw [law];exact output.2.1
  obtain ⟨c,hc,atRow⟩ := reached
  refine ⟨quiet_legal R eps K he fs gs g seed word hb hc atRow input.1 input.2.1 input.2.2.1
    input.2.2.2 unit,?_⟩
  have eq := C7DeployedLayout.physical_step L (row) eps K he fs seed word hk j _
    ⟨c,hc,atRow⟩ input.1 input.2.2.2
  rw [law] at eq
  exact eq

theorem idle_frame {v : Vec (base d)} (lve : Live d v) (one : v hu=1) : Frame fit v := by
  have q := C7DeployedLayout.quiet_stored d v 0 lve.ready lve.idle
  have hidden := C7DeployedLayout.idle fit (C7R9Network.stored d v 0) q.1 q.2
  refine ⟨hidden.1,?_,Successor.physical_box fit lve.box,hidden.2⟩
  rw [Successor.unit_at]
  exact one

def buffered (y : Vec p) := Groups.eval (buffer d) (pull R fit y)

theorem buffered_ok {y : Vec p} (one : y (reg 0)=1) (box : Bounded 1 y) :
    let z := buffered R fit y
    Frame fit z ∧ z hu=1 ∧ Bounded 1 z := by
  intro z
  have zero : pull R fit y hu=1 := (front R fit y 0).trans one
  have unit : z hu=1 := by
    unfold z buffered
    rw [linear]
    norm_num [buffer,fixedSlot,Fin.coe_ofNat_eq_mod] at zero ⊢
    exact zero
  have b : Bounded 1 z := buffer_box (v:=pull R fit y) (fun j => box (callerAt fit j))
  obtain ⟨ok,off⟩ := buffer_ready R fit (pull R fit y)
  refine ⟨⟨ok,?_,Successor.physical_box fit b,off⟩,unit,b⟩
  rw [Successor.unit_at];exact unit

end
end Coconut.F4UniformMomentRun.Caller

namespace Coconut.F4UniformMomentRun.Caller
noncomputable section
open C7SameNetworkBoot (readerWidth)
open C7R9Tap (base)
open C7R9ReadyLayout (control fixedSlot reader_room)
open C7DeployedLayout (Fits callerAt)
open Successor (B C Room)
open FiniteCircuit (basis dot dot_zero dot_basis)
open ScaleBounds (Bounded)
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000
set_option quotPrecheck false
variable {d a : ℕ}


open C7R9Network (Live)
open G2DeployedParameters (LowIdle)
open Bus.Wide (enable)
open Successor (On lane ready tag exitCell)
open Successor (physical Frame)
open C7DeployedLayout (History run network)
open G2ExitCarrierBound (Legal)
open C7R3ReaderPrefix (net)
variable (P : Plan d a)

local notation "ret" => (source P ⟨1,by omega⟩)
local notation "hu" => (fixedSlot d 0)
local notation "src" => source P
local notation "bak" => backup P

variable {p n r m : ℕ} (R : ReadySlots.Layout p) (fit : Fits d R.base.base)
    (eps K : ℚ) (he : 0<eps) (fs : List (List Bool)) (gs : List (Groups.Group p r))
    (g : Groups.Group p r) (seed : Phys p) (word : Fin n → Bool)
local notation "L" => R.base.base
local notation "W" => R.base
local notation "row" => gs++[g]
local notation "live" => run L (row) eps K he fs seed word
local notation "path" => Sample.Clean L eps K he fs (row) seed word
local notation "reg" => SampleSlots.reg W
local notation "here" => Location R fit eps K he fs (row) seed word
local notation "domain" => Legal L gs g eps K he fs seed word
local notation "I" => Sample.readInput L eps K he fs (row) seed word
local notation "heads" => Sample.outputs L eps K he fs (row) seed word
local notation "ab" => Sample.readings L eps K he fs (row) seed word

open DecodePrecisionSchedule (queryBits precision)
open ReferenceRawMoments (idealQuery)

/-- Three single-input equations for the deployed row table, only at
the observation and its own two successors. -/
def Steps (i : Fin 8) (y : Vec p) :=
  let x := Groups.eval (restore P) (buffered R fit y)
  Writes P R fit (row) y ∧
  Groups.run (row) (physical fit x) = physical fit (Groups.eval (jump P i) x)

/-- Run the real feedback machine from a single RESET, not from a
list of observation oracles. `Steps` is a local installation obligation.
The input to dispatch is physically reached, including the return
word and the squared-norm contribution of every saved slot. -/
theorem rejoin {B b : ℝ} (hb : 1≤B) (gain : BosBounds.GainBudget eps K)
    (law : Sample.WaitLaw R (row)) (t : ℕ) (v : Vec p) (prep : ReadyNetwork.Prepared R m v)
    (pos : 0<b) (reset : (live t).hidden=b • pair (ReadyReset.reset R v)) (clean : path t)
    (old : Vec (base d)) (saved : Held P R fit v old) (i : Fin 8) (ds : List (Fin 4))
    (dret : old ret=Stack.encode (3::ds)) :
    let k := t+(m+1)
    let query := I k (EosRead.pos R.base.base.base.reader 8)
    let terminal := WaitFeedback.run W (ReadyReset.reset R v) (m+1)
    ∃ u : ℝ, 0<u ∧ I k=u • pair terminal ∧ query= -u * v (ReadySlots.qprep R) ∧
      (0<v (ReadySlots.qprep R) → query<0) ∧ (v (ReadySlots.qprep R)=0 → query=0) ∧
      let y := terminal + u⁻¹ • EosRead.observations R.base.base.base.reader (heads k)
      let z := buffered R fit y
      let x := Groups.eval (restore P) z
      let w := Groups.eval (jump P i) x
      let A := w (fixedSlot d 19)
      let B' := w (fixedSlot d 20)
      A=(ab k).1/u ∧ B'=(ab k).2/u ∧ |A|≤1/8 ∧ 0<B' ∧ B'≤1/4 ∧
      (0<n → -(1/2:ℝ) ≤ query →
        ∀ σ j, n+2+k ≤ Bus.horizon σ n →
          |query-idealQuery n j| < precision (queryBits p n) →
          Bus.Read p σ j (n+2+k) eps K word query A B') ∧
      (Steps P R fit gs g i y →
        here (k+1) z ∧ here (k+2) x ∧ here (k+3) w ∧
        History L (row) eps K he fs seed word ∧ path (k+3) ∧
        (∀ l, t ≤ l → l < k+3 → domain B l) ∧
        x (control d 4)=1 ∧ (∀ l, x (src l)=old (src l)) ∧
        w (control d 8)=1 ∧ w ret=Stack.encode ds ∧
        (∀ l : Idx P, l.val≠1 → w (src l)=old (src l)) ∧
        (∀ j, j ≠ i → On (space P) (phase P i) (phase P j) w) ∧
        Frame fit w ∧ Live d w ∧ LowIdle d w) := by
  intro k query terminal
  obtain ⟨validPath,_,c,hc,atK,cap,hu',first,q,_,strict,zero,left,right,ha,hb',pb,box,
    shadowY,actual,hist,validRead⟩ :=
    Sample.wait_capture R eps K he fs (row) seed word gain law t v prep pos reset clean
  let u := BosProtocol.gainScale eps K c terminal
  refine ⟨u,hu',first,q,strict,zero,?_⟩
  intro y z x w A D
  have head : y (reg 0)=1 := by
    simp only [y,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      InitProtocol.observations_outside R.base.base.base _ (reg 0) (show (0:ℕ) ≠ 15 by decide)
        (show (0:ℕ) ≠ 16 by decide),mul_zero,add_zero]
    exact cap.carrier
  obtain ⟨fz,oz,bz⟩ := buffered_ok R fit head box
  have copied (l) : z (bak l)=old (src l) :=
    (shadow P (pull R fit y) l).trans
      ((shadowY _ (physical_backup P R fit l)).trans (saved l))
  obtain ⟨lx,_,pc4,lw,low,pc8,hw,popped,Aeq,Beq,on,keep⟩ :=
    dispatched P i ds bz oz ((copied _).trans dret)
  have fx : Frame fit x := idle_frame R fit lx (by
    rw [show x hu=_ from restored_low P z hu (by change 0<34;decide),if_pos (.inl rfl)]
    exact oz)
  have fw : Frame fit w := idle_frame R fit lw hw
  obtain ⟨l,rightEq,_⟩ := writeback P (pull R fit y)
  have la : A=y (reg 15) := Aeq.trans (l.trans (front R fit y 15))
  have ld : D=y (reg 16) := Beq.trans (rightEq.trans (front R fit y 16))
  refine ⟨la.trans left,ld.trans right,by rw [la];exact ha,by rw [ld];exact pb,
    by rw [ld];exact (le_abs_self _).trans hb',?_,?_⟩
  · intro hn lo σ j within accurate
    rw [la,ld]
    exact (validRead hn lo).2.2 _ _ within accurate
  rintro ⟨⟨readStep,retStep⟩,popStep⟩
  change Groups.run (row) y = physical fit z at readStep
  change ∃ b : ℝ, 0<b ∧ (live (k+1)).hidden=b • pair (Groups.run (row) y) at actual
  rw [readStep] at actual
  have hit : domain B k := by
    have init (j : Fin 17) (hj : 15 ≤ j.val) : terminal (reg j)=0 :=
      (Sample.fixed_lane R v (m+1) j (.inr hj)).trans (if_neg (by omega))
    apply Sample.legal L eps K he fs gs seed word g gain hb hc atK validPath cap.ready
      (fun j => abs_le.mpr (cap.box j)) cap.carrier cap.capture (init 15 (by decide)) (init 16 (by decide))
    rw [Sample.stored_read L eps K he fs gs seed word g gain.1 hc atK cap.ready]
    change Groups.run (row) y (reg 0)=1
    rw [readStep];exact fz.2.1
  obtain ⟨legR,arrR⟩ := idle_step R fit eps K he fs gs g seed word hb gain.1
    (j:=k+1) (x:=z) (y:=x) actual fz fx retStep
  obtain ⟨legD,arrD⟩ := idle_step R fit eps K he fs gs g seed word hb gain.1
    (j:=k+2) (x:=x) (y:=w) arrR fx fw popStep
  have extend {k' : ℕ} {x' : Vec (base d)} := @next_clean d p n r R fit eps K he fs gs g seed word k' x'
  have cleanW : path (k+3) :=
    extend (extend (extend validPath actual fz) arrR fx) arrD fw
  refine ⟨actual,arrR,arrD,hist,cleanW,?_,pc4,fun l => (restored P z l).trans (copied l),
    pc8,popped,fun l hl => (keep l hl).trans (copied l),on,fw,lw,low⟩
  intro l hl hi
  rcases (show l<k ∨ l=k ∨ l=k+1 ∨ l=k+2 by omega) with e|e|e|e
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hl
    exact legal_wait R eps K he fs gs g seed word hb gain law t v prep pos reset clean j (by omega)
  · rw [e];exact hit
  · rw [e];exact legR
  · rw [e];exact legD

end
end Coconut.F4UniformMomentRun.Caller

namespace Coconut.F4UniformMomentRun.Caller
noncomputable section
open C7SameNetworkBoot (readerWidth)
open C7R9Tap (base)
open C7R9ReadyLayout (control fixedSlot reader_room)
open C7DeployedLayout (Fits callerAt)
open Successor (B C Room)
open FiniteCircuit (basis dot dot_zero dot_basis)
open ScaleBounds (Bounded)
set_option maxRecDepth 6000
set_option maxHeartbeats 700000
set_option quotPrecheck false
variable {d a : ℕ}


open C7R9Network (Live)
open G2DeployedParameters (LowIdle)
open Bus.Wide (enable)
open Successor (On lane ready tag exitCell)
open Successor (physical Frame)
open C7DeployedLayout (History run network)
open G2ExitCarrierBound (Legal)
open C7R3ReaderPrefix (net)
variable (P : Plan d a)

local notation "ret" => (source P ⟨1,by omega⟩)
local notation "hu" => (fixedSlot d 0)
local notation "src" => source P
local notation "bak" => backup P


open ReadySlots (Shadow)
open C7DeployedLayout (move move_val address push_image push_off)
variable {p : ℕ} (R : ReadySlots.Layout p) (fit : Fits d R.base.base)
local notation "L" => R.base.base
local notation "addr" => callerAt fit

/-- Push the unique loader return symbol (top 4) and empty the
entire old narrow shadow before the simultaneous copy. -/
def issue : Groups.Group (base d) 0 where
  A j := if j.val=35 then (1/10 : ℚ) • (basis ret + (4:ℚ) • basis hu)
    else if 69 ≤ j.val ∧ j.val < 165 then 0 else basis j
  C := 0
  D := 0

theorem push_return (x : Vec (base d)) (tail : List (Fin 4))
    (unit : x hu=1) (old : x ret=Stack.encode tail) :
    Groups.eval (issue P) x ret=Stack.encode (3::tail) := by
  have eq := Stack.encode_cons (3 : Fin 4) tail
  norm_num [Stack.base,Stack.digit,Fin.coe_ofNat_eq_mod] at eq
  rw [linear]
  simp only [issue,if_pos (show (ret).val=35 from rfl),FiniteCircuit.dot_smul,FiniteCircuit.dot_add,
    dot_basis,unit,old]
  push_cast
  linarith

theorem issue_source (x : Vec (base d)) (j : Idx P) (hj : j.val≠1) :
    Groups.eval (issue P) x (src j)=x (src j) := by
  have no : (src j).val≠35 :=
    fun e => hj (congrArg Fin.val ((src).injective (show src j=ret from Fin.ext e)))
  have low : (src j).val<69 ∨ 165≤(src j).val := (extent P j).2.1
  rw [linear]
  simp only [issue,if_neg no,if_neg (show ¬(69≤(src j).val ∧ (src j).val<165) by omega),dot_basis]

theorem saved_box {x : Vec (base d)} (b : Bounded 1 x) :
    Bounded 1 (Groups.eval (save P) x) := by
  intro j
  rw [linear]
  simp only [save]
  split <;> rw [dot_basis] <;> exact b _

theorem issued_box {x : Vec (base d)} (b : Bounded 1 x) :
    Bounded 1 (Groups.eval (issue P) x) := by
  intro j
  rw [linear]
  simp only [issue]
  split_ifs <;> simp only [FiniteCircuit.dot_smul,FiniteCircuit.dot_add,dot_basis,dot_zero]
  · push_cast
    have h := abs_le.mp (b ret)
    have u := abs_le.mp (b hu)
    apply abs_le.mpr; constructor <;> linarith
  · norm_num
  exact b _

def image (l : Idx P) := addr (bak l)

/-- Account for *every* wide shadow slot. The unused physical complement
is zero, including any extra slots past the 96-cell narrow range. -/
structure Packed (v : Vec p) (x : Vec (base d)) : Prop where
  same : Held P R fit v x
  empty : ∀ j, Shadow R j → (¬∃ l, image P R fit l=j) → v j=0

open private Coconut.C7DeployedLayout.address_mono from Coconut.C7DeployedLayout
theorem reflected (j : Fin (C7R9Network.width d)) (hj : Shadow R (move fit j)) :
    69 ≤ j.val ∧ j.val < 165 := by
  have low : address L 69 ≤ address L j.val := by
    change address L 69 ≤ (move fit j).val
    have eq : address L 69 = NoPELayout.shadowStart L := by norm_num [address]
    rw [eq];exact hj.1
  have high : address L j.val < address L 165 := by
    change (move fit j).val < address L 165
    have eq : address L 165 = NoPELayout.analogStart L := by norm_num [address]
    rw [eq];exact hj.2
  exact ⟨(Coconut.C7DeployedLayout.address_mono fit).le_iff_le.mp low,(Coconut.C7DeployedLayout.address_mono fit).lt_iff_lt.mp high⟩

theorem pack (x : Vec (base d)) :
    let old := Groups.eval (issue P) x
    Packed P R fit (physical fit (Groups.eval (save P) old)) old := by
  intro old
  refine ⟨saved_held P R fit old,?_⟩
  intro j shadow absent
  by_cases h : ∃ i, move fit i=j
  · obtain ⟨i,rfl⟩ := h
    obtain ⟨lo,hi⟩ := reflected R fit i shadow
    have large : 165 ≤ base d := by have := reader_room d;unfold base;omega
    let k : Fin (base d) := ⟨i.val,hi.trans_le large⟩
    have no : ¬∃ l, bak l=k := by
      rintro ⟨l,e⟩
      apply absent
      exact ⟨l,congrArg (move fit) (show C7R9FullLayout.lift d (bak l)=i from Fin.ext (show (bak l).val=k.val from congrArg Fin.val e))⟩
    have mem : 69 ≤ k.val ∧ k.val < 165 := ⟨lo,hi⟩
    change physical fit _ (addr k)=0
    rw [physical,callerAt,push_image]
    refine (C7R9Network.lower (Groups.eval (save P) old) 0 k).trans ?_
    rw [linear]
    simp only [save,dif_neg no,dot_basis,old,linear,issue,if_neg (show k.val≠35 by omega),if_pos mem,dot_zero]
  rw [physical,push_off _ _ _ h]

end
end Coconut.F4UniformMomentRun.Caller

namespace Coconut.F4UniformMomentRun.Caller
noncomputable section
open C7SameNetworkBoot (readerWidth)
open C7R9Tap (base)
open C7R9ReadyLayout (control fixedSlot reader_room)
open C7DeployedLayout (Fits callerAt)
open Successor (B C Room)
open FiniteCircuit (basis dot dot_zero dot_basis)
open ScaleBounds (Bounded)
set_option maxRecDepth 6000
set_option maxHeartbeats 700000
set_option quotPrecheck false
variable {d a : ℕ}


open C7R9Network (Live)
open G2DeployedParameters (LowIdle)
open Bus.Wide (enable)
open Successor (On lane ready tag exitCell)
open Successor (physical Frame)
open C7DeployedLayout (History run network)
open G2ExitCarrierBound (Legal)
open C7R3ReaderPrefix (net)
variable (P : Plan d a)

local notation "ret" => (source P ⟨1,by omega⟩)
local notation "hu" => (fixedSlot d 0)
local notation "src" => source P
local notation "bak" => backup P


open ReadySlots (Shadow)
open C7DeployedLayout (move move_val address push_image push_off)
variable {p : ℕ} (R : ReadySlots.Layout p) (fit : Fits d R.base.base)
local notation "L" => R.base.base
local notation "addr" => callerAt fit


theorem injective : Function.Injective (image P R fit) := by
  intro i j eq
  have e := (move fit).injective eq
  exact (bak).injective (Fin.ext (show (C7R9FullLayout.lift d (bak i)).val=(C7R9FullLayout.lift d (bak j)).val from congrArg Fin.val e))

theorem unchanged {v w : Vec p} {x : Vec (base d)}
    (packed : Packed P R fit v x) (stay : ∀ j, Shadow R j → w j=v j) :
    Packed P R fit w x :=
  ⟨fun i => (stay _ (physical_backup P R fit i)).trans (packed.same i),
    fun j h off => (stay j h).trans (packed.empty _ h off)⟩

theorem energy {v : Vec p} {x : Vec (base d)} (packed : Packed P R fit v x) :
    WaitNorm.saved R v = ∑ i : Idx P, x (src i) ^ 2 := by
  let f : Fin p → ℝ := fun j => if Shadow R j then v j ^ 2 else 0
  let img := Finset.univ.image (image P R fit)
  have inside : img ⊆ Finset.univ := Finset.subset_univ _
  have eq : WaitNorm.saved R v = ∑ j ∈ img, f j := by
    symm
    apply Finset.sum_subset inside
    intro j _ off
    have missing : ¬∃ i, image P R fit i=j := by
      simpa only [img,Finset.mem_image,Finset.mem_univ,true_and] using off
    by_cases h : Shadow R j
    · simp [f,h,packed.empty _ h missing]
    simp [f,h]
  rw [eq]
  unfold img
  rw [Finset.sum_image (fun _ _ _ _ h => injective P R fit h)]
  apply Finset.sum_congr rfl
  intro j _
  unfold f
  rw [if_pos (show Shadow R (image P R fit j) from physical_backup P R fit j)]
  exact congrArg (· ^ 2) (packed.same j)

theorem energy_limit {v : Vec p} {x : Vec (base d)}
    (packed : Packed P R fit v x) (box : Bounded 1 x) :
    0 ≤ WaitNorm.saved R v ∧ WaitNorm.saved R v ≤ (26+P.extra : ℕ) ∧
    WaitNorm.saved R v ≤ 96 := by
  rw [energy P R fit packed]
  have le : (∑ i : Idx P, x (src i)^2) ≤ (26+P.extra : ℕ) := by
    calc
      _ ≤ ∑ _i : Idx P, (1:ℝ) := Finset.sum_le_sum (by
        intro i _
        have b := box (src i)
        nlinarith [sq_abs (x (src i)),abs_nonneg (x (src i))])
      _ = _ := by simp [Idx]
  exact ⟨Finset.sum_nonneg (fun i _ => sq_nonneg _),le,le.trans (by exact_mod_cast P.budget)⟩

/-- Removing qprep² from the physical inverse-square law *once*
gives the H used by calibrated_query, on the actual shadow support. -/
theorem separate_query {v : Vec p} {x : Vec (base d)} (packed : Packed P R fit v x)
    (α γ remainder : ℝ) :
    α * WaitNorm.base R v + γ + remainder =
      (α * (4 + ∑ i : Idx P, x (src i) ^ 2) + γ) +
        α * v (ReadySlots.qprep R) ^ 2 + remainder := by
  rw [WaitNorm.base,energy P R fit packed];ring

end
end Coconut.F4UniformMomentRun.Caller

namespace Coconut.F4UniformMomentRun.Caller
noncomputable section
open C7SameNetworkBoot (readerWidth)
open C7R9Tap (base)
open C7R9ReadyLayout (control fixedSlot reader_room)
open C7DeployedLayout (Fits callerAt)
open Successor (B C Room)
open FiniteCircuit (basis dot dot_zero dot_basis)
open ScaleBounds (Bounded)
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option quotPrecheck false
variable {d a : ℕ}


open C7R9Network (Live)
open G2DeployedParameters (LowIdle)
open Bus.Wide (enable)
open Successor (On lane ready tag exitCell)
open Successor (physical Frame)
open C7DeployedLayout (History run network)
open G2ExitCarrierBound (Legal)
open C7R3ReaderPrefix (net)
variable (P : Plan d a)

local notation "ret" => (source P ⟨1,by omega⟩)
local notation "hu" => (fixedSlot d 0)
local notation "src" => source P
local notation "bak" => backup P

open G2WaitCommit (fullRows frontRows)
open G2DeployedParameters (groups)
open ScaleProfile (coefficients beta)

variable {p n r m k' s h : ℕ} (R : ReadySlots.Layout p) (fit : Fits d R.base.base)
    (eps K : ℚ) (he : 0<eps) (fs : List (List Bool)) (ts : List (Groups.Group p h))
    (M : C7R9Network.Program d r s) (res : G2WaitCommit.Room d k' R.base.base)
    (seed : Phys p) (word : Fin n → Bool)
local notation "L" => R.base.base
local notation "W" => R.base
local notation "gs" => frontRows ts fit M res
local notation "last" => G2WaitCommit.commit h fit M res
local notation "row" => fullRows ts fit M res
local notation "G" => ts.length+groups M
local notation "co" => coefficients p eps K (CaptureScale.readRows (G) m)
local notation "live" => run L (row) eps K he fs seed word
local notation "path" => Sample.Clean L eps K he fs (row) seed word
local notation "reg" => SampleSlots.reg W
local notation "here" => Location R fit eps K he fs (row) seed word
local notation "domain" => Legal L gs last eps K he fs seed word
local notation "I" => Sample.readInput L eps K he fs (row) seed word
local notation "heads" => Sample.outputs L eps K he fs (row) seed word
local notation "ab" => Sample.readings L eps K he fs (row) seed word

open DecodePrecisionSchedule (queryBits precision)
open ReferenceRawMoments (idealQuery)


/-- The entire revised physical table, not a hypothesis on intermediate
WAIT rows. The same concrete first-reader gain is used on both sides
of the inverse-square identity, including the terminating pass. -/
theorem wait_law : Sample.WaitLaw R (row) :=
  fun _ x hw => G2WaitCommit.wait_eval R ts fit M res x hw

theorem exact_scale {b u : ℝ} (hk : 0<K) (t : ℕ) (v : Vec p) (prep : ReadyNetwork.Prepared R m v)
    (pos : 0<b) (reset : (live t).hidden=b • pair (ReadyReset.reset R v))
    (atK : I (t+(m+1)) = u • pair (WaitFeedback.run W (ReadyReset.reset R v) (m+1))) :
    u⁻¹^2=((co).1 : ℝ)*WaitNorm.base R v+((co).2 : ℝ)+
      (beta eps K : ℝ)^((m+1)*((G)+5)+1) * b⁻¹^2 := by
  obtain ⟨c,_,eq,inv,_⟩ :=
    G2WaitCommit.capture_after_wait R ts fit M res eps K he hk fs seed word t v prep pos reset
  have right := WaitFeedback.run_terminal W m _ (ReadyNetwork.prepared_waiting R m v prep)
  have same := congrFun (atK.symm.trans eq) (.inl (reg 0))
  simp only [Pi.smul_apply,pair_inl,smul_eq_mul,right.carrier,mul_one] at same
  rw [same]; exact inv

end
end Coconut.F4UniformMomentRun.Caller

namespace Coconut.F4UniformMomentRun.Caller
noncomputable section
open C7SameNetworkBoot (readerWidth)
open C7R9Tap (base)
open C7R9ReadyLayout (control fixedSlot reader_room)
open C7DeployedLayout (Fits callerAt)
open Successor (B C Room)
open FiniteCircuit (basis dot dot_zero dot_basis)
open ScaleBounds (Bounded)
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option quotPrecheck false
variable {d a : ℕ}


open C7R9Network (Live)
open G2DeployedParameters (LowIdle)
open Bus.Wide (enable)
open Successor (On lane ready tag exitCell)
open Successor (physical Frame)
open C7DeployedLayout (History run network)
open G2ExitCarrierBound (Legal)
open C7R3ReaderPrefix (net)
variable (P : Plan d a)

local notation "ret" => (source P ⟨1,by omega⟩)
local notation "hu" => (fixedSlot d 0)
local notation "src" => source P
local notation "bak" => backup P

open G2WaitCommit (fullRows frontRows)
open G2DeployedParameters (groups)
open ScaleProfile (coefficients beta)

variable {p n r m k' s h : ℕ} (R : ReadySlots.Layout p) (fit : Fits d R.base.base)
    (eps K : ℚ) (he : 0<eps) (fs : List (List Bool)) (ts : List (Groups.Group p h))
    (M : C7R9Network.Program d r s) (res : G2WaitCommit.Room d k' R.base.base)
    (seed : Phys p) (word : Fin n → Bool)
local notation "L" => R.base.base
local notation "W" => R.base
local notation "gs" => frontRows ts fit M res
local notation "last" => G2WaitCommit.commit h fit M res
local notation "row" => fullRows ts fit M res
local notation "G" => ts.length+groups M
local notation "co" => coefficients p eps K (CaptureScale.readRows (G) m)
local notation "live" => run L (row) eps K he fs seed word
local notation "path" => Sample.Clean L eps K he fs (row) seed word
local notation "reg" => SampleSlots.reg W
local notation "here" => Location R fit eps K he fs (row) seed word
local notation "domain" => Legal L gs last eps K he fs seed word
local notation "I" => Sample.readInput L eps K he fs (row) seed word
local notation "heads" => Sample.outputs L eps K he fs (row) seed word
local notation "ab" => Sample.readings L eps K he fs (row) seed word

open DecodePrecisionSchedule (queryBits precision)
open ReferenceRawMoments (idealQuery)


/-- With the physical RESET fixed, hold only the actual shadow range
through PREP. No gain, intermediate scale, clock law or decoded
reading is supplied. The caller data get back to their pre-issue
values, including the tail below the saved continuation. -/
theorem installed_wait {B b : ℝ} (hb : 1≤B) (gain : BosBounds.GainBudget eps K)
    (t : ℕ) (v : Vec p) (prep : ReadyNetwork.Prepared R m v)
    (pos : 0<b) (reset : (live t).hidden=b • pair (ReadyReset.reset R v)) (clean : path t)
    (call : Vec (base d)) (unit : call hu=1) (box : Bounded 1 call)
    (i : Fin 8) (ds : List (Fin 4)) (dret : call ret=Stack.encode ds)
    (retain : ∀ j, ReadySlots.Shadow R j →
      v j = physical fit (Groups.eval (save P) (Groups.eval (issue P) call)) j) :
    let old := Groups.eval (issue P) call
    let k := t+(m+1)
    let query := I k (EosRead.pos R.base.base.base.reader 8)
    let terminal := WaitFeedback.run W (ReadyReset.reset R v) (m+1)
    let mass := ∑ l : Idx P, old (src l) ^ 2
    let H := ((co).1 : ℝ) * (4+mass) + ((co).2 : ℝ)
    let residue := (beta eps K : ℝ)^((m+1)*((G)+5)+1) * b⁻¹^2
    WaitNorm.saved R v=mass ∧ 0≤mass ∧ mass≤96 ∧
    ∃ u : ℝ, 0<u ∧ I k=u • pair terminal ∧
      u⁻¹^2=H + ((co).1 : ℝ) * v (ReadySlots.qprep R)^2 + residue ∧ query= -u * v (ReadySlots.qprep R) ∧
      (0<v (ReadySlots.qprep R) → query<0) ∧ (v (ReadySlots.qprep R)=0 → query=0) ∧
      let y := terminal + u⁻¹ • EosRead.observations R.base.base.base.reader (heads k)
      let z := buffered R fit y
      let x := Groups.eval (restore P) z
      let w := Groups.eval (jump P i) x
      let A := w (fixedSlot d 19)
      let B' := w (fixedSlot d 20)
      A=(ab k).1/u ∧ B'=(ab k).2/u ∧ |A|≤1/8 ∧ 0<B' ∧ B'≤1/4 ∧
      (0<n → -(1/2:ℝ) ≤ query →
        ∀ σ j, n+2+k ≤ Bus.horizon σ n →
          |query-idealQuery n j| < precision (queryBits p n) →
          Bus.Read p σ j (n+2+k) eps K word query A B') ∧
      (Steps P R fit gs last i y →
        here (k+1) z ∧ here (k+2) x ∧ here (k+3) w ∧
        History L (row) eps K he fs seed word ∧ path (k+3) ∧
        (∀ l, t ≤ l → l < k+3 → domain B l) ∧
        x (control d 4)=1 ∧ (∀ l, x (src l)=old (src l)) ∧
        w (control d 8)=1 ∧ w ret=Stack.encode ds ∧
        (∀ l : Idx P, l.val≠1 → w (src l)=call (src l)) ∧
        (∀ j, j ≠ i → On (space P) (phase P i) (phase P j) w) ∧
        Frame fit w ∧ Live d w ∧ LowIdle d w) := by
  intro old k query terminal mass H residue
  have packed : Packed P R fit v old :=
    unchanged P R fit (pack P R fit call) retain
  have mass_eq : WaitNorm.saved R v=mass := energy P R fit packed
  obtain ⟨lo,_,hi⟩ := energy_limit P R fit packed (issued_box P box)
  rw [mass_eq] at lo hi
  obtain ⟨u,gt,active,q,strict,zero,Aeq,Beq,Ale,Bpos,Ble,read,back⟩ :=
    rejoin P R fit eps K he fs gs last seed word hb gain (wait_law R fit ts M res)
      t v prep pos reset clean old packed.same i ds (push_return P call ds unit dret)
  have eq := exact_scale R fit eps K he fs ts M res seed word gain.1 t v prep pos reset active
  refine ⟨mass_eq,lo,hi,u,gt,active,eq.trans (separate_query P R fit packed _ _ _),
    q,strict,zero,?_⟩
  intro y z x w A D
  refine ⟨Aeq,Beq,Ale,Bpos,Ble,read,?_⟩
  intro writes
  obtain ⟨zAt,xAt,wAt,hist,pathEnd,legal,p4,xOld,p8,pop,wOld,on,fr,lv,off⟩ := back writes
  exact ⟨zAt,xAt,wAt,hist,pathEnd,legal,p4,xOld,p8,pop,
    fun l hl => (wOld l hl).trans (issue_source P call l hl),on,fr,lv,off⟩

end
end Coconut.F4UniformMomentRun.Caller

namespace Coconut.F4UniformMomentRun.Caller
noncomputable section
open C7SameNetworkBoot (readerWidth)
open C7R9Tap (base)
open C7R9ReadyLayout (control fixedSlot reader_room)
open C7DeployedLayout (Fits callerAt)
open Successor (B C Room)
open FiniteCircuit (basis dot dot_zero dot_basis)
open ScaleBounds (Bounded)
set_option maxRecDepth 6000
set_option maxHeartbeats 700000
set_option quotPrecheck false
variable {d a : ℕ}


open C7R9Network (Live)
open G2DeployedParameters (LowIdle)
open Bus.Wide (enable)
open Successor (On lane ready tag exitCell)
open PostC7BudgetSetup.BudgetTape (W)
variable (P : Plan d a)

local notation "ret" => (source P ⟨1,by omega⟩)
local notation "hu" => (fixedSlot d 0)
local notation "src" => source P
local notation "bak" => backup P

open Router
variable {s : ℕ} (i : Fin 8) (other : List (Groups.Group (base d) s))
local notation "pc" => C7R9ReadyLayout.control d
local notation "buf" => buffer d
local notation "out" => restore P
local notation "go" => jump P i

def gate4 := combine hu (pc 4) other [go]
def gate3 := combine hu (pc 3) (gate4 P i other) [out]

/-- A statically installed outer decoder. PC2, PC3 and PC4 have
priority over budget selection, including when tag and B+1 are zero.
All three branches use only one final instruction. -/
def route := combine hu (pc 2) (gate3 P i other) [buf]

variable {x : Vec (base d)}

theorem singleton (unit : x (fixedSlot d 0)=1) {r : ℕ} (g : Groups.Group (base d) r) {j : Fin (base d)} {a : ℝ}
    (e : x j=a) : Seen hu j a [g] x := by
  intro l hl
  rw [List.length_singleton] at hl
  rw [show l=0 by omega]
  exact ⟨unit,e⟩

theorem route_capture (unit : x (fixedSlot d 0)=1) (b : Bounded 1 x) (c : x (pc 2)=1) :
    Groups.run (route P i other) x=Groups.eval (buffer d) x :=
  Router.after hu (pc 2) (gate3 P i other) [buf] x unit c b (singleton unit _ c)

theorem route_return (unit : x (fixedSlot d 0)=1) (b : Bounded 1 x) (c : x (pc 2)=0) (r : x (pc 3)=1) :
    Groups.run (route P i other) x=Groups.eval (restore P) x := by
  have seen : Seen hu (pc 2) 0 (gate3 P i other) x :=
    held_next_bit _ _ _ _ _ x unit c r b (singleton unit _ r) (singleton unit _ c)
  exact (before hu (pc 2) (gate3 P i other) [buf] x unit c b seen).trans
    (Router.after hu (pc 3) (gate4 P i other) [out] x unit r b (singleton unit _ r))

theorem route_dispatch (unit : x (fixedSlot d 0)=1) (b : Bounded 1 x) (c : x (pc 2)=0) (r : x (pc 3)=0) (j : x (pc 4)=1) :
    Groups.run (route P i other) x=Groups.eval (jump P i) x := by
  have same (u : Fin (base d)) (e : x u=0) : Seen hu u 0 (gate4 P i other) x :=
    held_next_bit _ _ _ _ _ x unit e j b (singleton unit _ j) (singleton unit _ e)
  have seen : Seen hu (pc 2) 0 (gate3 P i other) x :=
    held_bit _ _ _ _ _ x unit c r b (same _ r) (same _ c)
  exact (before hu (pc 2) (gate3 P i other) [buf] x unit c b seen).trans ((before hu (pc 3) (gate4 P i other) [out] x unit r b (same _ r)).trans
    (Router.after hu (pc 4) other [go] x unit j b (singleton unit _ j)))

theorem route_other (unit : x (fixedSlot d 0)=1) (b : Bounded 1 x) (c : x (pc 2)=0) (r : x (pc 3)=0) (j : x (pc 4)=0)
    (hc : Seen hu (pc 2) 0 other x) (hr : Seen hu (pc 3) 0 other x) (hj : Seen hu (pc 4) 0 other x) :
    Groups.run (route P i other) x=Groups.run other x := by
  have sc : Seen hu (pc 2) 0 (gate4 P i other) x :=
    held_bit _ _ _ _ _ x unit c j b hj hc
  have sr : Seen hu (pc 3) 0 (gate4 P i other) x :=
    held_bit _ _ _ _ _ x unit r j b hj hr
  have seen : Seen hu (pc 2) 0 (gate3 P i other) x :=
    held_bit _ _ _ _ _ x unit c r b sr sc
  exact (before hu (pc 2) (gate3 P i other) [buf] x unit c b seen).trans ((before hu (pc 3) (gate4 P i other) [out] x unit r b sr).trans
    (before hu (pc 4) other [go] x unit j b hj))

end
end Coconut.F4UniformMomentRun.Caller

namespace Coconut.F4UniformMomentRun.Caller
noncomputable section
open C7SameNetworkBoot (readerWidth)
open C7R9Tap (base)
open C7R9ReadyLayout (control fixedSlot reader_room)
open C7DeployedLayout (Fits callerAt)
open Successor (B C Room)
open FiniteCircuit (basis dot dot_zero dot_basis)
open ScaleBounds (Bounded)
set_option maxRecDepth 6000
set_option maxHeartbeats 700000
set_option quotPrecheck false
variable {d a : ℕ}


open C7R9Network (Live)
open G2DeployedParameters (LowIdle)
open Bus.Wide (enable)
open Successor (On lane ready tag exitCell)
open Successor (physical Frame)
open C7DeployedLayout (History run network)
open G2ExitCarrierBound (Legal)
open C7R3ReaderPrefix (net)
variable (P : Plan d a)

local notation "ret" => (source P ⟨1,by omega⟩)
local notation "hu" => (fixedSlot d 0)
local notation "src" => source P
local notation "bak" => backup P


open ReadySlots (Shadow)
open C7DeployedLayout (move move_val address push_image push_off)
variable {p : ℕ} (R : ReadySlots.Layout p) (fit : Fits d R.base.base)
local notation "L" => R.base.base
local notation "addr" => callerAt fit



open SampleSlots (reg)
open C7R9Network (Clear HighRow)
open C7R9ReadyLayout (accept targetState)
local notation "pc" => C7R9ReadyLayout.control d
local notation "f" => fixedSlot d
local notation "atSlot" => reg R.base
local notation "takeBack" => pull R fit
local notation "imm" => physical fit

theorem pc_addr (j : Fin 9) :
    addr (pc j) = ReadySlots.control R (j.castLE fit.controls) :=
  Fin.ext (C7DeployedLayout.move_control fit j)

/-- Only coordinates in the narrow caller may be nonzero at
CAPTURE. This is about the actual after-read vector before eval. -/
theorem exact_pull {y : Vec p}
    (off : ∀ j : Fin p, 17≤j.val → j≠ReadySlots.capture R →
      (¬∃ i, image P R fit i=j) → y j=0) :
    imm (takeBack y)=y := by
  funext j
  by_cases h : ∃ i, addr i=j
  · obtain ⟨i,rfl⟩ := h
    rw [physical,callerAt,push_image]
    exact C7R9Network.lower _ _ i
  have lo : 17≤j.val := by
    by_contra! lt
    let l : Fin 17 := ⟨j.val,lt⟩
    apply h
    refine ⟨f (l.castLE (by decide)),Fin.ext ?_⟩
    rw [C7DeployedLayout.callerAt_val]
    change address L j.val=j.val
    rw [address,if_pos (by omega)]
  have rest : j≠ReadySlots.capture R := fun e => h ⟨pc 2,(pc_addr R fit 2).trans e.symm⟩
  rw [off j lo rest (fun ⟨l,e⟩ => h ⟨bak l,e⟩)]
  by_cases inBank : ∃ i, move fit i=j
  · obtain ⟨i,rfl⟩ := inBank
    rw [physical,push_image,C7R9Network.no_scratch]
    clear lo rest
    revert h
    refine Fin.addCases (m:=base d) (n:=base d+(base d+C7R9Outer.pad (base d))) ?_ ?_ i
    · intro l nh
      exact (nh ⟨l,rfl⟩).elim
    · intro l _
      simp
  exact push_off _ _ _ inBank

open private Coconut.C7DeployedLayout.address_mono from Coconut.C7DeployedLayout
theorem pull_off (j : Fin (base d)) (hj : 17≤j.val)
    (no : j.val≠27) (free : j.val < 69 ∨ 165 ≤ j.val)
    {y : Vec p} (off : ∀ l : Fin p, 17≤l.val → l≠ReadySlots.capture R →
      (¬∃ i, image P R fit i=l) → y l=0) : takeBack y j=0 := by
  refine off (addr j) ?_ ?_ ?_
  · rw [C7DeployedLayout.callerAt_val]
    exact (show address L 17=17 by norm_num [address]).ge.trans
      ((Coconut.C7DeployedLayout.address_mono fit).monotone hj)
  · intro e
    have eq : addr j=addr (pc 2) := e.trans (pc_addr R fit 2).symm
    exact no (show (C7R9FullLayout.lift d j).val=(C7R9FullLayout.lift d (pc 2)).val
      from congrArg Fin.val ((move fit).injective eq))
  · rintro ⟨l,eq⟩
    have h : 69+l.val=j.val :=
      show (C7R9FullLayout.lift d (bak l)).val=(C7R9FullLayout.lift d j).val from
        congrArg Fin.val ((move fit).injective eq)
    have := P.budget
    omega

end
end Coconut.F4UniformMomentRun.Caller

namespace Coconut.F4UniformMomentRun.Caller
noncomputable section
open C7SameNetworkBoot (readerWidth)
open C7R9Tap (base)
open C7R9ReadyLayout (control fixedSlot reader_room)
open C7DeployedLayout (Fits callerAt)
open Successor (B C Room)
open FiniteCircuit (basis dot dot_zero dot_basis)
open ScaleBounds (Bounded)
set_option maxRecDepth 6000
set_option maxHeartbeats 700000
set_option quotPrecheck false
variable {d a : ℕ}


open C7R9Network (Live)
open G2DeployedParameters (LowIdle)
open Bus.Wide (enable)
open Successor (On lane ready tag exitCell)
open Successor (physical Frame)
open C7DeployedLayout (History run network)
open G2ExitCarrierBound (Legal)
open C7R3ReaderPrefix (net)
variable (P : Plan d a)

local notation "ret" => (source P ⟨1,by omega⟩)
local notation "hu" => (fixedSlot d 0)
local notation "src" => source P
local notation "bak" => backup P


open ReadySlots (Shadow)
open C7DeployedLayout (move move_val address push_image push_off)
variable {p : ℕ} (R : ReadySlots.Layout p) (fit : Fits d R.base.base)
local notation "L" => R.base.base
local notation "addr" => callerAt fit



open SampleSlots (reg)
open C7R9Network (Clear HighRow)
open C7R9ReadyLayout (accept targetState)
local notation "pc" => C7R9ReadyLayout.control d
local notation "f" => fixedSlot d
local notation "atSlot" => reg R.base
local notation "takeBack" => pull R fit
local notation "imm" => physical fit

/-- Post-L₂ data sufficient for the guarded ordinary rows. The
capture flag at coordinate 9 is deliberately unrestricted. -/
structure Decode (j : Fin 9) (x : Vec (base d)) : Prop where
  unit : x hu=1
  box : Bounded 1 x
  off : LowIdle d x
  clear : Clear d x
  accept_off : x (accept d)=0
  target : x (targetState d 0)=0
  state : ∀ h, x (pc h)=if h=j then 1 else 0

theorem capture_entry {m : ℕ} (v : Vec p) (prep : ReadyNetwork.Prepared R m v)
    {old : Vec (base d)} (packed : Packed P R fit v old) {y : Vec p} (box : Bounded 1 y)
    (fresh : ∀ j : Fin p, j.val≠15 → j.val≠16 →
      y j=WaitFeedback.run R.base (ReadyReset.reset R v) (m+1) j) :
    imm (takeBack y)=y ∧ Decode 2 (takeBack y) := by
  have cap := WaitFeedback.run_terminal R.base m _ (ReadyNetwork.prepared_waiting R m v prep)
  have high (j : Fin p) (lo : 17≤j.val) (hi : j.val < NoPELayout.workStart L) :
      y j = ReadyReset.reset R v j :=
    (fresh j (by omega) (by omega)).trans (WaitFeedback.run_high _ _ _ _ lo hi)
  have off (j : Fin p) (lo : 17≤j.val) (no : j≠ReadySlots.capture R)
      (absent : ¬∃ i, image P R fit i=j) : y j=0 := by
    by_cases hi : j.val < NoPELayout.workStart L
    · have ne (i : Fin 17) : j≠atSlot i := by
        intro e
        have h : j.val=i.val := congrArg Fin.val e
        omega
      rw [high j lo hi,ReadyReset.reset,if_neg (show ¬ (_ ∨ _ ∨ _ ∨ _) from
        not_or.mpr ⟨ne 0,not_or.mpr ⟨ne 6,not_or.mpr ⟨ne 10,no⟩⟩⟩)]
      split
      · exact packed.empty j (by assumption) absent
      rw [if_neg (ne 8),if_neg (ne 11)]
    exact (fresh j (by omega) (by omega)).trans (cap.clean _ (by exact le_of_not_gt hi))
  have one : (takeBack y) hu=1 :=
    (front R fit y 0).trans ((fresh (atSlot 0) (by change 0≠15;decide) (by change 0≠16;decide)).trans cap.carrier)
  have quiet (l : Fin 17) (lo : 10≤l.val) (hi : l.val≤14) :
      takeBack y (Initialization.slot (C7SameNetworkBoot.layout d).base l)=0 := by
    have same := fresh (atSlot l) (by change l.val≠15;omega) (by change l.val≠16;omega)
    refine ((front R fit y l).trans same).trans ?_
    rcases (show l=10 ∨ l=11 ∨ l=12 ∨ l=13 ∨ l=14 by omega) with rfl|rfl|rfl|rfl|rfl
    · exact cap.waiting
    · exact cap.clock
    · exact cap.z1_zero
    · exact cap.z2_zero
    · exact cap.v_zero
  refine ⟨exact_pull P R fit off,one,fun j => box (addr j),quiet,?_,?_,?_,?_⟩
  · intro j
    have h : (Fin.natAdd (readerWidth d) j).val=readerWidth d+j.val := rfl
    have := reader_room d
    exact pull_off P R fit _ (by omega) (by omega) (.inr (by omega)) off
  · exact pull_off P R fit (accept d) (by change 17≤21;decide) (by change 21≠27;decide)
      (.inl (by change 21<69;decide)) off
  · exact pull_off P R fit (targetState d 0) (by change 17≤24;decide) (by change 24≠27;decide)
      (.inl (by change 24<69;decide)) off
  intro j
  change y (addr (pc j))=_
  rw [pc_addr,high _ ((show 17≤24 by decide).trans (ReadySlots.control_range _ _).1)
    (ReadySlots.control_before R _),ReadyReset.reset_control,prep.carrier]
  change (if j.val=2 then (1:ℝ) else 0) = _
  exact if_congr (show j.val=2 ↔ j=2 by omega) rfl rfl

end
end Coconut.F4UniformMomentRun.Caller

namespace Coconut.F4UniformMomentRun.Caller
noncomputable section
open C7SameNetworkBoot (readerWidth)
open C7R9Tap (base)
open C7R9ReadyLayout (control fixedSlot reader_room)
open C7DeployedLayout (Fits callerAt)
open Successor (B C Room)
open FiniteCircuit (basis dot dot_zero dot_basis)
open ScaleBounds (Bounded)
set_option maxRecDepth 6000
set_option maxHeartbeats 700000
set_option quotPrecheck false
variable {d a : ℕ}


open C7R9Network (Live)
open G2DeployedParameters (LowIdle)
open Bus.Wide (enable)
open Successor (On lane ready tag exitCell)
open Successor (physical Frame)
open C7DeployedLayout (History run network)
open G2ExitCarrierBound (Legal)
open C7R3ReaderPrefix (net)
variable (P : Plan d a)

local notation "ret" => (source P ⟨1,by omega⟩)
local notation "hu" => (fixedSlot d 0)
local notation "src" => source P
local notation "bak" => backup P


open ReadySlots (Shadow)
open C7DeployedLayout (move move_val address push_image push_off)
variable {p : ℕ} (R : ReadySlots.Layout p) (fit : Fits d R.base.base)
local notation "L" => R.base.base
local notation "addr" => callerAt fit



open SampleSlots (reg)
open C7R9Network (Clear HighRow)
open C7R9ReadyLayout (accept targetState)
local notation "pc" => C7R9ReadyLayout.control d
local notation "f" => fixedSlot d
local notation "atSlot" => reg R.base
local notation "takeBack" => pull R fit
local notation "imm" => physical fit

theorem mk_port (k : Fin 9) (num : k=3 ∨ k=4) {z : Vec (base d)} (b : Bounded 1 z)
    (wipe : ∀ i : Fin (base d), readerWidth d ≤ i.val → z i=0)
    (low : ∀ j : Fin (base d), j.val<34 → j.val < 17 ∨ 21 ≤ j.val →
      z j=if j.val=0 ∨ j.val=6 ∨ j.val=25+k.val then 1 else 0) : Decode k z := by
  have small : k.val=3 ∨ k.val=4 := by omega
  refine ⟨(low hu (by change 0<34;decide) (Or.inl (by change 0<17;decide))).trans (if_pos (.inl rfl)),
    b,?_,fun j => wipe _ (Nat.le_add_right _ _),?_,?_,?_⟩
  · intro j lo hi
    let l := Initialization.slot (C7SameNetworkBoot.layout d).base j
    have h : l.val=j.val := rfl
    exact (low l (by omega) (Or.inl (by omega))).trans (if_neg (by omega))
  · have h : (accept d).val=21 := rfl
    exact (low _ (by omega) (Or.inr (by omega))).trans (if_neg (by omega))
  · have h : (targetState d 0).val=24 := rfl
    exact (low _ (by omega) (Or.inr (by omega))).trans (if_neg (by omega))
  intro j
  have h : (pc j).val=25+j.val := rfl
  rw [low _ (by omega) (Or.inr (by omega))]
  split_ifs <;> first | rfl | omega

theorem return_port {x : Vec (base d)} (unit : x hu=1) (b : Bounded 1 x) :
    Decode 3 (Groups.eval (buffer d) x) := by
  refine mk_port _ (Or.inl rfl) (buffer_box b) ?_ ?_
  · intro j h
    have := reader_room d
    rw [linear]
    simp only [buffer,if_neg (show ¬(j.val=0 ∨ 69≤j.val ∧ j.val<165) by omega),
      if_neg (show ¬(j.val=6 ∨ j.val=28) by omega),if_neg (show j.val≠17 by omega),
      if_neg (show j.val≠18 by omega),dot_zero]
  intro j h ok
  change _=if j.val=0 ∨ j.val=6 ∨ j.val=28 then 1 else 0
  rw [linear]
  simp only [buffer]
  split_ifs <;> simp only [dot_basis,dot_zero,unit] <;> first | omega | (rw [show j=hu from Fin.ext (by change j.val=0;omega)];exact unit)

theorem jump_port {x : Vec (base d)} (unit : x hu=1) (b : Bounded 1 x) :
    Decode 4 (Groups.eval (restore P) x) := by
  refine mk_port _ (Or.inr rfl) (restored_box P b) (fun j hj => restored_zero P x j (.inr hj)) ?_
  intro j h ok
  rw [restored_low P x j h,if_neg (show j.val≠19 by omega),if_neg (show j.val≠20 by omega),unit]
  rfl

variable {r s k h : ℕ} (ts : List (Groups.Group p h))
    (M : C7R9Network.Program d r s) (res : G2WaitCommit.Room d k R.base.base)

theorem activation (silent : G2WaitCommit.Passive res ts) (high : HighRow M)
    {j : Fin 9} (active : j=2 ∨ j=3 ∨ j=4) {x : Vec (base d)} (input : Decode j x) :
    Groups.run (G2WaitCommit.fullRows ts fit M res) (imm x)=imm (Groups.run M.next x) := by
  have idle := (G2DeployedParameters.low_stored_iff d x 0).mpr input.off
  have up : 0≤x hu := by rw [input.unit];exact zero_le_one
  have quiet := G2TerminalTransport.silent_stored fit x 0 up input.accept_off input.target
  have act : dot (C7R9Tap.enabled d) x=1 := by
    rcases active with rfl|rfl|rfl <;>
      norm_num [C7R9Tap.enabled,FiniteCircuit.dot_add,input.state,Fin.ext_iff,Fin.coe_ofNat_eq_mod]
  unfold physical
  rw [G2WaitCommit.full_run ts fit M res silent _ (G2DeployedParameters.dormant_push fit _ idle)
    quiet (G2TargetPrefix.free_push fit _),G2DeployedParameters.rows_idle fit M _ idle]
  exact congrArg (C7DeployedLayout.push (move fit)) (C7R9Join.active _ _ _ _ _ _ _ _ act
    (by simpa using! input.box) (high x input.clear))

end
end Coconut.F4UniformMomentRun.Caller

namespace Coconut.F4UniformMomentRun.Caller
noncomputable section
open C7SameNetworkBoot (readerWidth)
open C7R9Tap (base)
open C7R9ReadyLayout (control fixedSlot reader_room)
open C7DeployedLayout (Fits callerAt)
open Successor (B C Room)
open FiniteCircuit (basis dot dot_zero dot_basis)
open ScaleBounds (Bounded)
set_option maxRecDepth 6000
set_option maxHeartbeats 700000
set_option quotPrecheck false
variable {d a : ℕ}


open C7R9Network (Live)
open G2DeployedParameters (LowIdle)
open Bus.Wide (enable)
open Successor (On lane ready tag exitCell)
open Successor (physical Frame)
open C7DeployedLayout (History run network)
open G2ExitCarrierBound (Legal)
open C7R3ReaderPrefix (net)
variable (P : Plan d a)

local notation "ret" => (source P ⟨1,by omega⟩)
local notation "hu" => (fixedSlot d 0)
local notation "src" => source P
local notation "bak" => backup P


open ReadySlots (Shadow)
open C7DeployedLayout (move move_val address push_image push_off)
variable {p : ℕ} (R : ReadySlots.Layout p) (fit : Fits d R.base.base)
local notation "L" => R.base.base
local notation "addr" => callerAt fit



open SampleSlots (reg)
open C7R9Network (Clear HighRow)
open C7R9ReadyLayout (accept targetState)
local notation "pc" => C7R9ReadyLayout.control d
local notation "f" => fixedSlot d
local notation "atSlot" => reg R.base
local notation "takeBack" => pull R fit
local notation "imm" => physical fit

variable {r s k h h' : ℕ} (ts : List (Groups.Group p h))
    (M : C7R9Network.Program d r s) (res : G2WaitCommit.Room d k R.base.base)
    (silent : G2WaitCommit.Passive res ts) (high : HighRow M) (i : Fin 8)
    (other : List (Groups.Group (base d) h'))
    (code : ∀ w, Groups.run M.next w=Groups.run (route P i other) w)
include silent high code

/-- Interface to the circuit builder. Take M.next to be route, so
the code equality is reflexivity. The ordinary table can be arbitrary,
with no condition on its semantics or on the inactive alternatives. -/
theorem installed {m : ℕ} (v : Vec p) (prep : ReadyNetwork.Prepared R m v)
    {old : Vec (base d)} (packed : Packed P R fit v old) {y : Vec p} (box : Bounded 1 y)
    (fresh : ∀ j : Fin p, j.val≠15 → j.val≠16 →
      y j=WaitFeedback.run R.base (ReadyReset.reset R v) (m+1) j) :
    Steps P R fit (G2WaitCommit.frontRows ts fit M res) (G2WaitCommit.commit h fit M res) i y := by
  obtain ⟨eq,e⟩ := capture_entry P R fit v prep packed box fresh
  let z := buffered R fit y
  let x := Groups.eval (restore P) z
  have loop {j : Fin 9} (pcOK : j=2 ∨ j=3 ∨ j=4)
      {w : Vec (base d)} (dec : Decode j w) :
      Groups.run (G2WaitCommit.fullRows ts fit M res) (imm w) =
        imm (Groups.run (route P i other) w) :=
    (activation R fit ts M res silent high pcOK dec).trans (congrArg (physical fit) (code w))
  have r : Decode 3 z := return_port e.unit e.box
  have j : Decode 4 x := jump_port P r.unit r.box
  refine ⟨⟨?_,?_⟩,?_⟩
  · have first := loop (.inl rfl) e
    rw [eq,route_capture P i other e.unit e.box ((e.state _).trans (if_pos rfl))] at first
    exact first
  · have second := loop (.inr (.inl rfl)) r
    rw [route_return P i other r.unit r.box ((r.state _).trans (if_neg (by decide)))
      ((r.state _).trans (if_pos rfl))] at second
    exact second
  · have third := loop (.inr (.inr rfl)) j
    rw [route_dispatch P i other j.unit j.box ((j.state _).trans (if_neg (by decide)))
      ((j.state _).trans (if_neg (by decide))) ((j.state _).trans (if_pos rfl))] at third
    exact third

end
end Coconut.F4UniformMomentRun.Caller

namespace Coconut.F4UniformMomentRun.Caller
noncomputable section
open C7SameNetworkBoot (readerWidth)
open C7R9Tap (base)
open C7R9ReadyLayout (control fixedSlot reader_room)
open C7DeployedLayout (Fits callerAt)
open Successor (B C Room)
open FiniteCircuit (basis dot dot_zero dot_basis)
open ScaleBounds (Bounded)
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option quotPrecheck false
variable {d a : ℕ}


open C7R9Network (Live)
open G2DeployedParameters (LowIdle)
open Bus.Wide (enable)
open Successor (On lane ready tag exitCell)
open Successor (physical Frame)
open C7DeployedLayout (History run network)
open G2ExitCarrierBound (Legal)
open C7R3ReaderPrefix (net)
variable (P : Plan d a)

local notation "ret" => (source P ⟨1,by omega⟩)
local notation "hu" => (fixedSlot d 0)
local notation "src" => source P
local notation "bak" => backup P

open G2WaitCommit (fullRows frontRows)
open G2DeployedParameters (groups)
open ScaleProfile (coefficients beta)

variable {p n r m k' s h : ℕ} (R : ReadySlots.Layout p) (fit : Fits d R.base.base)
    (eps K : ℚ) (he : 0<eps) (fs : List (List Bool)) (ts : List (Groups.Group p h))
    (M : C7R9Network.Program d r s) (res : G2WaitCommit.Room d k' R.base.base)
    (seed : Phys p) (word : Fin n → Bool)
local notation "L" => R.base.base
local notation "W" => R.base
local notation "gs" => frontRows ts fit M res
local notation "last" => G2WaitCommit.commit h fit M res
local notation "row" => fullRows ts fit M res
local notation "G" => ts.length+groups M
local notation "co" => coefficients p eps K (CaptureScale.readRows (G) m)
local notation "live" => run L (row) eps K he fs seed word
local notation "path" => Sample.Clean L eps K he fs (row) seed word
local notation "reg" => SampleSlots.reg W
local notation "here" => Location R fit eps K he fs (row) seed word
local notation "domain" => Legal L gs last eps K he fs seed word
local notation "I" => Sample.readInput L eps K he fs (row) seed word
local notation "heads" => Sample.outputs L eps K he fs (row) seed word
local notation "ab" => Sample.readings L eps K he fs (row) seed word

open DecodePrecisionSchedule (queryBits precision)
open ReferenceRawMoments (idealQuery)


/-- With the physical RESET fixed, hold only the actual shadow range
through PREP. No clock oracle, intermediate scale, clock law or decoded
reading is supplied. The caller data get back to their pre-issue
values, including the tail below the saved continuation. -/
theorem deployed_call {f : ℕ} {B b : ℝ} (hb : 1≤B) (gain : BosBounds.GainBudget eps K)
    (t : ℕ) (v : Vec p) (prep : ReadyNetwork.Prepared R m v)
    (pos : 0<b) (reset : (live t).hidden=b • pair (ReadyReset.reset R v)) (clean : path t)
    (call : Vec (base d)) (unit : call hu=1) (box : Bounded 1 call)
    (i : Fin 8) (ds : List (Fin 4)) (dret : call ret=Stack.encode ds)
    (silent : G2WaitCommit.Passive res ts) (high : C7R9Network.HighRow M)
    (other : List (Groups.Group (base d) f))
    (code : ∀ w, Groups.run M.next w=Groups.run (route P i other) w)
    (retain : ∀ j, ReadySlots.Shadow R j →
      v j = physical fit (Groups.eval (save P) (Groups.eval (issue P) call)) j) :
    let old := Groups.eval (issue P) call
    let k := t+(m+1)
    let query := I k (EosRead.pos R.base.base.base.reader 8)
    let terminal := WaitFeedback.run W (ReadyReset.reset R v) (m+1)
    let mass := ∑ l : Idx P, old (src l) ^ 2
    let H := ((co).1 : ℝ) * (4+mass) + ((co).2 : ℝ)
    let residue := (beta eps K : ℝ)^((m+1)*((G)+5)+1) * b⁻¹^2
    WaitNorm.saved R v=mass ∧ 0≤mass ∧ mass≤96 ∧
    ∃ u : ℝ, 0<u ∧ I k=u • pair terminal ∧
      u⁻¹^2=H + ((co).1 : ℝ) * v (ReadySlots.qprep R)^2 + residue ∧ query= -u * v (ReadySlots.qprep R) ∧
      (0<v (ReadySlots.qprep R) → query<0) ∧ (v (ReadySlots.qprep R)=0 → query=0) ∧
      let y := terminal + u⁻¹ • EosRead.observations R.base.base.base.reader (heads k)
      let z := buffered R fit y
      let x := Groups.eval (restore P) z
      let w := Groups.eval (jump P i) x
      let A := w (fixedSlot d 19)
      let B' := w (fixedSlot d 20)
      A=(ab k).1/u ∧ B'=(ab k).2/u ∧ |A|≤1/8 ∧ 0<B' ∧ B'≤1/4 ∧
      (0<n → -(1/2:ℝ) ≤ query →
        ∀ σ j, n+2+k ≤ Bus.horizon σ n →
          |query-idealQuery n j| < precision (queryBits p n) →
          Bus.Read p σ j (n+2+k) eps K word query A B') ∧
      (here (k+1) z ∧ here (k+2) x ∧ here (k+3) w ∧
        History L (row) eps K he fs seed word ∧ path (k+3) ∧
        (∀ l, t ≤ l → l < k+3 → domain B l) ∧
        x (control d 4)=1 ∧ (∀ l, x (src l)=old (src l)) ∧
        w (control d 8)=1 ∧ w ret=Stack.encode ds ∧
        (∀ l : Idx P, l.val≠1 → w (src l)=call (src l)) ∧
        (∀ j, j ≠ i → On (space P) (phase P i) (phase P j) w) ∧
        Frame fit w ∧ Live d w ∧ LowIdle d w) := by
  intro old k query terminal mass H residue
  have packed : Packed P R fit v old :=
    unchanged P R fit (pack P R fit call) retain
  obtain ⟨me,lo,hi,u,gt,active,scale,q,strict,zero,Aeq,Beq,Ale,Bpos,Ble,read,back⟩ :=
    installed_wait P R fit eps K he fs ts M res seed word hb gain t v prep pos reset clean
      call unit box i ds dret retain
  refine ⟨me,lo,hi,u,gt,active,scale,q,strict,zero,?_⟩
  intro y z x w A D
  have stable (l : Fin p) (hl : l.val≠15) (hr : l.val≠16) : y l=terminal l := by
    simp only [y,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      InitProtocol.observations_outside R.base.base.base _ l hl hr,mul_zero,add_zero]
  obtain ⟨_,_,c,_,_,cap,_,axis,_,_,_,_,_,_,_,_,_,ybox,_⟩ :=
    Sample.wait_capture R eps K he fs (row) seed word gain (wait_law R fit ts M res)
      t v prep pos reset clean
  have same := congrFun (axis.symm.trans active) (.inl (reg 0))
  simp only [Pi.smul_apply,pair_inl,smul_eq_mul,cap.carrier,mul_one] at same
  rw [same] at ybox
  have writes := installed P R fit ts M res silent high i other code v prep packed ybox stable
  exact ⟨Aeq,Beq,Ale,Bpos,Ble,read,back writes⟩

end
end Coconut.F4UniformMomentRun.Caller

namespace Coconut.F4UniformMomentRun.Caller
noncomputable section
open DecodePrecisionSchedule (queryBits queryThreshold toleranceDenominator precision)
open ReferenceRawMoments (idealQuery idealQuery_interval)
open ExponentialMomentNodes (queryGrid queryGrid_bounds)
open G2CaptureResidual (Magnitude H alpha)
open C7SameNetworkBoot (constant)
open PositiveQueryCalibration (radicand localBits prepareMagnitude)
open ReadySlots (qprep)
set_option maxHeartbeats 900000
set_option maxRecDepth 8000
variable {p n j m : ℕ}

theorem five (fs : List (List Bool)) :
    4+|((constant fs):ℝ)| ≤ 5 := by
  let ds := (ConstantParserPrefixCost.packed fs).map EncodedConstantParser.bitGlyph
  change 4+|((BootstrapConstant.encode ds):ℝ)| ≤ 5
  have h := BootstrapConstant.encode_interval ds
  have lo : (0:ℝ) ≤ (BootstrapConstant.encode ds:ℝ) := by exact_mod_cast h.1
  have hi : (BootstrapConstant.encode ds:ℝ) < (1:ℝ)/2 := by
    simpa using (Rat.cast_lt (K:=ℝ)).mpr h.2
  rw [abs_of_nonneg lo]
  linarith only [hi]

/-- Use the rational round index on the actual grid, including the
zero-th request. -/
def request (n j : ℕ) : ℚ := (j:ℚ)/(8*queryGrid n)

theorem grid_request (n j : ℕ) : -(request n j:ℝ)=idealQuery n j := by
  simp [request,idealQuery,neg_div]

theorem request_interval (hj : j<n) :
    (request n j:ℝ) ∈ Set.Icc 0 (1/8:ℝ) := by
  have range := idealQuery_interval hj
  rw [←grid_request] at range
  exact ⟨neg_nonpos.mp range.2, neg_le_neg_iff.mp range.1⟩

theorem grid_gap (p n : ℕ) : 8*queryGrid n ≤ 2^queryBits p n := by
  have hi := (queryGrid_bounds n).2.2
  have pow : n+2 ≤ 2^(n+1) := (show n+1 < 2^(n+1) from Nat.lt_two_pow_self)
  have larger : 2^n ≤ 4^n := Nat.pow_le_pow_left (by decide) _
  rw [pow_succ] at pow
  have step : 8*queryGrid n ≤ toleranceDenominator n := by
    unfold toleranceDenominator
    omega
  refine step.trans (le_trans ?_ (SeedCounter.ceil_log_spec (queryThreshold p n)))
  unfold queryThreshold
  exact Nat.le_mul_of_pos_left _ (by positivity)

/-- Resolving the gap does not require a separate strict-positivity
hypothesis on the stored root. -/
theorem actual_sign (n j : ℕ) {x : ℝ} (side : x ∈ Set.Icc (idealQuery n j) 0)
    (acc : |x-idealQuery n j| < precision (queryBits p n)) :
    (j=0 → x=0) ∧ (0<j → x<0) := by
  refine ⟨?_,?_⟩
  · rintro rfl
    exact le_antisymm side.2 (by simpa [idealQuery] using side.1)
  intro hj'
  have g : 0 < (queryGrid n:ℝ) := by exact_mod_cast (show 0 < queryGrid n from (queryGrid_bounds n).1)
  have lo : (1:ℝ) ≤ j := by exact_mod_cast Nat.succ_le_of_lt hj'
  have room : (8:ℝ)*queryGrid n ≤ 2^queryBits p n := by exact_mod_cast grid_gap p n
  have sep : precision (queryBits p n) ≤ -idealQuery n j := by
    rw [precision,zpow_neg,zpow_natCast,←one_div,←grid_request,neg_neg]
    unfold request
    push_cast
    exact (one_div_le_one_div_of_le (by positivity) room).trans (div_le_div_of_nonneg_right lo (by positivity))
  linarith only [(abs_lt.mp acc).2,sep]

/-- Source demanded of PREP. At j=0 there is no root computation. For
j>0 the stored rational lower radicand and the rounded root refer to
this exact frame and depth, before any history-dependent error. -/
def RootSource (R : ReadySlots.Layout p) (v : Vec p) (G m : ℕ) (eps K : ℚ)
    (n j : ℕ) : Prop :=
  if j=0 then v (qprep R)=0 else
    let t := queryBits p n
    let d := radicand (alpha p G m eps K) (H R v G m eps K) (request n j)
    ∃ A B : ℕ, 0<B ∧ 1/(8*(p:ℝ)) ≤ (A:ℝ)/B ∧ (A:ℝ)/B ≤ d ∧
      d - (A:ℝ)/B ≤ 4*precision (localBits p t) ∧
      v (qprep R)=prepareMagnitude p t (request n j) A B

theorem root_source (R : ReadySlots.Layout p) (v : Vec p) (G : ℕ) {eps K : ℚ}
    (he : 0<eps) (hk : BosBounds.GainBudget eps K)
    (prep : ReadyNetwork.Prepared R m v) (hj : j<n) (src : RootSource R v G m eps K n j) :
    Magnitude p (queryBits p n) (alpha p G m eps K) (H R v G m eps K)
      (request n j) (v (qprep R)) := by
  unfold RootSource at src
  split at src
  · subst j
    rw [src,show request n 0=0 by simp [request],Rat.cast_zero]
    exact G2CaptureResidual.magnitude_zero _ _ _ _
  next nz =>
    obtain ⟨A,B,hB,lo,weak,err,slot⟩ := src
    have hp : 4 ≤ p := by have := R.base.base.base.room; omega
    have g : 0 < (queryGrid n:ℝ) := by exact_mod_cast (show 0 < queryGrid n from (queryGrid_bounds n).1)
    have pos : 0 < (request n j:ℝ) := by unfold request; push_cast; positivity
    obtain ⟨ha,_,hh⟩ := G2CaptureResidual.ranges R v prep G he hk
    rw [slot]
    exact G2CaptureResidual.magnitude_of_record hp ⟨pos,(request_interval hj).2⟩
      ⟨le_trans (by positivity) ha.1,ha.2⟩ hh A hB lo weak err

end
end Coconut.F4UniformMomentRun.Caller

namespace Coconut.F4UniformMomentRun.Caller
noncomputable section
open C7SameNetworkBoot (readerWidth)
open C7R9Tap (base)
open C7R9ReadyLayout (control fixedSlot reader_room)
open C7DeployedLayout (Fits callerAt)
open Successor (B C Room)
open FiniteCircuit (basis dot dot_zero dot_basis)
open ScaleBounds (Bounded)
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option quotPrecheck false
variable {d a : ℕ}


open C7R9Network (Live)
open G2DeployedParameters (LowIdle)
open Bus.Wide (enable)
open Successor (On lane ready tag exitCell)
open Successor (physical Frame)
open C7DeployedLayout (History run network)
open G2ExitCarrierBound (Legal)
open C7R3ReaderPrefix (net)
variable (P : Plan d a)

local notation "ret" => (source P ⟨1,by omega⟩)
local notation "hu" => (fixedSlot d 0)
local notation "src" => source P
local notation "bak" => backup P

open G2WaitCommit (fullRows frontRows)
open G2DeployedParameters (groups)
open ScaleProfile (coefficients beta)

variable {p n r m k' s h : ℕ} (R : ReadySlots.Layout p) (fit : Fits d R.base.base)
    (eps K : ℚ) (he : 0<eps) (fs : List (List Bool)) (ts : List (Groups.Group p h))
    (M : C7R9Network.Program d r s) (res : G2WaitCommit.Room d k' R.base.base)
    (seed : Phys p) (word : Fin n → Bool)
local notation "L" => R.base.base
local notation "W" => R.base
local notation "gs" => frontRows ts fit M res
local notation "last" => G2WaitCommit.commit h fit M res
local notation "row" => fullRows ts fit M res
local notation "G" => ts.length+groups M
local notation "co" => coefficients p eps K (CaptureScale.readRows (G) m)
local notation "live" => run L (row) eps K he fs seed word
local notation "path" => Sample.Clean L eps K he fs (row) seed word
local notation "reg" => SampleSlots.reg W
local notation "here" => Location R fit eps K he fs (row) seed word
local notation "domain" => Legal L gs last eps K he fs seed word
local notation "I" => Sample.readInput L eps K he fs (row) seed word
local notation "heads" => Sample.outputs L eps K he fs (row) seed word
local notation "ab" => Sample.readings L eps K he fs (row) seed word

open DecodePrecisionSchedule (queryBits precision)
open ReferenceRawMoments (idealQuery)




open G2WaitCommit (Before)
open G2TargetPrefix (Bound Free)
open G2TerminalTransport (Silent silent_scale exitSlot)
local notation "pre" => Before ts res fit M eps K he fs seed word
local notation "state" => fun l => (live l).hidden

/-- On the gated table the same proposed vector determines both the
last linear block and the next hidden. Hence the actual next state can
establish silence even on a clock or active read. -/
theorem before_of_bound {t : ℕ} (atT : pre t) (bound : Bound fit (live (t+1)).hidden) :
    pre (t+1) := by
  obtain ⟨x,_,_,_,paired,⟨a,ha,proposal⟩,b,hb,row'⟩ := atT.output
  have orig := bound
  obtain ⟨⟨⟨y,yrow,_,sil⟩,ex⟩,_⟩ := bound
  let z := Groups.run (row) x
  have scale : b • z = y := by
    funext j
    have eq := congrFun (row'.symm.trans yrow) (.inl j)
    simpa only [Pi.smul_apply,pair_inl] using eq
  refine ⟨atT.positive,atT.history,atT.prompt,?_,?_⟩
  · intro l lt
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ lt) with lt|rfl
    · exact atT.feedback l lt
    refine ⟨?_,paired⟩
    rw [proposal]
    change Silent L (a • z) ∧ (a • z) (exitSlot L)=0
    have rescale : a • z=(a/b) • y := by rw [←scale,smul_smul,div_mul_cancel₀ _ hb.ne']
    rw [rescale]
    rw [yrow,pair_inl] at ex
    exact ⟨silent_scale _ (div_pos ha hb).le sil,by rw [Pi.smul_apply,ex,smul_zero]⟩
  intro l le
  rcases lt_or_eq_of_le le with lt|eq
  · exact atT.state l (Nat.le_of_lt_succ lt)
  · rw [eq];exact orig

end
end Coconut.F4UniformMomentRun.Caller

namespace Coconut.F4UniformMomentRun.Caller
noncomputable section
open C7SameNetworkBoot (readerWidth)
open C7R9Tap (base)
open C7R9ReadyLayout (control fixedSlot reader_room)
open C7DeployedLayout (Fits callerAt)
open Successor (B C Room)
open FiniteCircuit (basis dot dot_zero dot_basis)
open ScaleBounds (Bounded)
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option quotPrecheck false
variable {d a : ℕ}


open C7R9Network (Live)
open G2DeployedParameters (LowIdle)
open Bus.Wide (enable)
open Successor (On lane ready tag exitCell)
open Successor (physical Frame)
open C7DeployedLayout (History run network)
open G2ExitCarrierBound (Legal)
open C7R3ReaderPrefix (net)
variable (P : Plan d a)

local notation "ret" => (source P ⟨1,by omega⟩)
local notation "hu" => (fixedSlot d 0)
local notation "src" => source P
local notation "bak" => backup P

open G2WaitCommit (fullRows frontRows)
open G2DeployedParameters (groups)
open ScaleProfile (coefficients beta)

variable {p n r m k' s h : ℕ} (R : ReadySlots.Layout p) (fit : Fits d R.base.base)
    (eps K : ℚ) (he : 0<eps) (fs : List (List Bool)) (ts : List (Groups.Group p h))
    (M : C7R9Network.Program d r s) (res : G2WaitCommit.Room d k' R.base.base)
    (seed : Phys p) (word : Fin n → Bool)
local notation "L" => R.base.base
local notation "W" => R.base
local notation "gs" => frontRows ts fit M res
local notation "last" => G2WaitCommit.commit h fit M res
local notation "row" => fullRows ts fit M res
local notation "G" => ts.length+groups M
local notation "co" => coefficients p eps K (CaptureScale.readRows (G) m)
local notation "live" => run L (row) eps K he fs seed word
local notation "path" => Sample.Clean L eps K he fs (row) seed word
local notation "reg" => SampleSlots.reg W
local notation "here" => Location R fit eps K he fs (row) seed word
local notation "domain" => Legal L gs last eps K he fs seed word
local notation "I" => Sample.readInput L eps K he fs (row) seed word
local notation "heads" => Sample.outputs L eps K he fs (row) seed word
local notation "ab" => Sample.readings L eps K he fs (row) seed word

open DecodePrecisionSchedule (queryBits precision)
open ReferenceRawMoments (idealQuery)




open G2WaitCommit (Before)
open G2TargetPrefix (Bound Free)
open G2TerminalTransport (Silent silent_scale exitSlot)
local notation "pre" => Before ts res fit M eps K he fs seed word
local notation "state" => fun l => (live l).hidden


open G2TerminalTransport (initialized_scale)
open C7DeployedLayout (move address)

/-- The WAIT clock may change, but all coordinates of the proposal
tested by the target and all coordinates outside the embedding remain
zero in each physical successor. -/
theorem clock_bound {a b : ℝ} {x y : Vec p} (ha : 0<a) (hb : 0<b)
    (prev : Bound fit (a • pair x))
    (ready : Initialization.Ready R.base.base.base y) (unit : y (reg 0)=1)
    (high : ∀ l : Fin p, 17≤l.val → l.val < NoPELayout.workStart L → y l=x l)
    (clear : ∀ l : Fin p, NoPELayout.workStart L ≤ l.val → y l=0) :
    Bound fit (b • pair y) := by
  obtain ⟨⟨⟨z,eq,_,sil⟩,_⟩,free⟩ := prev
  have zero (l : Fin p) (lo : 17≤l.val) (e : z l=0) : y l=0 := by
    rcases lt_or_ge l.val (NoPELayout.workStart L) with lt|ge
    · have h := congrFun eq (.inl l)
      rw [Pi.smul_apply,pair_inl,pair_inl,smul_eq_mul,e] at h
      exact (high l lo lt).trans ((mul_eq_zero.mp h).resolve_left ha.ne')
    exact clear _ ge
  have quiet : Silent L y := by
    refine ⟨?_,fun l => zero _ ?_ (sil.2.1 l),zero _ (by change 17≤21;decide) sil.2.2⟩
    · change 0≤y (reg 0)
      rw [unit];norm_num
    · change 17≤24+l.val;omega
  refine ⟨⟨initialized_scale L hb rfl ready quiet,?_⟩,?_⟩
  · rw [Pi.smul_apply,pair_inl,clear _ le_rfl,smul_zero]
  intro l outside
  have lo : 17≤l.val := by
    apply le_of_not_gt
    intro lt
    let t : Fin 25 := ⟨l.val,by omega⟩
    apply outside
    exact ⟨C7R9FullLayout.lift d (fixedSlot d t), Fin.ext (C7DeployedLayout.move_fixed fit t)⟩
  have e := free l outside
  change (a • pair x) (.inl l)=0 at e
  rw [eq,pair_inl] at e
  change (b • pair y) (.inl l)=0
  rw [Pi.smul_apply,pair_inl,zero l lo e,smul_zero]

theorem protect_wait (gain : BosBounds.GainBudget eps K)
    (t : ℕ) (v : Vec p) (prep : ReadyNetwork.Prepared R m v)
    {a : ℝ} (pos : 0<a) (reset : (live t).hidden=a • pair (ReadyReset.reset R v))
    (clean : path t) (prior : pre t) : pre (t+(m+1)) := by
  let x := ReadyReset.reset R v
  obtain ⟨_,reach,_⟩ := Sample.wait R eps K he fs (row) seed word gain (wait_law R fit ts M res)
    t v prep pos reset clean
  have first : Bound fit (a • pair x) := reset ▸ prior.state t le_rfl
  suffices all : ∀ l ≤ m+1, pre (t+l) from all _ le_rfl
  intro l
  induction l with
  | zero => exact fun _ => prior
  | succ l ih =>
    intro hl
    apply before_of_bound R fit eps K he fs ts M res seed word (ih (by omega))
    obtain ⟨b,hb,eq⟩ := reach (l+1) hl
    change Bound fit (live (t+(l+1))).hidden
    rw [eq]
    rcases hl.eq_or_lt with h|h
    · rw [h]
      have done := WaitFeedback.run_terminal W m x (ReadyNetwork.prepared_waiting R m v prep)
      exact clock_bound R fit pos hb first done.ready done.carrier
        (WaitFeedback.run_high W x (m+1)) done.clean
    have step := WaitFeedback.run_wait W (m-(l+1)) (l+1) x (by
      rw [Nat.sub_add_cancel (by omega)]
      exact ReadyNetwork.prepared_waiting R m v prep)
    exact clock_bound R fit pos hb first step.ready step.carrier
      (WaitFeedback.run_high W x (l+1)) step.clean

end
end Coconut.F4UniformMomentRun.Caller

namespace Coconut.F4UniformMomentRun.Caller
noncomputable section
open C7SameNetworkBoot (readerWidth)
open C7R9Tap (base)
open C7R9ReadyLayout (control fixedSlot reader_room)
open C7DeployedLayout (Fits callerAt)
open Successor (B C Room)
open FiniteCircuit (basis dot dot_zero dot_basis)
open ScaleBounds (Bounded)
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option quotPrecheck false
variable {d a : ℕ}


open C7R9Network (Live)
open G2DeployedParameters (LowIdle)
open Bus.Wide (enable)
open Successor (On lane ready tag exitCell)
open Successor (physical Frame)
open C7DeployedLayout (History run network)
open G2ExitCarrierBound (Legal)
open C7R3ReaderPrefix (net)
variable (P : Plan d a)

local notation "ret" => (source P ⟨1,by omega⟩)
local notation "hu" => (fixedSlot d 0)
local notation "src" => source P
local notation "bak" => backup P

open G2WaitCommit (fullRows frontRows)
open G2DeployedParameters (groups)
open ScaleProfile (coefficients beta)

variable {p n r m k' s h : ℕ} (R : ReadySlots.Layout p) (fit : Fits d R.base.base)
    (eps K : ℚ) (he : 0<eps) (fs : List (List Bool)) (ts : List (Groups.Group p h))
    (M : C7R9Network.Program d r s) (res : G2WaitCommit.Room d k' R.base.base)
    (seed : Phys p) (word : Fin n → Bool)
local notation "L" => R.base.base
local notation "W" => R.base
local notation "gs" => frontRows ts fit M res
local notation "last" => G2WaitCommit.commit h fit M res
local notation "row" => fullRows ts fit M res
local notation "G" => ts.length+groups M
local notation "co" => coefficients p eps K (CaptureScale.readRows (G) m)
local notation "live" => run L (row) eps K he fs seed word
local notation "path" => Sample.Clean L eps K he fs (row) seed word
local notation "reg" => SampleSlots.reg W
local notation "here" => Location R fit eps K he fs (row) seed word
local notation "domain" => Legal L gs last eps K he fs seed word
local notation "I" => Sample.readInput L eps K he fs (row) seed word
local notation "heads" => Sample.outputs L eps K he fs (row) seed word
local notation "ab" => Sample.readings L eps K he fs (row) seed word

open DecodePrecisionSchedule (queryBits precision)
open ReferenceRawMoments (idealQuery)




open G2WaitCommit (Before)
open G2TargetPrefix (Bound Free)
open G2TerminalTransport (Silent silent_scale exitSlot)
local notation "pre" => Before ts res fit M eps K he fs seed word
local notation "state" => fun l => (live l).hidden


open G2TerminalTransport (initialized_scale)
open C7DeployedLayout (move address)


open C7R9ReadyLayout (accept targetState)
open G2TerminalTransport (exit_stored silent_stored)
def Dark (x : Vec (base d)) : Prop :=
  x (accept d)=0 ∧ x (targetState d 0)=0 ∧ x (exitCell d)=0 ∧ x (fixedSlot d 22)=0

theorem stored_bound {j : ℕ} {x : Vec (base d)} (hit : here j x) (frame : Frame fit x)
    (dark : Dark x) : Bound fit (live j).hidden := by
  obtain ⟨b,hb,eq⟩ := hit
  have unit := frame.2.1
  rw [Successor.unit_at] at unit
  have quiet : Silent L (physical fit x) :=
    silent_stored fit x 0 (by rw [unit];norm_num) dark.1 dark.2.1
  refine ⟨⟨initialized_scale L hb eq frame.1 quiet,?_⟩,?_⟩
  · rw [eq,Pi.smul_apply,pair_inl,physical,exit_stored]
    change b • x (exitCell d) = (0:ℝ)
    rw [dark.2.2.1,smul_zero]
  intro j off
  change (live _).hidden (.inl j)=0
  rw [eq,Pi.smul_apply,pair_inl,physical,C7DeployedLayout.push_off _ _ j off,smul_zero]

theorem dark_buffer (z : Vec (base d)) : Dark (Groups.eval (buffer d) z) := by
  have off (j : Fin (base d)) (hj : j.val=21 ∨ j.val=24 ∨ j.val=205 ∨ j.val=22) :
      Groups.eval (buffer d) z j=0 := by
    rw [linear]
    simp only [buffer,if_neg (show ¬(j.val=0 ∨ 69≤j.val ∧ j.val<165) by omega),
      if_neg (show ¬(j.val=6 ∨ j.val=28) by omega),if_neg (show j.val≠17 by omega),
      if_neg (show j.val≠18 by omega),dot_zero]
  exact ⟨off _ (.inl rfl),off _ (.inr (.inl rfl)),off _ (.inr (.inr (.inl rfl))),off _ (.inr (.inr (.inr rfl)))⟩

theorem dark_restore (z : Vec (base d)) : Dark (Groups.eval (restore P) z) := by
  have off (j : Fin (base d)) (hj : j.val=21 ∨ j.val=24 ∨ j.val=22) :
      Groups.eval (restore P) z j=0 := by
    rw [restored_low P z j (by omega)]
    split_ifs <;> first | rfl | omega
  exact ⟨off _ (.inl rfl),off _ (.inr (.inl rfl)),restored_zero P z _ (.inl (.inl rfl)),off _ (.inr (.inr rfl))⟩

theorem dark_jump (i : Fin 8) {x : Vec (base d)} (dark : Dark x) :
    Dark (Groups.eval (jump P i) x) := by
  have off (j : Fin (base d)) (hj : j.val=21 ∨ j.val=24 ∨ j.val=205 ∨ j.val=22) :
      Groups.eval (jump P i) x j=x j := by
    have big : 206 ≤ B := by unfold B;omega
    have hc : 206 ≤ C a := by unfold C;omega
    rw [jump_eval,if_neg (by omega),if_neg (by unfold switch;omega),if_neg (by omega)]
  exact ⟨(off _ (.inl rfl)).trans dark.1,(off _ (.inr (.inl rfl))).trans dark.2.1,
    (off _ (.inr (.inr (.inl rfl)))).trans dark.2.2.1,(off _ (.inr (.inr (.inr rfl)))).trans dark.2.2.2⟩

theorem protect_return (i : Fin 8) {k : ℕ} (before : pre k)
    {y : Vec p} (one : y (reg 0)=1) (box : Bounded 1 y) :
    let z := buffered R fit y
    let x := Groups.eval (restore P) z
    let w := Groups.eval (jump P i) x
    here (k+1) z → here (k+2) x → here (k+3) w → Frame fit w → pre (k+3) := by
  intro z x w hz hx hw fw
  obtain ⟨fz,oz,bz⟩ := buffered_ok R fit one box
  have fx : Frame fit x := idle_frame R fit (valid_return P bz oz).1 (by
    rw [show x hu=_ from restored_low P z hu (by change 0<34;decide),if_pos (.inl rfl)]
    exact oz)
  have step {j : ℕ} := before_of_bound R fit eps K he fs ts M res seed word (t:=j)
  have a₁ := step before (stored_bound R fit eps K he fs ts M res seed word hz fz
    (dark_buffer (pull R fit y)))
  have a₂ := step a₁ (stored_bound R fit eps K he fs ts M res seed word hx fx (dark_restore P z))
  exact step a₂ (stored_bound R fit eps K he fs ts M res seed word hw fw
    (dark_jump P i (dark_restore P z)))

end
end Coconut.F4UniformMomentRun.Caller

namespace Coconut.F4UniformMomentRun.Caller
noncomputable section
open C7SameNetworkBoot (readerWidth)
open C7R9Tap (base)
open C7R9ReadyLayout (control fixedSlot reader_room)
open C7DeployedLayout (Fits callerAt)
open Successor (B C Room)
open FiniteCircuit (basis dot dot_zero dot_basis)
open ScaleBounds (Bounded)
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option quotPrecheck false
variable {d a : ℕ}


open C7R9Network (Live)
open G2DeployedParameters (LowIdle)
open Bus.Wide (enable)
open Successor (On lane ready tag exitCell)
open Successor (physical Frame)
open C7DeployedLayout (History run network)
open G2ExitCarrierBound (Legal)
open C7R3ReaderPrefix (net)
variable (P : Plan d a)

local notation "ret" => (source P ⟨1,by omega⟩)
local notation "hu" => (fixedSlot d 0)
local notation "src" => source P
local notation "bak" => backup P

open G2WaitCommit (fullRows frontRows)
open G2DeployedParameters (groups)
open ScaleProfile (coefficients beta)

variable {p n r m k' s h : ℕ} (R : ReadySlots.Layout p) (fit : Fits d R.base.base)
    (eps K : ℚ) (he : 0<eps) (fs : List (List Bool)) (ts : List (Groups.Group p h))
    (M : C7R9Network.Program d r s) (res : G2WaitCommit.Room d k' R.base.base)
    (seed : Phys p) (word : Fin n → Bool)
local notation "L" => R.base.base
local notation "W" => R.base
local notation "gs" => frontRows ts fit M res
local notation "last" => G2WaitCommit.commit h fit M res
local notation "row" => fullRows ts fit M res
local notation "G" => ts.length+groups M
local notation "co" => coefficients p eps K (CaptureScale.readRows (G) m)
local notation "live" => run L (row) eps K he fs seed word
local notation "path" => Sample.Clean L eps K he fs (row) seed word
local notation "reg" => SampleSlots.reg W
local notation "here" => Location R fit eps K he fs (row) seed word
local notation "domain" => Legal L gs last eps K he fs seed word
local notation "I" => Sample.readInput L eps K he fs (row) seed word
local notation "heads" => Sample.outputs L eps K he fs (row) seed word
local notation "ab" => Sample.readings L eps K he fs (row) seed word

open DecodePrecisionSchedule (queryBits precision)
open ReferenceRawMoments (idealQuery)
open private SingleRunMomentLoader.referenceMoment_range from Coconut.SingleRunMomentLoader



/-- A calibrated first attention block and the prefix ending at RESET.
Both point into this program's own cache history. -/
def Evidence (T t m j : ℕ) : Prop :=
  let q := I (t+(m+1)) (EosRead.pos R.base.base.base.reader 8)
  path t ∧ (∀ l, T ≤ l → l < t → domain 5 l) ∧
  q ∈ Set.Icc (idealQuery n j) 0 ∧ -(1/2:ℝ) ≤ q ∧
    |q-idealQuery n j| < precision (queryBits p n)

/-- The handoff at k+3. The final two error bounds apply to the
specified ratio iteration on precisely the returned operands. -/
def Delivered (T t m j σ : ℕ) (v : Vec p) (call : Vec (base d)) (i : Fin 8)
    (ds : List (Fin 4)) : Prop :=
    let old := Groups.eval (issue P) call
    let k := t+(m+1)
    let query := I k (EosRead.pos R.base.base.base.reader 8)
    let terminal := WaitFeedback.run W (ReadyReset.reset R v) (m+1)
    query ∈ Set.Icc (idealQuery n j) 0 ∧
    (j=0 → query=0) ∧ (0<j → query<0) ∧ |query-idealQuery n j| < precision (queryBits p n) ∧
    ∃ u : ℝ, 0<u ∧ I k=u • pair terminal ∧
      let y := terminal + u⁻¹ • EosRead.observations R.base.base.base.reader (heads k)
      let z := buffered R fit y
      let x := Groups.eval (restore P) z
      let w := Groups.eval (jump P i) x
      let A := w (fixedSlot d 19)
      let B' := w (fixedSlot d 20)
      A=(ab k).1/u ∧ B'=(ab k).2/u ∧ A ∈ Set.Icc 0 (1/8) ∧ 0<B' ∧ B'≤1/4 ∧
      Bus.Read p σ j (n+2+k) eps K word query A B' ∧
      Bus.sample p σ n A B' ∈ Set.Icc 0 1 ∧
      |Bus.sample p σ n A B' - A/((n:ℝ)*B')| < precision (queryBits p n) ∧
      |Bus.sample p σ n A B' -
        MomentReconstruction.moment (ExponentialMomentNodes.momentNodes p eps K n)
          (ReferenceMomentWeights.momentWeights p eps K n) (MomentReconstruction.bitValue word) j| <
          precision (queryBits p n) + precision (queryBits p n)/16 ∧
      (here (k+1) z ∧ here (k+2) x ∧ here (k+3) w ∧
        History L (row) eps K he fs seed word ∧ path (k+3) ∧
        (∀ l, T ≤ l → l < k+3 → domain 5 l) ∧
        Dark w ∧ (G2WaitCommit.Before ts res fit M eps K he fs seed word t →
          G2WaitCommit.Before ts res fit M eps K he fs seed word (k+3)) ∧
        x (control d 4)=1 ∧ (∀ l, x (src l)=old (src l)) ∧
        w (control d 8)=1 ∧ w ret=Stack.encode ds ∧
        (∀ l : Idx P, l.val≠1 → w (src l)=call (src l)) ∧
        (∀ j, j ≠ i → On (space P) (phase P i) (phase P j) w) ∧
        Frame fit w ∧ Live d w ∧ LowIdle d w)

theorem certified_return {f : ℕ} {b : ℝ} (gain : BosBounds.GainBudget eps K)
    {T t j σ : ℕ} (hj : j<n) (time : n+2+(t+(m+1)) ≤ Bus.horizon σ n)
    (v : Vec p) (prep : ReadyNetwork.Prepared R m v)
    (pos : 0<b) (reset : (live t).hidden=b • pair (ReadyReset.reset R v))
    (ev : Evidence R fit eps K he fs ts M res seed word T t m j)
    (call : Vec (base d)) (unit : call hu=1) (box : Bounded 1 call)
    (i : Fin 8) (ds : List (Fin 4)) (dret : call ret=Stack.encode ds)
    (silent : G2WaitCommit.Passive res ts) (high : C7R9Network.HighRow M)
    (other : List (Groups.Group (base d) f))
    (code : ∀ w, Groups.run M.next w=Groups.run (route P i other) w)
    (retain : ∀ j, ReadySlots.Shadow R j →
      v j = physical fit (Groups.eval (save P) (Groups.eval (issue P) call)) j) :

    Delivered P R fit eps K he fs ts M res seed word T t m j σ v call i ds := by
  obtain ⟨clean,prior,side,lo,acc⟩ := ev
  obtain ⟨_,_,_,u,hu',axis,_,_,_,_,Aeq,Beq,Ale,Bpos,Ble,get,
    bufferAt,restoreAt,hereAt,hist,pathAt,rows,rest⟩ :=
    deployed_call P R fit eps K he fs ts M res seed word (B:=5) (by norm_num) gain
      t v prep pos reset clean call unit box i ds dret silent high other code retain
  unfold Delivered
  intro old k query terminal
  have signs := actual_sign n j side acc
  refine ⟨side,signs.1,signs.2,acc,u,hu',axis,?_⟩
  intro y z x w A D
  have hn := Nat.zero_lt_of_lt hj
  have got : Bus.Read p σ j (n+2+k) eps K word query A D :=
    get hn lo σ j time acc
  have a0 : 0≤A := by
    have half := (SingleRunMomentLoader.referenceMoment_range
      R.base.base.base.reader.base hn he gain.1 word got.side).1
    have hd : 0<D := Bpos
    rw [←got.numerator, le_div_iff₀ (by positivity : 0 < (n:ℝ)*D),zero_mul] at half
    exact half
  have abox : A ≤ 1/8 := (le_abs_self A).trans Ale
  obtain ⟨interval,err,approximation⟩ := Bus.reading R.base.base.base.reader.base he gain hj got
    ⟨a0,abox.trans (by norm_num)⟩ ⟨Bpos.le,Ble.trans (by norm_num)⟩
  have fw : Frame fit w := rest.2.2.2.2.2.2.1
  have advance : G2WaitCommit.Before ts res fit M eps K he fs seed word t →
      G2WaitCommit.Before ts res fit M eps K he fs seed word (k+3) := by
    intro prev
    have atK := protect_wait R fit eps K he fs ts M res seed word gain t v prep pos reset clean prev
    obtain ⟨_,_,_,_,_,cap,_,input,_,_,_,_,_,_,_,_,_,boxY,_⟩ :=
      Sample.wait_capture R eps K he fs (row) seed word gain (wait_law R fit ts M res)
        t v prep pos reset clean
    have same := congrFun (input.symm.trans axis) (.inl (reg 0))
    simp only [Pi.smul_apply,pair_inl,smul_eq_mul,cap.carrier,mul_one] at same
    rw [same] at boxY
    have head : y (reg 0)=1 := by
      simp only [y,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
        InitProtocol.observations_outside R.base.base.base _ (reg 0) (show (0:ℕ) ≠ 15 by decide)
          (show (0:ℕ) ≠ 16 by decide),mul_zero,add_zero]
      exact cap.carrier
    exact protect_return P R fit eps K he fs ts M res seed word i atK head boxY
      bufferAt restoreAt hereAt fw
  refine ⟨Aeq,Beq,⟨a0,abox⟩,Bpos,Ble,got,interval,err,approximation,bufferAt,restoreAt,hereAt,hist,
    pathAt,?_,dark_jump P i (dark_restore P z),advance,rest⟩
  intro l beg before
  exact (lt_or_ge l t).elim (prior l beg) (fun h => rows l h before)

end
end Coconut.F4UniformMomentRun.Caller

namespace Coconut.F4UniformMomentRun.Caller
noncomputable section
open G2CaptureResidual (FitsDepth searchFactor Covers)
open G2CarrierRecovery (slack Transient)
open G2ExitCarrierBound (Legal radius)
open C7DeployedLayout (Fits)
open DecodePrecisionSchedule (queryBits)
open Groups (Group)
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option quotPrecheck false
variable {p m n : ℕ}
open CausalNetwork
open G2WaitCommit G2DeployedParameters C7FixedTrialToRecords C7FixedTrialToRecords.Round2Output
variable {h u k s q : ℕ} (R : ReadySlots.Layout p) (ts : List (Group p u))
    (room : Room (C7R4CommonRead.w m q+4) k R.base.base)
    (P : C7R6SearchBank.Ports q) (work : List (Group q h))
    (next : List (Group (C7R9Tap.base (C7R4CommonRead.w m q+4)) s))
    (fit : Fits (C7R4CommonRead.w m q+4) R.base.base)
    (eps K : ℚ) (he : 0<eps) (fs : List (List Bool)) (seed : Phys p) (raw : Fin n → Bool)
local notation "D₀" => (C7R4CommonRead.w m q+4)
local notation "pr" => C7R9Handoff.program P work m next
local notation "τ₀" => ConstantParserPrefixCost.parserTicks fs
local notation "L" => R.base.base
local notation "gs" => frontRows ts fit pr room
local notation "g" => commit u fit pr room
local notation "G₀" => (ts.length+groups pr)
local notation "full" => fullRows ts fit pr room
local notation "live" => C7DeployedLayout.run L full eps K he fs seed raw
local notation "t₀" => queryBits p n
local notation "m₀" => SeedCounter.rounds p t₀
local notation "domain" => Legal L gs g eps K he fs seed raw
local notation "weak" => Transient L gs g eps K he fs seed raw

/-- Fixed decoder bounds. The group count includes all reserved layers,
also when an identity layer is omitted from the estimate for the norm. -/
def Accounting (C : ℕ) : Prop :=
  ∃ (j e z : ℕ) (short : List (Group p (2+span p u D₀ (Entry.Neurons+6+h+6+3+RowWidth+4) s))),
    searchFactor P work m ≤ (2:ℝ)^j ∧ Covers short full ∧
    (GroupBudget.radius short:ℝ)*(3*(p:ℝ)/2) ≤ (2:ℝ)^e ∧
    radius short 5 ≤ (2:ℝ)^z ∧ FitsDepth p G₀ (slack j τ₀ (C+2) + z + e)

/-- A word-independent check of the accounting field at the actual
six parser fields. The covered list is used only for the radius. -/
theorem accounting_of_layout (costs : Costs) (a j C : ℕ)
    (short : List (Group p (2+span p u D₀ (Entry.Neurons+6+h+6+3+RowWidth+4) s)))
    (growth : searchFactor P work m ≤ (2:ℝ)^j)
    (skip : Covers short full)
    (cost : costs.budgetCoefficient.log2 ≤ a * G2CaptureResidual.bits p G₀)
    (mat : (GroupBudget.radius short:ℝ) ≤ 2^(a*G2CaptureResidual.bits p G₀))
    (large : G2CaptureResidual.padding (G2CaptureResidual.multiplier eps (2*a+5) j C) ≤ G₀) :
    Accounting (m:=m) R ts room P work next fit (config costs p G₀ eps).payloads C := by
  obtain ⟨e,z,factor,box,size⟩ :=
    G2CaptureResidual.layout_budget p G₀ eps costs a j C short cost mat large
  exact ⟨j,e,z,short,growth,skip,factor,box,size⟩

/-- Accuracy of the single stored magnitude, tied to the actual
depth and to the full shadow of this very PREP frame. -/
def StoredMagnitude (R : ReadySlots.Layout p) (v : Vec p) (G m : ℕ)
    (eps K : ℚ) (n j : ℕ) : Prop :=
  G2CaptureResidual.Magnitude p (queryBits p n) (G2CaptureResidual.alpha p G m eps K)
    (G2CaptureResidual.H R v G m eps K) (request n j) (v (ReadySlots.qprep R))

/-- The weak prefix already accounts for the latch. The legal segment
is open at RESET, whose Ready witness comes from the actual write. -/
theorem publication_magnitude (hk : BosBounds.GainBudget eps K) (silent : Passive room ts)
    {C t i r : ℕ} {hf : fs.length=6} {b c : Bool} {xs ys : List Bool}
    {orig : Phys (C7R9Network.width D₀)}
    (pub : Publication ts room P work next fit eps K he fs orig seed raw hf C t b c xs ys)
    (cost : Accounting (m:=m) R ts room P work next fit fs C)
    (le : t+2 ≤ i) (early : ∀ l<t+2, weak l)
    (late : ∀ l, t+2 ≤ l → l < i → domain 5 l)
    {v : Vec p} (prep : ReadyNetwork.Prepared R m₀ v)
    {a : ℝ} (ha : 0<a) (atReset : (live i).hidden = a • pair (ReadyReset.reset R v))
    (hr : r<n) (source : StoredMagnitude R v G₀ m₀ eps K n r) :
    Evidence R fit eps K he fs ts pr room seed raw (t+2) i m₀ r := by
  obtain ⟨j,e,z,short,growth,skip,factor,box,size⟩ := cost
  have query := G2CaptureResidual.publication_query (m:=m) R ts room P work next fit
    eps K he fs seed raw hk (five fs)
    (boot_unit (m:=m) ts room P work next fit fs silent (n+1))
    pub growth skip factor box size le early late prep ha atReset
    (request_interval hr) source
  dsimp only at query
  rw [grid_request] at query
  refine ⟨?_,late,query⟩
  intro l hl
  rcases hl.eq_or_lt with eq|lt
  · subst l
    exact ⟨a,_,ha,atReset,(ReadyNetwork.prepared_waiting R m₀ v prep).ready⟩
  unfold C7DeployedLayout.run
  rw [G2WaitCommit.full_network]
  by_cases hi : l<t+2
  · obtain ⟨d,x,pos,row,_,ready,_⟩ := early l hi
    exact ⟨d,x,pos,row,ready⟩
  obtain ⟨d,x,pos,row,_,ready,_⟩ := late l (le_of_not_gt hi) lt
  exact ⟨d,x,pos,row,ready⟩

theorem publication_evidence (hk : BosBounds.GainBudget eps K) (silent : Passive room ts)
    {C t i r : ℕ} {hf : fs.length=6} {b c : Bool} {xs ys : List Bool}
    {orig : Phys (C7R9Network.width D₀)}
    (pub : Publication ts room P work next fit eps K he fs orig seed raw hf C t b c xs ys)
    (cost : Accounting (m:=m) R ts room P work next fit fs C)
    (le : t+2 ≤ i) (early : ∀ l<t+2, weak l)
    (late : ∀ l, t+2 ≤ l → l < i → domain 5 l)
    {v : Vec p} (prep : ReadyNetwork.Prepared R m₀ v)
    {a : ℝ} (ha : 0<a) (atReset : (live i).hidden = a • pair (ReadyReset.reset R v))
    (hr : r<n) (source : RootSource R v G₀ m₀ eps K n r) :
    Evidence R fit eps K he fs ts pr room seed raw (t+2) i m₀ r := by
  exact publication_magnitude (m:=m) R ts room P work next fit eps K he fs seed raw
    hk silent pub cost le early late prep ha atReset hr (root_source R v G₀ he hk prep hr source)

end
end Coconut.F4UniformMomentRun.Caller

namespace Coconut.F4UniformMomentRun.Caller
noncomputable section
open G2CaptureResidual (Magnitude H alpha gamma)
open C7DeployedLayout (Fits)
open C7R9Tap (base)
open Successor (physical)
open DecodePrecisionSchedule (queryBits)
set_option maxHeartbeats 900000
set_option maxRecDepth 8000
variable {d a p : ℕ} (P : Plan d a) (R : ReadySlots.Layout p) (fit : Fits d R.base.base)

/-- The argument to the magnitude producer can be measured on the live
SAVE slots alone. This also fixes the correspondence between shadow
addresses and summation indices for a square-based producer. -/
theorem magnitude_at_save (call : Vec (base d)) (v : Vec p) (G m : ℕ) (eps K : ℚ)
    (n j : ℕ)
    (hold : ∀ l, ReadySlots.Shadow R l →
      v l=physical fit (Groups.eval (save P) (Groups.eval (issue P) call)) l) :
    let old := Groups.eval (issue P) call
    let saved := physical fit (Groups.eval (save P) old)
    let s := fun i : Idx P => saved (image P R fit i)
    (∀ i, s i = old (source P i)) ∧
    (StoredMagnitude R v G m eps K n j ↔
      Magnitude p (queryBits p n) (alpha p G m eps K)
        (alpha p G m eps K * (4 + ∑ i, s i ^ 2) + gamma p G m eps K)
        (request n j) (v (ReadySlots.qprep R))) := by
  intro old saved s
  have eq := pack P R fit call
  have same : ∀ i, s i = old (source P i) := eq.same
  have total : WaitNorm.saved R v=∑ i, s i^2 := by
    rw [energy P R fit (unchanged P R fit eq hold)]
    exact Finset.sum_congr rfl (fun i _ => congrArg (· ^ 2) (same i).symm)
  exact ⟨same,by rw [StoredMagnitude,H,total]⟩

end
end Coconut.F4UniformMomentRun.Caller

namespace Coconut.F4UniformMomentRun.Caller
noncomputable section
open C7DeployedLayout (Fits run)
open G2WaitCommit
open G2DeployedParameters (config groups gain Costs gain_bos)
open G2ExitCarrierBound (Legal)
open C7R9Tap (base)
open C7R9ReadyLayout (fixedSlot)
open C7R6StackTable (Program)
open C7R7BinaryPublish (nativeBody radius rawWidth)
open C7R6Recirculate (ports)
open C7R7Loader (publicationCoefficient)
open C7R6ThresholdProgram (program)
open C7R7ThresholdNative (entry inputPort outputPort)
open DecodePrecisionSchedule (queryBits)
open ScaleBounds (Bounded)
open Groups (Group)
open Successor (physical)
set_option maxRecDepth 11000
set_option maxHeartbeats 2600000
set_option quotPrecheck false

variable {q k : ℕ} (prog : Program q 2 k) (st : Fin q) (pin pout : Fin k)
local notation "body" => nativeBody prog st pin pout
local notation "ops" => C7R8Retire.rows body radius
local notation "bus" => ports body

/-- Freeze route, gain, capacity, horizons and the coefficient depth
before quantifying over the prompt. The publication and all pre-latch
rows are obtained from this very network. For each later call the
remaining execution obligations stop at RESET. The position bound uses
the ensuing CAPTURE, not the index of the saved request. -/
def WordCallsFor (test : ∀ {p : ℕ}, ReadySlots.Layout p → Vec p → ℕ → ℕ → ℚ → ℚ → ℕ → ℕ → Prop) :
    Prop :=
  ∀ (m a f : ℕ) (P : Plan (rawWidth q k m+4) a) (i : Fin 8)
    (other : List (Group (base (rawWidth q k m+4)) f))
    {p : ℕ} (R : ReadySlots.Layout p) (fit : Fits (rawWidth q k m+4) R.base.base)
    {u N : ℕ} (ts : List (Group p u)) (res : Room (rawWidth q k m+4) N R.base.base)
    (eps : ℚ) (he : 0<eps) (costs : Costs), Passive res ts →
    let d := rawWidth q k m+4
    let next := route P i other
    let M := C7R9Handoff.program bus ops m next
    let G := ts.length+groups M
    let params := config costs p G eps
    let fs := params.payloads
    let K : ℚ := gain eps
    let gs := frontRows ts fit M res
    let last := G2WaitCommit.commit u fit M res
    let rows := fullRows ts fit M res
    Fixed ts res fit M eps he costs ∧
    ∀ (n : ℕ) (word : Fin n → Bool),
      ∃ t b c xs ys,
        Publication (m:=m) ts res bus ops next fit eps K he fs 0 0 word rfl
          publicationCoefficient t b c xs ys ∧
        Before ts res fit M eps K he fs 0 word (t+2) ∧
        Continuation (m:=m) ts res bus ops next fit eps K he fs 0 word rfl t b c xs ys ∧
        PostC7BudgetSetup.Charge params n t ∧
        (n≤1 → t=ConstantParserPrefixCost.parserTicks fs) ∧
        (Accounting (m:=m) R ts res bus ops next fit fs publicationCoefficient →
          ∀ (j ℓ : ℕ), j<n → t+2 ≤ ℓ →
          let wait := SeedCounter.rounds p (queryBits p n)
          n+2+(ℓ+(wait+1)) ≤ Bus.horizon params.sigma n →
          (∀ l, t+2 ≤ l → l < ℓ → Legal R.base.base gs last eps K he fs 0 word 5 l) →
          ∀ (v : Vec p) (b₀ : ℝ), ReadyNetwork.Prepared R wait v →
          test R v G wait eps K n j → 0<b₀ →
          (run R.base.base rows eps K he fs 0 word ℓ).hidden = b₀ • pair (ReadyReset.reset R v) →
          ∀ (call : Vec (base d)) (ds : List (Fin 4)), call (fixedSlot d 0)=1 →
          Bounded 1 call → call (source P ⟨1,by omega⟩)=Stack.encode ds →
          (∀ l, ReadySlots.Shadow R l →
            v l=physical fit (Groups.eval (save P) (Groups.eval (issue P) call)) l) →
          Delivered P R fit eps K he fs ts M res 0 word (t+2) ℓ wait j params.sigma v call i ds)

def WordCallsMagnitude : Prop := WordCallsFor prog st pin pout @StoredMagnitude
def WordCalls : Prop := WordCallsFor prog st pin pout @RootSource

theorem word_calls_magnitude_of (src : WithPrefix prog st pin pout)
    (prior : RecoveryPrefix prog st pin pout) : WordCallsMagnitude prog st pin pout := by
  intro m a f P i other p R fit u N ts res eps he costs silent d next M G params fs K gs last rows
  obtain ⟨fixed,publishWord⟩ := src m _ next R.base.base fit ts res eps he costs silent
  refine ⟨fixed,?_⟩
  intro n word
  obtain ⟨t,b,c,xs,ys,pub,before,cont,charge,short,_⟩ := publishWord 0 0 n word
  refine ⟨t,b,c,xs,ys,pub,before,cont,charge,short,?_⟩
  intro cost j ℓ hj le wait time late v b₀ prep root pos reset call ds unit box tail saved
  have hk : BosBounds.GainBudget eps K := gain_bos eps he
  have early := (prior m _ next fit ts res silent eps K he hk.1 fs rfl
    0 0 n word t b c xs ys pub).2
  have ev := publication_magnitude (m:=m) R ts res bus ops next fit eps K he fs 0 word
    hk silent pub cost le early late prep pos reset hj root
  exact certified_return P R fit eps K he fs ts M res 0 word hk hj time v prep pos reset ev
    call unit box i ds tail silent (C7R9Handoff.high bus ops m next) other (fun _ => rfl) saved

/-- The same real execution is available to any physical producer
that proves the stored magnitude estimate. -/
theorem word_calls_magnitude : WordCallsMagnitude program entry inputPort outputPort :=
  word_calls_magnitude_of program entry inputPort outputPort from_empty_kv_with through_release

/-- The integer lower-radicand route remains a sufficient source for
the very same conclusion, via root_source. -/
theorem word_calls_of (src : WithPrefix prog st pin pout)
    (prior : RecoveryPrefix prog st pin pout) : WordCalls prog st pin pout := by
  intro m a f P i other p R fit u N ts res eps he costs silent d next M G params fs K gs last rows
  obtain ⟨fixed,publishWord⟩ := word_calls_magnitude_of prog st pin pout src prior
    m a f P i other R fit ts res eps he costs silent
  refine ⟨fixed,?_⟩
  intro n word
  obtain ⟨t,b,c,xs,ys,pub,before,cont,charge,short,later⟩ := publishWord n word
  refine ⟨t,b,c,xs,ys,pub,before,cont,charge,short,?_⟩
  intro cost j ℓ hj le wait time late v b₀ prep root
  exact later cost j ℓ hj le time late v b₀ prep
    (root_source R v G he (gain_bos eps he) prep hj root)

theorem word_calls : WordCalls program entry inputPort outputPort :=
  word_calls_of program entry inputPort outputPort from_empty_kv_with through_release

end
end Coconut.F4UniformMomentRun.Caller

namespace Coconut.F4UniformMomentRun.Caller
noncomputable section
open C7R9Tap (base)
open C7R9ReadyLayout (control fixedSlot)
open G5DeployedSetup (fullTable)
open Successor (tag ready lane table)
open ScaleBounds (Bounded)
open Groups (Group)
open Router (Seen combine)
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
set_option quotPrecheck false

section Single
variable {p r s : ℕ} {x z : Vec p}

/-- When a single final group wins a padded branch, every strict
prefix still carries the original input, including all other flags.
The group itself may change any of them. -/
structure LastOnly (xs : List (Group p r)) (x z : Vec p) : Prop where
  prior : ∀ l<xs.length, Groups.run (xs.take l) x=x
  out : Groups.run xs x=z

theorem LastOnly.single (leaf : Group p r) (x : Vec p) :
    LastOnly [leaf] x (Groups.eval leaf x) := by
  refine ⟨?_,rfl⟩
  intro l lt
  rw [List.length_singleton] at lt
  rw [show l=0 by omega]
  rfl

theorem LastOnly.seen {xs : List (Group p r)} (one : LastOnly xs x z)
    {c f : Fin p} {bit : ℝ} (unit : x c=1) (flag : x f=bit) :
    Seen c f bit xs x := by
  intro j hj
  dsimp only
  rw [one.prior j hj]
  exact ⟨unit,flag⟩

theorem LastOnly.combine_right (c f : Fin p) (old : List (Group p r))
    {xs : List (Group p s)} (hc : x c=1) (hf : x f=1) (box : Bounded 1 x)
    (leaf : LastOnly xs x z) : LastOnly (combine c f old xs) x z := by
  have sel := leaf.seen hc hf
  refine ⟨?_,(Router.after c f old xs x hc hf box sel).trans leaf.out⟩
  intro i hi
  funext j
  exact (Router.held_next_bit c j f old xs x hc rfl hf box sel (leaf.seen hc rfl) i hi).2

/-- The actual G.5 padded fork uses the same gate and radius. -/
theorem LastOnly.switch_right (c f : Fin p) (old : List (Group p r))
    {xs : List (Group p s)} (hc : x c=1) (hf : x f=1) (box : Bounded 1 x)
    (leaf : LastOnly xs x z) :
    LastOnly (G5DeployedSetup.Switch.fork c f old xs) x z :=
  LastOnly.combine_right c f old hc hf box leaf

end Single

variable {d a g r s : ℕ} (P : Plan d a) (i : Fin 8)
    (stop : Fin a) (core : List (Group a g)) (en : Fin (base d))
    (old : List (Group (base d) r)) (leaf : Group (base d) s)
local notation "hu" => fixedSlot d 0
local notation "six" => fixedSlot d 6
local notation "pc" => control d
local notation "room" => space P
local notation "cap" => Successor.capacity room

/-- The completion test is inside the shared-length successor. The
previous caller still gets control on en=0. -/
def completion := combine hu en old [leaf]

def exitArm :=
  fullTable cap stop core (table room (completion en old leaf))

def exitNext := route P i (exitArm P stop core en old leaf)

variable {x : Vec (base d)}

theorem exit_arm (unit0 : x hu=1) (unit6 : x six=1) (box : Bounded 1 x)
    (tag1 : x (tag room)=1) (sent : x (ready room)=1) (shared : x (lane room 3)=1)
    (on : x en=1) :
    LastOnly (exitArm P stop core en old leaf) x (Groups.eval leaf x) := by
  have finish : LastOnly (completion en old leaf) x (Groups.eval leaf x) :=
    LastOnly.combine_right hu en old unit0 on box (LastOnly.single leaf x)
  have inner : LastOnly (table room (completion en old leaf)) x (Groups.eval leaf x) :=
    LastOnly.combine_right (lane room 0) (lane room 3) _ unit6 shared box finish
  unfold exitArm fullTable G5DeployedSetup.schedule G5DeployedSetup.routing
  refine LastOnly.switch_right _ _ _ unit6 tag1 box ?_
  exact LastOnly.switch_right _ _ _ unit6 sent box inner

/-- Pointwise transfer on every current decoder input. In particular
the private exit flag does not occur among the selection premises. -/
theorem exit_next (unit0 : x hu=1) (unit6 : x six=1) (box : Bounded 1 x)
    (pc2 : x (pc 2)=0) (pc3 : x (pc 3)=0) (pc4 : x (pc 4)=0)
    (tag1 : x (tag room)=1) (sent : x (ready room)=1) (shared : x (lane room 3)=1)
    (on : x en=1) :
    Groups.run (exitNext P i stop core en old leaf) x = Groups.eval leaf x := by
  have arm := exit_arm P stop core en old leaf unit0 unit6 box tag1 sent shared on
  exact (route_other P i _ unit0 box pc2 pc3 pc4 (arm.seen unit0 pc2)
    (arm.seen unit0 pc3) (arm.seen unit0 pc4)).trans arm.out

end
end Coconut.F4UniformMomentRun.Caller

namespace Coconut.F4UniformMomentRun.Caller
noncomputable section
open C7R9Tap (base)
open C7R9ReadyLayout (control fixedSlot)
open G5DeployedSetup (fullTable RunOK)
open Successor (tag ready lane table Enabled)
open ScaleBounds (Bounded)
open Groups (Group)
open F3CoefficientRun.SharedLength (gate pass ticks State keep)
open F4ReciprocalBitStream (frame valueLE)
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000
set_option quotPrecheck false

theorem LastOnly.combine_left {p r s : ℕ} {x z : Vec p} (c f : Fin p)
    {xs : List (Group p r)} (later : List (Group p s))
    (hc : x c=1) (hf : x f=0) (box : Bounded 1 x)
    (leaf : LastOnly xs x z) : LastOnly (Router.combine c f xs later) x z := by
  have sel := leaf.seen hc hf
  refine ⟨?_,(Router.before c f xs later x hc hf box sel).trans leaf.out⟩
  intro i hi
  funext j
  exact (Router.held_bit c j f xs later x hc rfl hf box sel (leaf.seen hc rfl) i hi).2

variable {d a g r : ℕ} (P : Plan d a) (i : Fin 8)
    (stop : Fin a) (core : List (Group a g)) (later : List (Group (base d) r))
local notation "hu" => fixedSlot d 0
local notation "pc" => control d
local notation "room" => space P
local notation "cap" => Successor.capacity room
local notation "l" => lane room
local notation "arm" => fullTable cap stop core (table room later)
local notation "code₁" => route P i arm
variable {x : Vec (base d)}

/-- While shared length is not yet present, the new route performs the
single copy gate. This applies for every later program, in particular
the one containing the final decoder. -/
theorem copy_next (unit0 : x hu=1) (en : Enabled room x) (box : Bounded 1 x)
    (pc2 : x (pc 2)=0) (pc3 : x (pc 3)=0) (pc4 : x (pc 4)=0) (off : x (l 3)=0) :
    Groups.run (code₁) x=pass l x := by
  have inner : LastOnly (table room later) x (pass l x) :=
    LastOnly.combine_left (l 0) (l 3) later en.one off box (LastOnly.single (F3CoefficientRun.SharedLength.gate l) x)
  have one : LastOnly (arm) x (pass l x) := by
    unfold fullTable G5DeployedSetup.schedule G5DeployedSetup.routing
    refine LastOnly.switch_right _ _ _ en.one en.active box ?_
    exact LastOnly.switch_right _ _ _ en.one en.setup box inner
  exact (route_other P i _ unit0 box pc2 pc3 pc4 (one.seen unit0 pc2)
    (one.seen unit0 pc3) (one.seen unit0 pc4)).trans one.out

/-- The full routed table is used at every time, including every
strict prefix of the copy. Only the controls on the handoff row are
required. The suffix is outside the range charged to setup. -/
theorem copy_window (v : Vec (base d)) (j : ℕ)
    (ok : RunOK d (C7FixedTrialToRecords.Coupled.logical (code₁) v) j)
    (en : Enabled room (C7FixedTrialToRecords.Coupled.logical (code₁) v j))
    (pc8 : ∀ h : Fin 9, C7FixedTrialToRecords.Coupled.logical (code₁) v j (pc h) =
      if h=8 then 1 else 0)
    {z : List Bool} {n : ℕ} (hz : valueLE z.reverse=n)
    (entry : F3CoefficientRun.SharedLength.Entry l
      (C7FixedTrialToRecords.Coupled.logical (code₁) v j) z) :
    let X := C7FixedTrialToRecords.Coupled.logical (code₁) v
    let k := ticks z
    RunOK d X (j+k) ∧ (∀ t ≤ k, X (j+t)=(pass l)^[t] (X j)) ∧
      (∀ t<k, X (j+t) (l 3)=0) ∧ State l (X (j+k)) z (frame n.bits.reverse) 1 ∧
      (∀ h : Fin (base d), h.val < Successor.C a ∨ Successor.C a+1 < h.val →
        X (j+k) h=X j h) ∧ k ≤ z.length+2 ∧ k ≤ F3CoefficientRun.Inlet.pre z := by
  intro X k
  have init := ok.1 j le_rfl
  obtain ⟨valid,box,out,_,size,charge⟩ :=
    F3CoefficientRun.SharedLength.run entry init.1.box hz
  have bound (t) (ht : t ≤ k) : Bounded 1 ((pass l)^[t] (X j)) := by
    rcases ht.eq_or_lt with e|e
    · subst t; exact box
    exact (valid t e).1
  have same (t) (h : Fin (base d)) (hh : h.val < Successor.C a ∨ Successor.C a+1 < h.val) :
      (pass l)^[t] (X j) h=X j h := by
    have ix := (Successor.positions room).2.2
    exact keep l _ t h (by intro e;rw [e] at hh;omega) (by intro e;rw [e] at hh;omega)
  have ctrl (t) (h : Fin 9) (neg : h≠8) : (pass l)^[t] (X j) (pc h)=0 := by
    refine (same t _ (Or.inl ?_)).trans ((pc8 h).trans (if_neg neg))
    change 25+h.val < Successor.C a
    unfold Successor.C Successor.B
    omega
  have path (t) (ht : t ≤ k) : RunOK d X (j+t) ∧ X (j+t)=(pass l)^[t] (X j) := by
    induction t with
    | zero => exact ⟨ok,rfl⟩
    | succ t ih =>
      have lt : t<k := ht
      obtain ⟨pre,agree⟩ := ih lt.le
      obtain ⟨sel,live,_⟩ := Successor.preserve room en init.1 init.2.1 t (bound _ lt.le)
      have act : X (j+(t+1)) = pass l (X (j+t)) := by
        change Groups.run (code₁) (X (j+t))=_
        rw [agree]
        exact copy_next P i stop core later (live.ready.2.symm.trans sel.one) sel live.box
          (ctrl t 2 (by decide)) (ctrl t 3 (by decide)) (ctrl t 4 (by decide)) (valid t lt).2
      have hd : X (j+(t+1))=(pass l)^[t+1] (X j) := by
        rw [act,agree,Function.iterate_succ_apply']
      exact ⟨G5DeployedSetup.extend_ok pre (F3CoefficientRun.SharedLength.groups l)
        act (Successor.outside room)
        (show Bounded 1 (X (j+(t+1))) by rw [hd];exact bound _ ht),hd⟩
  obtain ⟨whole,last⟩ := path k le_rfl
  refine ⟨whole,fun t ht => (path t ht).2,?_,?_,?_,size,charge⟩
  · intro t ht
    rw [(path t ht.le).2]
    exact (valid t ht).2
  · rw [last]
    exact out
  · intro h hh
    rw [last]
    exact same k h hh

end
end Coconut.F4UniformMomentRun.Caller

namespace Coconut.F4UniformMomentRun.Caller
noncomputable section
open C7R9Tap (base)
open Successor (B C)
open F4ReciprocalBitStream (frame)
open ConstantParserPrefixCost (binary)
open DecodePrecisionSchedule (queryBits)
open G5DeployedSetup (localAt)
open G3SetupTape (resultPort output)
set_option maxRecDepth 9000
set_option maxHeartbeats 900000
set_option quotPrecheck false

variable {d a : ℕ} (P : Plan d a)
def degreeSlot : Idx P := ⟨12,by omega⟩
def precisionSlot : Idx P := ⟨14,by omega⟩
def roundSlot : Idx P := ⟨21,by omega⟩

theorem request_positions :
    (source P (degreeSlot P)).val=B+10 ∧ (source P (precisionSlot P)).val=B+12 ∧
    (source P (roundSlot P)).val=C a+10 ∧
    (backup P (degreeSlot P)).val=81 ∧ (backup P (precisionSlot P)).val=83 ∧
    (backup P (roundSlot P)).val=90 := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- All non-return live words at the two real source positions of
the SAVE matrix. Neither output reads an earlier shadow. -/
theorem save_agrees (x : Vec (base d)) (l : Idx P) (ne : l.val≠1) :
    let y := Groups.eval (save P) (Groups.eval (issue P) x)
    y (source P l)=x (source P l) ∧ y (backup P l)=x (source P l) := by
  intro y
  have same := issue_source P x l ne
  exact ⟨(original P _ l).trans same,(saved P _ l).trans same⟩

structure RequestInputs (p n j : ℕ) (addr : Idx P ↪ Fin (base d)) (x : Vec (base d)) : Prop where
  degree : x (addr (degreeSlot P)) = Stack.encode (frame (binary (3 + Nat.clog 2 n)))
  precision : x (addr (precisionSlot P)) = Stack.encode (frame (binary (queryBits p n)))
  counter : x (addr (roundSlot P)) = Bus.tally j

theorem request_inputs {p n j : ℕ} {x : Vec (base d)}
    (inp : RequestInputs P p n j (source P) x) :
    let y := Groups.eval (save P) (Groups.eval (issue P) x)
    RequestInputs P p n j (source P) y ∧ RequestInputs P p n j (backup P) y := by
  intro y
  have a₁ := save_agrees P x (degreeSlot P) (by change (12:ℕ)≠1;decide)
  have a₂ := save_agrees P x (precisionSlot P) (by change (14:ℕ)≠1;decide)
  have a₃ := save_agrees P x (roundSlot P) (by change (21:ℕ)≠1;decide)
  exact ⟨⟨a₁.1.trans inp.degree,a₂.1.trans inp.precision,a₃.1.trans inp.counter⟩,
    ⟨a₁.2.trans inp.degree,a₂.2.trans inp.precision,a₃.2.trans inp.counter⟩⟩

variable (Q : Plan d G3SetupTape.a)
local notation "cap" => Successor.capacity (space Q)

/-- G.3 publishes positive binary frames. The initial unary round is
the untouched cell above the local bank, not the signed record at 60. -/
theorem setup_inputs {p n σ : ℕ} {x : Vec (base d)}
    (ready : ∀ i, x (localAt cap (resultPort i)) =
      Stack.encode (frame (binary (output p n σ i))))
    (fresh : ∀ l : Fin (base d), C G3SetupTape.a+2 ≤ l.val → x l=0) :
    RequestInputs Q p n 0 (source Q) x := by
  refine ⟨?_,?_,?_⟩
  · have eq : source Q (degreeSlot Q)=localAt cap (resultPort 0) := Fin.ext rfl
    rw [eq]
    exact ready 0
  · have eq : source Q (precisionSlot Q)=localAt cap (resultPort 2) := Fin.ext rfl
    rw [eq]
    exact ready 2
  · rw [fresh _ (by rw [(request_positions Q).2.2.1];omega)]
    simp [Bus.tally,Stack.encode]

end
end Coconut.F4UniformMomentRun.Caller

namespace Coconut.F4UniformMomentRun.Caller
noncomputable section
open C7FixedTrialToRecords
open C7R9Tap (base)
open C7R9ReadyLayout (control packet)
open C7DeployedLayout (Fits)
open C7R9Network (stored)
open G2DeployedParameters (Execution)
open G2WaitCommit (Passive)
open G5DeployedSetup (fullTable RunOK localAt digit)
open Successor (tag ready lane table Enabled B C physical)
open G3SetupTape (stopPort resultPort output)
open Groups (Group)
open F3CoefficientRun.SharedLength (ticks State)
open F4ReciprocalBitStream (frame valueLE)
open ConstantParserPrefixCost (binary)
set_option maxRecDepth 12000
set_option maxHeartbeats 950000
set_option quotPrecheck false

variable {p q h n r : ℕ} {L : NoPELayout.Layout p}
    {D : C7R6SearchBank.Ports q} {work : List (Group q h)} {m : ℕ}
local notation "d₀" => (C7R4CommonRead.w m q+4)
variable (P : Plan (C7R4CommonRead.w m q+4) G3SetupTape.a) (i : Fin 8)
    (later : List (Group (base (C7R4CommonRead.w m q+4)) r))
    {fit : Fits (C7R4CommonRead.w m q+4) L}
    {eps K : ℚ} {hp : 0 < eps} (params : G5SharpLoadTime.Program)
    {old : Phys (C7R9Network.width (C7R4CommonRead.w m q+4))} {start : Phys p} {raw : Fin n → Bool}
    {J t : ℕ} {b c : Bool} {v z : List Bool}
    {U u : ℕ} (ts : List (Group p U))
    (res : G2WaitCommit.Room (C7R4CommonRead.w m q+4) u L)
local notation "room" => space P
local notation "cap" => Successor.capacity room
local notation "l" => lane room
local notation "arm" => fullTable cap stopPort G3SetupTape.rows (table room later)
local notation "code₁" => route P i arm
local notation "fs" => params.payloads
local notation "net" => C7R9Handoff.program D work m (code₁)
local notation "X" => Coupled.logical (code₁) (packet d₀ (C7R9Tap.data n fs rfl b v (c::z)))
local notation "go" => C7DeployedLayout.run L (G2WaitCommit.fullRows ts fit net res) eps K hp fs start raw
local notation "ex" => Execution D work m (code₁) fit eps K hp fs old start raw rfl J t b c v z
local notation "actual" => G5DeployedSetup.OnWait.Segment (D:=D) (work:=work) (m:=m)
  (code:=code₁) (fit:=fit) (eps:=eps) (K:=K) (hp:=hp) params (start:=start)
  (raw:=raw) (t:=t) (b:=b) (c:=c) (v:=v) (z:=z) ts res
local notation "record" => (fun j => Stack.encode (frame (binary (output params.fields.width n params.sigma j))))

/-- Continue the very same reference packet. The conclusion keeps all
coordinates and the full physical state, with Legal through the last
copy pass and Before up to the consumer. -/
theorem first_copy (silent : Passive res ts) (hK : 0<K) (e : ex)
    {j : ℕ} (ok : RunOK d₀ X j) (hz : valueLE (c::z).reverse=n)
    (active : X j (tag room)=1) (sent : X j (ready room)=1)
    (ctrl : ∀ h : Fin 9, X j (control d₀ h)=if h=8 then 1 else 0)
    (cur : X j (digit d₀ 22)=Stack.encode (C7FixedTrialToRecords.Writer.bits (c::z) ++ [3]))
    (clear : ∀ h : Fin (base d₀), C G3SetupTape.a ≤ h.val → X j h=0)
    (out : ∀ y, X j (localAt cap (resultPort y))=record y) :
    let τ := ticks (c::z)
    let a := j+τ
    let w := X a
    actual a ∧ (∃ s : ℝ, 0<s ∧ (go (t+2+a)).hidden=s • pair (physical fit w)) ∧
    State l w (c::z) (frame n.bits.reverse) 1 ∧ Enabled room w ∧
    RequestInputs P params.fields.width n 0 (source P) w ∧
    (∀ y, w (localAt cap (resultPort y))=record y) ∧
    (∀ h : Fin (base d₀), C G3SetupTape.a+2 ≤ h.val → w h=0) ∧
    (∀ h : Fin (base d₀), h.val<C G3SetupTape.a → w h=X j h) ∧
    (∀ u<τ, X (j+u) (l 3)=0) ∧ τ ≤ (c::z).length+2 ∧ τ ≤ F3CoefficientRun.Inlet.pre (c::z) := by
  intro τ a w
  have rs := (ok.1 _ le_rfl).2.2
  have en : Enabled room (X j) := ⟨rs _ (Or.inl rfl),active,sent,rs _ (Or.inr rfl)⟩
  have incoming : F3CoefficientRun.SharedLength.Entry l (X j) (c::z) :=
    ⟨en.one,cur,clear _ (show C G3SetupTape.a ≤ C G3SetupTape.a from le_rfl),
      clear _ (show C G3SetupTape.a ≤ C G3SetupTape.a+1 by omega)⟩
  obtain ⟨path,_,early,state,keep,len,cost⟩ := copy_window P i stopPort G3SetupTape.rows later
    (packet d₀ (C7R9Tap.data n fs rfl b v (c::z))) j ok en ctrl hz incoming
  have live := fun t ht => (path.1 t ht).1
  have safe := (path.1 _ le_rfl).2.2
  have prep := G2WaitCommit.caller_path hK e a live path.2
  have views := e.follow_idle hK a (fun t ht => live t ht.le)
    (fun t ht => (path.1 t ht.le).2.1)
  have current := (G2WaitCommit.mirror_on ts res fit net eps K hp fs start raw silent
    hK prep (t+2+a) (Nat.le_succ _)).frame views
  have same (h : Fin (base d₀)) (lo : h.val<C G3SetupTape.a) : w h=X j h :=
    keep h (Or.inl lo)
  have flags : Enabled room w := by
    refine ⟨safe _ (Or.inl rfl),(same _ ?_).trans active,(same _ ?_).trans sent,safe _ (Or.inr rfl)⟩
    · change 206+PostC7BudgetSetup.BudgetTape.W+1 < C G3SetupTape.a
      unfold C B
      omega
    · change B+1 < C G3SetupTape.a
      unfold C
      omega
  have fresh (h : Fin (base d₀)) (hi : C G3SetupTape.a+2 ≤ h.val) : w h=0 :=
    (keep h (Or.inr (by omega))).trans (clear _ (by omega))
  have words (y) : w (localAt cap (resultPort y))=record y :=
    (same _ (by change B+2+(resultPort y).val < B+2+G3SetupTape.a;omega)).trans (out y)
  exact ⟨G5DeployedSetup.OnWait.segment params ts res silent hK e path,current.2,state,flags,
    setup_inputs P words fresh,words,fresh,same,early,len,cost⟩

end
end Coconut.F4UniformMomentRun.Caller

namespace Coconut.F4UniformMomentRun.Caller
noncomputable section
open C7R9Tap (base)
open C7R9ReadyLayout (control fixedSlot)
open G5DeployedSetup (fullTable)
open Successor (tag ready lane table)
open ScaleBounds (Bounded)
open Groups (Group)
open Router (Seen combine)
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000
set_option quotPrecheck false

/-- A selected list need only leave the outer controls untouched on
its strict prefixes. It is free to compute features elsewhere. -/
structure Protected {p r : ℕ} (ctrl : Fin p → Prop) (xs : List (Group p r)) (x z : Vec p) : Prop where
  prior : ∀ j, ctrl j → ∀ k<xs.length, Groups.run (xs.take k) x j=x j
  out : Groups.run xs x=z

namespace Protected
variable {p r s : ℕ} {ctrl : Fin p → Prop} {xs : List (Group p r)} {x z : Vec p}

theorem single (leaf : Group p r) (x : Vec p) : Protected ctrl [leaf] x (Groups.eval leaf x) := by
  have last := LastOnly.single leaf x
  exact ⟨fun j _ k hk => congrFun (last.prior k hk) j,last.out⟩

theorem seen (path : Protected ctrl xs x z)
    {c f : Fin p} (u : ctrl c) (s : ctrl f) (hc : x c=1)
    {b : ℝ} (hf : x f=b) : Seen c f b xs x :=
  fun k hk => ⟨(path.prior c u k hk).trans hc,(path.prior f s k hk).trans hf⟩

theorem left (path : Protected ctrl xs x z) (later : List (Group p s))
    {c f : Fin p} (u : ctrl c) (s₀ : ctrl f) (hc : x c=1) (hf : x f=0)
    (box : Bounded 1 x) : Protected ctrl (combine c f xs later) x z := by
  have flag := path.seen u s₀ hc hf
  refine ⟨?_,(Router.before c f xs later x hc hf box flag).trans path.out⟩
  intro j hj i hi
  exact (Router.held_bit c j f xs later x hc rfl hf box flag (path.seen u hj hc rfl) i hi).2

theorem right (path : Protected ctrl xs x z) (earlier : List (Group p s))
    {c f : Fin p} (u : ctrl c) (s₀ : ctrl f) (hc : x c=1) (hf : x f=1)
    (box : Bounded 1 x) : Protected ctrl (combine c f earlier xs) x z := by
  have flag := path.seen u s₀ hc hf
  refine ⟨?_,(Router.after c f earlier xs x hc hf box flag).trans path.out⟩
  intro j hj i hi
  exact (Router.held_next_bit c j f earlier xs x hc rfl hf box flag (path.seen u hj hc rfl) i hi).2

theorem outer (path : Protected ctrl xs x z) (earlier : List (Group p s))
    {c f : Fin p} (u : ctrl c) (s₀ : ctrl f) (hc : x c=1) (hf : x f=1)
    (box : Bounded 1 x) : Protected ctrl (G5DeployedSetup.Switch.fork c f earlier xs) x z :=
  path.right earlier u s₀ hc hf box

end Protected

variable {d a g r s : ℕ} (P : Plan d a) (i : Fin 8)
    (stop : Fin a) (core : List (Group a g)) (en : Fin (base d))
    (old : List (Group (base d) r)) (leaf : Group (base d) s)
local notation "hu" => fixedSlot d 0
local notation "six" => fixedSlot d 6
local notation "pc" => control d
local notation "room" => space P
local notation "shared" => lane room 3

def ports (j : Fin (base d)) : Prop :=
  j=hu ∨ j=six ∨ j=pc 2 ∨ j=pc 3 ∨ j=pc 4 ∨ j=tag room ∨ j=ready room ∨ j=shared ∨ j=en

structure OrdinaryIn (x : Vec (base d)) : Prop where
  one : x hu=1
  six_on : x six=1
  box : Bounded 1 x
  c : x (pc 2)=0
  r₀ : x (pc 3)=0
  j : x (pc 4)=0
  outer : x (tag room)=1
  sent : x (ready room)=1
  copied : x shared=1
  before_end : x en=0

/-- Complement of exit_next. Covers actual multi-group computations
before the last sum, including a possibly destructive final group. -/
theorem ordinary_next {x z : Vec (base d)} (input : OrdinaryIn P en x)
    {ctrl : Fin (base d) → Prop} (inc : ∀ j, ports P en j → ctrl j)
    (path : Protected ctrl old x z) :
    Groups.run (exitNext P i stop core en old leaf) x=z := by
  have unit : ctrl hu := inc _ (Or.inl rfl)
  have six₁ : ctrl six := inc _ (by simp [ports])
  have fin : ctrl en := inc _ (by simp [ports])
  have copy : ctrl shared := inc _ (by simp [ports])
  have b : ctrl (ready room) := inc _ (by simp [ports])
  have a₁ : ctrl (tag room) := inc _ (by simp [ports])
  have inn : Protected ctrl (completion en old leaf) x z :=
    path.left [leaf] unit fin input.one input.before_end input.box
  have mid : Protected ctrl (table room (completion en old leaf)) x z :=
    inn.right _ six₁ copy input.six_on input.copied input.box
  have arm : Protected ctrl (exitArm P stop core en old leaf) x z := by
    unfold exitArm fullTable G5DeployedSetup.schedule G5DeployedSetup.routing
    refine Protected.outer ?_ _ six₁ a₁ input.six_on input.outer input.box
    exact mid.outer _ six₁ b input.six_on input.sent input.box
  exact (route_other P i _ input.one input.box input.c input.r₀ input.j
    (arm.seen unit (inc _ (by simp [ports])) input.one input.c)
    (arm.seen unit (inc _ (by simp [ports])) input.one input.r₀)
    (arm.seen unit (inc _ (by simp [ports])) input.one input.j)).trans arm.out

end
end Coconut.F4UniformMomentRun.Caller

namespace Coconut.F4UniformMomentRun.Caller
noncomputable section
open C7R9Tap (base)
open C7R9ReadyLayout (control fixedSlot)
open C7SameNetworkBoot (readerWidth)
open Successor (tag ready lane B C)
open PostC7BudgetSetup.BudgetTape (W)
open Groups (Group)
open Router (combine)
set_option maxRecDepth 14000
set_option maxHeartbeats 2400000
set_option quotPrecheck false

variable {d a : ℕ} (P : Plan d a)

/-- E is the start of the request converter. The decoder has its own
32 cells at U. Neither range is included in the 512 pulse cells. -/
structure PulseSpace where
  E : ℕ
  w : ℕ
  U : ℕ
  low : P.Z + P.extra ≤ E
  converter : 4 ≤ w
  high : E+w+1+512 ≤ U
  fit : U+32 ≤ readerWidth d

/-- The width of the shared request converter is 28. The separate
enable is the next coordinate. -/
def pulseSpace (E U : ℕ) (lo : P.Z+P.extra ≤ E) (hi : E+29+512 ≤ U)
    (endAt : U+32 ≤ readerWidth d) : PulseSpace P :=
  ⟨E,28,U,lo,by decide,hi,endAt⟩

variable {P} (Q : PulseSpace P)
def PulseSpace.start := Q.E+Q.w+1

def PulseSpace.active : Fin (base d) :=
  ⟨Q.E+Q.w,by have := Q.high;have := Q.fit;unfold base;omega⟩

def PulseSpace.cell : Fin 512 ↪ Fin (base d) where
  toFun j := ⟨Q.start+j.val,by
    have := Q.high
    have := Q.fit
    unfold PulseSpace.start base
    omega⟩
  inj' _ _ h := Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

local notation "hu" => fixedSlot d 0
local notation "halt" => Q.cell 106
local notation "finish" => phase P 7

def PulseSpace.lock (j : Fin (base d)) : Prop :=
  ports P finish j ∨ j=Q.active ∨ j=halt

theorem PulseSpace.before_features (j : Fin (base d)) (hj : Q.lock j) :
    j.val<Q.start+313 := by
  have l := Q.low
  have sep := P.separate
  have low : 206≤B := by unfold B;omega
  have hc : B+2≤C a := by unfold C;omega
  unfold PulseSpace.lock ports at hj
  unfold PulseSpace.start
  rcases hj with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|rfl|rfl
  · change 0<_;omega
  · change 6<_;omega
  · change 27<_;omega
  · change 28<_;omega
  · change 29<_;omega
  · change 206+W+1<_;unfold B at *;omega
  · change B+1<_;omega
  · change C a+1<_;omega
  · change C a+2+7<_;omega
  · change Q.E+Q.w<_;omega
  · change Q.E+Q.w+1+106<_;omega

variable {r f g s h : ℕ} (i : Fin 8) (stop : Fin a) (core : List (Group a g))
    (old : List (Group (base d) r)) (probe update : Group (base d) f)
    (finalGate : Group (base d) h) (leaf : Group (base d) s)

def PulseSpace.loop := combine hu halt [probe,update] [finalGate]
def PulseSpace.arms := combine hu Q.active old (Q.loop probe update finalGate)
def PulseSpace.next := exitNext P i stop core finish (Q.arms old probe update finalGate) leaf

theorem PulseSpace.fire_held {x : Vec (base d)} (input : OrdinaryIn P finish x)
    (active : x Q.active=1) (run : x halt=0)
    (feature : ∀ j : Fin (base d), Q.lock j → Groups.eval probe x j=x j) :
    Groups.run (Q.next i stop core old probe update finalGate leaf) x =
      Groups.eval update (Groups.eval probe x) := by
  have path : Protected Q.lock [probe,update] x (Groups.eval update (Groups.eval probe x)) := by
    refine ⟨?_,rfl⟩
    intro j hj k hk
    rw [List.length_cons,List.length_singleton] at hk
    rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
    · rfl
    · exact feature j hj
  have unit : Q.lock hu := Or.inl (Or.inl rfl)
  have hot : Q.lock Q.active := Or.inr (Or.inl rfl)
  have end₀ : Q.lock (halt) := Or.inr (Or.inr rfl)
  exact ordinary_next P i stop core finish _ leaf input (ctrl:=Q.lock) (fun _ => Or.inl)
    ((path.left [finalGate] unit end₀ input.one run input.box).right old unit hot input.one active input.box)

/-- Below the pulse gate, the ordinary program remains available for
the preceding request conversion and for the launch pass itself. -/
theorem PulseSpace.off {x z : Vec (base d)} (input : OrdinaryIn P finish x)
    (off : x Q.active=0)
    (prior : Protected (fun j => ports P finish j ∨ j=Q.active) old x z) :
    Groups.run (Q.next i stop core old probe update finalGate leaf) x=z :=
  ordinary_next P i stop core finish _ leaf input
    (ctrl:=fun j => ports P finish j ∨ j=Q.active) (fun _ => Or.inl)
    (prior.left (Q.loop probe update finalGate) (.inl (.inl rfl)) (.inr rfl) input.one off input.box)

/-- The first actual instruction writes only features. In particular
it cannot alter the state deciding whether to execute the finalGate. -/
theorem PulseSpace.fire {x : Vec (base d)} (input : OrdinaryIn P finish x)
    (active : x Q.active=1) (run : x halt=0)
    (feature : ∀ j : Fin (base d), j.val<Q.start+313 → Groups.eval probe x j=x j) :
    Groups.run (Q.next i stop core old probe update finalGate leaf) x =
      Groups.eval update (Groups.eval probe x) :=
  Q.fire_held i stop core old probe update finalGate leaf input active run
    (fun j hj => feature j (Q.before_features j hj))

theorem PulseSpace.close {x : Vec (base d)} (input : OrdinaryIn P finish x)
    (active : x Q.active=1) (done : x halt=1) :
    Groups.run (Q.next i stop core old probe update finalGate leaf) x=Groups.eval finalGate x := by
  have path : Protected Q.lock [finalGate] x (Groups.eval finalGate x) := Protected.single finalGate x
  have unit : Q.lock hu := Or.inl (Or.inl rfl)
  have hot : Q.lock Q.active := Or.inr (Or.inl rfl)
  have end₀ : Q.lock (halt) := Or.inr (Or.inr rfl)
  exact ordinary_next P i stop core finish _ leaf input (ctrl:=Q.lock) (fun _ => Or.inl)
    ((path.right [probe,update] unit end₀ input.one done input.box).right old unit hot input.one active input.box)

end
end Coconut.F4UniformMomentRun.Caller

namespace Coconut.F4UniformMomentRun.Caller
noncomputable section
open C7R9Tap (base)
open C7DeployedLayout (Fits callerAt move push push_image push_off)
open Successor (physical)
open G2CaptureResidual (Magnitude alpha H)
open ReferenceRawMoments (idealQuery)
open DecodePrecisionSchedule (queryBits)
open Groups (Group)
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000
set_option quotPrecheck false

variable {p d a : ℕ} (R : ReadySlots.Layout p) (fit : Fits d R.base.base)

/-- The small placement used by the last instruction and the full
embedding of the deployed network have the same physical vector. -/
theorem same_embedding (e : Fin (base d) ↪ Fin p) (atSlot : ∀ i, e i=callerAt fit i)
    (x : Vec (base d)) : physical fit x=push e x := by
  funext j
  by_cases h : ∃ i, e i=j
  · obtain ⟨i,rfl⟩ := h
    rw [push_image,atSlot,physical,callerAt,push_image]
    exact C7R9Network.lower _ _ i
  rw [push_off _ _ _ h]
  by_cases inBank : ∃ i, move fit i=j
  · obtain ⟨i,rfl⟩ := inBank
    rw [physical,push_image,C7R9Network.no_scratch]
    revert h
    refine Fin.addCases (m:=base d) (n:=base d+(base d+C7R9Outer.pad (base d))) ?_ ?_ i
    · intro l nh
      exact (nh ⟨l,atSlot l⟩).elim
    · intro l _
      simp
  exact push_off _ _ _ inBank

variable {P : Plan d a} (Q : PulseSpace P)
variable {r f g s h : ℕ} (i : Fin 8) (stop : Fin a) (core : List (Group a g))
    (old : List (Group (base d) r)) (probe update : Group (base d) f)
    (finalGate : Group (base d) h) (leaf : Group (base d) s)

/-- Use the very frame returned by the last instruction. No second
shadow sum or extra transfer of the two output operands is needed. -/
theorem PulseSpace.close_reset {x : Vec (base d)} (input : OrdinaryIn P (phase P 7) x)
    (active : x Q.active=1) (done : x (Q.cell 106)=1)
    (e : Fin (base d) ↪ Fin p) (atSlot : ∀ l, e l=callerAt fit l)
    {G m n j : ℕ} {eps K : ℚ} {v : Vec p} (call : Vec (base d))
    (prep : ReadyNetwork.Prepared R m v)
    (mag : Magnitude p (queryBits p n) (alpha p G m eps K) (H R v G m eps K)
      (-idealQuery n j) (v (ReadySlots.qprep R)))
    (final : push e (Groups.eval finalGate x)=ReadyReset.reset R v)
    (same : ∀ l, ReadySlots.Shadow R l →
      v l=physical fit (Groups.eval (save P) (Groups.eval (issue P) call)) l) :
    let code := Q.next i stop core old probe update finalGate leaf
    physical fit (Groups.run code x)=ReadyReset.reset R v ∧
    ReadyNetwork.Prepared R m v ∧ StoredMagnitude R v G m eps K n j ∧
    Packed P R fit v (Groups.eval (issue P) call) := by
  intro code
  refine ⟨?_,prep,?_,unchanged P R fit (pack P R fit call) same⟩
  · unfold code
    rw [Q.close i stop core old probe update finalGate leaf input active done,
      same_embedding R fit e atSlot,final]
  · unfold StoredMagnitude
    rw [←grid_request,neg_neg] at mag
    exact mag

end
end Coconut.F4UniformMomentRun.Caller

namespace Coconut.F4UniformMomentRun.Caller
noncomputable section
open C7FixedTrialToRecords
open C7R9Tap (base)
open C7R9ReadyLayout (control packet)
open C7DeployedLayout (Fits)
open C7R9Network (stored)
open G2DeployedParameters (Execution)
open G2WaitCommit (Passive)
open G5DeployedSetup (fullTable RunOK localAt digit)
open Successor (tag ready lane table Enabled B C physical)
open G3SetupTape (stopPort resultPort output)
open Groups (Group)
open F3CoefficientRun.SharedLength (ticks State)
open F4ReciprocalBitStream (frame valueLE)
open ConstantParserPrefixCost (binary)
set_option maxRecDepth 12000
set_option maxHeartbeats 950000
set_option quotPrecheck false

variable {p q h n r : ℕ} {L : NoPELayout.Layout p}
    {D : C7R6SearchBank.Ports q} {work : List (Group q h)} {m : ℕ}
local notation "d₀" => (C7R4CommonRead.w m q+4)
variable (P : Plan (C7R4CommonRead.w m q+4) G3SetupTape.a) (i : Fin 8)
    (later : List (Group (base (C7R4CommonRead.w m q+4)) r))
    {fit : Fits (C7R4CommonRead.w m q+4) L}
    {eps K : ℚ} {hp : 0 < eps} (params : G5SharpLoadTime.Program)
    {old : Phys (C7R9Network.width (C7R4CommonRead.w m q+4))} {start : Phys p} {raw : Fin n → Bool}
    {J t : ℕ} {b c : Bool} {v z : List Bool}
    {U u : ℕ} (ts : List (Group p U))
    (res : G2WaitCommit.Room (C7R4CommonRead.w m q+4) u L)
local notation "room" => space P
local notation "cap" => Successor.capacity room
local notation "l" => lane room
local notation "arm" => fullTable cap stopPort G3SetupTape.rows (table room later)
local notation "code₁" => route P i arm
local notation "fs" => params.payloads
local notation "net" => C7R9Handoff.program D work m (code₁)
local notation "X" => Coupled.logical (code₁) (packet d₀ (C7R9Tap.data n fs rfl b v (c::z)))
local notation "go" => C7DeployedLayout.run L (G2WaitCommit.fullRows ts fit net res) eps K hp fs start raw
local notation "ex" => Execution D work m (code₁) fit eps K hp fs old start raw rfl J t b c v z
local notation "actual" => G5DeployedSetup.OnWait.Segment (D:=D) (work:=work) (m:=m)
  (code:=code₁) (fit:=fit) (eps:=eps) (K:=K) (hp:=hp) params (start:=start)
  (raw:=raw) (t:=t) (b:=b) (c:=c) (v:=v) (z:=z) ts res
local notation "record" => (fun j => Stack.encode (frame (binary (output params.fields.width n params.sigma j))))

/-- Consume the setup writer's own receipt and preservation on the
handoff row, without a separate D22, PC or free-space premise. -/
theorem from_handoff (silent : Passive res ts) (hK : 0<K) (e : ex)
    {j : ℕ} (ok : RunOK d₀ X j) (hz : valueLE (c::z).reverse=n)
    (active : X j (tag room)=1) (sent : X j (ready room)=1)
    {b₀ : Vec (base d₀)} {w₀ : List Bool}
    (putState : G5DeployedSetup.AtSetup (cap).safe (C7R9Tap.data n fs rfl b v (c::z)) b₀ w₀)
    (kept : ∀ h : Fin (base d₀), h.val < B ∨ C G3SetupTape.a ≤ h.val → X j h=b₀ h)
    (out : ∀ y, X j (localAt cap (resultPort y))=record y) :
    let τ := ticks (c::z)
    let a := j+τ
    let w := X a
    actual a ∧ (∃ s : ℝ, 0<s ∧ (go (t+2+a)).hidden=s • pair (physical fit w)) ∧
    State l w (c::z) (frame n.bits.reverse) 1 ∧ Enabled room w ∧
    RequestInputs P params.fields.width n 0 (source P) w ∧
    (∀ y, w (localAt cap (resultPort y))=record y) ∧
    (∀ h : Fin (base d₀), C G3SetupTape.a+2 ≤ h.val → w h=0) ∧
    (∀ h : Fin (base d₀), h.val<C G3SetupTape.a → w h=X j h) ∧
    (∀ u<τ, X (j+u) (l 3)=0) ∧ τ ≤ (c::z).length+2 ∧ τ ≤ F3CoefficientRun.Inlet.pre (c::z) := by
  obtain ⟨clear,pc,_,cursor,_⟩ :=
    G5DeployedSetup.handoff_view cap putState kept
  exact first_copy P i later params ts res silent hK e (j:=j) ok hz active sent pc cursor clear out

end
end Coconut.F4UniformMomentRun.Caller

namespace Coconut.F4UniformMomentRun.Caller
noncomputable section
open C7SameNetworkBoot (readerWidth)
open C7R9Tap (base)
open C7R9ReadyLayout (fixedSlot)
open C7R9Network (Live HighRow)
open C7DeployedLayout (Fits run callerAt)
open G2WaitCommit (fullRows frontRows Before Passive)
open G2DeployedParameters (LowIdle)
open G2ExitCarrierBound (Legal)
open G2TerminalTransport (silent_stored)
open Successor (physical Frame)
open Groups (Group)
set_option maxRecDepth 12000
set_option maxHeartbeats 1550000
set_option quotPrecheck false

variable {p d a n r s k h : ℕ} (P : Plan d a) (R : ReadySlots.Layout p) (fit : Fits d R.base.base)
    (eps K : ℚ) (he : 0<eps) (fs : List (List Bool)) (ts : List (Group p h))
    (M : C7R9Network.Program d r s) (res : G2WaitCommit.Room d k R.base.base)
    (seed : Phys p) (word : Fin n → Bool)
local notation "L" => R.base.base
local notation "gs" => frontRows ts fit M res
local notation "last" => G2WaitCommit.commit h fit M res
local notation "row" => fullRows ts fit M res
local notation "live" => run L (row) eps K he fs seed word
local notation "here" => Location R fit eps K he fs (row) seed word
local notation "domain" => Legal L gs last eps K he fs seed word
local notation "pre" => Before ts res fit M eps K he fs seed word
local notation "hu" => fixedSlot d 0

theorem reset_frame {m : ℕ} {v : Vec p} {x : Vec (base d)}
    (prep : ReadyNetwork.Prepared R m v) (write : physical fit x = ReadyReset.reset R v) :
    Frame fit x := by
  unfold Frame
  rw [write]
  refine ⟨ReadyReset.reset_ready R v,?_,?_,?_⟩
  · exact (ReadyReset.reset_reg R v 0).trans prep.carrier
  · have h := ReadyReset.reset_box R v (by rw [prep.carrier];norm_num)
      ⟨(by linarith [prep.query.1]),by linarith [prep.query.2]⟩
      (by rw [prep.seed];constructor <;> linarith [(WaitClock.seed_bounds m).1,(WaitClock.seed_bounds m).2])
      prep.saved
    exact fun j => abs_le.mpr (h j)
  · exact (ReadyReset.reset_reg R v 9).trans rfl

theorem reset_dark {v : Vec p} {x z : Vec (base d)}
    (pack₁ : Packed P R fit v z) (write : physical fit x = ReadyReset.reset R v) :
    Dark x := by
  have off (j : Fin p) (lo : 17≤j.val) (no : j≠ReadySlots.capture R)
      (absent : ¬∃ i, image P R fit i=j) : ReadyReset.reset R v j=0 := by
    have ne (i : Fin 17) : j≠SampleSlots.reg R.base i := by
      intro e
      have h : j.val=i.val := congrArg Fin.val e
      omega
    rw [ReadyReset.reset,if_neg (show ¬ (_ ∨ _ ∨ _ ∨ _) from
      not_or.mpr ⟨ne 0,not_or.mpr ⟨ne 6,not_or.mpr ⟨ne 10,no⟩⟩⟩)]
    split
    · exact pack₁.empty j (by assumption) absent
    rw [if_neg (ne 8),if_neg (ne 11)]
  have zero (j : Fin (base d)) (hj : j.val=21 ∨ j.val=24 ∨ j.val=205 ∨ j.val=22) :
      x j=0 := by
    have h₀ : physical fit x (callerAt fit j)=x j := by
      rw [physical,callerAt,C7DeployedLayout.push_image]
      exact C7R9Network.lower _ _ _
    rw [←h₀,write]
    exact pull_off P R fit j (by omega) (by omega) (by omega) off
  exact ⟨zero _ (.inl rfl),zero _ (.inr (.inl rfl)),
    zero _ (.inr (.inr (.inl rfl))),zero _ (.inr (.inr (.inr rfl)))⟩

/-- Propagate an ordinary action on the actual clock-permuted network.
This includes the transition which writes a nonzero clock. -/
theorem actual_action (silent : Passive res ts) (high : HighRow M) (hk : 0<K)
    {j : ℕ} {x : Vec (base d)} (reached : here j x)
    (prev : pre j) (one : x hu=1) (inlet : Live d x) (low : LowIdle d x) (dark : Dark x)
    (frame : Frame fit (Groups.run M.next x)) (out : Dark (Groups.run M.next x)) :
    domain 5 j ∧ here (j+1) (Groups.run M.next x) ∧ pre (j+1) := by
  have idle := (G2DeployedParameters.low_stored_iff d x 0).mpr low
  have up : 0≤x hu := by rw [one];exact zero_le_one
  have quiet := silent_stored fit x 0 up dark.1 dark.2.1
  have step := G5DeployedSetup.lifted_step fit ts.length M high inlet low
  rw [G2TargetPrefix.full_run] at step
  have law : Groups.run (row) (physical fit x)=physical fit (Groups.run M.next x) := by
    unfold physical
    rw [G2WaitCommit.full_run ts fit M res silent _ (G2DeployedParameters.dormant_push fit _ idle)
      quiet (G2TargetPrefix.free_push fit _)]
    exact step
  obtain ⟨legal,hit⟩ := idle_step R fit eps K he fs gs last seed word (B:=5) (by norm_num)
    hk reached (idle_frame R fit inlet one) frame law
  exact ⟨legal,hit,before_of_bound R fit eps K he fs ts M res seed word prev
    (stored_bound R fit eps K he fs ts M res seed word hit frame out)⟩

/-- A seal on the logical table is enough to supply the actual
positive-scale RESET, the legal closing pass and the extended history. -/
theorem reset_action (silent : Passive res ts) (high : HighRow M) (hk : 0<K)
    {j : ℕ} {x : Vec (base d)} (reached : here j x)
    (prev : pre j) (one : x hu=1) (inlet : Live d x) (low : LowIdle d x) (dark : Dark x)
    {m : ℕ} {v : Vec p} {z : Vec (base d)} (prep : ReadyNetwork.Prepared R m v)
    (packed : Packed P R fit v z) (write : physical fit (Groups.run M.next x)=ReadyReset.reset R v) :
    domain 5 j ∧ (∃ b : ℝ, 0<b ∧ (live (j+1)).hidden=b • pair (ReadyReset.reset R v)) ∧
    pre (j+1) := by
  obtain ⟨paid,⟨b,pos,eq⟩,done⟩ := actual_action R fit eps K he fs ts M res seed word
    silent high hk reached prev one inlet low dark (reset_frame R fit prep write)
    (reset_dark P R fit packed write)
  rw [write] at eq
  exact ⟨paid,⟨b,pos,eq⟩,done⟩

end
end Coconut.F4UniformMomentRun.Caller

namespace Coconut.F4UniformMomentRun.Caller
noncomputable section
open C7DeployedLayout (Fits callerAt push)
open G2WaitCommit
open G2DeployedParameters (config groups gain Costs gain_bos)
open G2ExitCarrierBound (Legal)
open C7R9Tap (base)
open C7R9ReadyLayout (fixedSlot)
open C7R6StackTable (Program)
open C7R7BinaryPublish (nativeBody radius rawWidth)
open C7R7Loader (publicationCoefficient)
open C7R6ThresholdProgram (program)
open C7R7ThresholdNative (entry inputPort outputPort)
open DecodePrecisionSchedule (queryBits)
open ScaleBounds (Bounded)
open Groups (Group)
open G2CaptureResidual (Magnitude H alpha)
open ReferenceRawMoments (idealQuery)
open Successor (physical)
set_option maxRecDepth 11000
set_option maxHeartbeats 900000
set_option quotPrecheck false

variable {q k : ℕ} (prog : Program q 2 k) (st : Fin q) (pin pout : Fin k)
local notation "body" => nativeBody prog st pin pout
local notation "ops" => C7R8Retire.rows body radius
local notation "bus" => C7R6Recirculate.ports body

/-- Start at empty KV on a fixed route. A use of the
receipt now stops at the HALT input. Given the logical write proved by PulseSpace.close_reset,
its legal step, the RESET scale, and all subsequent actions through
DISPATCH are consequences. The post-read phase is fixed to 3. -/
def HaltCalls : Prop :=
  ∀ (m a f : ℕ) (P : Plan (rawWidth q k m+4) a)
    (other : List (Group (base (rawWidth q k m+4)) f))
    {p : ℕ} (R : ReadySlots.Layout p) (fit : Fits (rawWidth q k m+4) R.base.base)
    {u N : ℕ} (ts : List (Group p u)) (res : Room (rawWidth q k m+4) N R.base.base)
    (eps : ℚ) (he : 0<eps) (costs : Costs), Passive res ts →
    let d := rawWidth q k m+4
    let next := route P 3 other
    let M := C7R9Handoff.program bus ops m next
    let G := ts.length+groups M
    let params := config costs p G eps
    let fs := params.payloads
    let K : ℚ := gain eps
    let gs := frontRows ts fit M res
    let last := G2WaitCommit.commit u fit M res
    let rows := fullRows ts fit M res
    Fixed ts res fit M eps he costs ∧
    ∀ (n : ℕ) (word : Fin n → Bool),
      ∃ t b c xs ys,
        Publication (m:=m) ts res bus ops next fit eps K he fs 0 0 word rfl
          publicationCoefficient t b c xs ys ∧
        Before ts res fit M eps K he fs 0 word (t+2) ∧
        Continuation (m:=m) ts res bus ops next fit eps K he fs 0 word rfl t b c xs ys ∧
        PostC7BudgetSetup.Charge params n t ∧
        (n≤1 → t=ConstantParserPrefixCost.parserTicks fs) ∧
        (Accounting (m:=m) R ts res bus ops next fit fs publicationCoefficient →
          ∀ (j ℓ : ℕ), j<n → t+2 ≤ ℓ →
          let wait := SeedCounter.rounds p (queryBits p n)
          n+2+(ℓ+1+(wait+1)) ≤ Bus.horizon params.sigma n →
          (∀ l, t+2 ≤ l → l < ℓ → Legal R.base.base gs last eps K he fs 0 word 5 l) →
          Before ts res fit M eps K he fs 0 word ℓ →
          ∀ x, Location R fit eps K he fs rows 0 word ℓ x →
          C7R9Network.Live d x → G2DeployedParameters.LowIdle d x → Dark x →
          x (fixedSlot d 0)=1 → ∀ v, ReadyNetwork.Prepared R wait v →
          StoredMagnitude R v G wait eps K n j →
          physical fit (Groups.run next x)=ReadyReset.reset R v →
          ∀ (call : Vec (base d)) (ds : List (Fin 4)), call (fixedSlot d 0)=1 →
          Bounded 1 call → call (source P ⟨1,by omega⟩)=Stack.encode ds →
          (∀ l, ReadySlots.Shadow R l →
            v l=physical fit (Groups.eval (save P) (Groups.eval (issue P) call)) l) →
          Before ts res fit M eps K he fs 0 word (ℓ+1) ∧
          Delivered P R fit eps K he fs ts M res 0 word (t+2) (ℓ+1) wait j params.sigma v call 3 ds)

theorem halt_calls_of (src : WordCallsMagnitude prog st pin pout) :
    HaltCalls prog st pin pout := by
  intro m a f P other p R fit u N ts res
    eps he costs silent d next M G params fs K gs last rows
  obtain ⟨fixed,start⟩ := src m a f P 3 other R fit ts res eps he costs silent
  refine ⟨fixed,?_⟩
  intro n word
  obtain ⟨t,b,c,xs,ys,pub,before,cont,charge,short,run⟩ := start n word
  refine ⟨t,b,c,xs,ys,pub,before,cont,charge,short,?_⟩
  intro cost j ℓ hj le wait time late prev x reached inlet low dark one v prep ready write
    call ds unit box tail saved
  have packed := unchanged P R fit (pack P R fit call) saved
  have high := C7R9Handoff.high bus ops m next
  obtain ⟨paid,⟨b₀,pos,reset⟩,here⟩ :=
    reset_action P R fit eps K he fs ts M res 0 word silent high (gain_bos eps he).1
      reached prev one inlet low dark prep packed write
  refine ⟨here,run cost j (ℓ+1) hj (le.trans (Nat.le_succ _)) time ?_ v b₀ prep ready pos
    reset call ds unit box tail saved⟩
  intro l lo hi
  rcases (Nat.le_of_lt_succ hi).eq_or_lt with eq₀ | lt
  · rw [eq₀];exact paid
  exact late l lo lt

theorem halt_calls : HaltCalls program entry inputPort outputPort :=
  halt_calls_of program entry inputPort outputPort word_calls_magnitude

end
end Coconut.F4UniformMomentRun.Caller

namespace Coconut.F4UniformMomentRun.Caller
noncomputable section
open C7FixedTrialToRecords
open C7R9Tap (base)
open C7R9ReadyLayout (control packet)
open C7DeployedLayout (Fits)
open C7R9Network (stored)
open G2DeployedParameters (Execution)
open G2WaitCommit (Passive)
open G5DeployedSetup (fullTable RunOK localAt digit)
open Successor (tag ready lane table Enabled B C physical)
open G3SetupTape (stopPort resultPort output)
open Groups (Group)
open F3CoefficientRun.SharedLength (ticks State)
open F4ReciprocalBitStream (frame valueLE)
open ConstantParserPrefixCost (binary)
set_option maxRecDepth 12000
set_option maxHeartbeats 950000
set_option quotPrecheck false

variable {p q h n r : ℕ} {L : NoPELayout.Layout p}
    {D : C7R6SearchBank.Ports q} {work : List (Group q h)} {m : ℕ}
local notation "d₀" => (C7R4CommonRead.w m q+4)
variable (P : Plan (C7R4CommonRead.w m q+4) G3SetupTape.a) (i : Fin 8)
    (later : List (Group (base (C7R4CommonRead.w m q+4)) r))
    {fit : Fits (C7R4CommonRead.w m q+4) L}
    {eps K : ℚ} {hp : 0 < eps} (params : G5SharpLoadTime.Program)
    {old : Phys (C7R9Network.width (C7R4CommonRead.w m q+4))} {start : Phys p} {raw : Fin n → Bool}
    {J t : ℕ} {b c : Bool} {v z : List Bool}
    {U u : ℕ} (ts : List (Group p U))
    (res : G2WaitCommit.Room (C7R4CommonRead.w m q+4) u L)
local notation "room" => space P
local notation "cap" => Successor.capacity room
local notation "l" => lane room
local notation "arm" => fullTable cap stopPort G3SetupTape.rows (table room later)
local notation "code₁" => route P i arm
local notation "fs" => params.payloads
local notation "net" => C7R9Handoff.program D work m (code₁)
local notation "X" => Coupled.logical (code₁) (packet d₀ (C7R9Tap.data n fs rfl b v (c::z)))
local notation "go" => C7DeployedLayout.run L (G2WaitCommit.fullRows ts fit net res) eps K hp fs start raw
local notation "ex" => Execution D work m (code₁) fit eps K hp fs old start raw rfl J t b c v z
local notation "actual" => G5DeployedSetup.OnWait.Segment (D:=D) (work:=work) (m:=m)
  (code:=code₁) (fit:=fit) (eps:=eps) (K:=K) (hp:=hp) params (start:=start)
  (raw:=raw) (t:=t) (b:=b) (c:=c) (v:=v) (z:=z) ts res
local notation "record" => (fun j => Stack.encode (frame (binary (output params.fields.width n params.sigma j))))

open G5DeployedSetup.OnWait (routed Fallback)
open G5SharpLoadTime (logN)
open LoaderPrefixBudget (positionBudget prefixWidth)
open G5DeployedSetup (AtSetup initFactor)

/-- The writer, budget, copy and first consumer share a single clock and program.
Retain the actual publication's leading digit and exact copy charge. -/
def Copied : Prop :=
  ∃ k y T, k+1 ≤ 6000*(params.sigma+logN n+2)^2 ∧
    valueLE (true::y).reverse = positionBudget (n+2) params.sigma ∧ valueLE (c::z).reverse=n ∧
    AtSetup (cap).safe (C7R9Tap.data n fs rfl b v (c::z)) (X (k+2)) (true::y) ∧
    0<T ∧ T ≤ G3SetupTape.ticks params.fields.width n params.sigma ∧
    T ≤ G3SetupTape.factor params.fields.width * prefixWidth (n+2) params.sigma ^ 8 ∧
    T ≤ G3SetupTape.fixedFactor params.fields.width params.sigma * (n+2)^6 * logN n ∧
    let j := k+3+T
    4*(n+2+(t+2+j)) ≤ positionBudget (n+2) params.sigma ∧
    c=true ∧ ticks (c::z)=2 ∧
    let τ := ticks (c::z)
    let a := j+τ
    let w := X a
    actual a ∧ (∃ s : ℝ, 0<s ∧ (go (t+2+a)).hidden=s • pair (physical fit w)) ∧
    State l w (c::z) (frame n.bits.reverse) 1 ∧ Enabled room w ∧
    RequestInputs P params.fields.width n 0 (source P) w ∧
    (∀ y, w (localAt cap (resultPort y))=record y) ∧
    (∀ h : Fin (base d₀), C G3SetupTape.a+2 ≤ h.val → w h=0) ∧
    (∀ h : Fin (base d₀), h.val<C G3SetupTape.a → w h=X j h) ∧
    (∀ u<τ, X (j+u) (l 3)=0) ∧ τ ≤ (c::z).length+2 ∧ τ ≤ F3CoefficientRun.Inlet.pre (c::z)

theorem routed_copy (silent : Passive res ts) (hK : 0<K) (e : ex) (first : c=true)
    (hn : 0<n) (pos : 0<params.fields.width)
    (coeff : initFactor params.fields ≤ params.init)
    (stage : G3SetupTape.factor params.fields.width + 2 ≤ params.stage) (enable : 1 ≤ params.setup)
    (rate : G3SetupTape.fixedFactor params.fields.width params.sigma + 2 ≤ params.rate)
    (publication : t+3 ≤ ConstantParserPrefixCost.parserTicks params.payloads +
      (C7R7Loader.publicationCoefficient+2)*C7R5Sizes.L (n+2)^5) :
    Copied (D:=D) (work:=work) (m:=m) P i later (fit:=fit) (eps:=eps) (K:=K) (hp:=hp)
      params (start:=start) (raw:=raw) (t:=t) (b:=b) (c:=c) (v:=v) (z:=z) ts res := by
  have law : Fallback (code₁) (arm) := fun x => route_other P i (arm) (x:=x)
  obtain ⟨k,y,T,writer,val,len,putState,tpos,bound,coarse,fine,seg,_,_,gate,_,sent,kept,
    _,_,_,words,_,margin,_⟩ := routed params ts res cap (table room later) silent hK e law
      hn pos coeff stage enable rate publication
  have cost : ticks (c::z)=2 := by rw [first]; rfl
  exact ⟨k,y,T,writer,val,len,putState,tpos,bound,coarse,fine,margin,first,cost,
    from_handoff P i later params ts res silent hK e (j:=k+3+T) seg.1 len gate sent putState kept
      (fun y => (words y).1)⟩

end
end Coconut.F4UniformMomentRun.Caller

namespace Coconut.F4UniformMomentRun.Caller
noncomputable section
open C7FixedTrialToRecords
open C7R9Network (width)
open C7R9Tap (base)
open C7DeployedLayout (Fits)
open G2DeployedParameters
open G5DeployedSetup (reserveSetup reserveSetup_spec native_head fullTable)
open G5DeployedSetup.OnWait (Parse parse_cost Bypass routed_zero)
open C7R7BinaryPublish (rawWidth nativeBody radius)
open C7R7Loader (publicationCoefficient)
open C7R6ThresholdProgram (program)
open C7R7ThresholdNative (entry inputPort outputPort)
open ConstantParserPrefixCost (parserTicks)
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
set_option quotPrecheck false

section Native
variable {q k : ℕ} (prog : C7R6StackTable.Program q 2 k) (st : Fin q) (pin pout : Fin k)
local notation "body" => nativeBody prog st pin pout
local notation "ops" => C7R8Retire.rows body radius

/-- From empty KV to the nonempty canonical length tape, or to the empty pulse.
Phase 3 is fixed before the word. The continuation is already in this program. -/
def RawCopy : Prop :=
  ∀ (m : ℕ) {r : ℕ} (plan : Plan (rawWidth q k m+4) G3SetupTape.a)
    (later : List (Groups.Group (base (rawWidth q k m+4)) r))
    {p : ℕ} (L : NoPELayout.Layout p) (fit : Fits (rawWidth q k m+4) L)
    {U N : ℕ} (ts : List (Groups.Group p U)) (room : G2WaitCommit.Room (rawWidth q k m+4) N L)
    (eps : ℚ) (hp : 0<eps) (costs : Costs),
    G2WaitCommit.Passive room ts →
    let other := fullTable (Successor.capacity (space plan)) G3SetupTape.stopPort G3SetupTape.rows
      (Successor.table (space plan) later)
    let code := route plan 3 other
    let net := C7R9Handoff.program (C7R6Recirculate.ports body) ops m code
    let G := ts.length+G2DeployedParameters.groups net
    let fixedCosts := reserveSetup costs p G eps
    let P := config fixedCosts p G eps
    let K : ℚ := gain eps
    G2WaitCommit.Fixed ts room fit net eps hp fixedCosts ∧
    ∀ (old : Phys (C7R9Network.width (rawWidth q k m+4))) (start : Phys p) (n : ℕ) (raw : Fin n → Bool),
      ∃ t b c v z,
        G2WaitCommit.Publication (m:=m) ts room (C7R6Recirculate.ports body) ops code fit eps K hp P.payloads
          old start raw rfl publicationCoefficient t b c v z ∧
        G2WaitCommit.Continuation (m:=m) ts room (C7R6Recirculate.ports body) ops code fit eps K hp P.payloads
          start raw rfl t b c v z ∧
        t+1 ≤ parserTicks P.payloads + publicationCoefficient * C7R5Sizes.L (n+2)^5 ∧
        (n=0 → Bypass (D:=C7R6Recirculate.ports body) (work:=ops) (m:=m) (code:=code) (fit:=fit)
          (eps:=eps) (K:=K) (hp:=hp) P (start:=start) (raw:=raw)
          (t:=t) (b:=b) (c:=c) (v:=v) (z:=z) ts room) ∧
        (0<n → Copied (D:=C7R6Recirculate.ports body) (work:=ops) (m:=m) plan 3 later (fit:=fit)
          (eps:=eps) (K:=K) (hp:=hp) P (start:=start) (raw:=raw)
          (t:=t) (b:=b) (c:=c) (v:=v) (z:=z) ts room)

theorem run_copy (src : G2WaitCommit.WithPrefix prog st pin pout)
    (parse : Parse prog st pin pout) : RawCopy prog st pin pout := by
  intro m r plan later p L fit U N ts room eps hp costs passive other code net G fixedCosts P K
  obtain ⟨frozen,startRun⟩ := src m _ code L fit ts room eps hp fixedCosts passive
  refine ⟨frozen,?_⟩
  intro old start n raw
  obtain ⟨t,b,c,v,z,pub,_,continue_,_,small,long⟩ := startRun old start n raw
  have hK : 0<K := Nat.cast_pos.mpr (gain_pos eps hp)
  have e := execute (C7R6Recirculate.ports body) ops m code fit eps K hp P.payloads old start raw rfl
    publicationCoefficient t b c v z hK pub.reference
  refine ⟨t,b,c,v,z,pub,continue_,parse hK pub.reference,?_,?_⟩
  · exact routed_zero P ts room (Successor.capacity (space plan)) (Successor.table (space plan) later)
      passive hK e (fun x => route_other plan 3 other (x:=x))
  intro hn
  obtain ⟨init,stage,on_,_,rate⟩ := reserveSetup_spec costs p G eps
  have pos : 0<P.fields.width := (by decide : 0<6).trans_le frozen.large
  refine routed_copy plan 3 later P ts room passive hK e ?_ hn pos init.ge stage on_ rate pub.cost
  -- Only the tap value is compared. Each execution keeps its own caches.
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

theorem copy_from_word : RawCopy program entry inputPort outputPort :=
  run_copy program entry inputPort outputPort G2WaitCommit.from_empty_kv_with parse_cost

end
end Coconut.F4UniformMomentRun.Caller

namespace Coconut.F4UniformMomentRun.Caller.PulseSpace
noncomputable section
open C7R9Tap (base)
open C7R9ReadyLayout (fixedSlot control)
open C7SameNetworkBoot (readerWidth)
open Successor (B C tag ready lane)
open PostC7BudgetSetup.BudgetTape (W)
open E3RequestWord (Addr Outside Stable Start Result step request gridBits)
open Groups (Group)
open DecodePrecisionSchedule (queryBits)
open ScaleBounds (Bounded)
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000
set_option quotPrecheck false

variable {d a : ℕ} {P : Plan d a} (Q : PulseSpace P)
local notation "hu" => fixedSlot d 0
local notation "finish" => phase P 7

def bank (size : Q.w=28) : Addr ↪ Fin (base d) where
  toFun j := ⟨Q.E+j.val,by
    have := Q.high
    have := Q.fit
    unfold E3RequestWord.Addr at j
    unfold base
    omega⟩
  inj' _ _ h := Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

variable (size : Q.w=28)
theorem bank_free (j : Fin (base d)) (hj : j.val<Q.E ∨ readerWidth d≤j.val) :
    Outside (Q.bank size) j := by
  intro k e
  have h : Q.E+k.val=j.val := congrArg Fin.val e
  have := Q.high
  have := Q.fit
  have : k.val<28 := k.isLt
  omega

theorem source_lt (j : Idx P) : (source P j).val<Q.E := by
  have endAt : index P (26+P.extra)=P.Z+P.extra := by
    simp (disch := omega) only [index, if_neg]; omega
  exact ((ordered P j.isLt).trans_eq endAt).trans_le Q.low

theorem low_bank : B+2 ≤ Q.E := by
  have := P.separate
  have := Q.low
  unfold C at *
  omega

def layout (size : Q.w=28) : E3RequestWord.Layout (base d) where
  one := hu
  d := source P (degreeSlot P)
  t := source P (precisionSlot P)
  j := source P (roundSlot P)
  E := Q.bank size
  unitFree := Q.bank_free size _ (Or.inl (by change 0<Q.E;have := Q.low_bank;omega))
  dFree := Q.bank_free size _ (Or.inl (Q.source_lt _))
  tFree := Q.bank_free size _ (Or.inl (Q.source_lt _))
  jFree := Q.bank_free size _ (Or.inl (Q.source_lt _))

local notation "layout₀" => Q.layout size
local notation "e₀" => Q.bank size
variable {x y : Vec (base d)}

theorem begin_word {p n j : ℕ} (inp : RequestInputs P p n j (source P) x)
    (input : OrdinaryIn P finish x) (on_ : x (e₀ 0)=1)
    (blank : ∀ k : Addr, k≠0 → x (e₀ k)=0) :
    Start layout₀ 1 x (gridBits n) (queryBits p n) j :=
  ⟨input.one,on_,by simpa using! input.box,inp.degree,inp.precision,inp.counter,blank⟩

theorem earlier (same : Stable layout₀ x y) (j : Fin (base d))
    (lo : j.val<Q.E ∨ readerWidth d≤j.val) : y j=x j :=
  same.2 j (Q.bank_free size j lo)


end
end Coconut.F4UniformMomentRun.Caller.PulseSpace

namespace Coconut.F4UniformMomentRun.Caller.PulseSpace
noncomputable section
open C7R9Tap (base)
open C7R9ReadyLayout (fixedSlot control)
open C7SameNetworkBoot (readerWidth)
open Successor (B C tag ready lane)
open PostC7BudgetSetup.BudgetTape (W)
open E3RequestWord (Addr Outside Stable Start Result step request gridBits)
open Groups (Group)
open DecodePrecisionSchedule (queryBits)
open ScaleBounds (Bounded)
set_option maxRecDepth 12000
set_option maxHeartbeats 1850000
set_option quotPrecheck false

variable {d a : ℕ} {P : Plan d a} (Q : PulseSpace P) (size : Q.w=28)
local notation "hu" => fixedSlot d 0
local notation "finish" => phase P 7

local notation "layout₀" => Q.layout size
local notation "e₀" => Q.bank size
variable {x y : Vec (base d)}

open Router (combine)
open FiniteCircuit (basis dot_basis dot_zero)

/-- For the two loader rows, use E+0,E+1 = 00 → 01 → 10.
The converter's first stop is 11. Neither branch overwrites the
source of a subsequent stack operation. -/
def tagWrite (arm : Bool) (g : Group (base d) 0) : Group (base d) 0 where
  A i := if i=e₀ 0 then (if arm then basis hu else 0)
    else if i=e₀ 1 then (if arm then 0 else basis hu)
    else g.A i
  C := 0
  D := 0

def ask := Q.tagWrite size false (issue P)
def post := Q.tagWrite size true (save P)

theorem tag_eval (arm : Bool) (g : Group (base d) 0) (x : Vec (base d)) (i : Fin (base d)) :
    Groups.eval (Q.tagWrite size arm g) x i =
      if i=e₀ 0 then (if arm then x hu else 0)
      else if i=e₀ 1 then (if arm then 0 else x hu)
      else Groups.eval g x i := by
  rw [linear,linear]
  simp only [tagWrite]
  split_ifs <;> first | rfl | rw [dot_basis] | rw [dot_zero]

theorem tag_box (arm : Bool) (g : Group (base d) 0)
    (one : x hu=1) (box : Bounded 1 (Groups.eval g x)) :
    Bounded 1 (Groups.eval (Q.tagWrite size arm g) x) := by
  intro i
  rw [Q.tag_eval size,one]
  split_ifs <;> first | exact box _ | norm_num

variable {r f g s h b : ℕ} (stop : Fin a) (core : List (Group a g))
    (old : List (Group (base d) r)) (attach : Group (base d) b)
    (probe update : Group (base d) f) (finalGate : Group (base d) h) (leaf : Group (base d) s)

def loadRows := combine hu (e₀ 1)
  (combine hu (phase P 2) old [Q.ask size]) [Q.post size]

def wordRows := combine hu (e₀ 1)
  (E3RequestWord.groups layout₀ 1) [attach]

def prior :=
  combine hu (e₀ 0) (Q.loadRows size old) (Q.wordRows size attach)

local notation "pr" => Q.prior size old attach
local notation "all₀" => Q.next 3 stop core (pr) probe update finalGate leaf

theorem single_next {z : Vec (base d)} (init : OrdinaryIn P finish x)
    (cold : x Q.active=0) (path : LastOnly (pr) x z) :
    Groups.run (all₀) x=z :=
  Q.off 3 stop core _ probe update finalGate leaf init cold
    ⟨fun i _ j hj => congrFun (path.prior j hj) i,path.out⟩

theorem ask_next (init : OrdinaryIn P finish x) (cold : x Q.active=0)
    (lo : x (e₀ 0)=0) (run : x (e₀ 1)=0) (call : x (phase P 2)=1) :
    Groups.run (all₀) x=Groups.eval (Q.ask size) x := by
  apply Q.single_next size stop core old attach probe update finalGate leaf init cold
  unfold prior loadRows
  apply LastOnly.combine_left _ _ _ init.one lo init.box
  apply LastOnly.combine_left _ _ _ init.one run init.box
  apply LastOnly.combine_right _ _ _ init.one call init.box
  exact LastOnly.single (Q.ask size) x

theorem post_next (init : OrdinaryIn P finish x) (cold : x Q.active=0)
    (lo : x (e₀ 0)=0) (run : x (e₀ 1)=1) :
    Groups.run (all₀) x=Groups.eval (Q.post size) x := by
  apply Q.single_next size stop core old attach probe update finalGate leaf init cold
  unfold prior loadRows
  apply LastOnly.combine_left _ _ _ init.one lo init.box
  apply LastOnly.combine_right _ _ _ init.one run init.box
  exact LastOnly.single (Q.post size) x

theorem word_next (init : OrdinaryIn P finish x) (cold : x Q.active=0)
    (on_ : x (e₀ 0)=1) (run : x (e₀ 1)=0) :
    Groups.run (all₀) x=step layout₀ 1 x := by
  apply Q.single_next size stop core old attach probe update finalGate leaf init cold
  unfold prior wordRows
  apply LastOnly.combine_right _ _ _ init.one on_ init.box
  apply LastOnly.combine_left _ _ _ init.one run init.box
  exact LastOnly.single (E3RequestWord.request layout₀ 1).2 x

theorem attach_next (init : OrdinaryIn P finish x) (cold : x Q.active=0)
    (on_ : x (e₀ 0)=1) (done : x (e₀ 1)=1) :
    Groups.run (all₀) x=Groups.eval attach x := by
  apply Q.single_next size stop core old attach probe update finalGate leaf init cold
  unfold prior wordRows
  apply LastOnly.combine_right _ _ _ init.one on_ init.box
  apply LastOnly.combine_right _ _ _ init.one done init.box
  exact LastOnly.single attach x

end
end Coconut.F4UniformMomentRun.Caller.PulseSpace

namespace Coconut.F4UniformMomentRun.Caller.PulseSpace
noncomputable section
open C7R9Tap (base)
open C7R9ReadyLayout (fixedSlot control)
open C7SameNetworkBoot (readerWidth)
open Successor (B C tag ready lane)
open PostC7BudgetSetup.BudgetTape (W)
open E3RequestWord (Addr Outside Stable Start Result step request gridBits)
open Groups (Group)
open DecodePrecisionSchedule (queryBits)
open ScaleBounds (Bounded)
set_option maxRecDepth 12000
set_option maxHeartbeats 1850000
set_option quotPrecheck false

variable {d a : ℕ} {P : Plan d a} (Q : PulseSpace P) (size : Q.w=28)
local notation "hu" => fixedSlot d 0
local notation "finish" => phase P 7

local notation "layout₀" => Q.layout size
local notation "e₀" => Q.bank size
variable {x y : Vec (base d)}

open C7R9ReadyLayout (accept targetState)
open C7R9Network (Live)
open G2DeployedParameters (LowIdle)
open FiniteCircuit (dot_basis dot_add)
open Successor (exitCell)

def HeldControl (x y : Vec (base d)) : Prop :=
  ∀ j : Fin (base d), j.val<34 ∨ (205≤j.val ∧ j.val<Q.E) ∨
    j=Q.active ∨ readerWidth d≤j.val → y j=x j

theorem start_above : 206<Q.E := by
  have h := Q.low_bank
  unfold B at h
  omega

theorem control_of_stable (same : Stable layout₀ x y) : Q.HeldControl x y := by
  have h := Q.start_above
  intro j hj
  rcases hj with lo|lo|rfl|hi
  · exact Q.earlier size same j (.inl (by omega))
  · exact Q.earlier size same j (.inl lo.2)
  · apply same.2
    intro k hk
    have a₀ : Q.E+k.val=Q.E+Q.w := congrArg Fin.val hk
    have : k.val<28 := k.isLt
    omega
  exact Q.earlier size same j (.inr hi)

theorem control_route (same : Q.HeldControl x y) (box : Bounded 1 y)
    (init : OrdinaryIn P finish x) : OrdinaryIn P finish y := by
  have l := Q.low
  have sep := P.separate
  have low : 206≤B := by unfold B;omega
  have hc : B+2≤C a := by unfold C;omega
  have eq₀ (i : Fin (base d)) (h : i.val<34 ∨ 205 ≤ i.val ∧ i.val<Q.E) : y i=x i :=
    same i (h.imp_right Or.inl)
  refine ⟨(eq₀ _ ?_).trans init.one,(eq₀ _ ?_).trans init.six_on,box,
    (eq₀ _ ?_).trans init.c,(eq₀ _ ?_).trans init.r₀,(eq₀ _ ?_).trans init.j,
    (eq₀ _ ?_).trans init.outer,(eq₀ _ ?_).trans init.sent,(eq₀ _ ?_).trans init.copied,
    (eq₀ _ ?_).trans init.before_end⟩
  · exact .inl (show 0<34 by decide)
  · exact .inl (show 6<34 by decide)
  · exact .inl (show 27<34 by decide)
  · exact .inl (show 28<34 by decide)
  · exact .inl (show 29<34 by decide)
  · right;change 205≤206+W+1 ∧ 206+W+1<Q.E;unfold B at *;omega
  · right;change 205≤B+1 ∧ B+1<Q.E;omega
  · right;change 205≤C a+1 ∧ C a+1<Q.E;omega
  · right;change 205≤C a+2+7 ∧ C a+2+7<Q.E;omega

structure ReadyRow (x : Vec (base d)) : Prop where
  route : OrdinaryIn P finish x
  live : Live d x
  low : LowIdle d x
  dark : Dark x
  cold : x Q.active=0

theorem carry (same : Q.HeldControl x y) (box : Bounded 1 y)
    (init : Q.ReadyRow x) : Q.ReadyRow y := by
  have h := Q.start_above
  have low (i : Fin (base d)) (hi : i.val<34) := same i (Or.inl hi)
  have lowPC (i : Fin 9) : y (control d i)=x (control d i) :=
    low _ (by change 25+i.val < 34; omega)
  refine ⟨Q.control_route same box init.route,⟨⟨?_,?_⟩,?_,?_,box,?_⟩,?_,?_,
    (same _ (.inr (.inr (.inl rfl)))).trans init.cold⟩
  · intro i hi
    exact (low i (by omega)).trans (init.live.ready.1 i hi)
  · rw [low _ (by change (6:ℕ)<34;decide),low _ (by change (0:ℕ)<34;decide)]
    exact init.live.ready.2
  · exact (low _ (by change (9:ℕ)<34;decide)).trans init.live.idle
  · rw [←init.live.pc]
    simp only [C7R9Tap.enabled,dot_add,dot_basis,lowPC]
  · intro j
    exact (same _ (.inr (.inr (.inr (Nat.le_add_right _ j.val))))).trans (init.live.clear j)
  · intro i lo hi
    exact (low _ (by change i.val < 34;omega)).trans (init.low i lo hi)
  · exact ⟨(low _ (show 21<34 by decide)).trans init.dark.1,
      (low _ (show 24<34 by decide)).trans init.dark.2.1,
      (same _ (.inr (.inl (show 205≤205 ∧ 205<Q.E by omega)))).trans init.dark.2.2.1,
      (low _ (show 22<34 by decide)).trans init.dark.2.2.2⟩

theorem tag_outside (arm : Bool) (g : Group (base d) 0) (x : Vec (base d)) (j : Fin (base d))
    (h : j.val<Q.E ∨ Q.E+2≤j.val) :
    Groups.eval (Q.tagWrite size arm g) x j=Groups.eval g x j := by
  have no (k : Addr) (hk : k.val<2) : j≠e₀ k := by
    intro e
    have : j.val=Q.E+k.val := congrArg Fin.val e
    omega
  rw [Q.tag_eval size,if_neg (no 0 (by decide)),if_neg (no 1 (by decide))]

theorem preserve_both (x : Vec (base d)) (j : Fin (base d)) (ne : j.val≠35)
    (far : j.val<69 ∨ 165≤j.val) (hi : j.val<Q.E ∨ Q.E+2≤j.val) :
    Groups.eval (Q.ask size) x j=x j ∧ Groups.eval (Q.post size) x j=x j := by
  have no : ¬ ∃ k, backup P k=j := by
    rintro ⟨k,rfl⟩
    change 69+k.val<69 ∨ 165≤69+k.val at far
    have := P.budget
    omega
  rw [ask,post,Q.tag_outside size _ _ _ _ hi,Q.tag_outside size _ _ _ _ hi,linear,linear]
  simp only [issue,save,if_neg ne,if_neg (show ¬(69≤j.val ∧ j.val<165) by omega),dif_neg no,dot_basis]
  exact ⟨trivial,trivial⟩

theorem hold_both (x : Vec (base d)) :
    Q.HeldControl x (Groups.eval (Q.ask size) x) ∧ Q.HeldControl x (Groups.eval (Q.post size) x) := by
  have lo := Q.start_above
  have high := Q.high
  have fits := Q.fit
  have val : Q.active.val=Q.E+Q.w := rfl
  constructor <;> intro j hj <;>
    have hi : j.val<34 ∨ 205≤j.val ∧ (j.val<Q.E ∨ Q.E+2≤j.val) := by
      rcases hj with h|h|rfl|h <;> omega
  · exact (Q.preserve_both size x j (by omega) (by omega) (by omega)).1
  · exact (Q.preserve_both size x j (by omega) (by omega) (by omega)).2

end
end Coconut.F4UniformMomentRun.Caller.PulseSpace

namespace Coconut.F4UniformMomentRun.Caller.PulseSpace
noncomputable section
open C7R9Tap (base)
open C7R9ReadyLayout (fixedSlot control)
open C7SameNetworkBoot (readerWidth)
open Successor (B C tag ready lane)
open PostC7BudgetSetup.BudgetTape (W)
open E3RequestWord (Addr Outside Stable Start Result step request gridBits)
open Groups (Group)
open DecodePrecisionSchedule (queryBits)
open ScaleBounds (Bounded)
set_option maxRecDepth 12000
set_option maxHeartbeats 1850000
set_option quotPrecheck false

variable {d a : ℕ} {P : Plan d a} (Q : PulseSpace P) (size : Q.w=28)
local notation "hu" => fixedSlot d 0
local notation "finish" => phase P 7

local notation "layout₀" => Q.layout size
local notation "e₀" => Q.bank size
variable {x y : Vec (base d)}

open FiniteCircuit (dot_basis)
local notation "sent₀" => Groups.eval (Q.ask size) x
local notation "written" => Groups.eval (Q.post size) (sent₀)

theorem asks (init : Q.ReadyRow x) : Q.ReadyRow (sent₀) ∧
    (sent₀) (e₀ 0)=0 ∧ (sent₀) (e₀ 1)=1 := by
  refine ⟨Q.carry (Q.hold_both size x).1
    (Q.tag_box size false _ init.route.one (issued_box P init.route.box)) init,?_,?_⟩
  · rw [ask,Q.tag_eval size,if_pos rfl]; rfl
  · have ne : e₀ 1≠e₀ 0 := (e₀).injective.ne (by decide)
    rw [ask,Q.tag_eval size,if_neg ne,if_pos rfl]
    exact init.route.one

/-- In particular the entire saved shadow is exactly the one used
in the calibration proof, including its unused zero cells. -/
theorem post_agrees (x : Vec (base d)) (j : Fin (base d)) (lo : j.val<Q.E) :
    Groups.eval (Q.post size) (Groups.eval (Q.ask size) x) j =
      Groups.eval (save P) (Groups.eval (issue P) x) j := by
  rw [post,Q.tag_outside size _ _ _ _ (.inl lo),linear,linear]
  simp only [save]
  split
  · rw [dot_basis,dot_basis,ask,Q.tag_outside size _ _ _ _ (.inl (Q.source_lt _))]
  · rw [dot_basis,dot_basis,ask,Q.tag_outside size _ _ _ _ (.inl lo)]

theorem written_inputs {p n j : ℕ} (inp : RequestInputs P p n j (source P) x) :
    RequestInputs P p n j (source P) (written) := by
  have prior₀ := (request_inputs P inp).1
  exact ⟨(Q.post_agrees size x _ (Q.source_lt _)).trans prior₀.degree,
    (Q.post_agrees size x _ (Q.source_lt _)).trans prior₀.precision,
    (Q.post_agrees size x _ (Q.source_lt _)).trans prior₀.counter⟩

theorem posted {p n j : ℕ} (init : Q.ReadyRow x)
    (inp : RequestInputs P p n j (source P) x)
    (free : ∀ k : Addr, x (e₀ k)=0) :
    Q.ReadyRow (written) ∧ Start layout₀ 1 (written) (gridBits n) (queryBits p n) j := by
  have first := (Q.asks size init).1
  have now := Q.carry (Q.hold_both size (sent₀)).2
    (Q.tag_box size true _ first.route.one (saved_box P first.route.box)) first
  refine ⟨now,Q.begin_word size (Q.written_inputs size inp) now.route ?_ ?_⟩
  · rw [post,Q.tag_eval size,if_pos rfl]
    exact first.route.one
  intro k hk
  by_cases eq : k=1
  · subst k
    rw [post,Q.tag_eval size,if_neg ((e₀).injective.ne hk),if_pos rfl]
    rfl
  have bound : 2≤k.val := by
    have nz : k.val≠0 := fun h => hk (Fin.ext h)
    have no : k.val≠1 := fun h => eq (Fin.ext h)
    omega
  have h : (e₀ k).val=Q.E+k.val := rfl
  have := Q.start_above
  exact (Q.preserve_both size (sent₀) (e₀ k) (by omega) (by omega) (by omega)).2.trans
    ((Q.preserve_both size x (e₀ k) (by omega) (by omega) (by omega)).1.trans (free k))

end
end Coconut.F4UniformMomentRun.Caller.PulseSpace

namespace Coconut.F4UniformMomentRun.Caller.PulseSpace
noncomputable section
open C7R9Tap (base)
open C7R9ReadyLayout (fixedSlot control)
open C7SameNetworkBoot (readerWidth)
open Successor (B C tag ready lane)
open PostC7BudgetSetup.BudgetTape (W)
open E3RequestWord (Addr Outside Stable Start Result step request gridBits)
open Groups (Group)
open DecodePrecisionSchedule (queryBits)
open ScaleBounds (Bounded)
set_option maxRecDepth 12000
set_option maxHeartbeats 1850000
set_option quotPrecheck false

variable {d a : ℕ} {P : Plan d a} (Q : PulseSpace P) (size : Q.w=28)
local notation "hu" => fixedSlot d 0
local notation "finish" => phase P 7

local notation "layout₀" => Q.layout size
local notation "e₀" => Q.bank size
variable {x y : Vec (base d)}
open C7R9Network (HighRow)
open C7DeployedLayout (Fits run callerAt)
open G2WaitCommit (fullRows frontRows Before Passive)
open G2DeployedParameters (LowIdle)
open G2ExitCarrierBound (Legal)
open G2TerminalTransport (silent_stored)
open Successor (physical Frame)
open Groups (Group)

variable {p n r₀ s₀ k₀ h₀ : ℕ} (R : ReadySlots.Layout p) (fit : Fits d R.base.base)
    (eps K : ℚ) (he : 0<eps) (fs : List (List Bool)) (ts : List (Group p h₀))
    (M : C7R9Network.Program d r₀ s₀) (res : G2WaitCommit.Room d k₀ R.base.base)
    (seed : Phys p) (word : Fin n → Bool)
local notation "L" => R.base.base
local notation "gs" => frontRows ts fit M res
local notation "last" => G2WaitCommit.commit h₀ fit M res
local notation "row" => fullRows ts fit M res
local notation "live" => run L (row) eps K he fs seed word
local notation "here" => Location R fit eps K he fs (row) seed word
local notation "domain" => Legal L gs last eps K he fs seed word
local notation "pre" => Before ts res fit M eps K he fs seed word



variable (silent : Passive res ts) (high : HighRow M) (hk : 0<K)
include silent high hk

theorem apply_row {ℓ : ℕ} (source₀ : Q.ReadyRow x) (target : Q.ReadyRow y)
    (edge : Groups.run M.next x=y) (start : here ℓ x) (before : pre ℓ) :
    domain 5 ℓ ∧ here (ℓ+1) y ∧ pre (ℓ+1) := by
  have fr := idle_frame R fit target.live target.route.one
  have out := target.dark
  rw [←edge] at fr out
  have reached := actual_action R fit eps K he fs ts M res seed word silent high hk
    start before source₀.route.one source₀.live source₀.low source₀.dark fr out
  rw [edge] at reached
  exact reached

/-- Lift a finite ordinary segment by induction on the actual feedback
index. At every prefix the current physical state belongs to this same
network and the previous legal interval has been extended. -/
theorem walk_rows {ℓ k : ℕ} (X : ℕ → Vec (base d))
    (good : ∀ u≤k, Q.ReadyRow (X u))
    (act : ∀ u<k, Groups.run M.next (X u)=X (u+1))
    (start : here ℓ (X 0)) (before : pre ℓ) :
    ∀ u≤k, here (ℓ+u) (X u) ∧ pre (ℓ+u) ∧ ∀ i, ℓ ≤ i → i<ℓ+u → domain 5 i := by
  intro u hu₀
  induction u with
  | zero => exact ⟨start,before,by omega⟩
  | succ u ih =>
    obtain ⟨hit,prev,paid⟩ := ih (by omega)
    obtain ⟨legal,next₀,next₁⟩ := Q.apply_row R fit eps K he fs ts M res seed word silent high hk
      (good u (by omega)) (good _ hu₀) (act u hu₀) hit prev
    refine ⟨next₀,next₁,?_⟩
    intro i lo hi
    rcases (show i≤ℓ+u by omega).eq_or_lt with rfl|lt
    · exact legal
    exact paid _ lo lt

end
end Coconut.F4UniformMomentRun.Caller.PulseSpace

namespace Coconut.F4UniformMomentRun.Caller.PulseSpace
noncomputable section
open C7R9Tap (base)
open C7R9ReadyLayout (fixedSlot control)
open C7SameNetworkBoot (readerWidth)
open Successor (B C tag ready lane)
open PostC7BudgetSetup.BudgetTape (W)
open E3RequestWord (Addr Outside Stable Start Result step request gridBits)
open Groups (Group)
open DecodePrecisionSchedule (queryBits)
open ScaleBounds (Bounded)
set_option maxRecDepth 12000
set_option maxHeartbeats 1850000
set_option quotPrecheck false

variable {d a : ℕ} {P : Plan d a} (Q : PulseSpace P) (size : Q.w=28)
local notation "hu" => fixedSlot d 0
local notation "finish" => phase P 7

local notation "layout₀" => Q.layout size
local notation "e₀" => Q.bank size
variable {x y : Vec (base d)}
open C7R9Network (HighRow)
open C7DeployedLayout (move push_image push_off callerAt)
open C7DeployedLayout (Fits run callerAt)
open G2WaitCommit (fullRows frontRows Before Passive)
open G2DeployedParameters (LowIdle)
open G2ExitCarrierBound (Legal)
open G2TerminalTransport (silent_stored)
open Successor (physical Frame)
open Groups (Group)

variable {p n r₀ s₀ k₀ h₀ : ℕ} (R : ReadySlots.Layout p) (fit : Fits d R.base.base)
    (eps K : ℚ) (he : 0<eps) (fs : List (List Bool)) (ts : List (Group p h₀))
    (M : C7R9Network.Program d r₀ s₀) (res : G2WaitCommit.Room d k₀ R.base.base)
    (seed : Phys p) (word : Fin n → Bool)
local notation "L" => R.base.base
local notation "gs" => frontRows ts fit M res
local notation "last" => G2WaitCommit.commit h₀ fit M res
local notation "row" => fullRows ts fit M res
local notation "live" => run L (row) eps K he fs seed word
local notation "here" => Location R fit eps K he fs (row) seed word
local notation "domain" => Legal L gs last eps K he fs seed word
local notation "pre" => Before ts res fit M eps K he fs seed word


variable {r f g s h b : ℕ} (stop : Fin a) (core : List (Group a g))
    (old : List (Group (base d) r)) (attach : Group (base d) b)
    (probe update : Group (base d) f) (finalGate : Group (base d) h) (leaf : Group (base d) s)

local notation "pr" => Q.prior size old attach
local notation "all₀" => Q.next 3 stop core (pr) probe update finalGate leaf


/-- Equality of narrow shadow cells suffices for the whole physical
shadow, including the complement outside the caller embedding. -/
theorem shadow_at (same : ∀ i : Fin (base d), i.val<Q.E → y i=x i)
    (j : Fin p) (hj : ReadySlots.Shadow R j) :
    physical fit y j=physical fit x j := by
  by_cases inRange : ∃ i, move fit i=j
  · obtain ⟨i,rfl⟩ := inRange
    have hi := (reflected R fit i hj).2
    have big : 165 ≤ base d := by have := Q.start_above;have := Q.high;have := Q.fit;unfold base;omega
    let k : Fin (base d) := ⟨i.val,hi.trans_le big⟩
    change physical fit y (callerAt fit k) = physical fit x (callerAt fit k)
    rw [physical,physical,callerAt,push_image,push_image]
    exact (C7R9Network.lower y 0 k).trans ((same k (hi.trans (by have := Q.start_above;omega))).trans
      (C7R9Network.lower x 0 k).symm)
  rw [physical,physical,push_off _ _ _ inRange,push_off _ _ _ inRange]

/-- The embedding, prior program and four query groups are all chosen
before the word. Require only the program equation for these fixed rows. -/
def Installed : Prop := ∀ z, Groups.run M.next z=Groups.run (all₀) z

variable (silent : Passive res ts) (high : HighRow M) (hk : 0<K)
    (inst : Q.Installed size M stop core old attach probe update finalGate leaf)
local notation "ask₀" => Groups.eval (Q.ask size) x
local notation "posted₀" => Groups.eval (Q.post size) (ask₀)
local notation "orbit₀" => fun u : ℕ => (E3RequestWord.step (layout₀) 1)^[u] (posted₀)
local notation "saved₀" => Groups.eval (save P) (Groups.eval (issue P) x)

include silent high hk inst

/-- Enter on the actual CALL phase. Execute the two loader passes and
all parser, parity and reversal steps, up to the first attach input.
The unary precision and padded request are derived in this run. -/
theorem request_from_call {j ℓ : ℕ} (hj : j<n) (init : Q.ReadyRow x)
    (call : x (phase P 2)=1) (inp : RequestInputs P p n j (source P) x)
    (free : ∀ k : Addr, x (e₀ k)=0) (start : here ℓ x) (before : pre ℓ) :
    here (ℓ+1) (ask₀) ∧ here (ℓ+2) (posted₀) ∧
    ∃ k,
      let X := orbit₀
      let z := X k
      let ds := E3RequestWord.padded (gridBits n) j
      Result layout₀ 1 (posted₀) (gridBits n) (queryBits p n) j k ∧
      k ≤ 12*(j+gridBits n+queryBits p n+1)^2 ∧
      ds.length=gridBits n ∧ F4EncodedPopGate.reference 1 ds 0=(Caller.request n j : ℝ) ∧
      (∀ i≤k, here (ℓ+2+i) (X i) ∧ pre (ℓ+2+i) ∧ Q.ReadyRow (X i)) ∧
      (∀ i, ℓ ≤ i → i<ℓ+2+k → domain 5 i) ∧
      z (e₀ 2)=SeedCounter.code (queryBits p n) ∧ z (e₀ 3)=F4EncodedPopGate.encode ds ∧
      (∀ i : Fin (base d), i.val<Q.E → z i=(saved₀) i) ∧
      (∀ l, ReadySlots.Shadow R l → physical fit z l=physical fit (saved₀) l) ∧
      Groups.run M.next z=Groups.eval attach z := by
  obtain ⟨f₁,low₁,run₁⟩ := Q.asks size init
  obtain ⟨f₂,raw⟩ := Q.posted size init inp free
  have first := (inst x).trans (Q.ask_next size stop core old attach probe update finalGate leaf
    init.route init.cold (free 0) (free 1) call)
  have second := (inst (ask₀)).trans (Q.post_next size stop core old attach probe update finalGate leaf
    f₁.route f₁.cold low₁ run₁)
  obtain ⟨l₁,h₁,b₁⟩ := Q.apply_row R fit eps K he fs ts M res seed word silent high hk
    init f₁ first start before
  obtain ⟨l₂,h₂,b₂⟩ := Q.apply_row R fit eps K he fs ts M res seed word silent high hk
    f₁ f₂ second h₁ b₁
  obtain ⟨k,track,cost,len,num⟩ := E3RequestWord.grid_request raw le_rfl hj
  let X := orbit₀
  have safe := track.2.2.2.2.2.2.2.2.2.2
  have ok (u) (hu₀ : u≤k) : Q.ReadyRow (X u) := by
    have pass := safe u hu₀
    exact Q.carry (Q.control_of_stable size pass.2.1) (by simpa using pass.1) f₂
  have acts (u) (hu₀ : u<k) : Groups.run M.next (X u)=X (u+1) := by
    have pass := ok u hu₀.le
    refine (inst (X u)).trans ((Q.word_next size stop core old attach probe update finalGate leaf
      pass.route pass.cold (safe u hu₀.le).2.2.2 (track.first_stop.1 u hu₀)).trans ?_)
    exact (Function.iterate_succ_apply' _ _ _).symm
  have path := Q.walk_rows R fit eps K he fs ts M res seed word silent high hk X ok acts h₂ b₂
  have kept (i : Fin (base d)) (lo : i.val<Q.E) : X k i=(saved₀) i :=
    (Q.earlier size (safe k le_rfl).2.1 i (.inl lo)).trans (Q.post_agrees size x i lo)
  have end₀ := ok k le_rfl
  refine ⟨h₁,h₂,k,track,cost,len,?_,fun u hu₀ =>
      ⟨(path u hu₀).1,(path u hu₀).2.1,ok u hu₀⟩,?_,track.outputs.1,track.outputs.2,kept,
    Q.shadow_at R fit kept,(inst _).trans (Q.attach_next size stop core old attach probe update
      finalGate leaf end₀.route end₀.cold (safe k le_rfl).2.2.2 track.first_stop.2)⟩
  · simpa [Caller.request] using num
  · intro i lo hi
    by_cases e : i=ℓ
    · exact e.symm ▸ l₁
    by_cases f : i=ℓ+1
    · exact f.symm ▸ l₂
    exact (path k le_rfl).2.2 i (by omega) hi

end
end Coconut.F4UniformMomentRun.Caller.PulseSpace

namespace Coconut.F4UniformMomentRun.Caller.PulseSpace
noncomputable section
open C7R9Tap (base)
open C7R9ReadyLayout (fixedSlot control)
open C7SameNetworkBoot (readerWidth)
open Successor (B C tag ready lane)
open PostC7BudgetSetup.BudgetTape (W)
open E3RequestWord (Addr gridBits)
open Relaxation.PrivatePC (Window Segment sources)
open Relaxation
open C7R9Network (Live HighRow)
open G2DeployedParameters (LowIdle)
open C7DeployedLayout (Fits callerAt push)
open Successor (physical exitCell)
open Groups (Group)
open DecodePrecisionSchedule (queryBits)
open ScaleBounds (Bounded)
set_option maxRecDepth 12000
set_option maxHeartbeats 1850000
set_option quotPrecheck false

variable {d a : ℕ} {P : Plan d a} (Q : PulseSpace P)
local notation "hu" => fixedSlot d 0
local notation "fin₀" => phase P 7

variable {x y : Vec (base d)}

/-- The flag and the 512 private registers have the deployed addresses,
strictly after both framed inputs and their private converter. -/
def window : Window (base d) where
  flag := Q.active
  space := Q.cell
  high := by change 205≤Q.E+Q.w;have := Q.start_above;omega
  order := by
    intro i
    change Q.E+Q.w<Q.E+Q.w+1+i.val
    omega

local notation "win" => Q.window
theorem away (j : Fin (base d)) (pos : j.val < Q.E ∨ readerWidth d ≤ j.val) :
    (win).Outside j := by
  have hi := Q.high
  have fit := Q.fit
  constructor
  · intro e
    have h : j.val=Q.E+Q.w := congrArg Fin.val e
    omega
  · rintro ⟨i,rfl⟩
    change Q.E+Q.w+1+i.val<Q.E ∨ readerWidth d≤Q.E+Q.w+1+i.val at pos
    omega

theorem port_bound (l : Fin (base d)) (port : ports P fin₀ l) : l.val<Q.E := by
  have z := Q.low
  have sep := P.separate
  have low : 206≤B := by unfold B;omega
  have hc : B+2≤C a := by unfold C;omega
  rcases port with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0<_;omega
  · change 6<_;omega
  · change 27<_;omega
  · change 28<_;omega
  · change 29<_;omega
  · change 206+W+1<_;unfold B at *;omega
  · change B+1<_;omega
  · change C a+1<_;omega
  · change C a+2+7<_;omega

structure Running (x : Vec (base d)) : Prop where
  route : OrdinaryIn P fin₀ x
  live : Live d x
  low : LowIdle d x
  dark : Dark x

theorem to_running (init : Q.ReadyRow x) : Running (P:=P) x :=
  ⟨init.route,init.live,init.low,init.dark⟩

theorem working (init : Q.ReadyRow x) (box : WaitClock.Box y)
    (kept : ∀ l, (win).Outside l → y l=x l) : Running (P:=P) y := by
  have small : Bounded 1 y := fun j => abs_le.mpr (box j)
  have start := Q.start_above
  have same : G5DeployedSetup.Outside d x y := by
    intro i hi
    apply kept i
    exact Q.away i (hi.imp_left (fun l => l.trans_le ((Nat.le_add_right B 2).trans Q.low_bank)))
  have reserved : G5DeployedSetup.Reserved x := by
    intro i hi
    rcases hi with h|h
    · have eq : i=fixedSlot d 6 := Fin.ext h
      rw [if_pos h,eq,init.route.six_on]
    · have eq : i=exitCell d := Fin.ext h
      rw [if_neg (show i.val≠6 by omega),eq,init.dark.2.2.1]
  obtain ⟨live₀,low₀,_⟩ := G5DeployedSetup.outside_safe same init.live init.low reserved small
  have ctrl (l : Fin (base d)) (hl : ports P fin₀ l) : y l=x l :=
    kept l (Q.away l (.inl (Q.port_bound l hl)))
  have off (l : Fin (base d)) (hl : l.val≤205) : y l=x l :=
    kept l (Q.away l (.inl (by omega)))
  refine ⟨?_,live₀,low₀,?_,?_,?_,?_⟩
  · have h₀ := init.route
    exact ⟨(ctrl _ (.inl rfl)).trans h₀.one,(ctrl _ (by simp [ports])).trans h₀.six_on,small,
      (ctrl _ (by simp [ports])).trans h₀.c,(ctrl _ (by simp [ports])).trans h₀.r₀,
      (ctrl _ (by simp [ports])).trans h₀.j,(ctrl _ (by simp [ports])).trans h₀.outer,
      (ctrl _ (by simp [ports])).trans h₀.sent,(ctrl _ (by simp [ports])).trans h₀.copied,
      (ctrl _ (by simp [ports])).trans h₀.before_end⟩
  · exact (off _ (show 21≤205 by decide)).trans init.dark.1
  · exact (off _ (show 24≤205 by decide)).trans init.dark.2.1
  · exact (off _ (show 205≤205 by decide)).trans init.dark.2.2.1
  · exact (off _ (show 22≤205 by decide)).trans init.dark.2.2.2

variable (size : Q.w=28)
variable (p G : ℕ) (eps K : ℚ)
local notation "e₀" => Q.bank size
def attachGate := PrivatePC.attach Q.cell Q.active (sources (d:=d) (e₀ 2) (e₀ 3)) p
def firstGate : Group (base d) 13146 := ((win).blocks p G eps K)[0]'(by exact Nat.zero_lt_succ _)
def secondGate : Group (base d) 13146 := ((win).blocks p G eps K)[1]'(by exact Nat.lt_succ_self 1)
theorem blocks : (win).blocks p G eps K = [Q.firstGate p G eps K,Q.secondGate p G eps K] := rfl

end
end Coconut.F4UniformMomentRun.Caller.PulseSpace

namespace Coconut.F4UniformMomentRun.Caller.PulseSpace
noncomputable section
open C7R9Tap (base)
open C7R9ReadyLayout (fixedSlot control)
open C7SameNetworkBoot (readerWidth)
open Successor (B C tag ready lane)
open PostC7BudgetSetup.BudgetTape (W)
open E3RequestWord (Addr gridBits)
open Relaxation.PrivatePC (Window Segment sources)
open Relaxation
open C7R9Network (Live HighRow)
open G2DeployedParameters (LowIdle)
open C7DeployedLayout (Fits callerAt push)
open Successor (physical exitCell)
open Groups (Group)
open DecodePrecisionSchedule (queryBits)
open ScaleBounds (Bounded)
set_option maxRecDepth 12000
set_option maxHeartbeats 1850000
set_option quotPrecheck false

variable {d a : ℕ} {P : Plan d a} (Q : PulseSpace P) (size : Q.w=28)
local notation "hu" => fixedSlot d 0
local notation "fin₀" => phase P 7

local notation "layout₀" => Q.layout size
local notation "e₀" => Q.bank size
variable {x y : Vec (base d)}
open C7DeployedLayout (Fits run callerAt)
open G2WaitCommit (fullRows frontRows Before Passive)
open G2DeployedParameters (LowIdle)
open G2ExitCarrierBound (Legal)
open G2TerminalTransport (silent_stored)
open Successor (physical Frame)
open Groups (Group)

variable {p n r₀ s₀ k₀ h₀ : ℕ} (R : ReadySlots.Layout p) (fit : Fits d R.base.base)
    (eps K : ℚ) (he : 0<eps) (fs : List (List Bool)) (ts : List (Group p h₀))
    (M : C7R9Network.Program d r₀ s₀) (res : G2WaitCommit.Room d k₀ R.base.base)
    (seed : Phys p) (word : Fin n → Bool)
local notation "L" => R.base.base
local notation "gs" => frontRows ts fit M res
local notation "last" => G2WaitCommit.commit h₀ fit M res
local notation "row" => fullRows ts fit M res
local notation "live" => run L (row) eps K he fs seed word
local notation "here" => Location R fit eps K he fs (row) seed word
local notation "domain" => Legal L gs last eps K he fs seed word
local notation "pre" => Before ts res fit M eps K he fs seed word



open G5SharpLoadTime (waitCount)
open Relaxation.StackStart
variable {r g s : ℕ} (stop : Fin a) (core : List (Group a g))
    (old : List (Group (base d) r)) (leaf : Group (base d) s)
local notation "win" => Q.window
local notation "G₀" => (ts.length+G2DeployedParameters.groups M)
local notation "src" => sources (d:=d) (e₀ 2) (e₀ 3)
local notation "probe₀" => Q.firstGate p G₀ eps K
local notation "update₀" => Q.secondGate p G₀ eps K
local notation "attach₀" => Q.attachGate size p
local notation "final₀" => PrivatePC.finish R fit Q.cell
local notation "code₀" => Q.prior size old attach₀
local notation "net₀" => Q.next 3 stop core (code₀) probe₀ update₀ final₀ leaf
local notation "running" => Running (P:=P)
local notation "wired" => Q.Installed size M stop core old attach₀ probe₀ update₀ final₀ leaf
local notation "Y" => (win).atTick p G₀ eps K src
local notation "V₀" => (win).during p G₀ eps K src
local notation "feed" => push (Seal.place R fit)
local notation "saved₀" => Groups.eval (save P) (Groups.eval (issue P) x)

include he in
theorem boot_words {j : ℕ} (hn : R.base.base.shadowCount=96) (hj : j<n)
    (hk : BosBounds.GainBudget eps K) (init : Q.ReadyRow y)
    (timer : y (e₀ 2)=SeedCounter.code (queryBits p n))
    (bits : y (e₀ 3)=F4EncodedPopGate.encode (E3RequestWord.padded (gridBits n) j)) :
    ∃ k, Segment R fit win (e₀ 2) (e₀ 3) G₀ n j eps K y k := by
  have bound := Successor.physical_box fit init.route.box
  have phys : physical fit y=feed y := same_embedding R fit _ (fun _ => rfl) y
  rw [phys] at bound
  exact PrivatePC.prepare R fit win (e₀ 2) (e₀ 3) G₀ n j eps K y hn hj he hk
    init.route.one timer bits (fun i _ => abs_le.mp (bound i))

variable {j k : ℕ}

theorem during_ready (seg : Segment R fit win (e₀ 2) (e₀ 3) G₀ n j eps K y k)
    (init : Q.ReadyRow y) {i : ℕ} (hi : i≤k) :
    running (Y y i) :=
  Q.working init (seg.boxed (fun l => abs_le.mp (init.route.box l)) i hi 0 (by decide))
    (seg.hold i 0).2

theorem actual_pulse (seg : Segment R fit win (e₀ 2) (e₀ 3) G₀ n j eps K y k)
    (inst : wired) (init : Q.ReadyRow y) (i : ℕ) (hi : i<k) :
    Groups.run M.next (Y y i) = Y y (i+1) := by
  have start₀ : running (Y y i) :=
    Q.working init (seg.boxed (fun l => abs_le.mp (init.route.box l)) i hi.le 0 (by decide))
      (seg.hold i 0).2
  have locked (l : Fin (base d)) (hl : Q.lock l) :
      Groups.eval probe₀ (Y y i) l=Y y i l := by
    change V₀ y i 1 l=V₀ y i 0 l
    rcases hl with outer|rfl|rfl
    · have out := Q.away l (.inl (Q.port_bound l outer))
      exact ((seg.hold i 1).2 l out).trans ((seg.hold i 0).2 l out).symm
    · exact (seg.hold i 1).1.trans (seg.hold i 0).1.symm
    · exact (seg.strict i hi 1 (by decide)).trans (seg.strict i hi 0 (by decide)).symm
  have gate := Q.fire_held 3 stop core (code₀) probe₀ update₀ final₀ leaf start₀.route
    (seg.hold i 0).1 (seg.strict i hi 0 (by decide)) locked
  refine (inst _).trans (gate.trans ?_)
  exact (Function.iterate_succ_apply' (Groups.run ((win).blocks p G₀ eps K)) i _).symm

theorem end_write (seg : Segment R fit win (e₀ 2) (e₀ 3) G₀ n j eps K y k)
    (inst : wired) (init : Q.ReadyRow y)
    (saved : ∀ l, ReadySlots.Shadow R l → physical fit y l=physical fit (saved₀) l) :
    ∃ v : Vec p, ReadyNetwork.Prepared R (waitCount p n) v ∧
      StoredMagnitude R v G₀ (waitCount p n) eps K n j ∧
      physical fit (Groups.run M.next (Y y k))=ReadyReset.reset R v ∧
      (∀ l, ReadySlots.Shadow R l → v l=physical fit (saved₀) l) ∧
      (∀ l : Fin (base d), 205≤l.val → Groups.run M.next (Y y k) l=0) := by
  have last₀ : running (Y y k) :=
    Q.working init (seg.boxed (fun l => abs_le.mp (init.route.box l)) k le_rfl 0 (by decide))
      seg.late.2.2
  obtain ⟨v,prep,mag,write,shadow₀⟩ := seg.result
  have fromSave (l : Fin p) (hl : ReadySlots.Shadow R l) : v l=physical fit (saved₀) l := by
    have emb : physical fit y=feed y := same_embedding R fit _ (fun _ => rfl) y
    exact (shadow₀ l hl).trans ((congrFun emb.symm l).trans (saved l hl))
  have done := Q.close_reset R fit 3 stop core (code₀) probe₀ update₀ final₀ leaf
    last₀.route seg.late.1 seg.late.2.1 (Seal.place R fit) (fun _ => rfl) x prep mag write fromSave
  rw [inst (Y y k)]
  refine ⟨v,prep,done.2.2.1,done.1,fromSave,?_⟩
  rw [Q.close 3 stop core (code₀) probe₀ update₀ final₀ leaf last₀.route seg.late.1 seg.late.2.1]
  exact seg.clean

end
end Coconut.F4UniformMomentRun.Caller.PulseSpace

namespace Coconut.F4UniformMomentRun.Caller.PulseSpace
noncomputable section
open C7R9Tap (base)
open C7R9ReadyLayout (fixedSlot control)
open C7SameNetworkBoot (readerWidth)
open Successor (B C tag ready lane)
open PostC7BudgetSetup.BudgetTape (W)
open E3RequestWord (Addr gridBits)
open Relaxation.PrivatePC (Window Segment sources)
open Relaxation
open C7R9Network (Live HighRow)
open G2DeployedParameters (LowIdle)
open C7DeployedLayout (Fits callerAt push)
open Successor (physical exitCell)
open Groups (Group)
open DecodePrecisionSchedule (queryBits)
open ScaleBounds (Bounded)
set_option maxRecDepth 12000
set_option maxHeartbeats 1850000
set_option quotPrecheck false

variable {d a : ℕ} {P : Plan d a} (Q : PulseSpace P) (size : Q.w=28)
local notation "hu" => fixedSlot d 0
local notation "fin₀" => phase P 7

local notation "layout₀" => Q.layout size
local notation "e₀" => Q.bank size
variable {x y : Vec (base d)}
open C7DeployedLayout (Fits run callerAt)
open G2WaitCommit (fullRows frontRows Before Passive)
open G2DeployedParameters (LowIdle)
open G2ExitCarrierBound (Legal)
open G2TerminalTransport (silent_stored)
open Successor (physical Frame)
open Groups (Group)

variable {p n r₀ s₀ k₀ h₀ : ℕ} (R : ReadySlots.Layout p) (fit : Fits d R.base.base)
    (eps K : ℚ) (he : 0<eps) (fs : List (List Bool)) (ts : List (Group p h₀))
    (M : C7R9Network.Program d r₀ s₀) (res : G2WaitCommit.Room d k₀ R.base.base)
    (seed : Phys p) (word : Fin n → Bool)
local notation "L" => R.base.base
local notation "gs" => frontRows ts fit M res
local notation "last" => G2WaitCommit.commit h₀ fit M res
local notation "row" => fullRows ts fit M res
local notation "live" => run L (row) eps K he fs seed word
local notation "here" => Location R fit eps K he fs (row) seed word
local notation "domain" => Legal L gs last eps K he fs seed word
local notation "pre" => Before ts res fit M eps K he fs seed word



open G5SharpLoadTime
open Relaxation.StackStart
variable {r g s : ℕ} (stop : Fin a) (core : List (Group a g))
    (old : List (Group (base d) r)) (leaf : Group (base d) s)
local notation "win" => Q.window
local notation "G₀" => (ts.length+G2DeployedParameters.groups M)
local notation "src" => sources (d:=d) (e₀ 2) (e₀ 3)
local notation "probe₀" => Q.firstGate p G₀ eps K
local notation "update₀" => Q.secondGate p G₀ eps K
local notation "attach₀" => Q.attachGate size p
local notation "final₀" => PrivatePC.finish R fit Q.cell
local notation "code₀" => Q.prior size old attach₀
local notation "net₀" => Q.next 3 stop core (code₀) probe₀ update₀ final₀ leaf
local notation "running" => Running (P:=P)
local notation "wired" => Q.Installed size M stop core old attach₀ probe₀ update₀ final₀ leaf
local notation "Y" => (win).atTick p G₀ eps K src
local notation "V₀" => (win).during p G₀ eps K src
local notation "feed" => push (Seal.place R fit)
local notation "saved₀" => Groups.eval (save P) (Groups.eval (issue P) x)

variable (silent : Passive res ts) (high : HighRow M) (hk : BosBounds.GainBudget eps K)
include silent high hk

theorem advance {ℓ : ℕ} (inlet : running x) (target : running y)
    (edge : Groups.run M.next x=y) (start : here ℓ x) (before : pre ℓ) :
    domain 5 ℓ ∧ here (ℓ+1) y ∧ pre (ℓ+1) := by
  have fr := idle_frame R fit target.live target.route.one
  have out := target.dark
  rw [←edge] at fr out
  have reached := actual_action R fit eps K he fs ts M res seed word silent high hk.1
    start before inlet.route.one inlet.live inlet.low inlet.dark fr out
  rw [edge] at reached
  exact reached



/-- The initial copy and each pulse occur on one physical continuation.
The first HALT input is included. The seal is charged separately. -/
theorem to_halt (inst : wired) {j k ℓ : ℕ}
    (seg : Segment R fit win (e₀ 2) (e₀ 3) G₀ n j eps K y k)
    (init : Q.ReadyRow y) (start : here ℓ y) (before : pre ℓ)
    (boot : Groups.run M.next y=Groups.eval attach₀ y) :
    ∀ i≤k, here (ℓ+1+i) (Y y i) ∧ pre (ℓ+1+i) ∧ running (Y y i) ∧
      (∀ u, ℓ≤u → u<ℓ+1+i → domain 5 u) := by
  have valid (i : ℕ) (hi : i≤k) : running (Y y i) :=
    Q.during_ready size R fit eps K ts M seg init hi
  intro i hi
  induction i with
  | zero =>
    have b : Groups.run M.next y=Y y 0 := boot
    obtain ⟨paid,hit,next₀⟩ := advance (P:=P) R fit eps K he fs ts M res seed word silent high hk
      (Q.to_running init) (valid 0 hi) b start before
    exact ⟨hit,next₀,valid _ hi,fun u lo up => by rw [show u=ℓ by omega];exact paid⟩
  | succ i ih =>
    obtain ⟨loc,prev,ready,bill⟩ := ih (by omega)
    have step := Q.actual_pulse size R fit eps K ts M stop core old leaf seg inst init i hi
    obtain ⟨paid,hit,next₀⟩ := advance (P:=P) R fit eps K he fs ts M res seed word silent high hk
      ready (valid _ hi) step loc prev
    refine ⟨hit,next₀,valid _ hi,?_⟩
    intro u lo up
    rcases (show u≤ℓ+1+i by omega).eq_or_lt with rfl|lt
    · exact paid
    exact bill u lo lt

/-- One preinstalled query engine. Only the reached CALL input is given.
The returned value, shadow and normalized HALT row are all from that input;
no private trace, digit list, magnitude, clock seed or reset state is supplied. -/
theorem prepare_call (inst : wired) {j ℓ : ℕ} (count : R.base.base.shadowCount=96) (hj : j<n)
    (init : Q.ReadyRow x) (call : x (phase P 2)=1)
    (inp : RequestInputs P p n j (source P) x)
    (free : ∀ k : Addr, x (e₀ k)=0) (start : here ℓ x) (before : pre ℓ) :
    ∃ (b k : ℕ) (z : Vec (base d)) (v : Vec p),
      let haltAt := ℓ+2+b+1+k
      let m := waitCount p n
      b ≤ 12*(j+gridBits n+queryBits p n+1)^2 ∧
      k+2 ≤ rootTerms p n*(rootBits p n+1)*(20*(n+2)) ∧
      here haltAt z ∧ pre haltAt ∧ running z ∧
      z Q.active=1 ∧ z (Q.cell 106)=1 ∧
      (∀ u, ℓ≤u → u<haltAt → domain 5 u) ∧
      ReadyNetwork.Prepared R m v ∧ StoredMagnitude R v G₀ m eps K n j ∧
      physical fit (Groups.run M.next z)=ReadyReset.reset R v ∧
      (∀ l, ReadySlots.Shadow R l → v l=physical fit (saved₀) l) ∧
      (∀ l : Fin (base d), 205≤l.val → Groups.run M.next z l=0) := by
  obtain ⟨_,_,b,_,bd,_,_,rows,bill,timer,tape,_,shadow₀,boot⟩ :=
    Q.request_from_call size R fit eps K he fs ts M res seed word stop core old attach₀
      probe₀ update₀ final₀ leaf silent high hk.1 inst hj init call inp free start before
  obtain ⟨cur,prior₀,state⟩ := rows b le_rfl
  obtain ⟨k,seg⟩ := Q.boot_words size R fit eps K he ts M count hj hk state timer tape
  obtain ⟨loc,hist,active,paid⟩ := Q.to_halt size R fit eps K he fs ts M res seed word stop core old leaf
    silent high hk inst seg state cur prior₀ boot k le_rfl
  obtain ⟨v,ready,mag,eq,saved,cleared⟩ :=
    Q.end_write size R fit eps K ts M stop core old leaf seg inst state shadow₀
  refine ⟨b,k,_,v,bd,?_,loc,hist,active,seg.late.1,seg.late.2.1,?_,ready,mag,eq,saved,cleared⟩
  · simpa only [Nat.one_mul,Nat.mul_one] using seg.fee 1
  intro u lo hi
  by_cases lt : u<ℓ+2+b
  · exact bill u lo lt
  exact paid u (by omega) hi

end
end Coconut.F4UniformMomentRun.Caller.PulseSpace

namespace Coconut.F4UniformMomentRun.Caller.PulseSpace
noncomputable section
open C7R9Tap (base)
open C7R9ReadyLayout (fixedSlot control)
open C7SameNetworkBoot (readerWidth)
open Successor (B C tag ready lane)
open PostC7BudgetSetup.BudgetTape (W)
open E3RequestWord (Addr gridBits)
open Relaxation.PrivatePC (Window Segment sources)
open Relaxation
open C7R9Network (Live HighRow)
open G2DeployedParameters (LowIdle)
open C7DeployedLayout (Fits callerAt push)
open Successor (physical exitCell)
open Groups (Group)
open DecodePrecisionSchedule (queryBits)
open ScaleBounds (Bounded)
set_option maxRecDepth 12000
set_option maxHeartbeats 1850000
set_option quotPrecheck false

variable {d a : ℕ} {P : Plan d a} (Q : PulseSpace P) (size : Q.w=28)
local notation "hu" => fixedSlot d 0
local notation "fin₀" => phase P 7

local notation "layout₀" => Q.layout size
local notation "e₀" => Q.bank size
variable {x y : Vec (base d)}

open G3SetupTape (stopPort rows)
open G5DeployedSetup.Effective (caller_depth table_depth)
variable {p r s : ℕ} (R : ReadySlots.Layout p) (fit : Fits d R.base.base)
    (G : ℕ) (eps K : ℚ)
    (old : List (Group (base d) r)) (leaf : Group (base d) s)
local notation "input₀" => Q.attachGate size p
local notation "probe₀" => Q.firstGate p G eps K
local notation "update₀" => Q.secondGate p G eps K
local notation "final₀" => PrivatePC.finish R fit Q.cell
local notation "prior₀" => Q.prior size old input₀

def later := completion (phase P 7) (Q.arms prior₀ probe₀ update₀ final₀) leaf

theorem later_length :
    (Q.later size R fit G eps K old leaf).length = max 2 old.length := by
  simp only [later,completion,arms,prior,wordRows,loadRows,loop,Router.depth,
    E3RequestWord.groups_length,List.length_cons,List.length_nil]
  omega

end
end Coconut.F4UniformMomentRun.Caller.PulseSpace

namespace Coconut.F4UniformMomentRun.Caller.PulseSpace
noncomputable section
open C7R9Tap (base)
open G3SetupTape (stopPort rows)
open G5DeployedSetup.Effective (caller_depth table_depth)
open Groups (Group)
open C7DeployedLayout (Fits)
open Relaxation
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000
set_option quotPrecheck false
variable {d p r s : ℕ} {P : Plan d G3SetupTape.a} (Q : PulseSpace P) (size : Q.w=28)
    (R : ReadySlots.Layout p) (fit : Fits d R.base.base) (G : ℕ) (eps K : ℚ)
    (old : List (Group (base d) r)) (leaf : Group (base d) s)

def engine := route P 3 (G5DeployedSetup.fullTable (Successor.capacity (space P)) stopPort rows
  (Successor.table (space P) (Q.later size R fit G eps K old leaf)))

theorem engine_length :
    (Q.engine size R fit G eps K old leaf).length=max 10 old.length := by
  change (route P 3 (G5DeployedSetup.fullTable (Successor.capacity (space P)) stopPort rows
    (Successor.table (space P) (Q.later size R fit G eps K old leaf)))).length=_
  simp only [route,gate3,gate4,Router.depth,table_depth,Successor.depth,later_length,
    List.length_singleton]
  omega

end
end Coconut.F4UniformMomentRun.Caller.PulseSpace

namespace Coconut.F4UniformMomentRun.Caller.PulseSpace
noncomputable section
open C7R9Tap (base)
open C7DeployedLayout (Fits)
open Groups (Group)
open G3SetupTape (stopPort rows)
open Relaxation
set_option maxRecDepth 16000
set_option maxHeartbeats 320000
set_option quotPrecheck false

variable {q h r s p u : ℕ} (D : C7R6SearchBank.Ports q) (work : List (Group q h)) (m : ℕ)
local notation "d" => (C7R4CommonRead.w m q+4)
variable {P : Plan (C7R4CommonRead.w m q+4) G3SetupTape.a}
    (Q : PulseSpace P) (size : Q.w=28)
    (R : ReadySlots.Layout p) (fit : Fits (C7R4CommonRead.w m q+4) R.base.base)
    (eps K : ℚ) (ts : List (Group p u))
    (old : List (Group (base (C7R4CommonRead.w m q+4)) r)) (leaf : Group (base (C7R4CommonRead.w m q+4)) s)

def fullDepth := ts.length + ((C7R4CommonRead.table m work D.archive).length + 11 + max 10 old.length)
local notation "G" => fullDepth D work m ts old
local notation "next₀" => Q.engine size R fit G eps K old leaf
local notation "M" => C7R9Handoff.program D work m (next₀)
local notation "actual" => (ts.length+G2DeployedParameters.groups (M))

/-- Choose G before constructing the private query weights. The same
G is recovered by counting the actual padded groups of this program. -/
theorem mounted :
    actual=G ∧
    Q.Installed size (M) stopPort rows old (Q.attachGate size p)
      (Q.firstGate p actual eps K) (Q.secondGate p actual eps K)
      (PrivatePC.finish R fit Q.cell) leaf := by
  have depth : actual=G := by
    rw [G5DeployedSetup.Effective.caller_depth,Q.engine_length]
    rfl
  refine ⟨depth,?_⟩
  intro z
  simp only [depth]
  simp only [C7R9Handoff.program,engine,later,next,exitNext,exitArm]

end
end Coconut.F4UniformMomentRun.Caller.PulseSpace

namespace Coconut.F4UniformMomentRun.Caller.PulseSpace
noncomputable section
open C7DeployedLayout (Fits run)
open G2WaitCommit
open G2DeployedParameters (config groups gain Costs gain_bos)
open G2ExitCarrierBound (Legal)
open C7R9Tap (base)
open C7R9ReadyLayout (fixedSlot)
open C7R6StackTable (Program)
open C7R7BinaryPublish (nativeBody radius rawWidth)
open G3SetupTape (stopPort)
open G5SharpLoadTime (waitCount rootTerms rootBits)
open C7R7Loader (publicationCoefficient)
open C7R6ThresholdProgram (program)
open C7R7ThresholdNative (entry inputPort outputPort)
open DecodePrecisionSchedule (queryBits)
open ScaleBounds (Bounded)
open Groups (Group)
open Successor (physical)
set_option maxRecDepth 16000
set_option maxHeartbeats 320000
set_option quotPrecheck false

variable {q k : ℕ} (prog : Program q 2 k) (st : Fin q) (pin pout : Fin k)
local notation "body" => nativeBody prog st pin pout
local notation "ops" => C7R8Retire.rows body radius
local notation "bus" => C7R6Recirculate.ports body


/-- The same program is chosen for every input, including the caller,
the private pulse engine, the G.3 writer and the decoder continuation.
After receiving an actual CALL, first expose the computed lengths.
Only then is the bound on the actual CAPTURE position used. -/
def Answers : Prop :=
  ∀ (m r s : ℕ) (P : Plan (rawWidth q k m+4) G3SetupTape.a) (Q : PulseSpace P)
    (size : Q.w=28) (old : List (Group (base (rawWidth q k m+4)) r))
    (leaf : Group (base (rawWidth q k m+4)) s)
    {p : ℕ} (R : ReadySlots.Layout p) (fit : Fits (rawWidth q k m+4) R.base.base)
    {u N : ℕ} (ts : List (Group p u)) (res : Room (rawWidth q k m+4) N R.base.base)
    (eps : ℚ) (he : 0<eps) (costs : Costs), Passive res ts →
    let K : ℚ := gain eps
    let G := fullDepth bus ops m ts old
    let later₀ := Q.later size R fit G eps K old leaf
    let next := Q.engine size R fit G eps K old leaf
    let M := C7R9Handoff.program bus ops m next
    let fixedCosts := G5DeployedSetup.reserveSetup costs p (ts.length+groups M) eps
    let params := config fixedCosts p (ts.length+groups M) eps
    let fs := params.payloads
    let gs := frontRows ts fit M res
    let last := G2WaitCommit.commit u fit M res
    let full := fullRows ts fit M res
    ts.length+groups M=G ∧ Fixed ts res fit M eps he fixedCosts ∧
    ∀ (n : ℕ) (word : Fin n → Bool),
      ∃ t b c xs ys,
        Publication (m:=m) ts res bus ops next fit eps K he fs 0 0 word rfl
          publicationCoefficient t b c xs ys ∧
        Continuation (m:=m) ts res bus ops next fit eps K he fs 0 word rfl t b c xs ys ∧
        t+1 ≤ ConstantParserPrefixCost.parserTicks fs + publicationCoefficient*C7R5Sizes.L (n+2)^5 ∧
        (n=0 → G5DeployedSetup.OnWait.Bypass (D:=bus) (work:=ops) (m:=m) (code:=next)
          (fit:=fit) (eps:=eps) (K:=K) (hp:=he) params (start:=0) (raw:=word)
          (t:=t) (b:=b) (c:=c) (v:=xs) (z:=ys) ts res) ∧
        (0<n → Copied (D:=bus) (work:=ops) (m:=m) P 3 later₀ (fit:=fit)
          (eps:=eps) (K:=K) (hp:=he) params (start:=0) (raw:=word)
          (t:=t) (b:=b) (c:=c) (v:=xs) (z:=ys) ts res) ∧
        (R.base.base.shadowCount=96 →
         Accounting (m:=m) R ts res bus ops next fit fs publicationCoefficient →
         ∀ (j ℓ : ℕ), j<n → t+2≤ℓ →
          (∀ i, t+2 ≤ i → i<ℓ → Legal R.base.base gs last eps K he fs 0 word 5 i) →
          Before ts res fit M eps K he fs 0 word ℓ →
          ∀ x, Location R fit eps K he fs full 0 word ℓ x → Q.ReadyRow x →
            x (phase P 2)=1 → RequestInputs P p n j (source P) x →
            (∀ i, x (Q.bank size i)=0) →
            ∀ ds, x (source P ⟨1,by omega⟩)=Stack.encode ds →
            ∃ (w a : ℕ) (v : Vec p),
              let i := ℓ+2+w+1+a+1
              let wait := waitCount p n
              w ≤ 12*(j+E3RequestWord.gridBits n+queryBits p n+1)^2 ∧
              a+2 ≤ rootTerms p n*(rootBits p n+1)*(20*(n+2)) ∧
              ReadyNetwork.Prepared R wait v ∧
              (∃ scalar : ℝ, 0<scalar ∧ (run R.base.base full eps K he fs 0 word i).hidden =
                scalar • pair (ReadyReset.reset R v)) ∧
              Before ts res fit M eps K he fs 0 word i ∧
              (∀ l, t+2 ≤ l → l < i → Legal R.base.base gs last eps K he fs 0 word 5 l) ∧
              (n+2+(i+(wait+1)) ≤ Bus.horizon params.sigma n →
                Delivered P R fit eps K he fs ts M res 0 word (t+2) i wait j params.sigma v x 3 ds))

theorem answer_of (src : RawCopy prog st pin pout)
    (early₀ : RecoveryPrefix prog st pin pout) : Answers prog st pin pout := by
  intro m r s P Q size old leaf p R fit u N ts res eps he costs silent
    K G later₀ next M fixedCosts params fs gs last full
  have hk : BosBounds.GainBudget eps K := gain_bos eps he
  obtain ⟨depth,inst⟩ := mounted bus ops m Q size R fit eps K ts old leaf
  obtain ⟨fixed,load₀⟩ := src m P later₀ R.base.base fit ts res eps he costs silent
  refine ⟨depth,fixed,?_⟩
  intro n word
  obtain ⟨t,b,c,xs,ys,pub,cont,clock,empty,copy⟩ := load₀ 0 0 n word
  refine ⟨t,b,c,xs,ys,pub,cont,clock,empty,copy,?_⟩
  intro count budget j ℓ hj le paid before x start init call inp free ds tail
  have high : C7R9Network.HighRow M := C7R9Handoff.high bus ops m next
  obtain ⟨w,a,z,v,fee,rate,atSeal,prev,hot,_,_,bill,ready,mag,write,held,_⟩ :=
    Q.prepare_call size R fit eps K he fs ts M res 0 word stopPort G3SetupTape.rows old leaf
      silent high hk inst count hj init call inp free start before
  have packed := unchanged P R fit (pack P R fit x) held
  obtain ⟨closing,⟨scale,pos,row⟩,next₁⟩ := reset_action P R fit eps K he fs ts M res 0 word
    silent high hk.1 atSeal prev hot.route.one hot.live hot.low hot.dark ready packed write
  let i := ℓ+2+w+1+a+1
  have ledger (l : ℕ) (lo : t+2 ≤ l) (hi : l < i) : Legal R.base.base gs last eps K he fs 0 word 5 l := by
    by_cases h : l<ℓ
    · exact paid l lo h
    rcases (show l≤ℓ+2+w+1+a by unfold i at hi;omega).eq_or_lt with rfl|lt
    · exact closing
    exact bill l (by omega) lt
  refine ⟨w,a,v,fee,rate,ready,⟨scale,pos,row⟩,next₁,ledger,?_⟩
  intro time
  have early := (early₀ m _ next fit ts res silent eps K he hk.1 fs rfl
    0 0 n word t b c xs ys pub).2
  have ev := publication_magnitude (m:=m) R ts res bus ops next fit eps K he fs 0 word
    hk silent pub budget (show t+2 ≤ i by unfold i;omega) early ledger ready pos row hj mag
  let other := G5DeployedSetup.fullTable (Successor.capacity (space P)) stopPort G3SetupTape.rows
    (Successor.table (space P) later₀)
  have program_eq (w : Vec (base (rawWidth q k m+4))) :
      Groups.run M.next w = Groups.run (route P 3 other) w := by
    simp only [M,C7R9Handoff.program,next,engine,other,later₀]
  exact certified_return P R fit eps K he fs ts M res 0 word hk hj time v ready pos row ev
    x init.route.one init.route.box 3 ds tail silent high other program_eq held

theorem answer_from_word : Answers program entry inputPort outputPort :=
  answer_of program entry inputPort outputPort copy_from_word through_release

end
end Coconut.F4UniformMomentRun.Caller.PulseSpace

namespace Coconut.F4UniformMomentRun.Caller.PulseSpace
noncomputable section
open C7R9Tap (base)
open C7R9ReadyLayout (fixedSlot control)
open C7SameNetworkBoot (readerWidth)
open Successor (B C tag ready lane)
open PostC7BudgetSetup.BudgetTape (W)
open E3RequestWord (Addr gridBits)
open Relaxation.PrivatePC (Window Segment sources)
open Relaxation
open C7R9Network (Live HighRow)
open G2DeployedParameters (LowIdle)
open C7DeployedLayout (Fits callerAt push)
open Successor (physical exitCell)
open Groups (Group)
open DecodePrecisionSchedule (queryBits)
open ScaleBounds (Bounded)
set_option maxRecDepth 12000
set_option maxHeartbeats 1850000
set_option quotPrecheck false

variable {d a : ℕ} {P : Plan d a} (Q : PulseSpace P) (size : Q.w=28)
local notation "hu" => fixedSlot d 0
local notation "fin₀" => phase P 7

local notation "layout₀" => Q.layout size
local notation "e₀" => Q.bank size
variable {x y : Vec (base d)}
open C7DeployedLayout (Fits run callerAt)
open G2WaitCommit (fullRows frontRows Before Passive)
open G2DeployedParameters (LowIdle)
open G2ExitCarrierBound (Legal)
open G2TerminalTransport (silent_stored)
open Successor (physical Frame)
open Groups (Group)

variable {p n r₀ s₀ k₀ h₀ : ℕ} (R : ReadySlots.Layout p) (fit : Fits d R.base.base)
    (eps K : ℚ) (he : 0<eps) (fs : List (List Bool)) (ts : List (Group p h₀))
    (M : C7R9Network.Program d r₀ s₀) (res : G2WaitCommit.Room d k₀ R.base.base)
    (seed : Phys p) (word : Fin n → Bool)
local notation "L" => R.base.base
local notation "gs" => frontRows ts fit M res
local notation "last" => G2WaitCommit.commit h₀ fit M res
local notation "row" => fullRows ts fit M res
local notation "live" => run L (row) eps K he fs seed word
local notation "here" => Location R fit eps K he fs (row) seed word
local notation "domain" => Legal L gs last eps K he fs seed word
local notation "pre" => Before ts res fit M eps K he fs seed word



open G5SharpLoadTime
open Relaxation.StackStart
variable {r g s : ℕ} (stop : Fin a) (core : List (Group a g))
    (old : List (Group (base d) r)) (leaf : Group (base d) s)
local notation "win" => Q.window
local notation "G₀" => (ts.length+G2DeployedParameters.groups M)
local notation "src" => sources (d:=d) (e₀ 2) (e₀ 3)
local notation "probe₀" => Q.firstGate p G₀ eps K
local notation "update₀" => Q.secondGate p G₀ eps K
local notation "attach₀" => Q.attachGate size p
local notation "final₀" => PrivatePC.finish R fit Q.cell
local notation "code₀" => Q.prior size old attach₀
local notation "net₀" => Q.next 3 stop core (code₀) probe₀ update₀ final₀ leaf
local notation "running" => Running (P:=P)
local notation "wired" => Q.Installed size M stop core old attach₀ probe₀ update₀ final₀ leaf
local notation "Y" => (win).atTick p G₀ eps K src
local notation "V₀" => (win).during p G₀ eps K src
local notation "feed" => push (Seal.place R fit)
local notation "saved₀" => Groups.eval (save P) (Groups.eval (issue P) x)


/-- Exactly the control lines to leave untouched until the last group
of an ordinary instruction. The last group may call the query engine. -/
def guards (l : Fin (base d)) : Prop :=
  (ports P fin₀ l ∨ l=Q.active) ∨ l=e₀ 0 ∨ l=e₀ 1 ∨ l=phase P 2

theorem work_next {z : Vec (base d)} (inst : wired) (row₀ : Q.ReadyRow x)
    (wait₀ : x (e₀ 0)=0) (wait₁ : x (e₀ 1)=0) (off : x (phase P 2)=0)
    (path : Protected (Q.guards size) old x z) :
    Groups.run M.next x=z := by
  have unit : Q.guards size hu := Or.inl (Or.inl (Or.inl rfl))
  have u := row₀.route.one
  have b := row₀.route.box
  have h₀ := path.left [Q.ask size] unit (.inr (.inr (.inr rfl))) u off b
  have h₁ := h₀.left [Q.post size] unit (.inr (.inr (.inl rfl))) u wait₁ b
  have h₂ := h₁.left (Q.wordRows size attach₀) unit (.inr (.inl rfl)) u wait₀ b
  exact (inst _).trans (Q.off 3 stop core (code₀) probe₀ update₀ final₀ leaf row₀.route
    row₀.cold ⟨fun j hj => h₂.prior j (.inl hj),h₂.out⟩)

variable (silent : Passive res ts) (high : HighRow M) (hk : BosBounds.GainBudget eps K)
include silent high hk

/-- Lift a single protected old-table action into the actual machine,
including the first action to set phase two. -/
theorem work_step {z : Vec (base d)} (inst : wired) {ℓ : ℕ}
    (row₀ : Q.ReadyRow x) (wait₀ : x (e₀ 0)=0) (wait₁ : x (e₀ 1)=0)
    (off : x (phase P 2)=0) (path : Protected (Q.guards size) old x z)
    (good : Q.ReadyRow z) (loc : here ℓ x) (prior₁ : pre ℓ) :
    domain 5 ℓ ∧ here (ℓ+1) z ∧ pre (ℓ+1) :=
  advance (P:=P) R fit eps K he fs ts M res seed word silent high hk
    (Q.to_running row₀) (Q.to_running good)
    (Q.work_next size R fit eps K ts M stop core old leaf inst row₀ wait₀ wait₁ off path) loc prior₁

end
end Coconut.F4UniformMomentRun.Caller.PulseSpace

namespace Coconut.F4UniformMomentRun.Caller.PulseSpace
noncomputable section
open C7R9Tap (base)
open C7R9ReadyLayout (fixedSlot control)
open C7SameNetworkBoot (readerWidth)
open Successor (B C tag ready lane)
open PostC7BudgetSetup.BudgetTape (W)
open E3RequestWord (Addr gridBits)
open Relaxation.PrivatePC (Window Segment sources)
open Relaxation
open C7R9Network (Live HighRow)
open G2DeployedParameters (LowIdle)
open C7DeployedLayout (Fits callerAt push)
open Successor (physical exitCell)
open Groups (Group)
open DecodePrecisionSchedule (queryBits)
open ScaleBounds (Bounded)
set_option maxRecDepth 12000
set_option maxHeartbeats 1850000
set_option quotPrecheck false

variable {d a : ℕ} {P : Plan d a} (Q : PulseSpace P) (size : Q.w=28)
local notation "hu" => fixedSlot d 0
local notation "fin₀" => phase P 7

local notation "layout₀" => Q.layout size
local notation "e₀" => Q.bank size
variable {x y : Vec (base d)}
open C7DeployedLayout (Fits run callerAt)
open G2WaitCommit (fullRows frontRows Before Passive)
open G2DeployedParameters (LowIdle)
open G2ExitCarrierBound (Legal)
open G2TerminalTransport (silent_stored)
open Successor (physical Frame)
open Groups (Group)

variable {p n r₀ s₀ k₀ h₀ : ℕ} (R : ReadySlots.Layout p) (fit : Fits d R.base.base)
    (eps K : ℚ) (he : 0<eps) (fs : List (List Bool)) (ts : List (Group p h₀))
    (M : C7R9Network.Program d r₀ s₀) (res : G2WaitCommit.Room d k₀ R.base.base)
    (seed : Phys p) (word : Fin n → Bool)
local notation "L" => R.base.base
local notation "gs" => frontRows ts fit M res
local notation "last" => G2WaitCommit.commit h₀ fit M res
local notation "row" => fullRows ts fit M res
local notation "live" => run L (row) eps K he fs seed word
local notation "here" => Location R fit eps K he fs (row) seed word
local notation "domain" => Legal L gs last eps K he fs seed word
local notation "pre" => Before ts res fit M eps K he fs seed word




open Successor (On)
open FiniteCircuit (dot_zero)
open DecodePrecisionSchedule (precision)
open ReferenceRawMoments (idealQuery)

local notation "continuing" => Groups.eval (jump P 3)
local notation "back" => Groups.eval (restore P)
local notation "readAt" => Sample.readInput L eps K he fs (row) seed word
local notation "obs" => Sample.readings L eps K he fs (row) seed word

theorem cleared_work (buf : Vec (base d)) (l : Fin (base d)) (hi : Q.E ≤ l.val) :
    continuing (back buf) l=0 := by
  have cb : B+2≤C a := by unfold C; omega
  have b : 206≤B := by unfold B; omega
  have c := P.separate
  have e := Q.low
  have none : ¬∃ i, source P i=l := by
    rintro ⟨i,rfl⟩
    exact not_le.mpr (Q.source_lt i) hi
  have sw : ¬switch a 3 l.val := by
    have phase₃ : (3:Fin 8).val=3 := rfl
    unfold switch
    unfold B at *
    omega
  rw [jump_eval,if_neg (by omega),if_neg sw,if_neg (by omega),linear]
  simp only [restore,dif_neg none]
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),dot_zero]

theorem ready_after (buf : Vec (base d)) (valid : Live d (continuing (back buf)))
    (low₀ : LowIdle d (continuing (back buf))) (dark : Dark (continuing (back buf)))
    (flags : On (space P) (phase P 3) fin₀ (continuing (back buf))) :
    Q.ReadyRow (continuing (back buf)) := by
  let z := continuing (back buf)
  have b : 206≤B := by unfold B;omega
  have c : B+2≤C a := by unfold C; omega
  have pcs (l : Fin (base d)) (lo : 27≤l.val) (hi : l.val≤29) : z l=0 := by
    have sw : ¬switch a 3 l.val := by unfold switch; omega
    rw [show z l=_ from jump_eval P 3 (back buf) l,if_neg (by omega),if_neg sw]
    split
    · rfl
    rw [restored_low P buf l (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  have unit₆ : z (fixedSlot d 6)=1 := flags.en.one
  have unit₀ : z hu=1 := valid.ready.2.symm.trans unit₆
  exact ⟨⟨unit₀,unit₆,valid.box,pcs _ le_rfl (show 27≤29 by decide),
    pcs _ (show 27≤28 by decide) (show 28≤29 by decide),pcs _ (show 27≤29 by decide) le_rfl,
    flags.en.active,flags.en.setup,flags.shared,flags.no⟩,valid,low₀,dark,
    Q.cleared_work buf Q.active (Nat.le_add_right _ _)⟩

/-- The ordinary next pass can read both observations from the same
returned row. In particular the converter is idle again, with the same
source words and no surviving private control from a previous call. -/
theorem resume_at {T t m j σ : ℕ} {v : Vec p} {ds : List (Fin 4)}
    (prev : pre t) (inp : RequestInputs P p n j (source P) x)
    (receipt : Delivered P R fit eps K he fs ts M res seed word T t m j σ v x 3 ds) :
    let k := t+(m+1)
    let q := readAt k (EosRead.pos R.base.base.base.reader 8)
    ∃ (w : Vec (base d)) (u : ℝ), 0<u ∧
      here (k+3) w ∧ pre (k+3) ∧ (∀ l, T ≤ l → l < k+3 → domain 5 l) ∧
      Q.ReadyRow w ∧ w (phase P 3)=1 ∧ w (phase P 2)=0 ∧
      (∀ l : Fin (base d), Q.E ≤ l.val → w l=0) ∧ RequestInputs P p n j (source P) w ∧
      w (source P ⟨1,by omega⟩)=Stack.encode ds ∧
      (∀ l : Idx P, l.val≠1 → w (source P l)=x (source P l)) ∧
      let A := w (fixedSlot d 19)
      let B₀ := w (fixedSlot d 20)
      A=(obs k).1/u ∧ B₀=(obs k).2/u ∧
      Bus.Read p σ j (n+2+k) eps K word q A B₀ := by
  intro k q
  obtain ⟨_,_,_,_,u,pos,_,a₀,b₀,_,_,_,read,_,_,_,_,_,loc,_,_,paid,dark,future,
    _,_,_,ret,held,on,_,live₀,low₀⟩ := receipt
  have start₀ := Q.ready_after _ live₀ low₀ dark (on 7 (by decide))
  refine ⟨_,u,pos,loc,future prev,paid,start₀,(on 7 (by decide)).yes,(on 2 (by decide)).no,
    Q.cleared_work _,?_,ret,held,a₀,b₀,read⟩
  exact ⟨(held (degreeSlot P) (by change (12:ℕ)≠1;decide)).trans inp.degree,
    (held (precisionSlot P) (by change (14:ℕ)≠1;decide)).trans inp.precision,
    (held (roundSlot P) (by change (21:ℕ)≠1;decide)).trans inp.counter⟩

end
end Coconut.F4UniformMomentRun.Caller.PulseSpace

namespace Coconut.F4UniformMomentRun.Caller.PulseSpace
noncomputable section
open C7R9Tap (base)
open C7R9ReadyLayout (fixedSlot control)
open C7SameNetworkBoot (readerWidth)
open Successor (B C tag ready lane)
open PostC7BudgetSetup.BudgetTape (W)
open E3RequestWord (Addr gridBits)
open Relaxation.PrivatePC (Window Segment sources)
open Relaxation
open C7R9Network (Live HighRow)
open G2DeployedParameters (LowIdle)
open C7DeployedLayout (Fits callerAt push)
open Successor (physical exitCell)
open Groups (Group)
open DecodePrecisionSchedule (queryBits)
open ScaleBounds (Bounded)
set_option maxRecDepth 12000
set_option maxHeartbeats 1850000
set_option quotPrecheck false

variable {d a : ℕ} {P : Plan d a} (Q : PulseSpace P) (size : Q.w=28)
local notation "hu" => fixedSlot d 0
local notation "fin₀" => phase P 7

local notation "layout₀" => Q.layout size
local notation "e₀" => Q.bank size
variable {x y : Vec (base d)}

open FiniteCircuit (basis dot_basis dot_zero)
open Bus.Wide (project place project_at unchanged)
local notation "pc₃" => phase P 3
local notation "pc₄" => phase P 4
local notation "pc₅" => phase P 5
local notation "pc₂" => phase P 2
local notation "pc₇" => phase P 7
local notation "unitₛ" => Q.cell 359

/-- Coordinates untouched by the ratio slot map, including the old
selection prefix and the two address bits of the request converter. -/
def shield (l : Fin (base d)) : Prop :=
  l.val<17 ∨ (21 ≤ l.val ∧ l.val<34) ∨ (205 ≤ l.val ∧ l.val≤C a+1 ∧ l.val≠C a) ∨
    l=pc₂ ∨ l=pc₇ ∨ (Q.E ≤ l.val ∧ l.val≤Q.E+Q.w) ∨ readerWidth d ≤ l.val

theorem shielded {l : Fin (base d)} (g : Q.guards size l) : Q.shield l := by
  have low : 206≤B := by unfold B;omega
  have c : B+2≤C a := by unfold C;omega
  rcases g with ((rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|rfl)|rfl|rfl|rfl
  · exact .inl (show 0<17 by decide)
  · exact .inl (show 6<17 by decide)
  · exact .inr (.inl (show 21≤27 ∧ 27<34 by decide))
  · exact .inr (.inl (show 21≤28 ∧ 28<34 by decide))
  · exact .inr (.inl (show 21≤29 ∧ 29<34 by decide))
  · exact .inr (.inr (.inl (show 205≤206+W+1 ∧ 206+W+1≤C a+1 ∧ 206+W+1≠C a by unfold B at *;omega)))
  · exact .inr (.inr (.inl (show 205≤B+1 ∧ B+1≤C a+1 ∧ B+1≠C a by omega)))
  · exact .inr (.inr (.inl (show 205≤C a+1 ∧ C a+1≤C a+1 ∧ C a+1≠C a by omega)))
  · exact .inr (.inr (.inr (.inr (.inl rfl))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨Nat.le_add_right _ _,le_rfl⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl (show Q.E≤Q.E+0 ∧ Q.E+0≤Q.E+Q.w by omega))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl (show Q.E≤Q.E+1 ∧ Q.E+1≤Q.E+Q.w by omega))))))
  · exact .inr (.inr (.inr (.inl rfl)))

theorem stage_free (j : Fin 8) (lo : 3≤j.val) (hi : j.val≤5) :
    ¬Q.shield (phase P j) := by
  have c : 206≤C a := by unfold C B;omega
  have l := Q.low
  have m := P.separate
  have f := Q.fit
  have h := Q.high
  have k : (phase P j).val=C a+2+j.val := rfl
  have ne₂ : phase P j ≠ pc₂ := by
    intro e
    have e₁ : C a+2+j.val = C a+2+2 := congrArg Fin.val e
    omega
  have ne₇ : phase P j ≠ pc₇ := by
    intro e
    have e₁ : C a+2+j.val = C a+2+7 := congrArg Fin.val e
    omega
  unfold shield
  omega

theorem cell_free (i : Fin 512) : ¬Q.shield (Q.cell i) := by
  have l := Q.low
  have m := P.separate
  have f := Q.fit
  have h := Q.high
  have e := Q.start_above
  have h₀ : (Q.cell i).val=Q.E+Q.w+1+i.val := rfl
  have ne (j : Fin 8) : Q.cell i ≠ phase P j := by
    intro eq
    have k : Q.E+Q.w+1+i.val=C a+2+j.val := congrArg Fin.val eq
    omega
  have a₂ := ne 2
  have a₇ := ne 7
  unfold shield
  omega

theorem protected_ready (init : Q.ReadyRow x) (box : Bounded 1 y)
    (same : ∀ i, Q.shield i → y i=x i) : Q.ReadyRow y := by
  have low (i : Fin (base d)) (hi : i.val<17) := same i (Or.inl hi)
  have lowPC (i : Fin 9) : y (control d i)=x (control d i) :=
    same _ (.inr (.inl (show 21≤25+i.val ∧ 25+i.val<34 by omega)))
  have port (l : Fin (base d)) (hl : ports P pc₇ l) : y l=x l := by
    have lowB : 206≤B := by unfold B;omega
    have c : B+2≤C a := by unfold C;omega
    rcases hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact low _ (show 0<17 by decide)
    · exact low _ (show 6<17 by decide)
    · exact lowPC 2
    · exact lowPC 3
    · exact lowPC 4
    · exact same _ (.inr (.inr (.inl (show 205≤206+W+1 ∧ 206+W+1≤C a+1 ∧ 206+W+1≠C a by unfold B at *;omega))))
    · exact same _ (.inr (.inr (.inl (show 205≤B+1 ∧ B+1≤C a+1 ∧ B+1≠C a by omega))))
    · exact same _ (.inr (.inr (.inl (show 205≤C a+1 ∧ C a+1≤C a+1 ∧ C a+1≠C a by omega))))
    · exact same _ (.inr (.inr (.inr (.inr (.inl rfl)))))
  have c : 206≤C a := by unfold C B;omega
  refine ⟨?_,⟨⟨?_,?_⟩,?_,?_,box,?_⟩,?_,?_,
    (same _ (.inr (.inr (.inr (.inr (.inr (.inl ⟨Nat.le_add_right _ _,le_rfl⟩))))))).trans init.cold⟩
  · have h := init.route
    exact ⟨(port _ (.inl rfl)).trans h.one,(port _ (by simp [ports])).trans h.six_on,box,
      (lowPC 2).trans h.c,(lowPC 3).trans h.r₀,(lowPC 4).trans h.j,
      (port _ (by simp [ports])).trans h.outer,(port _ (by simp [ports])).trans h.sent,
      (port _ (by simp [ports])).trans h.copied,(port _ (by simp [ports])).trans h.before_end⟩
  · intro i hi
    exact (low i (by omega)).trans (init.live.ready.1 i hi)
  · rw [low _ (show 6<17 by decide),low _ (show 0<17 by decide)]
    exact init.live.ready.2
  · exact (low _ (show 9<17 by decide)).trans init.live.idle
  · rw [←init.live.pc]
    simp only [C7R9Tap.enabled,FiniteCircuit.dot_add,dot_basis,lowPC]
  · intro j
    exact (same _ (.inr (.inr (.inr (.inr (.inr (.inr (Nat.le_add_right _ j.val)))))))).trans
      (init.live.clear j)
  · intro i lo hi
    exact (low _ (show i.val < 17 by omega)).trans (init.low i lo hi)
  · exact ⟨(same _ (.inr (.inl (show 21≤21 ∧ 21<34 by decide)))).trans init.dark.1,
      (same _ (.inr (.inl (show 21≤24 ∧ 24<34 by decide)))).trans init.dark.2.1,
      (same _ (.inr (.inr (.inl (show 205≤205 ∧ 205≤C a+1 ∧ 205≠C a by omega))))).trans init.dark.2.2.1,
      (same _ (.inr (.inl (show 21≤22 ∧ 22<34 by decide)))).trans init.dark.2.2.2⟩

end
end Coconut.F4UniformMomentRun.Caller.PulseSpace

namespace Coconut.F4UniformMomentRun.Caller.PulseSpace
noncomputable section
open C7R9Tap (base)
open C7R9ReadyLayout (fixedSlot control)
open C7SameNetworkBoot (readerWidth)
open Successor (B C tag ready lane)
open PostC7BudgetSetup.BudgetTape (W)
open E3RequestWord (Addr gridBits)
open Relaxation.PrivatePC (Window Segment sources)
open Relaxation
open C7R9Network (Live HighRow)
open G2DeployedParameters (LowIdle)
open C7DeployedLayout (Fits callerAt push)
open Successor (physical exitCell)
open Groups (Group)
open DecodePrecisionSchedule (queryBits)
open ScaleBounds (Bounded)
set_option maxRecDepth 12000
set_option maxHeartbeats 1850000
set_option quotPrecheck false

variable {d a : ℕ} {P : Plan d a} (Q : PulseSpace P) (size : Q.w=28)
local notation "hu" => fixedSlot d 0
local notation "fin₀" => phase P 7

local notation "layout₀" => Q.layout size
local notation "e₀" => Q.bank size
variable {x y : Vec (base d)}

open FiniteCircuit (basis dot_basis dot_zero)
open Bus.Wide (project place project_at unchanged)
local notation "pc₃" => phase P 3
local notation "pc₄" => phase P 4
local notation "pc₅" => phase P 5
local notation "pc₂" => phase P 2
local notation "pc₇" => phase P 7
local notation "unitₛ" => Q.cell 359

/-- The three internal phases assigned to the restored query,
the running ratio, and the consumed coefficient. -/
def band (l : Fin (base d)) := l=pc₃ ∨ l=pc₄ ∨ l=pc₅

theorem free_band (i : Fin 512) : ¬band (P:=P) (Q.cell i) := by
  have lo := Q.low
  have sp := P.separate
  have h (j : Fin 8) : Q.cell i ≠ phase P j := by
    intro eq
    have b : Q.E+Q.w+1+i.val=C a+2+j.val := congrArg Fin.val eq
    omega
  rintro (eq|eq|eq)
  · exact h 3 eq
  · exact h 4 eq
  · exact h 5 eq

variable {m : ℕ} (slot : Fin m ↪ Fin (base d))

/-- The local carrier is inside the released pulse region. All local
rows, including scratch and guards, avoid the outer selectors. -/
structure DisjointRatio : Prop where
  outer : ∀ i, ¬Q.shield (slot i)
  internal : ∀ i, ¬band (P:=P) (slot i)

variable (r : Fin (base d))

def launch : Group (base d) 0 where
  A i := if i=pc₃ then 0 else if i=pc₄ ∨ i=unitₛ ∨ i=r then basis hu else basis i
  C := 0
  D := 0

theorem launch_at (one : x hu=1) (i : Fin (base d)) :
    Groups.eval (Q.launch r) x i =
      if i=pc₃ then 0 else if i=pc₄ ∨ i=unitₛ ∨ i=r then 1 else x i := by
  rw [linear]
  simp only [launch]
  split_ifs <;> simp_all only [dot_zero,dot_basis]

theorem launch_ok (safe : ¬Q.shield r) (apart : ¬band (P:=P) r)
    (init : Q.ReadyRow x) :
    let z := Groups.eval (Q.launch r) x
    Q.ReadyRow z ∧ z pc₃=0 ∧ z pc₄=1 ∧ z pc₅=x pc₅ ∧
      (∀ i, Q.shield i → z i=x i) ∧
      (∀ i, ¬band (P:=P) i → i≠unitₛ → i≠r → z i=x i) := by
  intro z
  have at₀ (i) : z i = _ := Q.launch_at r init.route.one i
  have hi : Bounded 1 z := by
    intro i
    rw [at₀]
    split_ifs <;> first | exact init.route.box i | norm_num
  have same (i : Fin (base d)) (h : ¬band (P:=P) i) (b : i≠unitₛ) (c : i≠r) :
      z i=x i := by
    rw [at₀,if_neg (fun e => h (.inl e)),if_neg]
    exact fun s => s.elim (fun e => h (.inr (.inl e))) (fun v => v.elim b c)
  have keep (i) (h : Q.shield i) : z i=x i := by
    apply same
    · rintro (rfl|rfl|rfl)
      · exact Q.stage_free 3 (by decide) (by decide) h
      · exact Q.stage_free 4 (by decide) (by decide) h
      · exact Q.stage_free 5 (by decide) (by decide) h
    · exact fun eq => Q.cell_free 359 (eq ▸ h)
    · exact fun eq => safe (eq ▸ h)
  have ne {i j : Fin 8} (h : i ≠ j) : phase P i≠phase P j := by
    intro eq
    exact h (Fin.ext (Nat.add_left_cancel (show C a+2+i.val=C a+2+j.val from congrArg Fin.val eq)))
  refine ⟨Q.protected_ready init hi keep,?_,?_,?_,keep,same⟩
  · rw [at₀,if_pos rfl]
  · rw [at₀,if_neg (ne (by decide)),if_pos (.inl rfl)]
  · rw [at₀,if_neg (ne (by decide)),if_neg]
    rintro (e|e|e)
    · exact ne (i:=5) (j:=4) (by decide) e
    · exact Q.free_band 359 (.inr (.inr e.symm))
    · exact apart (.inr (.inr e.symm))

/-- The only feedback action needed to initialize the local unit and
the division PC. The two updates on the right describe its projection. -/
theorem launch_project (sep : Q.DisjointRatio slot) (localUnit initial : Fin m)
    (hu₀ : slot localUnit=unitₛ) (one : x hu=1) :
    project slot (Groups.eval (Q.launch (slot initial)) x) =
      Function.update (Function.update (project slot x) localUnit 1) initial 1 := by
  funext j
  rw [project,Q.launch_at _ one,if_neg (fun e => sep.internal j (.inl e))]
  by_cases h : j=initial
  · subst j
    rw [if_pos (.inr (.inr rfl)),Function.update_self]
  rw [Function.update_of_ne h]
  by_cases k : j=localUnit
  · subst j
    rw [if_pos (.inr (.inl hu₀)),Function.update_self]
  rw [Function.update_of_ne k,if_neg]
  · rfl
  rintro (e|e|e)
  · exact sep.internal j (.inr (.inl e))
  · exact k (slot.injective (e.trans hu₀.symm))
  · exact h (slot.injective e)

end
end Coconut.F4UniformMomentRun.Caller.PulseSpace

namespace Coconut.F4UniformMomentRun.Caller.PulseSpace
noncomputable section
open C7R9Tap (base)
open C7R9ReadyLayout (fixedSlot control)
open C7SameNetworkBoot (readerWidth)
open Successor (B C tag ready lane)
open PostC7BudgetSetup.BudgetTape (W)
open E3RequestWord (Addr gridBits)
open Relaxation.PrivatePC (Window Segment sources)
open Relaxation
open C7R9Network (Live HighRow)
open G2DeployedParameters (LowIdle)
open C7DeployedLayout (Fits callerAt push)
open Successor (physical exitCell)
open Groups (Group)
open DecodePrecisionSchedule (queryBits)
open ScaleBounds (Bounded)
set_option maxRecDepth 12000
set_option maxHeartbeats 1850000
set_option quotPrecheck false

variable {d a : ℕ} {P : Plan d a} (Q : PulseSpace P) (size : Q.w=28)
local notation "hu" => fixedSlot d 0
local notation "fin₀" => phase P 7

local notation "layout₀" => Q.layout size
local notation "e₀" => Q.bank size
variable {x y : Vec (base d)}

open FiniteCircuit (basis dot_basis dot_zero)
open Bus.Wide (project place project_at unchanged)
local notation "pc₃" => phase P 3
local notation "pc₄" => phase P 4
local notation "pc₅" => phase P 5
local notation "pc₂" => phase P 2
local notation "pc₇" => phase P 7
local notation "unitₛ" => Q.cell 359


variable {m f b : ℕ} (slot : Fin m ↪ Fin (base d))
    (arithmetic : List (Group m f)) (done initial : Fin m)
    (fallback : List (Group (base d) b))
local notation "block₀" => Successor.finish slot arithmetic done pc₄ pc₅
local notation "action₀" => Q.launch (slot initial)
local notation "step₀" => Groups.run (place slot arithmetic)
local notation "result₀" => Successor.update pc₄ pc₅ (slot done)

/-- The returned query is taken exactly once. The next arm runs
the fixed local program until its own stop bit is raised. -/
def ratioArm := Router.combine hu pc₃
  (Router.combine hu pc₄ fallback block₀) [action₀]

local notation "arm₀" => Q.ratioArm slot arithmetic done initial fallback

theorem launch_selected (init : Q.ReadyRow x) (on : x pc₃=1) :
    Protected (Q.guards size) arm₀ x (Groups.eval action₀ x) := by
  have h := LastOnly.combine_right hu pc₃ (Router.combine hu pc₄ fallback block₀)
    init.route.one on init.route.box (LastOnly.single action₀ x)
  exact ⟨fun j _ k hk => congrFun (h.prior k hk) j,h.out⟩

theorem ratio_selected (sep : Q.DisjointRatio slot)
    (init : Q.ReadyRow x) (off : x pc₃=0) (on : x pc₄=1) :
    Protected (Q.guards size) arm₀ x (result₀ (step₀ x)) := by
  let ctrl := fun l => Q.shield l ∨ band (P:=P) l
  have one : ctrl hu := .inl (.inl (show 0<17 by decide))
  have step : Protected ctrl block₀ x (result₀ (step₀ x)) := by
    refine ⟨?_,Successor.committed slot arithmetic done pc₄ pc₅ x⟩
    intro j hj k hk
    have ht : k ≤ (place slot arithmetic).length := by
      simp only [Successor.finish,List.length_append,List.length_cons,List.length_nil] at hk
      omega
    have eq : (block₀).take k = place slot (arithmetic.take k) := by
      rw [Successor.finish,List.take_append_of_le_length ht]
      simp only [place,F4FixedFeedbackSchedule.extendGroups,List.map_take]
    rw [eq]
    apply Bus.Wide.unchanged slot (arithmetic.take k) x 1
    intro l e
    subst j
    exact hj.elim (sep.outer l) (sep.internal l)
  have go := step.right fallback one (.inr (.inr (.inl rfl))) init.route.one on init.route.box
  have lifted := go.left [action₀] one (.inr (.inl rfl)) init.route.one off init.route.box
  exact ⟨fun j g => lifted.prior j (.inl (Q.shielded size g)),lifted.out⟩

theorem other_selected {z : Vec (base d)}
    (init : Q.ReadyRow x) (off : x pc₃=0) (low : x pc₄=0)
    (path : Protected (fun i => Q.guards size i ∨ i=pc₃ ∨ i=pc₄) fallback x z) :
    Protected (Q.guards size) arm₀ x z := by
  have u : Q.guards size hu := .inl (.inl (.inl rfl))
  have h := path.left block₀ (.inl u) (.inr (.inr rfl)) init.route.one low init.route.box
  have w := h.left [action₀] (.inl u) (.inr (.inl rfl)) init.route.one off init.route.box
  exact ⟨fun j hj => w.prior j (.inl hj),w.out⟩

end
end Coconut.F4UniformMomentRun.Caller.PulseSpace

namespace Coconut.F4UniformMomentRun.Caller.PulseSpace
noncomputable section
open C7R9Tap (base)
open C7R9ReadyLayout (fixedSlot control)
open C7SameNetworkBoot (readerWidth)
open Successor (B C tag ready lane)
open PostC7BudgetSetup.BudgetTape (W)
open E3RequestWord (Addr gridBits)
open Relaxation.PrivatePC (Window Segment sources)
open Relaxation
open C7R9Network (Live HighRow)
open G2DeployedParameters (LowIdle)
open C7DeployedLayout (Fits callerAt push)
open Successor (physical exitCell)
open Groups (Group)
open DecodePrecisionSchedule (queryBits)
open ScaleBounds (Bounded)
set_option maxRecDepth 12000
set_option maxHeartbeats 1850000
set_option quotPrecheck false

variable {d a : ℕ} {P : Plan d a} (Q : PulseSpace P) (size : Q.w=28)
local notation "hu" => fixedSlot d 0
local notation "fin₀" => phase P 7

local notation "layout₀" => Q.layout size
local notation "e₀" => Q.bank size
variable {x y : Vec (base d)}

open FiniteCircuit (basis dot_basis dot_zero)
open Bus.Wide (project place project_at unchanged)
local notation "pc₃" => phase P 3
local notation "pc₄" => phase P 4
local notation "pc₅" => phase P 5
local notation "pc₂" => phase P 2
local notation "pc₇" => phase P 7
local notation "unitₛ" => Q.cell 359

/-- Public locations for the two readings, the accumulator, length and
the source tapes. All other local ports belong to the cleared pulse area. -/
def ratioAddress (j : Fin (base d)) : Prop :=
  j.val=19 ∨ j.val=20 ∨ j.val=187 ∨ j.val=C a ∨
    (C a+10 ≤ j.val ∧ j.val≤C a+28) ∨ ∃ i : Fin 512, j=Q.cell i

theorem source_address (i : Idx P) (hi : i.val=6 ∨ 20 ≤ i.val ∧ i.val≤25) :
    Q.ratioAddress (source P i) := by
  rcases i with ⟨i,hi'⟩
  change i=6 ∨ 20 ≤ i ∧ i ≤ 25 at hi
  rcases hi with h|h
  · subst i
    exact .inr (.inr (.inl rfl))
  rcases h with ⟨lo,hi⟩
  interval_cases i
  · exact .inr (.inr (.inr (.inl rfl)))
  all_goals
    right;right;right;right;left
    simp only [source]
    norm_num [index]

theorem disjoint_of_addr {m : ℕ} (slot : Fin m ↪ Fin (base d))
    (addr : ∀ j, Q.ratioAddress (slot j)) : Q.DisjointRatio slot := by
  have h (j : Fin m) : ¬Q.shield (slot j) ∧ ¬band (P:=P) (slot j) := by
    have l := Q.low
    have sp := P.separate
    have bound := P.high
    have ca : 206≤C a := by unfold C B;omega
    rcases addr j with h|h|h|h|h|⟨i,e⟩
    all_goals try exact e.symm ▸ And.intro (Q.cell_free i) (Q.free_band i)
    all_goals
      have ne (i : Fin 8) : slot j≠phase P i := by
        intro e
        have v : (slot j).val=C a+2+i.val := congrArg Fin.val e
        omega
      have h₂ := ne 2
      have h₇ := ne 7
      refine ⟨?_,fun b => b.elim (ne 3) (fun b' => b'.elim (ne 4) (ne 5))⟩
      unfold shield
      omega
  exact ⟨fun j => (h j).1,fun j => (h j).2⟩

end
end Coconut.F4UniformMomentRun.Caller.PulseSpace

namespace Coconut.F4UniformMomentRun.Caller.PulseSpace
noncomputable section
open C7R9Tap (base)
open C7R9ReadyLayout (fixedSlot control)
open C7SameNetworkBoot (readerWidth)
open Successor (B C tag ready lane)
open PostC7BudgetSetup.BudgetTape (W)
open E3RequestWord (Addr gridBits)
open Relaxation.PrivatePC (Window Segment sources)
open Relaxation
open C7R9Network (Live HighRow)
open G2DeployedParameters (LowIdle)
open C7DeployedLayout (Fits callerAt push)
open Successor (physical exitCell)
open Groups (Group)
open DecodePrecisionSchedule (queryBits)
open ScaleBounds (Bounded)
set_option maxRecDepth 12000
set_option maxHeartbeats 1850000
set_option quotPrecheck false

variable {d a : ℕ} {P : Plan d a} (Q : PulseSpace P) (size : Q.w=28)
local notation "hu" => fixedSlot d 0
local notation "fin₀" => phase P 7

local notation "layout₀" => Q.layout size
local notation "e₀" => Q.bank size
variable {x y : Vec (base d)}
open C7DeployedLayout (Fits run callerAt)
open G2WaitCommit (fullRows frontRows Before Passive)
open G2DeployedParameters (LowIdle)
open G2ExitCarrierBound (Legal)
open G2TerminalTransport (silent_stored)
open Successor (physical Frame)
open Groups (Group)

variable {p n r₀ s₀ k₀ h₀ : ℕ} (R : ReadySlots.Layout p) (fit : Fits d R.base.base)
    (eps K : ℚ) (he : 0<eps) (fs : List (List Bool)) (ts : List (Group p h₀))
    (M : C7R9Network.Program d r₀ s₀) (res : G2WaitCommit.Room d k₀ R.base.base)
    (seed : Phys p) (word : Fin n → Bool)
local notation "L" => R.base.base
local notation "gs" => frontRows ts fit M res
local notation "last" => G2WaitCommit.commit h₀ fit M res
local notation "row" => fullRows ts fit M res
local notation "live" => run L (row) eps K he fs seed word
local notation "here" => Location R fit eps K he fs (row) seed word
local notation "domain" => Legal L gs last eps K he fs seed word
local notation "pre" => Before ts res fit M eps K he fs seed word




open Successor (On)
open FiniteCircuit (dot_zero)
open DecodePrecisionSchedule (precision)
open ReferenceRawMoments (idealQuery)

local notation "continuing" => Groups.eval (jump P 3)
local notation "back" => Groups.eval (restore P)
local notation "readAt" => Sample.readInput L eps K he fs (row) seed word
local notation "obs" => Sample.readings L eps K he fs (row) seed word

/-- Recover the operand bounds from the same physical RETURN and
record the inactive destination stage before launching arithmetic. -/
theorem resume_operands {T t m j σ : ℕ} {v : Vec p} {ds : List (Fin 4)}
    (prev : pre t) (inp : RequestInputs P p n j (source P) x)
    (receipt : Delivered P R fit eps K he fs ts M res seed word T t m j σ v x 3 ds) :
    let k := t+(m+1)
    let q := readAt k (EosRead.pos R.base.base.base.reader 8)
    ∃ (w : Vec (base d)) (u : ℝ), 0<u ∧
      here (k+3) w ∧ pre (k+3) ∧ (∀ l, T ≤ l → l < k+3 → domain 5 l) ∧
      Q.ReadyRow w ∧ w (phase P 3)=1 ∧ w (phase P 2)=0 ∧ w (phase P 5)=0 ∧
      (∀ l : Fin (base d), Q.E ≤ l.val → w l=0) ∧ RequestInputs P p n j (source P) w ∧
      w (source P ⟨1,by omega⟩)=Stack.encode ds ∧
      (∀ l : Idx P, l.val≠1 → w (source P l)=x (source P l)) ∧
      let A := w (fixedSlot d 19)
      let B₀ := w (fixedSlot d 20)
      A=(obs k).1/u ∧ B₀=(obs k).2/u ∧
      A ∈ Set.Icc 0 (1/8) ∧ 0<B₀ ∧ B₀≤1/4 ∧
      Bus.Read p σ j (n+2+k) eps K word q A B₀ := by
  intro k q
  obtain ⟨_,_,_,_,u,pos,_,a₀,b₀,al,bp,bl,read,_,_,_,_,_,loc,_,_,paid,dark,future,
    _,_,_,ret,held,on,_,live₀,low₀⟩ := receipt
  have start₀ := Q.ready_after _ live₀ low₀ dark (on 7 (by decide))
  refine ⟨_,u,pos,loc,future prev,paid,start₀,(on 7 (by decide)).yes,(on 2 (by decide)).no,
    (on 5 (by decide)).no,Q.cleared_work _,?_,ret,held,a₀,b₀,al,bp,bl,read⟩
  exact ⟨(held (degreeSlot P) (by change (12:ℕ)≠1;decide)).trans inp.degree,
    (held (precisionSlot P) (by change (14:ℕ)≠1;decide)).trans inp.precision,
    (held (roundSlot P) (by change (21:ℕ)≠1;decide)).trans inp.counter⟩

end
end Coconut.F4UniformMomentRun.Caller.PulseSpace

namespace Coconut.F4UniformMomentRun.Caller.PulseSpace
noncomputable section
open C7R9Tap (base)
open C7R9ReadyLayout (fixedSlot control)
open C7SameNetworkBoot (readerWidth)
open Successor (B C tag ready lane)
open PostC7BudgetSetup.BudgetTape (W)
open E3RequestWord (Addr gridBits)
open Relaxation.PrivatePC (Window Segment sources)
open Relaxation
open C7R9Network (Live HighRow)
open G2DeployedParameters (LowIdle)
open C7DeployedLayout (Fits callerAt push)
open Successor (physical exitCell)
open Groups (Group)
open DecodePrecisionSchedule (queryBits)
open ScaleBounds (Bounded)
set_option maxRecDepth 12000
set_option maxHeartbeats 1850000
set_option quotPrecheck false

variable {d a : ℕ} {P : Plan d a} (Q : PulseSpace P) (size : Q.w=28)
local notation "hu" => fixedSlot d 0
local notation "fin₀" => phase P 7

local notation "layout₀" => Q.layout size
local notation "e₀" => Q.bank size
variable {x y : Vec (base d)}
open C7DeployedLayout (Fits run callerAt)
open G2WaitCommit (fullRows frontRows Before Passive)
open G2DeployedParameters (LowIdle)
open G2ExitCarrierBound (Legal)
open G2TerminalTransport (silent_stored)
open Successor (physical Frame)
open Groups (Group)

variable {p n r₀ s₀ k₀ h₀ : ℕ} (R : ReadySlots.Layout p) (fit : Fits d R.base.base)
    (eps K : ℚ) (he : 0<eps) (fs : List (List Bool)) (ts : List (Group p h₀))
    (M : C7R9Network.Program d r₀ s₀) (res : G2WaitCommit.Room d k₀ R.base.base)
    (seed : Phys p) (word : Fin n → Bool)
local notation "L" => R.base.base
local notation "gs" => frontRows ts fit M res
local notation "last" => G2WaitCommit.commit h₀ fit M res
local notation "row" => fullRows ts fit M res
local notation "live" => run L (row) eps K he fs seed word
local notation "here" => Location R fit eps K he fs (row) seed word
local notation "domain" => Legal L gs last eps K he fs seed word
local notation "pre" => Before ts res fit M eps K he fs seed word



open G5SharpLoadTime
open Relaxation.StackStart
variable {r g s : ℕ} (stop : Fin a) (core : List (Group a g))
    (leaf : Group (base d) s)
local notation "win" => Q.window
local notation "G₀" => (ts.length+G2DeployedParameters.groups M)
local notation "src" => sources (d:=d) (e₀ 2) (e₀ 3)
local notation "probe₀" => Q.firstGate p G₀ eps K
local notation "update₀" => Q.secondGate p G₀ eps K
local notation "attach₀" => Q.attachGate size p
local notation "final₀" => PrivatePC.finish R fit Q.cell
open FiniteCircuit (basis dot_basis dot_zero)
open Bus.Wide (project place project_at unchanged)
local notation "pc₃" => phase P 3
local notation "pc₄" => phase P 4
local notation "pc₅" => phase P 5
local notation "pc₂" => phase P 2
local notation "pc₇" => phase P 7
local notation "unitₛ" => Q.cell 359


variable {m f b : ℕ} (slot : Fin m ↪ Fin (base d))
    (arithmetic : List (Group m f)) (done initial : Fin m)
    (fallback : List (Group (base d) b))
local notation "block₀" => Successor.finish slot arithmetic done pc₄ pc₅
local notation "action₀" => Q.launch (slot initial)
local notation "step₀" => Groups.run (place slot arithmetic)
local notation "result₀" => Successor.update pc₄ pc₅ (slot done)

local notation "arm₀" => Q.ratioArm slot arithmetic done initial fallback
local notation "wired" => Q.Installed size M stop core arm₀ attach₀ probe₀ update₀ final₀ leaf
local notation "Y₁" => (fun i => (step₀)^[i] x)
local notation "Y₂" => (fun i => (Groups.run arithmetic)^[i] (project slot x))

structure Available (x : Vec (base d)) : Prop where
  ready : Q.ReadyRow x
  zero : x (e₀ 0)=0
  idle : x (e₀ 1)=0
  low : x pc₂=0

theorem available_after (h : Q.Available size x) (box : Bounded 1 y)
    (same : ∀ i, Q.shield i → y i=x i) : Q.Available size y :=
  ⟨Q.protected_ready h.ready box same,
    (same _ (Q.shielded size (.inr (.inl rfl)))).trans h.zero,
    (same _ (Q.shielded size (.inr (.inr (.inl rfl))))).trans h.idle,
    (same _ (Q.shielded size (.inr (.inr (.inr rfl))))).trans h.low⟩

theorem phase_ne {i j : Fin 8} (h : i≠j) : phase P i ≠ phase P j := by
  intro e
  exact h (Fin.ext (Nat.add_left_cancel (show C a+2+i.val=C a+2+j.val from congrArg Fin.val e)))

theorem local_row (sep : Q.DisjointRatio slot) (init : Q.Available size x)
    (off : x pc₃=0) (on : x pc₄=1) (dest : x pc₅=0)
    (i : ℕ) (valid : Bounded 1 (Y₂ i)) :
    Q.Available size (Y₁ i) ∧ Y₁ i pc₃=0 ∧ Y₁ i pc₄=1 ∧ Y₁ i pc₅=0 := by
  have same (l) (h : band (P:=P) l) : Y₁ i l = x l :=
    Bus.Wide.unchanged slot arithmetic x i l (fun j e => sep.internal j (e.symm ▸ h))
  refine ⟨Q.available_after size init ?_ ?_,(same _ (.inl rfl)).trans off,
    (same _ (.inr (.inl rfl))).trans on,(same _ (.inr (.inr rfl))).trans dest⟩
  · intro l
    by_cases ht : ∃ j, slot j=l
    · obtain ⟨j,rfl⟩ := ht
      change Bounded 1 ((Groups.run arithmetic)^[i] (project slot x)) at valid
      rw [←project_at slot arithmetic x i] at valid
      exact valid j
    change |(step₀)^[i] x l| ≤ 1
    rw [Bus.Wide.unchanged slot arithmetic x i l (not_exists.mp ht)]
    exact init.ready.route.box l
  intro l hl
  exact Bus.Wide.unchanged slot arithmetic x i l (fun j e => sep.outer j (e.symm ▸ hl))

theorem switch_row (sep : Q.DisjointRatio slot) (init : Q.Available size x)
    (off : x pc₃=0) (on : x pc₄=1) (done₁ : x (slot done)=1) :
    let z := result₀ x
    Q.Available size z ∧ z pc₃=0 ∧ z pc₄=0 ∧ z pc₅=1 ∧
      project slot z=project slot x ∧ (∀ j, j≠pc₄ → j≠pc₅ → z j=x j) := by
  intro z
  have same (j) (a₁ : j≠pc₄) (b₁ : j≠pc₅) : z j=x j := by
    simp only [z,Successor.update,if_neg a₁,if_neg b₁]
  have lo : z pc₄=0 := by simp [z,Successor.update,on,done₁]
  have hi : z pc₅=1 := by
    simp only [z,Successor.update,if_neg (phase_ne (P:=P) (i:=5) (j:=4) (by decide)),if_true,done₁]
  refine ⟨Q.available_after size init ?_ ?_,(same _ (phase_ne (by decide)) (phase_ne (by decide))).trans off,
    lo,hi,?_,same⟩
  · intro j
    by_cases a₁ : j=pc₄
    · rw [a₁,lo]; norm_num
    by_cases b₁ : j=pc₅
    · rw [b₁,hi]; norm_num
    rw [same j a₁ b₁]
    exact init.ready.route.box j
  · exact fun l h => same l (fun e => Q.stage_free 4 (by decide) (by decide) (e ▸ h))
      (fun e => Q.stage_free 5 (by decide) (by decide) (e ▸ h))
  funext j
  exact same _ (fun e => sep.internal j (.inr (.inl e))) (fun e => sep.internal j (.inr (.inr e)))

end
end Coconut.F4UniformMomentRun.Caller.PulseSpace

namespace Coconut.F4UniformMomentRun.Caller.PulseSpace
noncomputable section
open C7R9Tap (base)
open C7R9ReadyLayout (fixedSlot control)
open C7SameNetworkBoot (readerWidth)
open Successor (B C tag ready lane)
open PostC7BudgetSetup.BudgetTape (W)
open E3RequestWord (Addr gridBits)
open Relaxation.PrivatePC (Window Segment sources)
open Relaxation
open C7R9Network (Live HighRow)
open G2DeployedParameters (LowIdle)
open C7DeployedLayout (Fits callerAt push)
open Successor (physical exitCell)
open Groups (Group)
open DecodePrecisionSchedule (queryBits)
open ScaleBounds (Bounded)
set_option maxRecDepth 12000
set_option maxHeartbeats 1850000
set_option quotPrecheck false

variable {d a : ℕ} {P : Plan d a} (Q : PulseSpace P) (size : Q.w=28)
local notation "hu" => fixedSlot d 0
local notation "fin₀" => phase P 7

local notation "layout₀" => Q.layout size
local notation "e₀" => Q.bank size
variable {x y : Vec (base d)}
open C7DeployedLayout (Fits run callerAt)
open G2WaitCommit (fullRows frontRows Before Passive)
open G2DeployedParameters (LowIdle)
open G2ExitCarrierBound (Legal)
open G2TerminalTransport (silent_stored)
open Successor (physical Frame)
open Groups (Group)

variable {p n r₀ s₀ k₀ h₀ : ℕ} (R : ReadySlots.Layout p) (fit : Fits d R.base.base)
    (eps K : ℚ) (he : 0<eps) (fs : List (List Bool)) (ts : List (Group p h₀))
    (M : C7R9Network.Program d r₀ s₀) (res : G2WaitCommit.Room d k₀ R.base.base)
    (seed : Phys p) (word : Fin n → Bool)
local notation "L" => R.base.base
local notation "gs" => frontRows ts fit M res
local notation "last" => G2WaitCommit.commit h₀ fit M res
local notation "row" => fullRows ts fit M res
local notation "live" => run L (row) eps K he fs seed word
local notation "here" => Location R fit eps K he fs (row) seed word
local notation "domain" => Legal L gs last eps K he fs seed word
local notation "pre" => Before ts res fit M eps K he fs seed word



open G5SharpLoadTime
open Relaxation.StackStart
variable {r g s : ℕ} (stop : Fin a) (core : List (Group a g))
    (leaf : Group (base d) s)
local notation "win" => Q.window
local notation "G₀" => (ts.length+G2DeployedParameters.groups M)
local notation "src" => sources (d:=d) (e₀ 2) (e₀ 3)
local notation "probe₀" => Q.firstGate p G₀ eps K
local notation "update₀" => Q.secondGate p G₀ eps K
local notation "attach₀" => Q.attachGate size p
local notation "final₀" => PrivatePC.finish R fit Q.cell
open FiniteCircuit (basis dot_basis dot_zero)
open Bus.Wide (project place project_at unchanged)
local notation "pc₃" => phase P 3
local notation "pc₄" => phase P 4
local notation "pc₅" => phase P 5
local notation "pc₂" => phase P 2
local notation "pc₇" => phase P 7
local notation "unitₛ" => Q.cell 359


variable {m f b : ℕ} (slot : Fin m ↪ Fin (base d))
    (arithmetic : List (Group m f)) (done initial : Fin m)
    (fallback : List (Group (base d) b))
local notation "block₀" => Successor.finish slot arithmetic done pc₄ pc₅
local notation "action₀" => Q.launch (slot initial)
local notation "step₀" => Groups.run (place slot arithmetic)
local notation "result₀" => Successor.update pc₄ pc₅ (slot done)

local notation "arm₀" => Q.ratioArm slot arithmetic done initial fallback
local notation "wired" => Q.Installed size M stop core arm₀ attach₀ probe₀ update₀ final₀ leaf
local notation "Y₁" => (fun i => (step₀)^[i] x)
local notation "Y₂" => (fun i => (Groups.run arithmetic)^[i] (project slot x))

variable (silent : Passive res ts) (high : HighRow M) (hk : BosBounds.GainBudget eps K)
include silent high hk

/-- The first feedback step raises the local unit and the start gate
simultaneously with the branch change. It is not a free initialization. -/
theorem arm_ratio (inst : wired) (sep : Q.DisjointRatio slot)
    (localUnit : Fin m) (alias₀ : slot localUnit=unitₛ)
    {j : ℕ} (init : Q.Available size x) (on : x pc₃=1) (dest : x pc₅=0)
    (loc : here j x) (prev : pre j) :
    let z := Groups.eval action₀ x
    domain 5 j ∧ here (j+1) z ∧ pre (j+1) ∧ Q.Available size z ∧
      z pc₃=0 ∧ z pc₄=1 ∧ z pc₅=0 ∧
      project slot z=Function.update (Function.update (project slot x) localUnit 1) initial 1 ∧
      ∀ l, ¬band (P:=P) l → l≠unitₛ → l≠slot initial → z l=x l := by
  intro z
  obtain ⟨rd,off,go,zero,same,keep⟩ :=
    Q.launch_ok (slot initial) (sep.outer initial) (sep.internal initial) init.ready
  have path := Q.launch_selected size slot arithmetic done initial fallback init.ready on
  obtain ⟨legal,next,prior₀⟩ :=
    Q.work_step size R fit eps K he fs ts M res seed word stop core arm₀ leaf
      silent high hk inst init.ready init.zero init.idle init.low path rd loc prev
  exact ⟨legal,next,prior₀,Q.available_after size init rd.route.box same,off,go,zero.trans dest,
    Q.launch_project slot sep localUnit initial alias₀ init.ready.route.one,keep⟩

/-- On each actual pass the arithmetic arm is selected from its own
input. Its strict prefixes must leave the two outer dispatch bits low.
The final local stop is read in the same pass by the commit group. -/
theorem traverse (inst : wired) (sep : Q.DisjointRatio slot)
    {j k : ℕ} (init : Q.Available size x) (off : x pc₃=0) (on : x pc₄=1) (dest : x pc₅=0)
    (loc : here j x) (prev : pre j) (pos : 0<k)
    (valid : ∀ i<k, Bounded 1 (Y₂ i) ∧ Y₂ i done=0)
    (exit : Bounded 1 (Y₂ k) ∧ Y₂ k done=1) :
    let z := result₀ (Y₁ k)
    (∀ i<k, here (j+i) (Y₁ i) ∧ pre (j+i) ∧ domain 5 (j+i)) ∧
      here (j+k) z ∧ pre (j+k) ∧ Q.Available size z ∧
      z pc₃=0 ∧ z pc₄=0 ∧ z pc₅=1 ∧ project slot z=Y₂ k ∧
      ∀ l, (∀ t, slot t ≠ l) → l ≠ pc₄ → l ≠ pc₅ → z l=x l := by
  intro z
  have local₀ := Q.local_row size slot arithmetic sep init off on dest
  have clear (i : ℕ) (h : i<k) : result₀ (Y₁ i) = Y₁ i :=
    Successor.keep_high _ _ _ (local₀ _ (valid i h).1).2.2.2
      ((congrFun (project_at slot arithmetic x i) done).trans (valid i h).2)
  have top : Y₁ k (slot done)=1 := (congrFun (project_at slot arithmetic x k) done).trans exit.2
  obtain ⟨av,low,up,_⟩ := local₀ k exit.1
  obtain ⟨end₀,out₃,out₄,out₅,image,stay⟩ := Q.switch_row size slot done sep av low up top
  have ready (i) (le : i≤k) : Q.Available size (result₀ (Y₁ i)) := by
    rcases le.eq_or_lt with rfl|lt
    · exact end₀
    rw [clear _ lt]
    exact (local₀ i (valid i lt).1).1
  have step (i) (hi : i<k) (cur : here (j+i) (Y₁ i)) (prev₀ : pre (j+i)) :
      domain 5 (j+i) ∧ here (j+(i+1)) (result₀ (Y₁ (i+1))) ∧ pre (j+(i+1)) := by
    obtain ⟨g,b₃,b₄,_⟩ := local₀ i (valid i hi).1
    have path := Q.ratio_selected size slot arithmetic done initial fallback sep g.ready b₃ b₄
    have eq : Y₁ (i+1) = step₀ (Y₁ i) := Function.iterate_succ_apply' _ i _
    rw [←eq] at path
    exact Q.work_step size R fit eps K he fs ts M res seed word stop core arm₀ leaf silent high hk
      inst g.ready g.zero g.idle g.low path (ready _ hi).ready cur prev₀
  have trace (i) (ht : i≤k) : here (j+i) (result₀ (Y₁ i)) ∧ pre (j+i) := by
    induction i with
    | zero => rw [clear _ pos]; exact ⟨loc,prev⟩
    | succ i ih =>
      have h := ih (Nat.le_of_lt ht)
      rw [clear _ ht] at h
      exact (step i ht h.1 h.2).2
  refine ⟨?_,(trace k le_rfl).1,(trace k le_rfl).2,end₀,out₃,out₄,out₅,
    image.trans (project_at slot arithmetic x k),?_⟩
  · intro i hi
    have h := trace i hi.le
    rw [clear _ hi] at h
    exact ⟨h.1,h.2,(step i hi h.1 h.2).1⟩
  intro l hl a₁ b₁
  exact (stay l a₁ b₁).trans (Bus.Wide.unchanged slot arithmetic x k l hl)

end
end Coconut.F4UniformMomentRun.Caller.PulseSpace

namespace Coconut.F4UniformMomentRun.Reciprocal
noncomputable section
open G5SharpLoadTime F4FixedFeedbackSchedule F4ReciprocalTape
/-- The start impulse has its own feedback pass. The same fixed rate
pays for it even if the division reaches its full reserved budget. -/
theorem start_overhead (p σ n k : ℕ) (hn : 0 < n)
    (hk : k ≤ budget n (ratioBits p σ n)) :
    let u := ratioBits p σ n
    k + (digits n u).length + 2 ≤
      (ratioRounds p σ n+1)*(u+1)*(rate p σ * (n+2)^4 * logN n) := by
  let u := ratioBits p σ n
  have hw : u+1 ≤ workFactor p σ * ((n+2)*logN n) := (ratio_widths p σ n hn).2
  have hd : (digits n u).length ≤ u := by
    have s := digits_spec n u hn
    split at s
    · simp [s]
    · exact s.1.le
  have hlog : 1 ≤ logN n :=
    Nat.clog_pos (by decide : 1 < 2) (by omega : 2 ≤ n+2)
  have hx : n+2 ≤ (n+2)^4 * logN n := by
    have pow : n+2 ≤ (n+2)^4 := Nat.le_self_pow (by decide) _
    exact pow.trans (Nat.le_mul_of_pos_right _ hlog)
  have hu : u+1 ≤ workFactor p σ * ((n+2)^4*logN n) :=
    hw.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)))
  have bound : 2*n+3*u+16 ≤ rate p σ*(n+2)^4*logN n := by
    unfold rate
    rw [Nat.mul_assoc,Nat.add_mul,Nat.mul_assoc]
    omega
  change k ≤ budget n u at hk
  unfold budget at hk
  calc
    k + (digits n u).length + 2 ≤ (u+1)*(2*n+3*u+16) := by nlinarith
    _ ≤ (u+1)*(rate p σ*(n+2)^4*logN n) := Nat.mul_le_mul_left _ bound
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

end
end Coconut.F4UniformMomentRun.Reciprocal

namespace Coconut.F4UniformMomentRun.Reciprocal
noncomputable section
open F4FixedFeedbackSchedule F4FixedFeedbackSchedule.CallerBank
open F4ClippedRatio (workBits rounds)
open ScaleBounds (Bounded)
open DecodePrecisionSchedule (queryBits)
open G5SharpLoadTime (ratioBits ratioRounds)
open F4ReciprocalTape (Sources Fresh digits prepare release orbit released Result)
open FiniteCircuit (basis dot)
set_option quotPrecheck false
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000
variable {a : ℕ} {e : F4ReciprocalTape.Layout a}
  {F : Layout a} {T : Term.Layout a} {Q g : Fin a} {s : Sources e}
  {v : Vec a} {n b t r k : ℕ} {bs : List Bool} {neg : Bool} {A B acc : ℝ}

open DecodePrecisionSchedule (accumulatorBits)
open ComputedMomentAccumulator (computedCoeff)
open GeneratedLoaderMomentRecords (records)
open F1ReturnToNextRequest (coefficientInteger magnitudeBits)
open BaseFourCodeInit (bitCode codeTolerance)
open G5SharpLoadTime (scan)
variable {p σ m : ℕ} {eps K : ℚ} {raw : Fin (m+1) → Bool}
local notation "N" => (m+1)
local notation "b₀" => Bus.budget p σ N
local notation "t₀" => queryBits p N
local notation "u₀" => ratioBits p σ N
local notation "ds" => digits N u₀
local notation "total" => Bus.duration p σ N ds bs
local notation "src" => deliver s F g v k
local notation "steps" => run s F T Q g v

/-- Timing from the returned row, including the outer launch. -/
theorem started_clock (P : G5SharpLoadTime.Program) (hr : F4ReciprocalTape.rate p P.sigma ≤ P.rate)
    (eq : P.sigma = σ)
    (tr : Transfer s F T Q g N b₀ t₀ r bs neg A B acc v k) :
    let L := ratioRounds p σ N
    ∃ overhead, 1+(k+2+total) = overhead + Joined.totalPasses u₀ L + (bs.length+1) ∧
      overhead ≤ (L+1)*(u₀+1)*scan P N := by
  have h := start_overhead p σ N (k+2) (by omega) tr.loop.reserve
  have rr : F4ReciprocalTape.rate p σ ≤ P.rate := eq ▸ hr
  refine ⟨k+2+(ds).length+2,?_,?_⟩
  · have et : Bus.ticks N b₀ t₀ = Joined.totalPasses u₀ (ratioRounds p σ N) := rfl
    simp only [Bus.duration,Bus.cost,et,Nat.add_assoc]
    omega
  exact h.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ rr)))

end
end Coconut.F4UniformMomentRun.Reciprocal

namespace Coconut.F4UniformMomentRun.Caller.PulseSpace
noncomputable section
open C7R9Tap (base)
open C7R9ReadyLayout (fixedSlot control)
open C7SameNetworkBoot (readerWidth)
open Successor (B C tag ready lane)
open PostC7BudgetSetup.BudgetTape (W)
open E3RequestWord (Addr gridBits)
open Relaxation.PrivatePC (Window Segment sources)
open Relaxation
open C7R9Network (Live HighRow)
open G2DeployedParameters (LowIdle)
open C7DeployedLayout (Fits callerAt push)
open Successor (physical exitCell)
open Groups (Group)
open DecodePrecisionSchedule (queryBits)
open ScaleBounds (Bounded)
set_option maxRecDepth 12000
set_option maxHeartbeats 1850000
set_option quotPrecheck false

variable {d a : ℕ} {P : Plan d a} (Q : PulseSpace P) (size : Q.w=28)
local notation "hu" => fixedSlot d 0
local notation "fin₀" => phase P 7

local notation "layout₀" => Q.layout size
local notation "e₀" => Q.bank size
variable {x y : Vec (base d)}
open C7DeployedLayout (Fits run callerAt)
open G2WaitCommit (fullRows frontRows Before Passive)
open G2DeployedParameters (LowIdle)
open G2ExitCarrierBound (Legal)
open G2TerminalTransport (silent_stored)
open Successor (physical Frame)
open Groups (Group)

variable {p n r₀ s₀ k₀ h₀ : ℕ} (R : ReadySlots.Layout p) (fit : Fits d R.base.base)
    (eps K : ℚ) (he : 0<eps) (fs : List (List Bool)) (ts : List (Group p h₀))
    (M : C7R9Network.Program d r₀ s₀) (res : G2WaitCommit.Room d k₀ R.base.base)
    (seed : Phys p) (word : Fin (n+1) → Bool)
local notation "L" => R.base.base
local notation "gs" => frontRows ts fit M res
local notation "last" => G2WaitCommit.commit h₀ fit M res
local notation "row" => fullRows ts fit M res
local notation "live" => run L (row) eps K he fs seed word
local notation "here" => Location R fit eps K he fs (row) seed word
local notation "domain" => Legal L gs last eps K he fs seed word
local notation "pre" => Before ts res fit M eps K he fs seed word



open G5SharpLoadTime

variable {g s : ℕ} (stop : Fin a) (core : List (Group a g))
    (leaf : Group (base d) s)
local notation "win" => Q.window
local notation "G₀" => (ts.length+G2DeployedParameters.groups M)

local notation "probe₀" => Q.firstGate p G₀ eps K
local notation "update₀" => Q.secondGate p G₀ eps K
local notation "attach₀" => Q.attachGate size p
local notation "final₀" => PrivatePC.finish R fit Q.cell
open FiniteCircuit (basis dot_basis dot_zero)
open Bus.Wide (project place project_at unchanged)
local notation "pc₃" => phase P 3
local notation "pc₄" => phase P 4
local notation "pc₅" => phase P 5
local notation "pc₂" => phase P 2
local notation "pc₇" => phase P 7
local notation "unitₛ" => Q.cell 359


open F4FixedFeedbackSchedule
open F4FixedFeedbackSchedule.CallerBank
open F4ClippedRatio (workBits rounds)
open F4ReciprocalTape (Sources digits)
open F4ReciprocalBitStream (frame)
open DecodePrecisionSchedule (accumulatorBits)
open ComputedMomentAccumulator (computedCoeff)
open GeneratedLoaderMomentRecords (records)
open F1ReturnToNextRequest (coefficientInteger magnitudeBits)
open BaseFourCodeInit (bitCode codeTolerance)
open Reciprocal (addr wrap wrap_read)
variable {u b : ℕ} {e : F4ReciprocalTape.Layout u} {S : Sources e}
    {F : Layout u} {T : Term.Layout u} {count flag : Fin u}
    (slot : Fin (u+2+2+2) ↪ Fin (base d)) (fallback : List (Group (base d) b))
    {v : Vec u} {r σ : ℕ} {bs : List Bool} {neg : Bool} {acc : ℝ}

local notation "N" => (n+1)
local notation "b₀" => Bus.budget p σ N
local notation "t₀" => queryBits p N
local notation "u₀" => ratioBits p σ N
local notation "ds" => digits N u₀
local notation "κ₀" => accumulatorBits p N
local notation "cost₀" => Bus.duration p σ N ds bs
local notation "ar₀" => Reciprocal.table S F T count flag
local notation "stop₀" => addr (F (.pc 13))
local notation "init₀" => addr (e (.pc .start))
local notation "car₀" => addr (F .carrier)
local notation "col₀" => Q.ratioArm slot ar₀ stop₀ init₀ fallback
local notation "wired" => Q.Installed size M stop core col₀ attach₀ probe₀ update₀ final₀ leaf
local notation "act₀" => Q.launch (slot init₀)
local notation "stage₀" => Groups.eval act₀ x
local notation "B₀" => x (fixedSlot d 20)
local notation "A₀" => x (fixedSlot d 19)
local notation "out₀" => slot (addr (T .acc))
local notation "steps" => Reciprocal.run S F T count flag v


/-- The addresses are fixed once, independently of the word and all
feedback indices. The coefficient producer has already retired. -/
structure RatioMap (Q : PulseSpace P) (S : Sources e) (F : Layout u) (T : Term.Layout u)
    (count : Fin u) (slot : Fin (u+2+2+2) ↪ Fin (base d)) : Prop where
  allowed : ∀ j, Q.ratioAddress (slot j)
  carrier : slot (addr (F .carrier))=Q.cell 359
  obsA : slot (addr (F .obsA))=fixedSlot d 19
  obsB : slot (addr (F .obsB))=fixedSlot d 20
  length : slot (addr S.len)=source P ⟨20,lt_of_lt_of_le (by decide : 20<26) (Nat.le_add_right _ _)⟩
  width : slot (addr S.prec)=source P ⟨22,lt_of_lt_of_le (by decide : 22<26) (Nat.le_add_right _ _)⟩
  rounds : slot (addr (F (.bits true)))=source P ⟨23,lt_of_lt_of_le (by decide : 23<26) (Nat.le_add_right _ _)⟩
  bits : slot (addr (T .stack))=source P ⟨24,lt_of_lt_of_le (by decide : 24<26) (Nat.le_add_right _ _)⟩
  sign : slot (addr (T .sign))=source P ⟨25,lt_of_lt_of_le (by decide : 25<26) (Nat.le_add_right _ _)⟩
  sum : slot (addr (T .acc))=source P ⟨6,lt_of_lt_of_le (by decide : 6<26) (Nat.le_add_right _ _)⟩
  tally : slot (addr count)=source P ⟨21,lt_of_lt_of_le (by decide : 21<26) (Nat.le_add_right _ _)⟩

/-- The single local start row can be composed into launch, without
invoking a separate decoder or charging twice for the same action. -/
theorem start_projection (maps : Q.RatioMap S F T count slot)
    {f : ℕ} (start : Group (u+2+2+2) f)
    (eval₀ : ∀ z, Groups.eval start z=Function.update z init₀ (z car₀))
    (unit : x hu=1) :
    project slot stage₀ = Groups.eval start (Function.update (project slot x) car₀ 1) := by
  rw [eval₀,Function.update_self]
  exact Q.launch_project slot (Q.disjoint_of_addr slot maps.allowed) car₀ init₀ maps.carrier unit

theorem depth_ratio :
    (Q.ratioArm slot ar₀ stop₀ init₀ fallback).length =
      max fallback.length ((ar₀).length+1) := by
  simp only [ratioArm,Router.depth,Successor.finish,place,F4FixedFeedbackSchedule.extendGroups,
    List.length_map,List.length_append,List.length_singleton]
  omega

variable (silent : Passive res ts) (high : HighRow M) (hk : BosBounds.GainBudget eps K)
include silent high hk

/-- One positive-length word, on the actual post-dispatch clock. The
local proof supplies only the finite arithmetic computation. Its input
is the projection after the *same* arm action, and the output uses the
same physical caller addresses. -/
theorem ratio_pass
    (pins : Reciprocal.Pins S F T count flag) (wires : Bus.Wiring F T count)
    (maps : Q.RatioMap S F T count slot) (lenSafe : Bus.Protected F T count S.len)
    (inst : wired) {j : ℕ} (loc : here j x) (prev : pre j)
    (init : Q.Available size x) (on : x pc₃=1) (dest : x pc₅=0)
    (proj : project slot stage₀ = wrap v)
    (entry : Reciprocal.Input S F T count flag N b₀ t₀ r bs neg A₀ B₀ acc v)
    {i : ℕ} {q : ℝ} (hr : r < N) (read : Bus.Read p σ r i eps K word q A₀ B₀)
    (old : Bus.PartialSum p eps K word r acc)
    (sg : neg = decide (coefficientInteger (records p eps K n) r < 0))
    (tape : bs = magnitudeBits (F3CoefficientRun.slots p N)
      (coefficientInteger (records p eps K n) r).natAbs) :
    ∃ (k : ℕ) (u₁ z w : Vec u) (y : Vec (base d)),
      let τ := k+2+cost₀
      let endAt := j+1+τ
      Reciprocal.Transfer S F T count flag N b₀ t₀ r bs neg A₀ B₀ acc v k ∧
      Bus.Slice F T count p σ N r ds bs neg A₀ B₀ acc (Reciprocal.deliver S F flag v k) u₁ z w ∧
      (∀ l<τ, ∃ ξ, here (j+1+l) ξ ∧ pre (j+1+l) ∧ project slot ξ=steps l) ∧
      (∀ l, j≤l → l<endAt → domain 5 l) ∧
      here endAt y ∧ pre endAt ∧ Q.Available size y ∧ y pc₃=0 ∧ y pc₄=0 ∧ y pc₅=1 ∧
      project slot y=wrap w ∧ y (slot stop₀)=1 ∧
      (∀ l, (∀ h, slot h ≠ l) → ¬band (P:=P) l → y l=x l) ∧
      y (source P ⟨20,lt_of_lt_of_le (by decide : 20<26) (Nat.le_add_right _ _)⟩)=Stack.encode (frame (N).bits.reverse) ∧
      y (source P ⟨21,lt_of_lt_of_le (by decide : 21<26) (Nat.le_add_right _ _)⟩)=Bus.tally (r+1) ∧
      Bus.ReadingError p eps K word r (z (F .y)) ∧
      y (source P ⟨6,lt_of_lt_of_le (by decide : 6<26) (Nat.le_add_right _ _)⟩) = acc + (computedCoeff (records p eps K n) r : ℝ) *
        z (F .y) / (2:ℝ)^κ₀ ∧
      Bus.PartialSum p eps K word (r+1) (y (source P ⟨6,lt_of_lt_of_le (by decide : 6<26) (Nat.le_add_right _ _)⟩)) ∧
      |y (source P ⟨6,lt_of_lt_of_le (by decide : 6<26) (Nat.le_add_right _ _)⟩)| ≤ 1/4 ∧
      (r+1=N → |(2:ℝ)^κ₀ * y (source P ⟨6,lt_of_lt_of_le (by decide : 6<26) (Nat.le_add_right _ _)⟩) - bitCode word| < codeTolerance N) ∧
      (∀ l ≤ cost₀, steps (k+2+l) =
        Bus.extend (Bus.run F T count (Bus.pack (Reciprocal.deliver S F flag v k)) l)) := by
  have sep := Q.disjoint_of_addr slot maps.allowed
  obtain ⟨startLegal,at₀,before₀,active,off,yes,no,_,keep⟩ :=
    Q.arm_ratio size R fit eps K he fs ts M res seed word stop core leaf slot ar₀ stop₀ init₀
      fallback silent high hk inst sep car₀ maps.carrier init on dest loc prev
  obtain ⟨k,u₁,z,w,tr,path,early,end₀,exit,tail,box,err,written,part,small,bound⟩ :=
    Reciprocal.round pins wires R.base.base.base.reader.base he hk entry hr read old sg tape
  let τ := k+2+cost₀
  have nz : 0<τ := by unfold τ;omega
  have agree (l) : (Groups.run ar₀)^[l] (project slot stage₀)=steps l := by rw [proj];rfl
  have val (l) (hl : l<τ) : Bounded 1 ((Groups.run ar₀)^[l] (project slot stage₀)) ∧
      (Groups.run ar₀)^[l] (project slot stage₀) stop₀ = 0 := by
    rw [agree]; exact early l hl
  have top : Bounded 1 ((Groups.run ar₀)^[τ] (project slot stage₀)) ∧
      (Groups.run ar₀)^[τ] (project slot stage₀) stop₀ = 1 := by
    rw [agree]
    refine ⟨?_,exit⟩
    rw [show steps τ=wrap w from end₀]
    exact Reciprocal.wrap_box box
  let y := Successor.update pc₄ pc₅ (slot stop₀)
    ((Groups.run (place slot ar₀))^[τ] stage₀)
  obtain ⟨rows,at₁,before₁,ready,drop,idle,next,final,stay⟩ :=
    Q.traverse size R fit eps K he fs ts M res seed word stop core leaf slot ar₀ stop₀ init₀
      fallback silent high hk inst sep active off yes no at₀ before₀ nz val top
  have image : project slot y=wrap w := final.trans ((agree τ).trans end₀)
  have get (l) : y (slot (addr l)) = w l := (congrFun image (addr l)).trans (wrap_read w l)
  have sum : y (source P ⟨6,lt_of_lt_of_le (by decide : 6<26) (Nat.le_add_right _ _)⟩)=w (T .acc) := by rw [←maps.sum,get]
  refine ⟨k,u₁,z,w,y,tr,path,?_,?_,at₁,before₁,ready,drop,idle,next,image,?_,?_,?_,?_,
    err,sum.trans written,?_,?_,?_,tail⟩
  · intro l hl
    exact ⟨_,(rows l hl).1,(rows l hl).2.1,
      (project_at slot ar₀ stage₀ l).trans (agree l)⟩
  · intro l hl h
    rcases hl.eq_or_lt with rfl|lt
    · exact startLegal
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le lt
    exact (rows b (by omega)).2.2
  · exact (get _).trans ((path.out.pc _).trans (if_pos rfl))
  · intro l hl free
    exact (stay l hl (fun b => free (.inr (.inl b))) (fun b => free (.inr (.inr b)))).trans
      (keep l free (fun h => hl _ (maps.carrier.trans h.symm)) (hl _).symm)
  · rw [← maps.length,get]
    exact (path.out.preserve lenSafe).trans (tr.len.trans entry.fresh.len)
  · rw [← maps.tally,get]
    exact path.out.round
  · rw [sum]; exact part
  · rw [sum]; exact small
  · rw [sum]; exact bound

end
end Coconut.F4UniformMomentRun.Caller.PulseSpace

namespace Coconut.F4UniformMomentRun.Caller.PulseSpace
noncomputable section
open C7R9Tap (base)
open C7R9ReadyLayout (fixedSlot control)
open C7SameNetworkBoot (readerWidth)
open Successor (B C tag ready lane)
open PostC7BudgetSetup.BudgetTape (W)
open E3RequestWord (Addr gridBits)
open Relaxation.PrivatePC (Window Segment sources)
open Relaxation
open C7R9Network (Live HighRow)
open G2DeployedParameters (LowIdle)
open C7DeployedLayout (Fits callerAt push)
open Successor (physical exitCell)
open Groups (Group)
open DecodePrecisionSchedule (queryBits)
open ScaleBounds (Bounded)
set_option maxRecDepth 12000
set_option maxHeartbeats 1850000
set_option quotPrecheck false

variable {d a : ℕ} {P : Plan d a} (Q : PulseSpace P) (size : Q.w=28)
local notation "hu" => fixedSlot d 0
local notation "fin₀" => phase P 7

local notation "layout₀" => Q.layout size
local notation "e₀" => Q.bank size
variable {x y : Vec (base d)}
open C7DeployedLayout (Fits run callerAt)
open G2WaitCommit (fullRows frontRows Before Passive)
open G2DeployedParameters (LowIdle)
open G2ExitCarrierBound (Legal)
open G2TerminalTransport (silent_stored)
open Successor (physical Frame)
open Groups (Group)

variable {p n r₀ s₀ k₀ h₀ : ℕ} (R : ReadySlots.Layout p) (fit : Fits d R.base.base)
    (eps K : ℚ) (he : 0<eps) (fs : List (List Bool)) (ts : List (Group p h₀))
    (M : C7R9Network.Program d r₀ s₀) (res : G2WaitCommit.Room d k₀ R.base.base)
    (seed : Phys p) (word : Fin (n+1) → Bool)
local notation "L" => R.base.base
local notation "gs" => frontRows ts fit M res
local notation "last" => G2WaitCommit.commit h₀ fit M res
local notation "row" => fullRows ts fit M res
local notation "live" => run L (row) eps K he fs seed word
local notation "here" => Location R fit eps K he fs (row) seed word
local notation "domain" => Legal L gs last eps K he fs seed word
local notation "pre" => Before ts res fit M eps K he fs seed word



open G5SharpLoadTime

variable {g s : ℕ} (stop : Fin a) (core : List (Group a g))
    (leaf : Group (base d) s)
local notation "win" => Q.window
local notation "G₀" => (ts.length+G2DeployedParameters.groups M)

local notation "probe₀" => Q.firstGate p G₀ eps K
local notation "update₀" => Q.secondGate p G₀ eps K
local notation "attach₀" => Q.attachGate size p
local notation "final₀" => PrivatePC.finish R fit Q.cell
open FiniteCircuit (basis dot_basis dot_zero)
open Bus.Wide (project place project_at unchanged)
local notation "pc₃" => phase P 3
local notation "pc₄" => phase P 4
local notation "pc₅" => phase P 5
local notation "pc₂" => phase P 2
local notation "pc₇" => phase P 7
local notation "unitₛ" => Q.cell 359


open F4FixedFeedbackSchedule
open F4FixedFeedbackSchedule.CallerBank
open F4ClippedRatio (workBits rounds)
open F4ReciprocalTape (Sources digits)
open F4ReciprocalBitStream (frame)
open DecodePrecisionSchedule (accumulatorBits)
open ComputedMomentAccumulator (computedCoeff)
open GeneratedLoaderMomentRecords (records)
open F1ReturnToNextRequest (coefficientInteger magnitudeBits)
open BaseFourCodeInit (bitCode codeTolerance)
open Reciprocal (addr wrap wrap_read)
variable {u b : ℕ} {e : F4ReciprocalTape.Layout u} {S : Sources e}
    {F : Layout u} {T : Term.Layout u} {count flag : Fin u}
    (slot : Fin (u+2+2+2) ↪ Fin (base d)) (fallback : List (Group (base d) b))
    {v : Vec u} {r σ : ℕ} {bs : List Bool} {neg : Bool} {acc : ℝ}

local notation "N" => (n+1)
local notation "b₀" => Bus.budget p σ N
local notation "t₀" => queryBits p N
local notation "u₀" => ratioBits p σ N
local notation "ds" => digits N u₀
local notation "κ₀" => accumulatorBits p N
local notation "cost₀" => Bus.duration p σ N ds bs
local notation "ar₀" => Reciprocal.table S F T count flag
local notation "stop₀" => addr (F (.pc 13))
local notation "init₀" => addr (e (.pc .start))
local notation "car₀" => addr (F .carrier)
local notation "col₀" => Q.ratioArm slot ar₀ stop₀ init₀ fallback
local notation "wired" => Q.Installed size M stop core col₀ attach₀ probe₀ update₀ final₀ leaf
local notation "act₀" => Q.launch (slot init₀)
local notation "stage₀" => Groups.eval act₀ x
local notation "B₀" => x (fixedSlot d 20)
local notation "A₀" => x (fixedSlot d 19)
local notation "out₀" => slot (addr (T .acc))
local notation "steps" => Reciprocal.run S F T count flag v



open EncodedConstantParser (bitStack)
open ConstantParserPrefixCost (binary)

/-- Six restored source registers of the caller. The seventh digital
operand is the counter in RequestInputs. The observed pair is not
stored here and must come from this very RETURN. -/
structure RatioWords (P : Plan d a) (p σ n : ℕ) (bs : List Bool) (neg : Bool)
    (acc : ℝ) (x : Vec (base d)) : Prop where
  length : x (source P ⟨20,lt_of_lt_of_le (by decide : 20<26) (Nat.le_add_right _ _)⟩)=Stack.encode (frame n.bits.reverse)
  width : x (source P ⟨22,lt_of_lt_of_le (by decide : 22<26) (Nat.le_add_right _ _)⟩)=bitStack (binary (ratioBits p σ n))
  rounds : x (source P ⟨23,lt_of_lt_of_le (by decide : 23<26) (Nat.le_add_right _ _)⟩)=bitStack (binary (ratioRounds p σ n))
  bits : x (source P ⟨24,lt_of_lt_of_le (by decide : 24<26) (Nat.le_add_right _ _)⟩)=F4EncodedPopGate.encode bs
  sign : x (source P ⟨25,lt_of_lt_of_le (by decide : 25<26) (Nat.le_add_right _ _)⟩)=if neg then 1 else 0
  sum : x (source P ⟨6,lt_of_lt_of_le (by decide : 6<26) (Nat.le_add_right _ _)⟩)=acc

theorem words_kept (w : RatioWords P p σ n bs neg acc x)
    (keep : ∀ l : Idx P, l.val≠1 → y (source P l)=x (source P l)) :
    RatioWords P p σ n bs neg acc y :=
  ⟨(keep _ (show (20:ℕ)≠1 by decide)).trans w.length,
   (keep _ (show (22:ℕ)≠1 by decide)).trans w.width,
   (keep _ (show (23:ℕ)≠1 by decide)).trans w.rounds,
   (keep _ (show (24:ℕ)≠1 by decide)).trans w.bits,
   (keep _ (show (25:ℕ)≠1 by decide)).trans w.sign,
   (keep _ (show (6:ℕ)≠1 by decide)).trans w.sum⟩

/-- Static start interface. The quantified state need only satisfy the
real address equalities and blank scratch. No feedback orbit is assumed. -/
def Loader (Q : PulseSpace P) (S : Sources e) (F : Layout u) (T : Term.Layout u)
    (count flag : Fin u) (slot : Fin (u+2+2+2) ↪ Fin (base d)) : Prop :=
  ∀ (p σ n r : ℕ) (bs : List Bool) (neg : Bool) (acc : ℝ) (x : Vec (base d)),
    Bounded 1 x → (∀ l : Fin (base d), Q.E≤l.val → x l=0) →
    x (fixedSlot d 19) ∈ Set.Icc 0 1 → x (fixedSlot d 20) ∈ Set.Icc 0 1 →
    RatioWords P p σ n bs neg acc x → x (source P ⟨21,lt_of_lt_of_le (by decide : 21<26) (Nat.le_add_right _ _)⟩)=Bus.tally r →
    ∃ v, Function.update (Function.update (project slot x) (addr (F .carrier)) 1)
        (addr (e (.pc .start))) 1 = wrap v ∧
      Reciprocal.Input S F T count flag n (Bus.budget p σ n) (queryBits p n)
        r bs neg (x (fixedSlot d 19)) (x (fixedSlot d 20)) acc v

theorem loader_start {f : ℕ} (start : Group (u+2+2+2) f)
    (eval₀ : ∀ z, Groups.eval start z=Function.update z init₀ (z car₀))
    (input : ∀ (p σ n r : ℕ) (bs : List Bool) (neg : Bool) (acc : ℝ) (x : Vec (base d)),
      Bounded 1 x → (∀ l : Fin (base d), Q.E≤l.val → x l=0) →
      x (fixedSlot d 19) ∈ Set.Icc 0 1 → x (fixedSlot d 20) ∈ Set.Icc 0 1 →
      RatioWords P p σ n bs neg acc x → x (source P ⟨21,lt_of_lt_of_le (by decide : 21<26) (Nat.le_add_right _ _)⟩)=Bus.tally r →
      ∃ v, Groups.eval start (Function.update (project slot x) car₀ 1) = wrap v ∧
        Reciprocal.Input S F T count flag n (Bus.budget p σ n) (queryBits p n)
          r bs neg (x (fixedSlot d 19)) (x (fixedSlot d 20)) acc v) :
    Q.Loader S F T count flag slot := by
  intro p₁ σ₁ n₁ r₁ tape sg value row₀ box clear a₀ b₁ stored tick
  obtain ⟨z,eq,h⟩ := input _ _ _ _ _ _ _ _ box clear a₀ b₁ stored tick
  rw [eval₀,Function.update_self] at eq
  exact ⟨z,eq,h⟩



/-- The low thirteen G.3 registers, including the signed k frame,
survive from the actual CALL to the accumulation boundary. -/
theorem g3_shield (i : Idx P) (lo : 7 ≤ i.val) (hi : i.val < 20) :
    Q.shield (source P i) ∧ ¬band (P:=P) (source P i) := by
  have low : 206≤B := by unfold B;omega
  have room : B+2+16≤C a := Nat.add_le_add_left P.lo _
  have val : (source P i).val=B+2+(i.val-4) := by
    change index P i.val=_
    simp (disch := omega) only [index,if_pos,if_neg]
  have ne (j : Fin 8) : source P i ≠ phase P j := by
    intro eq
    have v : (source P i).val=C a+2+j.val := congrArg Fin.val eq
    omega
  exact ⟨.inr (.inr (.inl (by omega))),fun b => b.elim (ne 3) (fun b' => b'.elim (ne 4) (ne 5))⟩

theorem g3_held {m : ℕ} (slot : Fin m ↪ Fin (base d)) (sep : Q.DisjointRatio slot)
    {z : Vec (base d)}
    (held : ∀ l : Idx P, l.val≠1 → x (source P l)=z (source P l))
    (stay : ∀ l, (∀ h, slot h≠l) → ¬band (P:=P) l → y l=x l)
    (i : Idx P) (lo : 7 ≤ i.val) (hi : i.val<20) :
    y (source P i)=z (source P i) := by
  obtain ⟨safe,free⟩ := Q.g3_shield i lo hi
  exact (stay _ (fun j e => sep.outer j (e.symm ▸ safe)) free).trans (held i (by omega))

variable (silent : Passive res ts) (high : HighRow M) (hk : BosBounds.GainBudget eps K)
include silent high hk
local notation "qinput" => Sample.readInput L eps K he fs (row) seed word
local notation "obs" => Sample.readings L eps K he fs (row) seed word
local notation "sum₀" => source P ⟨6,lt_of_lt_of_le (by decide : 6<26) (Nat.le_add_right _ _)⟩
local notation "round₀" => source P ⟨21,lt_of_lt_of_le (by decide : 21<26) (Nat.le_add_right _ _)⟩
local notation "len₀" => source P ⟨20,lt_of_lt_of_le (by decide : 20<26) (Nat.le_add_right _ _)⟩
local notation "coef₀" => computedCoeff (records p eps K n) r

/-- Feedback rows for Horner initialization, division and accumulation
on the same return. The observations and duration are outputs. -/
theorem settle
    (pins : Reciprocal.Pins S F T count flag) (wires : Bus.Wiring F T count)
    (maps : Q.RatioMap S F T count slot) (lenSafe : Bus.Protected F T count S.len)
    (start : Q.Loader S F T count flag slot) (inst : wired)
    (price : G5SharpLoadTime.Program) (rate : F4ReciprocalTape.rate p price.sigma ≤ price.rate)
    (fixed : price.sigma=σ)
    {cut t m : ℕ} {buf : Vec p} {stack : List (Fin 4)}
    (prev : pre t) (inp : RequestInputs P p N r (source P) x)
    (words : RatioWords P p σ N bs neg acc x)
    (receipt : Delivered P R fit eps K he fs ts M res seed word cut t m r σ buf x 3 stack)
    (hr : r<N) (old : Bus.PartialSum p eps K word r acc)
    (sg : neg = decide (coefficientInteger (records p eps K n) r < 0))
    (tape : bs = magnitudeBits (F3CoefficientRun.slots p N)
      (coefficientInteger (records p eps K n) r).natAbs) :
    let cap := t+(m+1)
    let cur := cap+3
    let q := qinput cap (EosRead.pos R.base.base.base.reader 8)
    ∃ (back : Vec (base d)) (c : ℝ) (k overhead : ℕ) (load div y : Vec (base d)),
      let A := back (fixedSlot d 19)
      let B₁ := back (fixedSlot d 20)
      let ys := slot (addr (F .y))
      let elapsed := k+2+cost₀
      let ls := k+2+((ds).length+1)
      let li := k+2+((ds).length+1+Bus.ticks N b₀ t₀)
      let endAt := cur+1+elapsed
      here cur back ∧ 0<c ∧ A=(obs cap).1/c ∧ B₁=(obs cap).2/c ∧
      Bus.Read p σ r (N+2+cap) eps K word q A B₁ ∧
      here (cur+1+ls) load ∧ load ys=F4RealRatioLoop.truncatedStart N u₀ A ∧
      (N=1 → ds=[] ∧ load ys=A) ∧
      here (cur+1+li) div ∧ div ys=Bus.sample p σ N A B₁ ∧
      Bus.ReadingError p eps K word r (div ys) ∧
      here endAt y ∧ pre endAt ∧ (∀ l, cut≤l → l<endAt → domain 5 l) ∧
      Q.Available size y ∧ y pc₃=0 ∧ y pc₄=0 ∧ y pc₅=1 ∧ y (slot stop₀)=1 ∧
      y len₀=Stack.encode (frame (N).bits.reverse) ∧ y round₀=Bus.tally (r+1) ∧
      y sum₀=acc + (coef₀ : ℝ) * div ys / (2:ℝ)^κ₀ ∧
      Bus.PartialSum p eps K word (r+1) (y sum₀) ∧ |y sum₀| ≤ 1/4 ∧
      (r+1=N → |(2:ℝ)^κ₀ * y sum₀ - bitCode word| < codeTolerance N) ∧
      1+elapsed=overhead+Joined.totalPasses u₀ (ratioRounds p σ N)+(bs.length+1) ∧
      overhead ≤ (ratioRounds p σ N+1)*(u₀+1)*scan price N ∧
      back (source P ⟨1,lt_of_lt_of_le (by decide : 1<26) (Nat.le_add_right _ _)⟩)=Stack.encode stack ∧
      (∀ i : Idx P, 7 ≤ i.val → i.val < 20 → y (source P i)=x (source P i)) ∧
      (∀ l : Fin (base d), Q.E ≤ l.val → back l=0) ∧
      (∀ l : Idx P, l.val≠1 → back (source P l)=x (source P l)) ∧
      (∀ l, (∀ h, slot h≠l) → ¬band (P:=P) l → y l=back l) := by
  intro cap cur q
  obtain ⟨back,c,pos,loc,before₀,paid,ready,on,off,dest,clear,data,ret,held,obsA,obsB,ha,hb,huB,read⟩ :=
    Q.resume_operands R fit eps K he fs ts M res seed word prev inp receipt
  have inv : Q.Available size back :=
    ⟨ready,clear _ (Nat.le_add_right Q.E 0),clear _ (Nat.le_add_right Q.E 1),off⟩
  have RA : back (fixedSlot d 19) ∈ Set.Icc 0 1 :=
    ⟨ha.1,ha.2.trans (by norm_num)⟩
  have RB : back (fixedSlot d 20) ∈ Set.Icc 0 1 :=
    ⟨hb.le,huB.trans (by norm_num)⟩
  have kept := words_kept words held
  obtain ⟨v₀,proj,entry⟩ := start p σ N r bs neg acc back ready.route.box clear RA RB kept data.counter
  have image := (Q.launch_project slot (Q.disjoint_of_addr slot maps.allowed)
    car₀ init₀ maps.carrier ready.route.one).trans proj
  obtain ⟨k,u₁,z,w,y,tr,path,prefixes,more,done,after₁,ok,lo₃,lo₄,hi₅,_,stopped,stay,
    len,tick,err,written,part,small,final,trace⟩ :=
    Q.ratio_pass size R fit eps K he fs ts M res seed word stop core leaf slot fallback
      silent high hk pins wires maps lenSafe inst loc before₀ inv on dest image entry hr read old sg tape
  obtain ⟨overhead,time,fee⟩ := Reciprocal.started_clock price rate fixed tr
  have seen (l) (lt : l<cost₀) (out : Vec u)
      (at₀ : Bus.run F T count (Bus.pack (Reciprocal.deliver S F flag v₀ k)) l=Bus.pack out) :
      ∃ ξ, here (cur+1+(k+2+l)) ξ ∧ ξ (slot (addr (F .y)))=out (F .y) := by
    obtain ⟨ξ,hit,_,eq⟩ := prefixes (k+2+l) (Nat.add_lt_add_left lt _)
    have im : project slot ξ = wrap out := by
      rw [eq,trace l lt.le,at₀]
      rfl
    exact ⟨ξ,hit,(congrFun im (addr (F .y))).trans (wrap_read _ _)⟩
  obtain ⟨load,hit₁,init₁⟩ := seen _ (by unfold Bus.duration Bus.cost;omega) u₁ path.load
  obtain ⟨div,hit₂,div₁⟩ := seen _ (by unfold Bus.duration Bus.cost;omega) z path.div
  have value : z (F .y)=Bus.sample p σ N (back (fixedSlot d 19)) (back (fixedSlot d 20)) := by
    rw [← wires.source]
    exact path.reads.next.source
  refine ⟨back,c,k,overhead,load,div,y,loc,pos,obsA,obsB,read,hit₁,init₁.trans path.init,
    ?_,hit₂,div₁.trans value,?_,done,after₁,?_,ok,lo₃,lo₄,hi₅,stopped,len,tick,?_,part,
    small,final,time,fee,ret,Q.g3_held slot (Q.disjoint_of_addr slot maps.allowed) held stay,clear,held,stay⟩
  · intro h
    have n₀ : n=0 := by omega
    subst n
    exact ⟨by simp [F4ReciprocalTape.digits],
      init₁.trans (by simpa only [F4RealRatioLoop.truncatedStart,if_true] using path.init)⟩
  · rw [div₁];exact err
  · intro j hj h
    by_cases lt : j<cur
    · exact paid j hj lt
    exact more j (le_of_not_gt lt) h
  · rw [div₁];exact written

end
end Coconut.F4UniformMomentRun.Caller.PulseSpace
