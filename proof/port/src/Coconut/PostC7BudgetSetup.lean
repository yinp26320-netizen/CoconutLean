import Coconut.G5SharpLoadTime
import Coconut.C7DeployedLayout

set_option backward.isDefEq.respectTransparency false

/-! C.7 to G.3 (145 pages, pp. 69–70, 111, 115–116 and 119–122).

A projected C.7 record, the result of interpreting that record, and a
subsequent physical write are distinct. In particular, a stack of the
correct *value* on the host is not a new row of the prefilled network.
The cursor after the actual first pop is used below. -/

namespace Coconut.PostC7BudgetSetup

open F4ReciprocalBitStream (Glyph valueLE readRecord frame recordBit)
open C7FixedTrialToRecords C7RecoveredLengthRecords
open C7FixedTrialToRecords.Round2Output (Published pub pubWidth)
open C7R6Recirculate (ports rows)
open C7R7BinaryPublish (nativeBody rawWidth radius)
open C7R6SearchBank (readAt)
open C7SameNetworkBoot (readerWidth)
open ConstantParserPrefixCost EncodedParserFeedbackRun
open G5SharpLoadTime DecodePrecisionSchedule ParameterEvaluationPrecision
open LoaderPrefixBudget CaptureAnchorPrecision

set_option maxRecDepth 8500
set_option maxHeartbeats 1800000

/-- Four input tapes. On the length tape the plus sign has already been
consumed. The total, width and exponent tapes still have their signs. -/
structure Heads where
  total : List Glyph
  digits : List Glyph
  width : List Glyph
  exponent : List Glyph
  deriving DecidableEq, Repr

def heads (w z : List Bool) (p σ : ℕ) : Heads :=
  ⟨frame w, Writer.bits z ++ [3], frame (binary p), frame (binary σ)⟩

def readNat (xs : List Glyph) : Option ℕ := (readRecord xs).map fun result => valueLE result.bitsLE

private theorem frame_value (w : List Bool) : readNat (frame w) = some (valueLE w.reverse) := by
  unfold readNat
  rw [show frame w = frame w ++ [] by simp, F4ReciprocalBitStream.readRecord_framed]
  rfl

private theorem bits_value (n : ℕ) : valueLE n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [valueLE]
  | bit b m h ih =>
    rw [Nat.bits_append_bit m b h, valueLE, ih]
    cases b <;> simp [Nat.bit, Nat.add_comm]

private theorem binary_value (n : ℕ) : readNat (frame (binary n)) = some n := by
  rw [frame_value]
  by_cases h : n = 0
  · subst n; rfl
  · simp only [binary, if_neg h, List.reverse_reverse, bits_value]

/-- Straight-line specification of the four multiplications and final shift. -/
def budgetValue (N σ : ℕ) :=
  let a := N*N
  let b := a*a
  let c := b*b
  (c*N) <<< σ

theorem budgetValue_eq (N σ : ℕ) : budgetValue N σ = positionBudget N σ := by
  unfold budgetValue positionBudget
  rw [Nat.shiftLeft_eq]
  ring

/-- Requested records. These are values to be written, not physical states. -/
structure Plan where
  V : ℕ
  b : ℕ
  t : ℕ
  ta : ℕ
  k : ℕ
  node : ℕ
  weight : ℕ
  gridLog : ℕ
  deriving DecidableEq, Repr

def plan (p n V : ℕ) : Plan :=
  ⟨V, anchorBits p V, queryBits p n, coefficientBits n, accumulatorBits p n,
    nodeBits p n, weightBits p n, Nat.clog 2 n⟩

/-- The ratio consumer keeps the published length spelling, including any
leading zeros. Its two other framed records are reusable for every round. -/
def Plan.ratioRecords (x : Plan) (z : List Bool) (tail : F4ReciprocalBitStream.Records) :=
  F4ReciprocalBitStream.framedRecords z (payload x.b) (payload x.t) tail

/-- F5Outer uses the exponent of 8 times the grid, followed by t. -/
def Plan.parameters (x : Plan) :=
  frame (3+x.gridLog).bits.reverse ++ frame x.t.bits.reverse

def Plan.roundZero (_ : Plan) := frame []

/-- Invalid frames and inconsistent lengths fail. The empty branch is
selected before accessing the width or exponent records. -/
inductive Action where
  | cleanup
  | setup (x : Plan)
  deriving DecidableEq, Repr

def interpret (u : Heads) : Option Action := do
  let n ← readNat (2 :: u.digits)
  if n = 0 then return .cleanup
  let N ← readNat u.total
  if N ≠ n+2 then none else
    let p ← readNat u.width
    let σ ← readNat u.exponent
    return .setup (plan p n (budgetValue N σ))

theorem interpret_heads {w z : List Bool} {n : ℕ} (hw : valueLE w.reverse = n+2)
    (hz : valueLE z.reverse = n) (p σ : ℕ) :
    interpret (heads w z p σ) = some (if n = 0 then .cleanup else
      .setup (plan p n (positionBudget (n+2) σ))) := by
  have h : readNat (2 :: (heads w z p σ).digits) = some n :=
    (frame_value z).trans (congrArg some hz)
  have ht : readNat (heads w z p σ).total = some (n+2) :=
    (frame_value w).trans (congrArg some hw)
  unfold interpret
  simp only [h, ht, Option.pure_def]
  by_cases hn : n = 0
  · simp [hn]
  · simp [hn, heads, binary_value, budgetValue_eq]

/-- Two actual capture positions can use the same framed anchor and t.
Neither bound is obtained from the other reading. -/
theorem two_captures {p n σ i j : ℕ} (hp : 0 < p)
    (hi : 0 < i) (hiV : i ≤ positionBudget (n+2) σ)
    (hj : 0 < j) (hjV : j ≤ positionBudget (n+2) σ)
    {B₁ B₂ : ℝ} (h₁ : 1 / (48 * (p : ℝ)^3 * (i : ℝ)^2) ≤ B₁)
    (h₂ : 1 / (48 * (p : ℝ)^3 * (j : ℝ)^2) ≤ B₂) :
    let b := (plan p n (positionBudget (n+2) σ)).b
    (2 : ℝ)^(-(b : ℤ)) ≤ B₁ ∧ (2 : ℝ)^(-(b : ℤ)) ≤ B₂ :=
  ⟨dyadic_le_capture hp hi hiV h₁, dyadic_le_capture hp hj hjV h₂⟩

private theorem ceil_eq (a : ℕ) : F4ReciprocalBitStream.ceilLog2 a = Nat.clog 2 a :=
  Nat.le_antisymm ((F4ReciprocalBitStream.ceilLog2_le_iff _ _).mpr
    (Nat.le_pow_clog (by decide) _)) ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    ((F4ReciprocalBitStream.ceilLog2_le_iff _ _).mp le_rfl))

theorem direct_record (x : Plan) (z : List Bool) (hz : valueLE z.reverse = 1)
    (tail : F4ReciprocalBitStream.Records) :
    F4ReciprocalBitStream.run (x.ratioRecords z tail) = some .directA :=
  F4ReciprocalBitStream.run_directA _ _ _ _ hz

theorem ratio_records {n : ℕ} (p σ : ℕ) (z : List Bool) (hz : valueLE z.reverse = n)
    (hn : 1 < n) (tail : F4ReciprocalBitStream.Records) :
    let x := plan p n (positionBudget (n+2) σ)
    ∃ out, F4ReciprocalBitStream.run (x.ratioRecords z tail) = some (.reciprocal out) ∧
      out.precision = ratioRounds p σ n ∧ out.budget = ratioBits p σ n ∧
      valueLE out.bits = 2^(ratioBits p σ n) / n ∧
      valueLE out.remainder = 2^(ratioBits p σ n) % n ∧
      out.inputReads = z.length + (payload x.b).length + (payload x.t).length + 6 ∧
      out.unread = tail := by
  intro x
  obtain ⟨out, run, hprec, hbudget, _, _, hq, hr, ht, hu⟩ :=
    F4ReciprocalBitStream.run_framed z (payload x.b) (payload x.t) tail (hz.symm ▸ hn)
  simp only [payload_value, hz, F4ReciprocalBitStream.digitBudget,
    F4ReciprocalBitStream.precision, ceil_eq] at hprec hbudget hq hr
  exact ⟨out, run, hprec, hbudget, hq, hr, ht, hu⟩
/-- The actual normalized C.7 public output and retained parameter rows. -/
def Shows (y : Vec pubWidth) (reg : EncodedParserGates.Reg → ℝ) (u : Heads) : Prop :=
  y (pub .total) = Stack.encode u.total ∧
  y (pub .length) = Stack.encode (2 :: u.digits) ∧
  y (pub .nextDigits) = Stack.encode u.digits ∧
  reg (.right 0) = Stack.encode u.width ∧ reg (.right 5) = Stack.encode u.exponent

theorem shows_unique {y : Vec pubWidth} {reg : EncodedParserGates.Reg → ℝ} {u v : Heads}
    (h : Shows y reg u) (k : Shows y reg v) : u = v := by
  obtain ⟨hu, _, hd, hp, hs⟩ := h
  obtain ⟨ku, _, kd, kp, ks⟩ := k
  have e₁ := Stack.encode_injective (hu.symm.trans ku)
  have e₂ := Stack.encode_injective (hd.symm.trans kd)
  have e₃ := Stack.encode_injective (hp.symm.trans kp)
  have e₄ := Stack.encode_injective (hs.symm.trans ks)
  cases u; cases v
  simp_all

private theorem signed_eq (w : List Bool) :
    EncodedConstantParser.symbolStack (signedRecord w) = Stack.encode (frame w) := by
  simp only [EncodedConstantParser.symbolStack, signedRecord, List.map_cons, List.map_append,
    List.map_map, List.map_nil]
  rfl

theorem published_heads {x y : Vec pubWidth} {reg : EncodedParserGates.Reg → ℝ}
    {w z : List Bool} (pub₀ : Published w z [] [] x y) (f : FixedFields) (σ : ℕ)
    {u : ℝ} (hreg : ∀ r, reg r = finishedValue u (sixPayloads f σ) rfl r) :
    Shows y reg (heads w z f.width σ) := by
  refine ⟨pub₀.totalNext.trans (pub₀.total.trans ?_),
    pub₀.lengthNext.trans (pub₀.length.trans ?_), pub₀.signPopped, ?_, ?_⟩
  · simp [heads]
  · rw [List.append_nil]; rfl
  · rw [hreg]; exact signed_eq (binary f.width)
  · rw [hreg]; exact signed_eq (binary σ)

/-- The sensor is the same quotient as raw_parameters and is evaluated on
the program half of a full wordRun hidden state. -/
noncomputable def registers (m q : ℕ) (x : Phys (C7R4CommonRead.w m q))
    (r : EncodedParserGates.Reg) : ℝ :=
  x (.inl (C7R4ArchiveWriter.sourcePort
    (C7R4CycleEntry.leftPort m q (Entry.reg (RawShort.K m) r)))) /
    x (.inl (C7R4CommonRead.shortAt m q .unit))

section Readout

variable {q h n : ℕ} (D : C7R6SearchBank.Ports q) (work : List (Groups.Group q h))
    (m : ℕ) (eps K : ℚ) (heps : 0 < eps) (f : FixedFields) (σ : ℕ)
    (seed : Phys (readerWidth (C7R4CommonRead.w m q) + C7R4CommonRead.w m q)) (raw : Fin n → Bool)

local notation "fs" => sixPayloads f σ
local notation "groups" => C7R4CommonRead.table m work D.archive
local notation "output" => readAt D work m eps K heps fs seed raw
local notation "phys" => C7R4CommonRead.actual m work D.archive eps K heps fs seed raw

/-- Neither the precision flat value nor a stack encoding is supplied by
the caller. This result also specifies which outputs are still immutable. -/
theorem actual_heads (hK : 0 < K) {i : ℕ} (hi : parserTicks fs ≤ i)
    {w z : List Bool} (pub₀ : Published w z [] [] (output i) (output (i+1))) :
    Shows (output (i+1)) (registers m q (phys (i+1))) (heads w z f.width σ) := by
  apply published_heads pub₀ f σ (u := BosRead.fingerprint (n+1))
  intro r
  obtain ⟨j, e⟩ := Nat.exists_eq_add_of_le (hi.trans (Nat.le_succ i))
  rw [Nat.succ_eq_add_one] at e
  rw [e]
  exact C7R6SearchBank.raw_parameters D work m eps K heps fs seed raw hK rfl j r

/-- The physical ratio of every signed constant stack stays nonzero on
every later pass. Clearing the sixth field is already impossible here. -/
theorem retained_fields (hK : 0 < K) {t : ℕ} (ht : parserTicks fs ≤ t) (j : Fin 6) :
    registers m q (phys t) (.right j) ≠ 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  have hr := C7R6SearchBank.raw_parameters D work m eps K heps fs seed raw hK rfl d (.right j)
  intro zero
  have he : EncodedConstantParser.symbolStack (signedRecord ((fs).get j)) = 0 :=
    hr.symm.trans zero
  rw [signed_eq] at he
  have hf : frame ((fs).get j) = [] := Stack.encode_injective he
  simp [frame] at hf

end Readout

/-- A *single* witness for the first pop, the raw retained fields, the
two branches of the derived request, the physical history and the clock.
The parameters of the physical C.7 machine are fixed before n is known. -/
def Receipt {q k : ℕ} (machine : C7R6StackTable.Program q 2 k) (start : Fin q)
    (pin pout : Fin k) (A : ℕ) : Prop :=
  ∀ (n m : ℕ) (eps K : ℚ) (heps : 0 < eps) (_ : 0 < K) (f : FixedFields) (σ : ℕ)
      (seed : Phys (readerWidth (rawWidth q k m) + rawWidth q k m)) (raw : Fin n → Bool),
    let B := nativeBody machine start pin pout
    let fs := sixPayloads f σ
    let Q := C7CycleReset.width (C7R7BinaryPublish.engineWidth q k) 7
    let get := readAt (ports B) (rows B radius) m eps K heps fs seed raw
    let x := C7R4CommonRead.actual m (rows B radius) (ports B).archive eps K heps fs seed raw
    ∃ i w z, parserTicks fs ≤ i ∧ i+1 ≤ parserTicks fs + (48*A+411)*C7R5Sizes.L (n+2)^5 ∧
      valueLE w.reverse = n+2 ∧ valueLE z.reverse = n ∧
      Published w z [] [] (get i) (get (i+1)) ∧
      Shows (get (i+1)) (registers m Q (x (i+1))) (heads w z f.width σ) ∧
      (∀ u, Shows (get (i+1)) (registers m Q (x (i+1))) u →
        interpret u = some (if n = 0 then .cleanup else
          .setup (plan f.width n (positionBudget (n+2) σ)))) ∧
      C7R4PhysicalRecords.history (C7R4CommonRead.table m (rows B radius) (ports B).archive)
        eps K heps fs seed raw

private theorem receipt_of_traces {q k : ℕ} (machine : C7R6StackTable.Program q 2 k)
    (start : Fin q) (pin pout : Fin k) (A : ℕ)
    (bound : C7R7BinaryContract.Traces machine start pin pout A) :
    Receipt machine start pin pout A := by
  intro n m eps K heps hK f σ seed raw B fs Q get x
  have choose : ∃ i w z, parserTicks fs ≤ i ∧
      i+1 ≤ parserTicks fs + (48*A+411)*C7R5Sizes.L (n+2)^5 ∧
      valueLE w.reverse = n+2 ∧ valueLE z.reverse = n ∧
      Published w z [] [] (get i) (get (i+1)) ∧
      C7R4PhysicalRecords.history (C7R4CommonRead.table m (rows B radius) (ports B).archive)
        eps K heps fs seed raw := by
    by_cases hn : 2 ≤ n
    · obtain ⟨tr, e, obs, _, ht⟩ := bound n m hn eps K heps hK fs rfl seed raw
      rw [Nat.add_assoc (n+2) (parserTicks fs)] at ht
      exact ⟨parserTicks fs+e+C7R5WriterTiming.writerDelay n, payload (n+2), _,
        by omega, Nat.le_of_add_le_add_left ht, payload_value _, obs.2.2.1, obs.2.2.2.1, obs.2.2.2.2⟩
    · have short : n ≤ 1 := by omega
      have hs := C7R6SearchBank.raw_short (ports B) (rows B radius) m eps K heps fs seed raw hK rfl short
      have hl : 0 < C7R5Sizes.L (n+2) := by unfold C7R5Sizes.L; omega
      have hpos : 0 < (48*A+411)*C7R5Sizes.L (n+2)^5 := by positivity
      refine ⟨parserTicks fs, [true,decide (n=1)], [decide (n=1)], le_rfl, by omega, ?_, ?_, hs⟩
      all_goals interval_cases n <;> rfl
  obtain ⟨i,w,z,hi,hclock,hw,hz,hpub,hist⟩ := choose
  have shown := actual_heads (ports B) (rows B radius) m eps K heps f σ seed raw hK hi hpub
  exact ⟨i,w,z,hi,hclock,hw,hz,hpub,shown,
    fun _ hu => (shows_unique hu shown).symm ▸ interpret_heads hw hz _ _,hist⟩

open C7R6ThresholdProgram (program)
open C7R7ThresholdNative (entry inputPort outputPort)

theorem raw_receipt : Receipt program entry inputPort outputPort C7R7Loader.nativeCoefficient :=
  receipt_of_traces _ _ _ _ _ C7R7Loader.publication_trace


/-! The post-pop transition of the currently exported C.7 network.
On short inputs even the whole normalized vector is stationary. -/
open C7SameNetworkBoot C7R4CycleEntry
open C7FixedTrialToRecords.Round2Output (coordinates neurons publicNeurons)
open Coupled (logical)

noncomputable section
section Left

variable (m n : ℕ) (fs : List (List Bool)) (hf : fs.length = 6)
local notation "U" => BosRead.fingerprint (n+1)
local notation "T" => parserTicks fs
local notation "left" => logical (Coupled.leftRows m) (Coupled.initialLeft m n fs)
local notation "sz" => RawShort.K m

include hf in
private theorem outside_step (j : ℕ) (i : Fin (Coupled.LW m))
    (hi : ¬∃ r, RawShort.addr m r = i) :
    let b := Entry.bank U fs T
    let w := left (T+j) ∘ Entry.aux sz
    left (T+j+1) i = Fin.append b (Entry.nextAux sz b w) i := by
  intro b w
  obtain ⟨v,hv⟩ := (C7R4ShortCycle.selected m n fs hf j).1
  have he : w = v := by
    funext x
    simp only [w, Function.comp_apply, hv, Entry.aux, Fin.append_right]
  have hb : Entry.bank U fs (T+j+1) = b := by
    unfold b Entry.bank
    rw [parsePrefix_eq_parseSix_of_ge U fs hf (by omega), parsePrefix_eq_parseSix_of_ge U fs hf le_rfl]
  change Groups.run (Coupled.leftRows m) (left (T+j)) i = _
  rw [he,hv,Coupled.leftRows,Groups.run_append,Entry.groups_eval,Entry.bank_step,hb]
  exact Rows.run_outside _ _ _ _ _ (fun r h => hi ⟨r,h.symm⟩)

include hf in
private theorem active (j : ℕ) :
    left (T+j) (Entry.aux sz (Entry.entered sz)) = 1 := by
  have h := congrFun (C7R4ShortCycle.selected m n fs hf j).2 .active
  apply h.trans
  cases j <;> simp [RawShort.stable, RawShort.fields, Short.result, RawShort.view]

include hf in
private theorem left_fixed (j : ℕ) : left (T+j+1+1) = left (T+j+1) := by
  funext i
  by_cases hi : ∃ r, RawShort.addr m r = i
  · obtain ⟨r, rfl⟩ := hi
    have h₁ := congrFun (C7R4ShortCycle.selected m n fs hf (j+1)).2 r
    have h₂ := congrFun (C7R4ShortCycle.selected m n fs hf (j+1+1)).2 r
    simp only [Nat.succ_ne_zero, if_false, Function.comp_apply, ← Nat.add_assoc] at h₁ h₂
    exact h₂.trans h₁.symm
  · have h₁ := outside_step m n fs hf j i hi
    have h₂ := outside_step m n fs hf (j+1) i hi
    rw [← Nat.add_assoc T j 1] at h₂
    rw [h₂]
    revert h₁
    refine Fin.addCases (fun a h₁ => ?_) (fun a h₁ => ?_) i
    · rw [h₁, Fin.append_left, Fin.append_left]
    · by_cases h : a = Entry.entered sz ∨ a = Entry.active sz ∨ a = Entry.hinge sz
      · rw [h₁, Fin.append_right, Fin.append_right]
        simp only [Entry.nextAux,Function.comp_apply,active m n fs hf, Nat.add_assoc T j 1]
        rcases h with h|h|h <;> simp [h]
      · simp only [not_or] at h
        rw [Fin.append_right]
        simp only [Entry.nextAux, if_neg h.1, if_neg h.2.1, if_neg h.2.2, Function.comp_apply]
        rfl
end Left
section Short
variable {q s n : ℕ} (m : ℕ) (work : List (Groups.Group q s)) (ar : Fin 7 → Fin q)
  (fs : List (List Bool)) (hf : fs.length=6) (hn : n ≤ 1)
local notation "G" => C7R4CycleEntry.rows m work
local notation "v₀" => C7R4CycleEntry.base m n q fs
local notation "carrier₀₀" => leftPort m q (RawShort.addr m Short.R.unit)
local notation "ar₀" => (fun i => rightPort m (ar i))
local notation "gs" => C7R4CommonRead.table m work ar
local notation "v" => C7R4ArchiveWriter.base v₀

include hf hn in
private theorem unit_short (t : ℕ) : logical G v₀ t carrier₀₀ = 1 := by
  rw [C7R4ShortCycle.short_trace m n work fs hf hn]
  simp only [leftPort,GateReplay.anc,Fin.append_left]
  rcases lt_or_ge t (parserTicks fs) with ht|ht
  · rw [Coupled.left_before m n fs hf t ht]
    change Fin.append (Entry.bank (BosRead.fingerprint (n+1)) fs t) (0:Vec (3+RawShort.K m))
      (Fin.castAdd _ carrierIndex) = 1
    rw [Fin.append_left, RawShort.bank_unit]
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ht
    apply (congrFun (C7R4ShortCycle.selected m n fs hf j).2 .unit).trans
    cases j <;> simp [RawShort.fields,RawShort.stable,Short.result,RawShort.view]

include hf hn in
private theorem short_unarmed (t : ℕ) :
    logical gs v t = Fin.append (C7R2Terminal.current (C7R4ArchiveWriter.ports carrier₀₀ ar₀)
      (C7R4ArchiveWriter.clipRows G carrier₀₀ ar₀) (Fin.append v₀ 0) t) 0 := by
  apply C7R2Terminal.not_armed (C7R4ArchiveWriter.ports carrier₀₀ ar₀)
    (C7R4ArchiveWriter.clipRows G carrier₀₀ ar₀) (Fin.append v₀ 0) coordinates neurons publicNeurons t
    (C7R4ArchiveWriter.safe G carrier₀₀ ar₀ v₀ (unit_short m work fs hf hn))
  intro k _
  apply C7R4ArchiveWriter.screen_cold G carrier₀₀ ar₀ v₀ k (unit_short m work fs hf hn k)
  left
  change logical G v₀ k (rightPort m (ar 1)) = 0
  rw [C7R4ShortCycle.short_trace m n work fs hf hn]
  simp [rightPort]

include hf hn in
private theorem short_fixed (j : ℕ) :
    logical gs v (parserTicks fs+1+j) = logical gs v (parserTicks fs+1) := by
  have lock : logical G v₀ (parserTicks fs+1+j) = logical G v₀ (parserTicks fs+1) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      apply Eq.trans _ ih
      rw [show parserTicks fs+1+j.succ = parserTicks fs+j+1+1 by omega,
        show parserTicks fs+1+j = parserTicks fs+j+1 by omega,
        C7R4ShortCycle.short_trace m n work fs hf hn,
        C7R4ShortCycle.short_trace m n work fs hf hn, left_fixed m n fs hf j]
  rw [short_unarmed m work ar fs hf hn, short_unarmed m work ar fs hf hn]
  simp only [C7R2Terminal.current, C7R4ArchiveWriter.clip_trace,
    if_neg (by omega : parserTicks fs+1+j ≠ 0), if_neg (by omega : parserTicks fs+1 ≠ 0), lock]

end Short

open C7R8DualPayload (common portsOut CacheOrigin)
open ReferenceLoaderCost (Timing)

section Wide
set_option quotPrecheck false
variable {q r n : ℕ} (D : C7R6SearchBank.Ports q) (work : List (Groups.Group q r))
    (m : ℕ) (eps K : ℚ) (hp : 0 < eps) (fs : List (List Bool))
    (seed : Phys (readerWidth (C7R4CommonRead.w m q+4)+(C7R4CommonRead.w m q+4))) (raw : Fin n → Bool)
local notation "wd" => C7R4CommonRead.w m q
local notation "I" => common m q
local notation "carrier₀" => (I).unit.castAdd 4
local notation "gs" => C7R4CommonRead.table m work D.archive
local notation "xs" => C7R8DualPayload.rows I gs
local notation "v₀" => C7R4ArchiveWriter.base (C7R4CycleEntry.base m n q fs)
local notation "go" => C7R8RestoredReader.wordRun (d:=wd+4) carrier₀ xs eps K hp fs seed raw
local notation "T" => parserTicks fs
local notation "hist" => CacheOrigin (d:=wd+4) carrier₀ xs eps K hp fs seed raw

/-- The enlarged network writes its four fresh outputs, then repeats the
*same* vector up to positive scale on both short branches. The caches
continue growing according to this enlarged network's own inputs. -/
theorem wide_stationary (hK : 0 < K) (hf : fs.length=6) (hn : n ≤ 1) :
    hist ∧ ∃ y, ∀ j : ℕ, ∃ a : ℝ, 0 < a ∧ (go (T+1+j)).hidden = a • pair y := by
  have pad : IsPadded (Entry.bank (BosRead.fingerprint (n+1)) fs 0) v₀ :=
    (C7R4CycleEntry.base_padded m n q fs).append.append.append
  refine ⟨C7R8RestoredReader.history carrier₀ xs eps K hp fs seed raw,
    C7R8RestoredReader.encoded carrier₀ (logical xs (Fin.append v₀ 0) (T+1)), ?_⟩
  intro j
  obtain ⟨a,ha,h⟩ := C7R8RestoredReader.trajectory carrier₀ xs eps K hp hK fs seed raw
    (Fin.append v₀ 0) pad.append (T+1+j)
  have fixed : logical xs (Fin.append v₀ 0) (T+1+j) = logical xs (Fin.append v₀ 0) (T+1) := by
    rw [show T+1+j=T+j+1 by omega, C7R8DualPayload.trajectory, C7R8DualPayload.trajectory,
      show T+j+1=T+1+j by omega, short_fixed m work D.archive fs hf hn]
  rw [fixed] at h
  exact ⟨a,ha,h⟩

/-- Arbitrary linear rows include coordinate projections and paired
half-differences. This quantifies over every possible choice of carrier. -/
theorem wide_read_frozen (hK : 0 < K) (hf : fs.length=6) (hn : n ≤ 1)
    (read scale : Phys (readerWidth (wd+4)+(wd+4)) →ₗ[ℝ] ℝ) (j : ℕ) :
    read (go (T+1+j)).hidden / scale (go (T+1+j)).hidden =
      read (go (T+1)).hidden / scale (go (T+1)).hidden := by
  obtain ⟨_,y,hy⟩ := wide_stationary D work m eps K hp fs seed raw hK hf hn
  obtain ⟨a, ha, h₁⟩ := hy j
  obtain ⟨b, hb, h₂⟩ := hy 0
  change (go (T+1)).hidden = b • pair y at h₂
  rw [h₁,h₂]
  simp only [map_smul,smul_eq_mul,mul_div_mul_left _ _ ha.ne',mul_div_mul_left _ _ hb.ne']


/-- At the very times charged to the two ordinary-mode operations, even
a single cleared destination cannot have received its required record.
No constraint on the proposed times (not even positivity) is needed. -/
theorem singleton_write_obstruction (hK : 0 < K) (hf : fs.length=6) (word : Fin 1 → Bool)
    (read scale : Phys (readerWidth (wd+4)+(wd+4)) →ₗ[ℝ] ℝ)
    (p σ : ℕ) (c : Timing 1) :
    let run := C7R8RestoredReader.wordRun (d:=wd+4) carrier₀ xs eps K hp fs seed word
    let obs := fun j => read (run (T+1+j)).hidden / scale (run (T+1+j)).hidden
    let x := plan p 1 (positionBudget 3 σ)
    obs 0 = 0 →
      obs c.writeBudget ≠ Stack.encode (frame (payload x.V)) ∧
      obs (c.writeBudget+c.setup) ≠ Stack.encode x.parameters ∧
      obs (c.writeBudget+c.setup) ≠ Stack.encode x.roundZero := by
  intro run obs x cleared
  have empty (j : ℕ) (a : List Glyph) (ne : a ≠ []) : obs j ≠ Stack.encode a := by
    have lock : obs j = obs 0 :=
      wide_read_frozen D work m eps K hp fs seed word hK hf le_rfl read scale j
    intro e
    exact ne (Stack.encode_injective (e.symm.trans (lock.trans cleared)))
  exact ⟨empty _ _ (by simp [frame]), empty _ _ (by simp [Plan.parameters,frame]),
    empty _ _ (by simp [Plan.roundZero,frame])⟩

/-- Empty input bypasses the ordinary-mode writes. Its first obstruction
is erasing the six signed constants. Even allowing any finite cleanup
time, each original stack still holds a nonempty frame. -/
theorem empty_cleanup_obstruction (hK : 0 < K) (hf : fs.length=6) (word : Fin 0 → Bool)
    (c : Timing 0) (j : Fin 6) :
    let x := C7R8Wide.source D work m eps K hp fs seed word
    registers m q (x (T+1+c.emptyCleanup)) (.right j) ≠ 0 := by
  intro x zero
  have hr := C7R8Wide.caller_at D work m eps K hp fs seed word hK hf
    (T+1+c.emptyCleanup) (by omega) (.right j)
  have he : EncodedConstantParser.symbolStack (signedRecord (fs.get ⟨j.val, hf.symm ▸ j.isLt⟩)) = 0 :=
    hr.2.symm.trans zero
  rw [signed_eq] at he
  have he' : frame (fs.get ⟨j.val, hf.symm ▸ j.isLt⟩) = [] := Stack.encode_injective he
  simp [frame] at he'

/-- This also covers the long branch. At any proposed write time
the retired search bank is *still* erased, on both physical halves.
Its old stack ports cannot double as the V register. -/
theorem retired_bank_obstruction {i : ℕ}
    (clear : ∀ j, i ≤ j → C7R8Wide.Erased D work m eps K hp fs seed raw j)
    (c : Timing n) (σ : ℕ) (lane : Fin q) :
    C7R8Wide.bank D work m eps K hp fs seed raw (i+1+c.writeBudget) lane ≠
      Stack.encode (frame (payload (positionBudget (n+2) σ))) := by
  have hz := (clear (i+1+c.writeBudget) (by omega) lane).1
  intro he
  unfold C7R8Wide.bank at he
  rw [hz, zero_div] at he
  have bad : frame (payload (positionBudget (n+2) σ)) = [] := Stack.encode_injective he.symm
  simp [frame] at bad

private theorem lane_ratio {d : ℕ} (y : Vec (readerWidth d+d))
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (i r : Fin d) :
    let x := programHalf (q:=d) (a • pair y)
    let z := programHalf (q:=d) (b • pair y)
    x (.inl i) / x (.inl r) = z (.inl i) / z (.inl r) := by
  simp only [programHalf,Pi.smul_apply,smul_eq_mul,mul_div_mul_left _ _ ha.ne',mul_div_mul_left _ _ hb.ne']

private theorem fixed_lane (hK : 0 < K) (hf : fs.length=6) (hn : n ≤ 1) (j : ℕ) (i : Fin (wd+4)) :
    let y := programHalf (q:=wd+4) (go (T+1+j)).hidden
    let z := programHalf (q:=wd+4) (go (T+1)).hidden
    y (.inl i) / y (.inl carrier₀) = z (.inl i) / z (.inl carrier₀) := by
  obtain ⟨_,y,hy⟩ := wide_stationary D work m eps K hp fs seed raw hK hf hn
  obtain ⟨a, ha, h₁⟩ := hy j
  obtain ⟨b, hb, h₂⟩ := hy 0
  change (go (T+1)).hidden = b • pair y at h₂
  rw [h₁,h₂]
  exact lane_ratio y a b ha hb i carrier₀

private theorem first_tail (hK : 0 < K) (hf : fs.length=6) (word : Fin 1 → Bool) :
    let run := C7R8RestoredReader.wordRun (d:=wd+4) carrier₀ xs eps K hp fs seed word
    let y := programHalf (q:=wd+4) (run (T+1)).hidden
    y (.inl (Fin.natAdd wd 2)) / y (.inl carrier₀) = Stack.encode [recordBit true, 3] := by
  have pub₀ := (C7R6SearchBank.raw_short D work m eps K hp fs 0 word hK hf le_rfl).1
  obtain ⟨κ,pos,out⟩ := C7R8DualPayload.published D work m eps K hp fs word hK hf
    T true (decide (1=1)) [decide (1=1)] [] pub₀ seed
  have h := C7R8DualPayload.output_lanes (I).unit _ _
    (C7R8ShortPhysical.source_unit_one D work m (n:=1) fs hf (T+1)) _ κ pos out
  exact (h.2 2).1

/-- N=3 is spelled 11. At the first payload read the N remainder
is [1,end]. Even at the next feedback (or any later one) the *actual*
new N tape never reduces to [end]. No spare-port premise is involved. -/
theorem singleton_cursor (hK : 0 < K) (hf : fs.length=6) (word : Fin 1 → Bool) (j : ℕ) :
    let run := C7R8RestoredReader.wordRun (d:=wd+4) carrier₀ xs eps K hp fs seed word
    let y := programHalf (q:=wd+4) (run (T+1+j)).hidden
    let tail := y (.inl (Fin.natAdd wd 2)) / y (.inl carrier₀)
    tail = Stack.encode [recordBit true, 3] ∧ tail ≠ Stack.encode ([3] : List Glyph) := by
  intro run y tail
  have he : tail = Stack.encode [recordBit true, 3] :=
    (fixed_lane D work m eps K hp fs seed word hK hf le_rfl j (Fin.natAdd wd 2)).trans
      (first_tail D work m eps K hp fs seed hK hf word)
  refine ⟨he,fun e => ?_⟩
  have bad := Stack.encode_injective (he.symm.trans e)
  exact absurd bad (by decide)

variable (P : Program)
local notation "F" => P.payloads
local notation "get" => C7R8Wide.readAt D work m eps K hp F seed raw
local notation "x" => C7R8Wide.source D work m eps K hp F seed raw
local notation "newRun" => C7R8RestoredReader.wordRun (d:=wd+4) carrier₀ xs eps K hp F seed raw

/-- Read the two new bits and both remainder tapes from the last four
program lanes. Retain the two signs, the live scale and the parser rows
at the very same feedback time. -/
def Observed (i : ℕ) : Prop :=
  let y := programHalf (q:=wd+4) (newRun (i+1)).hidden
  let a := y (.inl carrier₀)
  let reg := registers m q (x (i+1))
  ∃ (b c : Bool) (v z : List Bool),
    b::v = payload (n+2) ∧ valueLE (c::z).reverse = n ∧
    Published (b::v) (c::z) [] [] (get i) (get (i+1)) ∧
    0 < a ∧ (∀ j : Fin 4,
      let val := portsOut b c (v.map recordBit ++ [3]) (z.map recordBit ++ [3]) j
      y (.inl (Fin.natAdd wd j))/a = val ∧ y (.inr (Fin.natAdd wd j))/a = -val) ∧
    Shows (get (i+1)) reg (heads (b::v) (c::z) P.fields.width P.sigma) ∧
    ∀ inp, Shows (get (i+1)) reg inp →
      interpret inp = some (if n = 0 then .cleanup else
        .setup (plan P.fields.width n (positionBudget (n+2) P.sigma)))

theorem wide_heads {C i : ℕ}
    (d : C7R8Wide.Delivery D work m eps K hp F seed raw rfl C i) :
    Observed D work m eps K hp seed raw P i := by
  obtain ⟨hi,_,⟨b,c,v,z,κ,hN,hn,pub₀,pos,out⟩,caller,_⟩ := d
  have shown : Shows (get (i+1)) (registers m q (x (i+1)))
      (heads (b::v) (c::z) P.fields.width P.sigma) :=
    published_heads pub₀ P.fields P.sigma (u := BosRead.fingerprint (n+1))
      (fun r => (caller (i+1) (by omega) r).2)
  have lanes := C7R8DualPayload.output_lanes (I).unit _ _
    (C7R8ShortPhysical.source_unit_one D work m (n:=n) F rfl (i+1)) _ κ pos out
  refine ⟨b,c,v,z,hN,hn,pub₀,lt_of_lt_of_eq pos lanes.1.symm,lanes.2,shown,?_⟩
  intro inp hinp
  rw [shows_unique hinp shown]
  exact interpret_heads (hN.symm ▸ payload_value (n+2)) hn _ _

end Wide

end

open ReferenceLoaderCost (Timing referenceSchedule)

theorem publication_split {k : ℕ} (prog : Program) (c : Timing k) (i : ℕ) (h : parserTicks prog.payloads ≤ i) :
    (onPublication prog c i).parseConstants = parserTicks prog.payloads ∧
    (onPublication prog c i).recoverLength = i+1-parserTicks prog.payloads := by
  change min (parserTicks prog.payloads) (i+1) = parserTicks prog.payloads ∧
    i+1-parserTicks prog.payloads = i+1-parserTicks prog.payloads
  exact ⟨min_eq_left (h.trans (Nat.le_succ i)),rfl⟩

/-- On either short branch wide_receipt sets i to parserTicks. Only
one feedback pass after the parser is then charged to the C.7 read. -/
theorem short_clock {k : ℕ} (prog : Program) (c : Timing k) :
    let t := onPublication prog c (parserTicks prog.payloads)
    t.parseConstants = parserTicks prog.payloads ∧ t.recoverLength = 1 := by
  have e := publication_split prog c _ le_rfl
  exact ⟨e.1, e.2.trans (Nat.add_sub_cancel_left _ _)⟩

/-- The actual two clock entries of the widened trace. The remaining
operations enter only in the conditional cost bound. -/
def Charge (P : Program) (n i : ℕ) : Prop :=
  ∀ c : Timing n, (onPublication P c i).parseConstants + (onPublication P c i).recoverLength = i+1 ∧
    ∀ (s : ℕ) (nodes : Fin n → ℤ) (num bits : Fin n → ℕ),
      LocalClocks P P.fields.width s nodes num bits (onPublication P c i) →
      (referenceSchedule P.fields.width s nodes (onPublication P c i)).handoffPosition - (n+2) ≤
        P.D P.fields.width * (n+2)^7 * logN n^2

theorem charge_publication (P : Program) (n i : ℕ)
    (time : i+1 ≤ parserTicks P.payloads + C7R7Loader.publicationCoefficient * C7R5Sizes.L (n+2)^5) :
    Charge P n i := by
  intro c
  refine ⟨publication_elapsed P c i, ?_⟩
  intro s nodes num bits clocks
  exact sharp_load_time P P.fields.width s nodes num bits (onPublication P c i)
    clocks
    ((publication_elapsed P c i).trans_le time)

/-- The dispatch, the physical read and the G.5 length entries use a
single witness. Keep Delivery (including caller rows and all KV births)
and the actual erased search bank for the next writer. -/
def WideReceipt {q k : ℕ} (machine : C7R6StackTable.Program q 2 k) (start : Fin q)
    (pin pout : Fin k) : Prop :=
  ∀ (P : Program) (n m : ℕ) (eps K : ℚ) (hp : 0 < eps) (_ : 0 < K)
      (seed : Phys (readerWidth (rawWidth q k m+4)+(rawWidth q k m+4))) (raw : Fin n → Bool),
    let B := nativeBody machine start pin pout
    let W := C7R8Retire.rows B radius
    ∃ i, (n ≤ 1 → i = parserTicks P.payloads) ∧
      C7R8Wide.Delivery (ports B) W m eps K hp P.payloads seed raw rfl
        C7R7Loader.publicationCoefficient i ∧
      (∀ j, i ≤ j → C7R8Wide.Erased (ports B) W m eps K hp P.payloads seed raw j) ∧
      Observed (ports B) W m eps K hp seed raw P i ∧ Charge P n i

private theorem wide_of_dispatch {q k : ℕ} (machine : C7R6StackTable.Program q 2 k)
    (start : Fin q) (pin pout : Fin k)
    (h : C7R8Wide.Dispatch machine start pin pout C7R7Loader.publicationCoefficient) :
    WideReceipt machine start pin pout := by
  intro P n m eps K hp hK seed raw B W
  have exec := h n m eps K hp hK P.payloads rfl seed raw
  have found : ∃ i, (n ≤ 1 → i = parserTicks P.payloads) ∧
      C7R8Wide.Delivery (ports B) W m eps K hp P.payloads seed raw rfl
        C7R7Loader.publicationCoefficient i ∧
      (∀ j, i ≤ j → C7R8Wide.Erased (ports B) W m eps K hp P.payloads seed raw j) := by
    split at exec
    · exact ⟨_,fun _ => rfl,exec.1,fun j _ => exec.2 j⟩
    · rename_i hn
      obtain ⟨tr,e,_,_,_,erased,lt,d⟩ := exec
      exact ⟨_,fun h₁ => (hn h₁).elim,d,fun j hj => erased j (lt.trans_le hj)⟩
  obtain ⟨i,short,d,cleared⟩ := found
  exact ⟨i,short,d,cleared,wide_heads _ _ _ _ _ _ _ _ _ d,charge_publication P n i d.2.1⟩

theorem wide_receipt : WideReceipt program entry inputPort outputPort :=
  wide_of_dispatch _ _ _ _ C7R8Wide.from_empty_kv

end Coconut.PostC7BudgetSetup

/-! 145-R9. Only the deployed handoff of a857a9ee is used below for
the physical run. R8 results above remain available for the old layout. -/

namespace Coconut.PostC7BudgetSetup.BudgetTape

open F4ReciprocalBitStream (Glyph valueLE frame recordBit)
open C7RecoveredLengthRecords (payload payload_value)
open ConstantParserPrefixCost (binary)
open LoaderPrefixBudget (positionBudget)
open C7FixedTrialToRecords
open C7R6StackTable (Act)
set_option maxRecDepth 5000
set_option maxHeartbeats 500000

/-! G.4.5. A finite controller for the two signed MSB-first source
records. Only symbols at the stack tops affect an instruction. The six
work stacks hold little-endian bits during multiplication. -/
inductive Phase | first | second | third | last
  deriving DecidableEq, Fintype

inductive PC
  | start | load | mul (a : Phase) (p : C7R6Multiplier.Ctrl)
  | reverse (a : Phase) | copy (a : Phase)
  | bit | twice | more | restore | emit | trim | done
  deriving DecidableEq, Fintype

inductive Lane | total | expo | save | x | y | z | u | v
  deriving DecidableEq, Fintype

structure Store (α : Type) where
  total : α
  expo : α
  save : α
  x : α
  y : α
  z : α
  u : α
  v : α

def Store.get {α} (a : Store α) : Lane → α
  | .total => a.total | .expo => a.expo | .save => a.save | .x => a.x
  | .y => a.y | .z => a.z | .u => a.u | .v => a.v

def tab {α} (f : Lane → α) : Store α :=
  ⟨f .total, f .expo, f .save, f .x, f .y, f .z, f .u, f .v⟩

abbrev Tape := List Glyph
abbrev S := Store Tape
abbrev State := PC × S
abbrev Top := Store (Option Glyph)
abbrev Moves := Store (Act 4)

def hold : Moves := tab fun _ => .keep

def op : C7R6Multiplier.Op → Act 4
  | .keep => .keep | .pop => .pop | .push b => .push (recordBit b)

def test (v : Option Glyph) := v.map fun d => decide (d=1)

def mult (a : Phase) (p : C7R6Multiplier.Ctrl) (h : Top) : PC × Moves :=
  let heads := if a = .last then
    C7R6Multiplier.five (test h.z) (test h.save) (test h.x) (test h.u) (test h.v)
    else C7R6Multiplier.five (test h.x) (test h.y) (test h.z) (test h.u) (test h.v)
  match C7R6Multiplier.rules p heads with
  | none => (.mul a p, hold)
  | some (q, f) =>
    (.mul a q, if a = .last then
      ⟨.keep,.keep,op (f .y),op (f .z),.keep,op (f .x),op (f .saved),op (f .rev)⟩
      else ⟨.keep,.keep,.keep,op (f .x),op (f .y),op (f .z),op (f .saved),op (f .rev)⟩)

/-- Three squarings, multiplication by the saved N, unary expansion
of the *input* exponent and emission into the original total tape.
The fourth multiplication permutes the roles of x, y, z and save. -/
def command (p : PC) (h : Top) : PC × Moves :=
  match p with
  | .start => (.load, {hold with total := .pop, expo := .pop})
  | .load =>
    if h.total = some 3 then (.mul .first .select,hold) else
    let a := Act.push (h.total.getD 0)
    (.load,{hold with total := .pop, save := a, x := a, y := a})
  | .mul a .done =>
    match a with
    | .first => (.reverse .second,hold)
    | .second => (.reverse .third,hold)
    | .third => (.mul .last .select,hold)
    | .last => (.bit,hold)
  | .mul a c => mult a c h
  | .reverse a =>
    match h.z with
    | none => (.copy a,hold)
    | some b => (.reverse a,{hold with z := .pop, u := .push b})
  | .copy a =>
    match h.u with
    | none => (.mul a .select,hold)
    | some b => (.copy a,{hold with u := .pop, x := .push b, y := .push b})
  | .bit =>
    if h.expo = some 3 then (.emit,{hold with expo := .pop})
    else (.twice,{hold with expo := .pop, y := if h.expo = some 1 then .push 0 else .keep})
  | .twice => if h.total = some 3 then (.restore,hold)
    else (.more,{hold with total := .pop,y := .push 0})
  | .more => (.twice,{hold with y := .push 0})
  | .restore => if h.y = none then (.bit,hold)
    else (.restore,{hold with y := .pop,total := .push 0})
  | .emit =>
    match h.x with
    | some b => (.emit,{hold with total := .push b,x := .pop})
    | none => (.trim,hold)
  | .trim => if h.total = some 0 then (.trim,{hold with total := .pop})
    else (.done,{hold with total := .push 2})
  | .done => (.done,hold)

def step (s : State) : State :=
  let a := command s.1 (tab fun i => (s.2.get i).head?)
  (a.1, tab fun i => (a.2.get i).apply (s.2.get i))

def run (s : State) (n : ℕ) := step^[n] s
theorem run_add (s : State) (a b : ℕ) : run s (a+b) = run (run s a) b :=
  by rw [Nat.add_comm]; exact Function.iterate_add_apply _ _ _ _

def digits (w : List Bool) := w.map recordBit
def stop (w : List Bool) := digits w ++ [3]
def initial (w e : List Bool) : State := (.start,⟨frame w,frame e,[],[],[],[],[],[]⟩)
def ready (w : List Bool) : State := (.done,⟨frame w,[],[],[],[],[],[],[]⟩)
def block (a : Phase) (e h : List Bool) (s : C7R6Multiplier.Local) : State :=
  let d := fun j => digits (s.cell j)
  (.mul a s.ctl, if a = .last then ⟨[3],stop e,d .y,d .z,[],d .x,d .saved,d .rev⟩
    else ⟨[3],stop e,digits h,d .x,d .y,d .z,d .saved,d .rev⟩)

private theorem op_map (o : C7R6Multiplier.Op) (w : List Bool) :
    (op o).apply (digits w) = digits (C7R6Multiplier.applyOp o w) := by
  cases o <;> cases w <;> rfl

private theorem test_digits (w : List Bool) : test (digits w).head? = w.head? := by
  cases w with
  | nil => rfl
  | cons b w => cases b <;> rfl

open C7R6Multiplier (Ctrl Bank Local cfg next rules)

private theorem mult_entry (a : Phase) (c : Ctrl) (h : Top) (hc : c ≠ .done) :
    command (.mul a c) h = mult a c h := by
  cases c <;> first | rfl | exact (hc rfl).elim

private theorem block_step (a : Phase) (e h : List Bool) (s : Local) (active : s.ctl ≠ .done) :
    step (block a e h s) = block a e h (next s) := by
  have η : C7R6Multiplier.five (s.cell .x).head? (s.cell .y).head? (s.cell .z).head?
      (s.cell .saved).head? (s.cell .rev).head? = fun j => (s.cell j).head? := by
    funext j; cases j <;> rfl
  simp only [step, block, mult_entry a s.ctl _ active]
  by_cases ha : a = .last
  all_goals
    simp only [mult, ha, if_true, if_false,
      tab,Store.get,test_digits,η,next]
    cases r : rules s.ctl (fun j => (s.cell j).head?) with
    | none => rfl
    | some p =>
      obtain ⟨pc,f⟩ := p
      simp only [op_map]
      rfl

private theorem local_inj {q k : ℕ} (l : Ctrl ↪ Fin q) (t : Bool ↪ Fin 4)
    (d : Bank ↪ Fin k) (a b : Local)
    (he : C7R6Multiplier.embed l t d (fun _ => []) a =
      C7R6Multiplier.embed l t d (fun _ => []) b) : a = b := by
  have hp : a.ctl = b.ctl := l.injective (congrArg (·.pc) he)
  have hc : a.cell = b.cell := by
    funext j
    have e := congrArg (fun y => y.stacks (d j)) he
    simp only [C7R6Multiplier.embed, C7R6Multiplier.overlay_at] at e
    exact List.map_injective_iff.mpr t.injective e
  cases a; cases b; simp_all

theorem multiply (a : Phase) (e h x y : List Bool) :
    ∃ t w, t ≤ C7R6Multiplier.bound x.length y.length ∧ w.length ≤ x.length+y.length ∧
      valueLE w = valueLE x * valueLE y ∧
      run (block a e h (cfg .select x y [] [] [])) t = block a e h (cfg .done [] [] w [] []) := by
  let l := (Fintype.equivFin Ctrl).toEmbedding
  let d := (Fintype.equivFin Bank).toEmbedding
  let τ : Bool ↪ Fin 4 := ⟨recordBit,by intro b c; cases b <;> cases c <;> decide⟩
  let u := cfg .select x y [] [] []
  let prior := fun _ : Fin (Fintype.card Bank) => ([] : Tape)
  obtain ⟨t,w,ht,hw,hv,early,out,halt⟩ := C7R6Multiplier.multiply l τ d prior x y
  rw [C7R6Multiplier.run_eq] at out
  have endeq : next^[t] u = cfg .done [] [] w [] [] := local_inj l τ d _ _ out
  have active (i : ℕ) (hi : i < t) : (next^[i] u).ctl ≠ .done := by
    intro done
    have frozen : next (next^[i] u) = next^[i] u := by rw [next,done]; rfl
    apply early i hi
    rw [C7R6Multiplier.run_eq]
    change C7R6StackTable.halted _ (C7R6Multiplier.embed l τ d prior (next^[i] u))
    rw [C7R6Multiplier.run_eq] at halt
    change C7R6StackTable.halted _ (C7R6Multiplier.embed l τ d prior (next^[t] u)) at halt
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hi.le
    rw [hj] at halt
    rwa [Nat.add_comm i j, Function.iterate_add_apply, Function.iterate_fixed frozen] at halt
  refine ⟨t,w,ht,hw,hv,?_⟩
  have path (j : ℕ) (hj : j ≤ t) : run (block a e h u) j = block a e h (next^[j] u) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [run, Function.iterate_succ_apply', ← run, ih (by omega),block_step _ _ _ _ (active j hj),
        Function.iterate_succ_apply']
  exact (path t le_rfl).trans (congrArg (block a e h) endeq)

private theorem one {s r : State} {n : ℕ} (h : run (step s) n = r) :
    run s (n+1) = r := by
  rw [run, Function.iterate_succ_apply]
  exact h

private theorem join {s r t : State} {a b : ℕ} (ha : run s a = r) (hb : run r b = t) :
    run s (a+b) = t := by rw [run_add,ha,hb]

def enter (a : Phase) (e h x y : List Bool) := block a e h (cfg .select x y [] [] [])
def leave (a : Phase) (e h z : List Bool) := block a e h (cfg .done [] [] z [] [])
def reading (w e acc : List Bool) : State :=
  (.load,⟨stop w,stop e,digits acc,digits acc,digits acc,[],[],[]⟩)

private theorem load_run (w e acc : List Bool) :
    let x := w.reverse ++ acc
    run (reading w e acc) (w.length+1) = enter .first e x x x := by
  induction w generalizing acc with
  | nil => rfl
  | cons b w ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    apply one
    have hi := ih (b::acc)
    cases b <;> exact hi

def flipping (a : Phase) (e h z u : List Bool) : State :=
  (.reverse a,⟨[3],stop e,digits h,[],[],digits z,digits u,[]⟩)
def copying (a : Phase) (e h u x : List Bool) : State :=
  (.copy a,⟨[3],stop e,digits h,digits x,digits x,[],digits u,[]⟩)

private theorem flip_run (a : Phase) (e h z u : List Bool) :
    run (flipping a e h z u) (z.length+1) = copying a e h (z.reverse++u) [] := by
  induction z generalizing u with
  | nil => rfl
  | cons b z ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact one (ih (b::u))

private theorem copy_run (a : Phase) (ha : a ≠ .last) (e h u x : List Bool) :
    run (copying a e h u x) (u.length+1) = enter a e h (u.reverse++x) (u.reverse++x) := by
  induction u generalizing x with
  | nil => cases a <;> first | rfl | exact (ha rfl).elim
  | cons b u ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact one (ih (b::x))

private theorem square_again (a : Phase) (ha : a ≠ .last) (e h z : List Bool) :
    run (flipping a e h z []) (z.length+1+(z.length+1)) = enter a e h z z := by
  have walk := join (flip_run a e h z []) (copy_run a ha e h (z.reverse++[]) [])
  simpa using walk

def shifting (e x : List Bool) (k : ℕ) : State :=
  (.bit,⟨List.replicate k 0 ++ [3],stop e,[],digits x,[],[],[],[]⟩)

theorem ninth (w e : List Bool) :
    ∃ t z, t ≤ 1400*(w.length+1)^2 ∧ z.length ≤ 9*w.length ∧
      valueLE z = valueLE w.reverse ^ 9 ∧ run (initial w e) t = shifting e z 0 := by
  let x := w.reverse
  have load : run (initial w e) (w.length+1+1) = enter .first e x x x := by
    apply one
    have hs : step (initial w e) = reading w e [] := rfl
    rw [hs]
    simpa only [List.append_nil, x] using (load_run w e [])
  obtain ⟨a,v,ha,hv,ev,p⟩ := multiply .first e x x x
  obtain ⟨b,u,hb,hu,eu,q⟩ := multiply .second e x v v
  obtain ⟨c,r,hc,hr,er,s⟩ := multiply .third e x u u
  obtain ⟨d,z,hd,hz,ez,j⟩ := multiply .last e [] r x
  have pp : run (leave .first e x v) (v.length+1+(v.length+1)+1) = enter .second e x v v :=
    one (square_again .second (by decide) e x v)
  have qq : run (leave .second e x u) (u.length+1+(u.length+1)+1) = enter .third e x u u :=
    one (square_again .third (by decide) e x u)
  have ss : run (leave .third e x r) 1 = enter .last e [] r x := rfl
  have jj : run (leave .last e [] z) 1 = shifting e z 0 := rfl
  have path := join (join (join (join (join (join (join (join load p) pp) q) qq) s) ss) j) jj
  refine ⟨_,z,?_,?_,?_,path⟩
  · have small (l m : ℕ) (hl : l ≤ 8*w.length) (hm : m ≤ 8*w.length) :
        C7R6Multiplier.bound l m ≤ 320*(w.length+1)^2 := by
      unfold C7R6Multiplier.bound
      have hmul := Nat.mul_le_mul hm (show 2*(l+m)+4 ≤ 32*w.length+4 by omega)
      nlinarith
    have ex : x.length = w.length := List.length_reverse
    have a' := ha.trans (small _ _ (by omega) (by omega))
    have b' := hb.trans (small _ _ (by omega) (by omega))
    have c' := hc.trans (small _ _ (by omega) (by omega))
    have d' := hd.trans (small _ _ (by omega) (by omega))
    nlinarith
  · have ex : x.length = w.length := List.length_reverse
    omega
  · rw [ez, er, eu, ev]
    unfold x
    ring

def zeros (k : ℕ) : Tape := List.replicate k 0

def doubling (p : PC) (e x : List Bool) (k l : ℕ) : State :=
  (p,⟨zeros k ++ [3],stop e,[],digits x,zeros l,[],[],[]⟩)

private theorem double_run (e x : List Bool) (k l : ℕ) :
    run (doubling .twice e x k l) (2*k+1) = doubling .restore e x 0 (l+2*k) := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1)+1 = 2*k+1+1+1 by omega,
      show l+2*(k+1) = (l+1+1)+2*k by omega]
    exact one (one (ih (l+1+1)))

private theorem restore_run (e x : List Bool) (k l : ℕ) :
    run (doubling .restore e x k l) (l+1) = shifting e x (k+l) := by
  induction l generalizing k with
  | zero => rfl
  | succ l ih =>
    rw [show k+(l+1)=k+1+l by omega]
    exact one (ih (k+1))

private theorem shift_one (b : Bool) (e x : List Bool) (k : ℕ) :
    let nextK := (if b then 1 else 0) + 2*k
    run (shifting (b::e) x k) (2*k+1+(nextK+1)+1) = shifting e x nextK := by
  intro nextK
  have r := join (double_run e x k (if b then 1 else 0)) (restore_run e x 0 nextK)
  rw [Nat.zero_add nextK] at r
  apply one
  cases b <;> exact r

private theorem shift_run (e x front : List Bool) :
    let s := valueLE (e.reverse ++ front)
    valueLE front ≤ s ∧ ∃ t, t ≤ e.length * (4*s+4) ∧
      run (shifting e x (valueLE front)) t = shifting [] x s := by
  induction e generalizing front with
  | nil => exact ⟨le_rfl,0,Nat.zero_le _,rfl⟩
  | cons b e ih =>
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    obtain ⟨h,t,ht,path⟩ := ih (b::front)
    have travel := join (shift_one b e x (valueLE front)) path
    rw [valueLE] at h
    refine ⟨by omega,_,?_,travel⟩
    rw [Nat.succ_mul e.length]
    split <;> omega

def writing (pc : PC) (acc x : List Bool) : State :=
  (pc,⟨stop acc,[],[],digits x,[],[],[],[]⟩)

private theorem emit_run (x acc : List Bool) :
    run (writing .emit acc x) (x.length+1) = writing .trim (x.reverse ++ acc) [] := by
  induction x generalizing acc with
  | nil => rfl
  | cons b x ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact one (ih (b::acc))

private theorem high_zero (w : List Bool) : valueLE (w ++ [false]) = valueLE w := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [valueLE, ih]

private theorem trim_run (w : List Bool) (pos : 0 < valueLE w.reverse) :
    ∃ t y, t ≤ w.length+1 ∧ valueLE (true::y).reverse = valueLE w.reverse ∧
      run (writing .trim w []) t = ready (true::y) := by
  induction w with
  | nil => simp [valueLE] at pos
  | cons b w ih =>
    cases b with
    | true => exact ⟨1,w,by simp,rfl,rfl⟩
    | false =>
      rw [List.reverse_cons,high_zero] at pos ⊢
      obtain ⟨t,y,ht,hv,path⟩ := ih pos
      exact ⟨t+1,y,by simp;omega,hv,one path⟩

private theorem low_zeros (x : List Bool) (k : ℕ) :
    valueLE (List.replicate k false ++ x) = 2^k * valueLE x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,valueLE,ih,pow_succ]
    simp only [Bool.false_eq_true, if_false,zero_add]
    ring

private theorem write_run (x : List Bool) (k : ℕ) (pos : 0 < valueLE x) :
    ∃ t y, t ≤ 2*x.length+k+3 ∧ valueLE (true::y).reverse = 2^k * valueLE x ∧
      run (shifting [] x k) t = ready (true::y) := by
  let w := x.reverse ++ List.replicate k false
  have hv : valueLE w.reverse = 2^k * valueLE x := by
    simp only [w,List.reverse_append,List.reverse_replicate,List.reverse_reverse,low_zeros]
  obtain ⟨t,y,ht,hy,path⟩ := trim_run w (hv.symm ▸ (by positivity : 0 < 2^k * valueLE x))
  have init : step (shifting [] x k) = writing .emit (List.replicate k false) x := by
    have he : stop (List.replicate k false) = zeros k ++ [3] := by
      simp [stop,digits,List.map_replicate,zeros,recordBit]
    unfold writing
    rw [he]
    rfl
  refine ⟨x.length+1+t+1,y,?_,hy.trans hv,?_⟩
  · simp [w] at ht; omega
  · apply one
    rw [init]
    exact join (emit_run x _) path

theorem program_result (w e : List Bool) (hw : 0 < valueLE w.reverse) :
    ∃ t y, t ≤ 1500*(w.length + e.length + valueLE e.reverse + 1)^2 ∧
      run (initial w e) t = ready (true::y) ∧
      valueLE (true::y).reverse = positionBudget (valueLE w.reverse) (valueLE e.reverse) := by
  obtain ⟨a,u,ha,hu,hv,hpath⟩ := ninth w e
  have shifted := (shift_run e u []).2
  simp only [List.append_nil,valueLE] at shifted
  obtain ⟨b,hb,p⟩ := shifted
  have nz : 0 < valueLE u := hv.symm ▸ pow_pos hw 9
  obtain ⟨c,y,hc,vy,q⟩ := write_run u (valueLE e.reverse) nz
  refine ⟨_, y, ?_, join (join hpath p) q, ?_⟩
  · nlinarith
  · rw [vy,hv];rfl

noncomputable section
abbrev Q := Fintype.card PC
abbrev K := Fintype.card Lane
def index := Fintype.equivFin PC
def address := Fintype.equivFin Lane

def encode (s : State) : C7R6StackTable.Config Q 4 K :=
  ⟨index s.1,fun i => s.2.get (address.symm i)⟩

/-- The done PC retains the result until the enclosing controller moves on. -/
def program : C7R6StackTable.Program Q 4 K where
  table p heads :=
    let a := command (index.symm p) (tab fun i => heads (address i))
    some ⟨index a.1,fun i => a.2.get (address.symm i)⟩

private theorem tab_get {α} (f : Lane → α) (i : Lane) : (tab f).get i = f i := by cases i <;> rfl

theorem step_encode (s : State) : C7R6StackTable.step program (encode s) = encode (step s) := by
  simp only [C7R6StackTable.step,C7R6StackTable.instruction,program,encode,
    Equiv.symm_apply_apply,step,tab_get]

def bank (s : State) := C7R6StackTable.pack (encode s) 0

theorem group_step (s : State) :
    Groups.run (C7R6StackTable.groups program) (bank s) = bank (step s) := by
  have off := (C7R6StackTable.haltValue_zero program (encode s)).mpr (by
    simp [C7R6StackTable.halted,C7R6StackTable.instruction,program])
  unfold bank
  rw [C7R6StackTable.groups_run,off,step_encode]

theorem group_run (s : State) (j : ℕ) :
    Coupled.logical (C7R6StackTable.groups program) (bank s) j = bank (run s j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Coupled.logical,ih,group_step,run,run,Function.iterate_succ_apply']

def port (i : Lane) := C7R6StackTable.regIndex Q 4 K
  (C7R6StackTable.data (C7R6StackTable.stack (address i)))

theorem bank_read (s : State) (i : Lane) : bank s (port i) = Stack.encode (s.2.get i) := by
  rw [bank,port,C7R6StackTable.pack_stack]
  simp only [encode,Equiv.symm_apply_apply]

end

noncomputable section

abbrev W := C7R6StackTable.width Q 4 K

/-- Load only the two observed right-stack coordinates, starting with
the one-hot start PC and zero work space. The input records are retained
outside this scratch bank. -/
def inlet (total expo : ℝ) : Vec W :=
  let lanes : Store ℝ := ⟨total,expo,0,0,0,0,0,0⟩
  let values : C7R6StackTable.Data Q K → ℝ :=
    Sum.elim (Machine.oneHot (index .start))
      (Sum.elim (fun i => lanes.get (address.symm i)) (fun _ => 0))
  FiniteCircuit.encode (C7R6StackTable.regIndex Q 4 K) (C7R6StackTable.frame values 0 0)

theorem inlet_eq (w e : List Bool) :
    inlet (Stack.encode (frame w)) (Stack.encode (frame e)) = bank (initial w e) := by
  unfold inlet bank C7R6StackTable.pack
  apply congrArg (fun g : C7R6StackTable.Data Q K → ℝ =>
    FiniteCircuit.encode (C7R6StackTable.regIndex Q 4 K) (C7R6StackTable.frame g 0 0))
  funext i
  rcases i with i | (i|i)
  · rfl
  · obtain ⟨a,rfl⟩ := address.surjective i
    simp only [Sum.elim_inr,Sum.elim_inl,C7R6StackTable.values,encode,Equiv.symm_apply_apply]
    cases a <;> rfl
  · rfl

private theorem binary_data (s : ℕ) : valueLE (binary s).reverse = s := by
  by_cases h : s = 0
  · subst s; rfl
  · simp only [binary,if_neg h,List.reverse_reverse,bits_value]
end

end Coconut.PostC7BudgetSetup.BudgetTape

namespace Coconut.PostC7BudgetSetup.BudgetTape
noncomputable section
open C7FixedTrialToRecords FiniteCircuit C7SameNetworkBoot
open Groups (Group)
open F4ReciprocalBitStream (Glyph valueLE frame)
set_option maxRecDepth 6000
set_option maxHeartbeats 500000

section Lift
variable {p w r : ℕ} (f : Fin w ↪ Fin p)

def liftRow (a : Fin w → ℚ) : Fin p → ℚ := ∑ i, a i • basis (f i)

private theorem dot_lift (a : Fin w → ℚ) (x : Vec p) :
    dot (liftRow f a) x = dot a (x ∘ f) := by
  simp only [liftRow,dot_sum,dot_smul,dot_basis]
  rfl

def lifted (g : Group w r) : Group p r where
  A := Function.extend f (fun i => liftRow f (g.A i)) basis
  C := fun i => liftRow f (g.C i)
  D := Function.extend f g.D (fun _ => 0)

theorem lifted_in (g : Group w r) (x : Vec p) :
    Groups.eval (lifted f g) x ∘ f = Groups.eval g (x ∘ f) := by
  funext i
  change dot ((lifted f g).A (f i)) x +
    dot ((lifted f g).D (f i)) (fun j => relu (dot ((lifted f g).C j) x)) = _
  have hD : Function.extend f g.D (fun _ => 0) (f i) = g.D i :=
    f.injective.extend_apply _ _ _
  change dot (Function.extend f (fun i => liftRow f (g.A i)) basis (f i)) x +
    dot (Function.extend f g.D (fun _ => 0) (f i))
     (fun j => relu (dot (liftRow f (g.C j)) x)) = _
  rw [hD, f.injective.extend_apply]
  simpa only [dot_lift] using (show dot (g.A i) (x ∘ f) +
    dot (g.D i) (fun j => relu (dot (g.C j) (x ∘ f))) = Groups.eval g (x ∘ f) i from rfl)

theorem lifted_out (g : Group w r) (x : Vec p) (i : Fin p) (h : ¬∃ j, f j=i) :
    Groups.eval (lifted f g) x i = x i := by
  change dot ((lifted f g).A i) x + dot ((lifted f g).D i) _ = _
  simp [lifted, Function.extend,h]

def front (p₁ : ℕ) (g : Group p r) : Group p (p₁+r) where
  A := g.A
  C := Fin.append 0 g.C
  D i := Fin.append 0 (g.D i)

private theorem front_eval (p₁ : ℕ) (g : Group p r) (x : Vec p) :
    Groups.eval (front p₁ g) x = Groups.eval g x := by
  funext i
  change dot (g.A i) x + dot (Fin.append (0 : Fin p₁ → ℚ) (g.D i))
    (fun j => relu (dot ((front p₁ g).C j) x)) = dot (g.A i) x + dot (g.D i) _
  simp only [front,dot,Fin.sum_univ_add,Fin.append_left,Fin.append_right,Pi.zero_apply,
    Rat.cast_zero,zero_mul,Finset.sum_const_zero,zero_add]
  simp only [qmul]

def liftedRows (gs : List (Group w r)) := gs.map fun g => front p (lifted f g)

theorem run_lifted (gs : List (Group w r)) (x : Vec p) :
    let y := Groups.run (liftedRows f gs) x
    y ∘ f = Groups.run gs (x ∘ f) ∧ ∀ i, (¬∃ j, f j=i) → y i = x i := by
  induction gs generalizing x with
  | nil => exact ⟨rfl,fun _ _ => rfl⟩
  | cons g gs ih =>
    change (Groups.run (liftedRows f gs) (Groups.eval (front p (lifted f g)) x) ∘ f = _) ∧ _
    simp only [liftedRows,List.map_cons,Groups.run,front_eval] at ih ⊢
    exact ⟨(ih _).1.trans (congrArg _ (lifted_in f g x)),
      fun i h => ((ih _).2 i h).trans (lifted_out f g x i h)⟩
end Lift

end
end Coconut.PostC7BudgetSetup.BudgetTape

namespace Coconut.PostC7BudgetSetup.BudgetTape
noncomputable section
open C7FixedTrialToRecords FiniteCircuit C7SameNetworkBoot
open Groups (Group)
set_option maxRecDepth 6000
set_option maxHeartbeats 850000

/-- Physical slots in the one-target/nine-control example. Reserve only
compiled work space, above the D, Y and analog regions, for the tape. -/
structure Place (p : ℕ) where
  hdr : Fin 57 ↪ Fin p
  low : ∀ i, (hdr i).val=i.val
  reg : Fin W ↪ Fin p
  high : ∀ i, 205 ≤ (reg i).val

section Start
variable {p : ℕ} (L : Place p)

def sense (u : ℝ) :=
  relu (1000*u-230)-relu (1000*u-231)-(relu (1000*u-235)-relu (1000*u-236))

theorem sense_eq (n : ℕ) : sense (BosRead.fingerprint (n+1)) = if n=0 then 1 else 0 := by
  unfold sense
  rcases LengthGap.split_margins (n:=n+1) (by omega) with h|h|h
  · rw [if_pos (by omega : n=0),relu_of_nonneg (by linarith [h.2.1]),
      relu_of_nonneg (by linarith [h.2.1]),relu_of_nonpos (by linarith [h.2.2]),
      relu_of_nonpos (by linarith [h.2.2])]
    ring
  · rw [if_neg (by omega : n≠0),relu_of_nonneg (by linarith [h.2.1]),
      relu_of_nonneg (by linarith [h.2.1]),relu_of_nonneg (by linarith [h.2.2]),
      relu_of_nonneg (by linarith [h.2.2])]
    ring
  · rw [if_neg (by omega : n≠0),relu_of_nonpos (by linarith [h.2.1]),
      relu_of_nonpos (by linarith [h.2.1]),relu_of_nonpos (by linarith [h.2.2]),
      relu_of_nonpos (by linarith [h.2.2])]
    ring

def cutoff (a : ℚ) := (1000:ℚ) • basis (L.hdr 7) - a • basis (L.hdr 0)

def sensor : Group p p where
  A i := if i = L.hdr 35 then 0 else basis i
  C i := if i=L.hdr 0 then cutoff L 230 else if i=L.hdr 1 then cutoff L 231
    else if i=L.hdr 2 then cutoff L 235 else cutoff L 236
  D i := if i=L.hdr 35 then basis (L.hdr 0)-basis (L.hdr 1)-
    (basis (L.hdr 2)-basis (L.hdr 3)) else 0

theorem sensor_at (x : Vec p) (h : x (L.hdr 0)=1) :
    Groups.eval (sensor L) x (L.hdr 35) = sense (x (L.hdr 7)) := by
  change dot ((sensor L).A _) x + dot ((sensor L).D _) (fun j => relu (dot ((sensor L).C j) x)) = _
  norm_num [sensor,cutoff,h,sense,show (2 : Fin 57) ≠ 0 by decide,
    show (2 : Fin 57) ≠ 1 by decide, show (3 : Fin 57) ≠ 0 by decide,
    show (3 : Fin 57) ≠ 1 by decide, show (3 : Fin 57) ≠ 2 by decide]

theorem sensor_off (x : Vec p) (i : Fin p) (hi : i ≠ L.hdr 35) :
    Groups.eval (sensor L) x i = x i := by
  change dot ((sensor L).A _) x + dot ((sensor L).D _) _ = _
  simp [sensor,hi]

def source (i : Fin W) : Fin p → ℚ :=
  match (C7R6StackTable.regIndex Q 4 K).symm i with
  | .inl _ => basis (L.hdr 0)
  | .inr (.inl (.inl j)) => if j = index .start then basis (L.hdr 0) else 0
  | .inr (.inl (.inr (.inl j))) =>
    match address.symm j with
    | .total => basis (L.hdr 50)
    | .expo => basis (L.hdr 48)
    | _ => 0
  | _ => 0

private theorem source_read (x : Vec p) (h : x (L.hdr 0)=1) (i : Fin W) :
    dot (source L i) x = inlet (x (L.hdr 50)) (x (L.hdr 48)) i := by
  unfold inlet FiniteCircuit.encode C7R6StackTable.frame source
  cases (C7R6StackTable.regIndex Q 4 K).symm i with
  | inl => simp [h]
  | inr v =>
    rcases v with j|j
    · rcases j with j|j
      · by_cases hj : j = index .start
        · simp [hj,Machine.oneHot,h]
        · simp [hj,Machine.oneHot]
      · rcases j with j|j
        · cases hj : address.symm j <;> simp [Store.get,hj]
        · simp
    · rcases j with j|j <;> simp

def jumpA (i : Fin p) : Fin p → ℚ :=
  if i.val = 32 then basis i + basis (L.hdr 33) - basis (L.hdr 35)
  else if i.val = 26 then basis i + basis (L.hdr 35)
  else if 33 ≤ i.val ∧ i.val ≤ 56 then 0 else basis i

def startGroup : Group p p where
  A := jumpA L
  C i := if 34 ≤ i.val ∧ i.val ≤ 56 then basis i - basis (L.hdr 35)
    else Function.extend L.reg (fun j => source L j + basis (L.hdr 33)
      - basis (L.hdr 35) - basis (L.hdr 0)) (fun _ => 0) i
  D i := basis i

def kick (x : Vec p) := Groups.eval (startGroup L) (Groups.eval (sensor L) x)

theorem kick_in (x : Vec p) (hu : x (L.hdr 0)=1) (i : Fin W) :
    kick L x (L.reg i) = x (L.reg i) +
      relu (inlet (x (L.hdr 50)) (x (L.hdr 48)) i + x (L.hdr 33)
        - sense (x (L.hdr 7)) - 1) := by
  let y := Groups.eval (sensor L) x
  have he (a : Fin 57) (ha : a ≠ 35) : y (L.hdr a) = x (L.hdr a) :=
    sensor_off L x _ (by simpa)
  have hi := L.high i
  have ne : L.reg i ≠ L.hdr 35 := by
    intro e; rw [e,L.low] at hi; omega
  change dot (jumpA L (L.reg i)) y +
    dot (basis (L.reg i)) (fun j => relu (dot ((startGroup L).C j) y)) = _
  have hy := (he 0 (by decide)).trans hu
  simp only [dot_basis, startGroup, jumpA, if_neg (by omega : (L.reg i).val ≠ 32),
    if_neg (by omega : (L.reg i).val ≠ 26), if_neg (by omega : ¬(33 ≤ (L.reg i).val ∧ (L.reg i).val ≤ 56)),
    if_neg (by omega : ¬(34 ≤ (L.reg i).val ∧ (L.reg i).val ≤ 56)),L.reg.injective.extend_apply,
    dot_add,dot_sub,source_read L y hy,hy,he 33 (by decide),he 50 (by decide),he 48 (by decide)]
  rw [show y (L.reg i) = _ from sensor_off L x _ ne,
    show y (L.hdr 35) = _ from sensor_at L x hu]

def outside (x : Vec p) (i : Fin p) : ℝ :=
  let e := sense (x (L.hdr 7))
  if i.val=32 then x i+x (L.hdr 33)-e
  else if i.val=26 then x i+e
  else if i.val=33 then 0
  else if 34 ≤ i.val ∧ i.val ≤ 56 then relu (x i-e)
  else x i

theorem kick_out (x : Vec p) (hu : x (L.hdr 0)=1) (hz : x (L.hdr 35)=0)
    (e : 0 ≤ sense (x (L.hdr 7))) (i : Fin p) (h : ¬∃ j, L.reg j=i) :
    kick L x i = outside L x i := by
  let y := Groups.eval (sensor L) x
  have he : y (L.hdr 35) = sense (x (L.hdr 7)) := sensor_at L x hu
  have ht : y (L.hdr 33) = x (L.hdr 33) := sensor_off L x _ (by simp)
  change dot (jumpA L i) y + dot (basis i) (fun j => relu (dot ((startGroup L).C j) y)) = _
  rw [dot_basis]
  by_cases eq : i=L.hdr 35
  · subst i
    have off : relu (0-sense (x (L.hdr 7))) = 0 := relu_of_nonpos (by linarith)
    have v35 : (L.hdr 35).val = 35 := L.low _
    norm_num [jumpA,startGroup,outside,v35,hz,he,relu,max_eq_right (neg_nonpos.mpr e)]
  have yi : y i = x i := sensor_off L x _ eq
  have no : Function.extend L.reg (fun j => source L j + basis (L.hdr 33)
      - basis (L.hdr 35) - basis (L.hdr 0)) (fun _ => 0) i = 0 := by
    simp [Function.extend,h]
  simp only [jumpA,startGroup,outside,no]
  split_ifs <;> first | omega | simp [he,ht,yi,relu]

abbrev H := C7R6StackTable.hidden Q 4 K
def suffix : List (Group p (p+H)) :=
  Round2Clock.pad H (sensor L) :: Round2Clock.pad H (startGroup L) ::
    liftedRows L.reg (C7R6StackTable.groups program)

private theorem suffix_run_aux (gs : List (Group W H)) (x : Vec p) :
    let y := Groups.run (Round2Clock.pad H (sensor L) :: Round2Clock.pad H (startGroup L) ::
      liftedRows L.reg gs) x
    y ∘ L.reg = Groups.run gs (kick L x ∘ L.reg) ∧
    ∀ i, (¬∃ j,L.reg j=i) → y i = kick L x i := by
  simp only [Groups.run, Round2Clock.pad_eval]
  exact run_lifted L.reg gs (kick L x)

set_option maxRecDepth 32768 in
theorem suffix_run (x : Vec p) :
    let y := Groups.run (suffix L) x
    y ∘ L.reg = Groups.run (C7R6StackTable.groups program) (kick L x ∘ L.reg) ∧
    ∀ i, (¬∃ j,L.reg j=i) → y i = kick L x i :=
  suffix_run_aux L (C7R6StackTable.groups program) x

theorem inlet_box (x : Vec p) (hu : x (L.hdr 0)=1) (h : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) (i : Fin W) :
    inlet (x (L.hdr 50)) (x (L.hdr 48)) i ∈ Set.Icc (0:ℝ) 1 := by
  rw [← source_read L x hu]
  unfold source
  split <;> try first | simpa only [dot_basis] using h _ | simp
  all_goals split <;> first | simpa only [dot_basis, Set.mem_Icc] using h _ | simp

theorem bank_box (s : State) (i : Fin W) : |bank s i| ≤ 1 :=
  C7R6StackTable.frame_bound (C7R6StackTable.values_bound (encode s) 0 (by simp))
    (by simp) (by simp) _

theorem no_overlap (i : Fin p) (h : i.val < 205) : ¬∃ j, L.reg j=i := by
  rintro ⟨j,rfl⟩
  have := L.high j
  omega

end Start

end
end Coconut.PostC7BudgetSetup.BudgetTape

namespace Coconut.PostC7BudgetSetup.BudgetTape
noncomputable section
open C7FixedTrialToRecords FiniteCircuit C7SameNetworkBoot C7R9ReadyLayout
open C7R9Tap (base)
set_option quotPrecheck false
open C7R9Network (Live)
open F4ReciprocalBitStream (Glyph valueLE frame)
open C7RecoveredLengthRecords (payload payload_value)
open ConstantParserPrefixCost (binary)
open Groups (Group)
set_option maxRecDepth 6500
set_option maxHeartbeats 850000

def Room (d : ℕ) := 206+W ≤ readerWidth d

def place (d : ℕ) (room : Room d) : Place (base d) where
  hdr := ⟨fun i => ⟨i.val, by have := reader_room d; unfold base;omega⟩,
    by intro i j h; exact Fin.ext (congrArg (@Fin.val (base d)) h)⟩
  low := fun _ => rfl
  reg := ⟨fun i => ⟨206+i.val, by unfold Room at room;unfold base;omega⟩,
    by intro i j h; exact Fin.ext (Nat.add_left_cancel (congrArg (@Fin.val (base d)) h))⟩
  high := fun i => by change 205 ≤ 206+i.val;omega

def posted (d : ℕ) (v : Vec 13) (i : Fin (base d)) :=
  if i.val=32 then (1:ℝ) else if i.val=33 then 0 else packet d v i

/-- Before install: zero target state, zero accept, two empty target
stacks, loader control 1, retained carrier, initialization and U only. -/
def cleared (d : ℕ) (v : Vec 13) (i : Fin (base d)) :=
  if i.val=26 then (1:ℝ) else if 33 ≤ i.val then 0 else packet d v i

section Packet
variable (d : ℕ) (room : Room d) (v : Vec 13)
local notation "f" => place d room
local notation "reg" => (place d room).reg
local notation "hdr" => (place d room).hdr
local notation "nextRows" => suffix (place d room)
local notation "orig" => packet d v

def Holds (s : State) (x : Vec (base d)) : Prop :=
  x ∘ (place d room).reg = bank s ∧
    ∀ i, (¬∃ j, (place d room).reg j=i) → x i = posted d v i

private theorem hlow (i : Fin 57) : ¬ ∃ j, reg j=hdr i :=
  no_overlap f _ (by change i.val < 205; omega)

private theorem outside_regular (x : Vec (base d)) (e : sense (x (hdr 7)) = 0)
    (pc : x (hdr 32)+x (hdr 33)=1) (same : ∀ i, (¬ ∃ j, reg j=i) →
      i.val≠32 → i.val≠33 → x i=orig i)
    (box : ∀ i, 0 ≤ orig i) (i) (h : ¬ ∃ j, reg j=i) :
    outside f x i = posted d v i := by
  unfold outside posted
  dsimp only
  rw [e]
  by_cases a : i.val=32
  · have hi : i=hdr 32 := Fin.ext a
    rw [if_pos a,if_pos a,hi,sub_zero,pc]
  by_cases b : i.val=33
  · simp [b]
  rw [same i h a b]
  split_ifs <;> first | omega | simp [relu_of_nonneg (box i)]

private theorem released_zeros (j : Fin W) : orig (reg j) = 0 :=
  above_clear d v _ (by change 56 < 206+j.val; omega)

theorem start_nonempty (unit : v 10=1) (pos : sense (v 0)=0)
    (box : ∀ i, orig i ∈ Set.Icc (0:ℝ) 1) (w e : List Bool)
    (hN : v 8 = Stack.encode (frame w)) (hS : v 7 = Stack.encode (frame e)) :
    Holds d room v (step (initial w e)) (Groups.run nextRows orig) := by
  have hu : orig (hdr 0)=1 := unit
  have hz : orig (hdr 35)=0 := rfl
  have he : sense (orig (hdr 7))=0 := pos
  have hp : orig (hdr 33)=1 := unit
  have init : inlet (orig (hdr 50)) (orig (hdr 48)) = bank (initial w e) := by
    change inlet (v 8) (v 7) = _
    rw [hN,hS,inlet_eq]
  have kick_eq : kick f orig ∘ reg = bank (initial w e) := by
    rw [← init]
    funext i
    have lo := (inlet_box f orig hu box i).1
    simp only [Function.comp_apply,kick_in f orig hu,released_zeros d room v i,hp,he,
      sub_zero,add_sub_cancel_right,relu_of_nonneg lo,zero_add]
  obtain ⟨inside,others⟩ := suffix_run f orig
  refine ⟨inside.trans ((congrArg _ kick_eq).trans (group_step _)),?_⟩
  intro i hi
  rw [others i hi,kick_out f orig hu hz he.ge i hi]
  exact outside_regular d room v orig he (by rw [hp];exact zero_add _) (fun _ _ _ _ => rfl)
    (fun i => (box i).1) i hi

theorem start_empty (unit : v 10=1) (empty : sense (v 0)=1)
    (box : ∀ i, orig i ∈ Set.Icc (0:ℝ) 1) :
    Groups.run nextRows orig = cleared d v := by
  have hu : orig (hdr 0)=1 := unit
  have hz : orig (hdr 35)=0 := rfl
  have he : sense (orig (hdr 7))=1 := empty
  have hp : orig (hdr 33)=1 := unit
  have zero : kick f orig ∘ reg = 0 := by
    funext j
    have hi := (inlet_box f orig hu box j).2
    simp only [Function.comp_apply,kick_in f orig hu,released_zeros d room v j,hp,he,
      add_sub_cancel_right,relu_of_nonpos (sub_nonpos.mpr hi),zero_add]
    rfl
  obtain ⟨inside,others⟩ := suffix_run f orig
  rw [zero,Coupled.run_zero] at inside
  funext i
  by_cases h : ∃ j, reg j=i
  · obtain ⟨j,rfl⟩ := h
    have hi := (f).high j
    exact (congrFun inside j).trans (by simp [cleared,show (reg j).val ≠ 26 by omega,
      show 33 ≤ (reg j).val by omega])
  rw [others i h,kick_out f orig hu hz (by rw [he];norm_num) i h]
  have off := relu_of_nonpos (sub_nonpos.mpr (box i).2)
  unfold outside cleared
  dsimp only
  rw [he,hp]
  by_cases a : i.val=26
  · have hi : i=control d 1 := Fin.ext a
    have hx : orig i=0 := by rw [hi,pc_value]; rfl
    simp [a,hx]
  split_ifs <;> first | omega | simp | exact above_clear d v i (by omega)

private theorem outside_low {x : Vec (base d)} {s : State} (hx : Holds d room v s x)
    (i : Fin 57) (hi : i.val ≠ 32) (hi' : i.val ≠ 33) : x (hdr i) = orig (hdr i) := by
  rw [hx.2 _ (hlow d room i),posted]
  simp [show (hdr i).val=i.val from rfl,hi,hi']

theorem retain_step (unit : v 10=1) (pos : sense (v 0)=0)
    (box : ∀ i, orig i ∈ Set.Icc (0:ℝ) 1)
    (s : State) (x : Vec (base d)) (hx : Holds d room v s x) :
    Holds d room v (step s) (Groups.run nextRows x) := by
  have hu : x (hdr 0)=1 := (outside_low d room v hx _ (by decide) (by decide)).trans unit
  have hz : x (hdr 35)=0 := (outside_low d room v hx _ (by decide) (by decide)).trans rfl
  have he : sense (x (hdr 7))=0 := by
    rw [outside_low d room v hx _ (by decide) (by decide)]
    exact pos
  have hp : x (hdr 33)=0 := (hx.2 _ (hlow d room 33)).trans rfl
  have hp' : x (hdr 32)=1 := (hx.2 _ (hlow d room 32)).trans rfl
  have keep : kick f x ∘ reg = bank s := by
    rw [←hx.1]
    funext i
    have hi := (inlet_box f orig (show orig (hdr 0)=1 from unit) box i).2
    simp only [Function.comp_apply,kick_in f x hu,hp,he,
      outside_low d room v hx 50 (by decide) (by decide),outside_low d room v hx 48 (by decide) (by decide),
      sub_zero,add_zero,relu_of_nonpos (sub_nonpos.mpr hi)]
  obtain ⟨inside,others⟩ := suffix_run f x
  refine ⟨inside.trans ((congrArg _ keep).trans (group_step _)),?_⟩
  intro i hi
  rw [others _ hi,kick_out f x hu hz he.ge i hi]
  apply outside_regular d room v x he (by rw [hp,hp',add_zero]) _ (fun j => (box j).1) i hi
  intro j hj a b
  rw [hx.2 _ hj,posted,if_neg a,if_neg b]

theorem holds_pc {x : Vec (base d)} {s : State} (hx : Holds d room v s x) (i : Fin 9) :
    x (control d i) = if i=7 then 1 else 0 := by
  have low : (control d i).val < 205 := by change 25+i.val < 205;omega
  rw [hx.2 _ (no_overlap f _ low), posted,pc_value]
  fin_cases i <;> rfl

theorem holds_digital {x : Vec (base d)} {s : State} (hx : Holds d room v s x) (i : Fin 35) :
    let j := NoPELayout.digital (C7R9ReadyLayout.layout d) i
    x j = orig j := by
  intro j
  have e : j.val = 34+i.val := rfl
  rw [hx.2 _ (no_overlap f _ (by omega)),posted,if_neg (by omega),if_neg (by omega)]

theorem holds_live {x : Vec (base d)} {s : State} (hx : Holds d room v s x)
    (good : Ordinary d orig) : Live d x := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
  · intro i hi
    rw [hx.2 _ (no_overlap f _ (by omega)),posted,if_neg (by omega),if_neg (by omega)]
    exact good.ready.1 i hi
  · change x (hdr 6)=x (hdr 0)
    rw [outside_low d room v hx 6 (by decide) (by decide),
      outside_low d room v hx 0 (by decide) (by decide)]
    rfl
  · exact outside_low d room v hx 9 (by decide) (by decide)
  · simp [C7R9Tap.enabled,holds_pc d room v hx]
  · intro i
    by_cases h : ∃ j, reg j=i
    · obtain ⟨j,rfl⟩ := h
      have e : x (reg j) = bank s j := congrFun hx.1 j
      rw [e]; exact bank_box _ _
    rw [hx.2 _ h,posted]
    split_ifs <;> first | norm_num;done | rw [abs_of_nonneg (good.bounded _).1];exact (good.bounded _).2
  · intro j
    let i := Fin.natAdd (readerWidth d) j
    have hx' : i.val = readerWidth d + j.val := rfl
    have hi : 56 < i.val := by have := reader_room d;omega
    have h : ¬∃ k, reg k=i := by
      rintro ⟨k,hk⟩
      have hv : 206+k.val=i.val := congrArg Fin.val hk
      unfold Room at room
      omega
    change x i=0
    rw [hx.2 _ h, posted,if_neg (by omega),if_neg (by omega)]
    exact above_clear d v i hi

theorem holds_path (unit : v 10=1) (pos : sense (v 0)=0)
    (good : Ordinary d orig) (w e : List Bool)
    (hN : v 8 = Stack.encode (frame w)) (hS : v 7 = Stack.encode (frame e)) (j : ℕ) :
    Holds d room v (run (initial w e) (j+1)) (Coupled.logical nextRows orig (j+1)) := by
  induction j with
  | zero => exact start_nonempty d room v unit pos good.bounded w e hN hS
  | succ j ih =>
    rw [run,Function.iterate_succ_apply']
    exact retain_step d room v unit pos good.bounded _ _ ih

theorem cleared_pc (i : Fin 9) : cleared d v (control d i) = if i=1 then 1 else 0 := by
  unfold cleared
  rw [pc_value]
  fin_cases i <;> rfl

theorem cleared_data (i : Fin (base d)) (hi : 34 ≤ i.val) : cleared d v i = 0 := by
  simp [cleared,show i.val ≠ 26 by omega,show 33 ≤ i.val by omega]

theorem cleared_target :
    cleared d v (accept d)=0 ∧ cleared d v (targetLeft d)=0 ∧
    cleared d v (targetRight d)=0 ∧ ∀ i, cleared d v (targetState d i)=0 := by
  exact ⟨rfl,rfl,rfl,fun _ => rfl⟩

end Packet

end
end Coconut.PostC7BudgetSetup.BudgetTape

namespace Coconut.PostC7BudgetSetup.BudgetTape
noncomputable section
open C7FixedTrialToRecords FiniteCircuit C7SameNetworkBoot C7R9ReadyLayout
open C7R9Tap (base)
open C7R9Network (Live At History)
open F4ReciprocalBitStream (Glyph valueLE frame)
open C7RecoveredLengthRecords (payload payload_value)
open ConstantParserPrefixCost (binary sixPayloads FixedFields parserTicks)
open LoaderPrefixBudget (positionBudget)
set_option maxRecDepth 8500
set_option maxHeartbeats 1500000
set_option quotPrecheck false

theorem word_steps (n σ : ℕ) :
    ∃ k y, k+1 ≤ 6000 * (σ + G5SharpLoadTime.logN n + 2)^2 ∧
      valueLE (true::y).reverse = positionBudget (n+2) σ ∧
      run (initial (payload (n+2)) (binary σ)) (k+1) = ready (true::y) := by
  obtain ⟨t,v,ht,path,val⟩ := program_result (payload (n+2)) (binary σ) (by rw [payload_value]; omega)
  rw [payload_value,binary_data] at val
  rw [binary_data,C7RecoveredLengthRecords.payload_length,ConstantParserPrefixCost.binary_length] at ht
  have cap : t ≤ 6000 * (σ + G5SharpLoadTime.logN n + 2)^2 := by
    have a : (n+2).log2 ≤ G5SharpLoadTime.logN n := by
      rw [Nat.log2_eq_log_two]; exact Nat.log_le_clog _ _
    have b := Nat.log2_le_self σ
    have hi : (n+2).log2+1+(σ.log2+1)+σ+1 ≤ 2*(σ+G5SharpLoadTime.logN n+2) := by omega
    apply ht.trans
    apply (Nat.mul_le_mul_left 1500 (Nat.pow_le_pow_left hi 2)).trans
    exact le_of_eq (by ring)
  cases t with
  | zero =>
    have bad : PC.start = PC.done := congrArg Prod.fst path
    contradiction
  | succ k => exact ⟨k,v,cap,val,path⟩

section Actual
variable {q h n : ℕ} (D : C7R6SearchBank.Ports q) (work : List (Groups.Group q h)) (m : ℕ)
local notation "d" => (C7R4CommonRead.w m q+4)
variable (room : Room (C7R4CommonRead.w m q+4)) (eps gain : ℚ) (hp : 0 < eps)
  (fields : FixedFields) (σ : ℕ) (seed : Phys (C7R9Network.width (C7R4CommonRead.w m q+4))) (raw : Fin n → Bool)
local notation "fs" => sixPayloads fields σ
local notation "tapeRows" => suffix (place d room)
local notation "net" => C7R9Handoff.program D work m tapeRows
local notation "here" => At net eps gain hp fs seed raw
local notation "actual" => C7R9Handoff.Result D work m tapeRows eps gain hp fs seed raw rfl
local notation "hist" => History net eps gain hp fs seed raw
variable {C t : ℕ} {b c : Bool} {v z : List Bool}
local notation "vals" => C7R9Tap.data n fs rfl b v (c::z)

theorem empty_cleanup_time (del : actual C t b c v z) (hn : n = 0) :
    here (t+2+1) (cleared d vals) 0 ∧ hist ∧
    t+2+1 ≤ parserTicks fs + (C+2)*(C7R5Sizes.L (n+2))^5 := by
  have empty : sense ((vals) 0) = 1 := (sense_eq n).trans (if_pos hn)
  have eq := start_empty d room vals rfl empty (C7R9Tap.entry d n fs rfl b v (c::z)).bounded
  exact ⟨eq ▸ del.first,del.history,del.cost⟩

/-- A fixed set of next rows after the actual C.7 return. The workspace
is in the compiled region of this specific layout. -/
def Written (t k : ℕ) (b c : Bool) (v z y : List Bool) : Prop :=
  let V₀ := C7R9Tap.data n fs rfl b v (c::z)
  let y₀ := Coupled.logical tapeRows (packet d V₀)
  here (t+2+(k+1)) (y₀ (k+1)) 0 ∧ hist ∧
    Holds d room V₀ (ready (true::y)) (y₀ (k+1)) ∧
    (∀ j, j ≤ k+1 → Live d (y₀ j)) ∧
    (∀ j, j ≤ k → ∀ i : Fin 9, y₀ (j+1) (control d i) = if i=7 then 1 else 0) ∧
    (∀ j, j ≤ k → ∀ i : Fin 35, let a := NoPELayout.digital (C7R9ReadyLayout.layout d) i
      y₀ (j+1) a = packet d V₀ a ∧ ValidStack (y₀ (j+1) a)) ∧
    y₀ (k+1) ((place d room).reg (port .total)) = Stack.encode (frame (true::y)) ∧
    (∀ i : Lane, i ≠ .total → y₀ (k+1) ((place d room).reg (port i)) = 0)

theorem writeBudget_time (hGain : 0 < gain) (del : actual C t b c v z) (hn : 0 < n) :
    ∃ k y, k+1 ≤ 6000 * (σ+G5SharpLoadTime.logN n+2)^2 ∧
      valueLE (true::y).reverse = positionBudget (n+2) σ ∧
      Written D work m room eps gain hp fields σ seed raw t k b c v z y := by
  obtain ⟨k,y,bound,value,path⟩ := word_steps n σ
  have orig := C7R9Tap.entry d n fs rfl b v (c::z)
  have pos : sense ((vals) 0)=0 := (sense_eq n).trans (if_neg hn.ne')
  have hw : (vals) 8 = Stack.encode (frame (payload (n+2))) :=
    congrArg (fun w => Stack.encode (frame w)) del.total
  have hs : (vals) 7 = Stack.encode (frame (binary σ)) := by
    change EncodedConstantParser.symbolStack (ConstantParserPrefixCost.signedRecord (binary σ)) = _
    exact signed_eq _
  have walk := holds_path d room vals rfl pos orig _ _ hw hs
  have live (j : ℕ) : Live d (Coupled.logical tapeRows (packet d vals) j) := by
    cases j with
    | zero => exact C7R9Handoff.live_entry d vals rfl orig
    | succ i => exact holds_live d room vals (walk i) orig
  have last := walk k
  rw [path] at last
  refine ⟨k,y,bound,value,?_,del.history,last,fun j _ => live j,
    fun j _ i => holds_pc d room vals (walk j) i,?_,?_,?_⟩
  · exact C7R9Handoff.continue_rows D work m tapeRows eps gain hp fs seed raw hGain rfl
      C t b c v z del (k+1) (fun j _ => live j)
  · intro j _ i
    have eq := holds_digital d room vals (walk j) i
    exact ⟨eq,eq.symm ▸ orig.digitalStack i⟩
  · exact (congrFun last.1 (port .total)).trans (bank_read _ _)
  · intro i hi
    apply (congrFun last.1 (port i)).trans
    rw [bank_read]
    cases i <;> first | rfl | exact (hi rfl).elim
end Actual

end
end Coconut.PostC7BudgetSetup.BudgetTape

namespace Coconut.PostC7BudgetSetup.BudgetTape
noncomputable section
open C7FixedTrialToRecords C7SameNetworkBoot C7R9ReadyLayout
open C7R9Tap (base)
open C7R9Network (At History)
open F4ReciprocalBitStream (valueLE)
open ConstantParserPrefixCost (sixPayloads parserTicks)
open C7R7BinaryPublish (rawWidth nativeBody radius)
open C7R6Recirculate (ports)
open C7R7Loader (publicationCoefficient)
open LoaderPrefixBudget (positionBudget)
set_option maxRecDepth 8500
set_option maxHeartbeats 1700000
set_option quotPrecheck false

/-- A sufficient padding choice independent of the input and of σ. -/
theorem room_of_padding (m q : ℕ) (hm : 206+W ≤ m) : Room (C7R4CommonRead.w m q+4) := by
  let a := C7R4CommonRead.w m q+4
  have cap : m ≤ a := by
    unfold a C7R4CommonRead.w C7R4CommonRead.d C7R4ArchiveWriter.Width Coupled.LW
      Entry.Width RawShort.K
    omega
  have fit : a ≤ readerWidth a := by
    unfold readerWidth
    have e : (a+76)*(a+76)=a*a+152*a+5776 := by ring
    omega
  exact hm.trans (cap.trans fit)

section Whole
variable {q k : ℕ} (prog : C7R6StackTable.Program q 2 k) (st : Fin q) (pin pout : Fin k)
local notation "B" => nativeBody prog st pin pout
local notation "work" => C7R8Retire.rows B radius

/-- One choice of rows for every n. All the projections, including
the clock witness, are obtained from the same raw run. -/
def FromPrompt : Prop :=
  ∀ (m : ℕ) (room : Room (rawWidth q k m+4)) (P : G5SharpLoadTime.Program)
      (eps gain : ℚ) (hp : 0 < eps) (_ : 0 < gain)
      (seed : Phys (C7R9Network.width (rawWidth q k m+4))) (n : ℕ) (raw : Fin n → Bool),
    let rs := suffix (place (rawWidth q k m+4) room)
    let net := C7R9Handoff.program (ports B) work m rs
    ∃ t b c v z,
      C7R9Handoff.Result (ports B) work m rs eps gain hp P.payloads seed raw rfl
        publicationCoefficient t b c v z ∧
      (n ≤ 1 → t=parserTicks P.payloads) ∧ Charge P n t ∧
      (n = 0 → At net eps gain hp P.payloads seed raw (t+3)
        (cleared _ (C7R9Tap.data n P.payloads rfl b v (c::z))) 0) ∧
      (0 < n → ∃ j y, j+1 ≤ 6000*(P.sigma+G5SharpLoadTime.logN n+2)^2 ∧
        valueLE (true::y).reverse = positionBudget (n+2) P.sigma ∧
        Written (ports B) work m room eps gain hp P.fields P.sigma seed raw t j b c v z y)

private theorem from_dispatch
    (r8 : C7R8Wide.Dispatch prog st pin pout publicationCoefficient)
    (r9 : C7R9Loader.Dispatch prog st pin pout publicationCoefficient) :
    FromPrompt prog st pin pout := by
  intro m room P eps gain hp hK seed n raw rs net
  let T := parserTicks P.payloads
  have call := r9 m _ rs eps gain hp hK P.payloads rfl seed n raw
  have bound := r8 n m eps gain hp hK P.payloads rfl 0 raw
  have hit : ∃ t b c v z,
      C7R9Handoff.Result (ports B) work m rs eps gain hp P.payloads seed raw rfl
        publicationCoefficient t b c v z ∧
      (n ≤ 1 → t=T) ∧ t+1 ≤ T+publicationCoefficient*(C7R5Sizes.L (n+2))^5 := by
    by_cases hn : n ≤ 1
    · rw [if_pos hn] at call bound
      exact ⟨_,_,_,_,_,call,fun _ => rfl,bound.1.2.1⟩
    rw [if_neg hn] at call bound
    obtain ⟨tr,e,_,_,b,c,v,z,del⟩ := call
    obtain ⟨tr',e',path⟩ := bound
    have endTime := path.2.2.2.2.2.2.1
    obtain ⟨_,_,_,_,_,_,check⟩ := C7R9Loader.long B radius m rs eps gain hp P.payloads seed raw
      hK rfl (by omega) (C7R7BinaryPublish.engine_room q k) tr' e' publicationCoefficient path
    have first : T+e+C7R5WriterTiming.writerDelay n ≤ T+e'+C7R5WriterTiming.writerDelay n := by
      by_contra! early
      have bad : (0:ℝ) = 1 := (del.quiet _ early).symm.trans check.published.ordinary
      exact zero_ne_one bad
    exact ⟨_,_,_,_,_,del,fun h => (hn h).elim,(Nat.succ_le_succ first).trans endTime⟩
  obtain ⟨t,b,c,v,z,del,short,ht⟩ := hit
  refine ⟨_,_,_,_,_,del,short,charge_publication P n t ht,?_,?_⟩
  · intro hn
    exact (empty_cleanup_time (ports B) work m room eps gain hp P.fields P.sigma seed raw del hn).1
  · exact writeBudget_time (ports B) work m room eps gain hp P.fields P.sigma seed raw hK del
end Whole

theorem from_empty_kv : FromPrompt C7R6ThresholdProgram.program C7R7ThresholdNative.entry
    C7R7ThresholdNative.inputPort C7R7ThresholdNative.outputPort :=
  from_dispatch _ _ _ _ C7R8Wide.from_empty_kv C7R9Loader.from_empty_kv

end
end Coconut.PostC7BudgetSetup.BudgetTape

namespace Coconut.PostC7BudgetSetup.BudgetTape
open ReferenceLoaderCost (Timing referenceSchedule)
open G5SharpLoadTime

/-- Charge release once, after the length read at t+1. The nonempty
branch uses j+1 actual transition-table passes. The empty branch uses
one release and one clearing pass, with installation still to come. -/
def charged {n : ℕ} (c : Timing n) (j : ℕ) : Timing n :=
  { c with
    writeBudget := if n=0 then 0 else j+2
    emptyCleanup := if n=0 then 2 else 0
    setup := if n=0 then 0 else c.setup }

def clock (P : Program) {n : ℕ} (c : Timing n) (t j : ℕ) : Timing n :=
  onPublication P (charged c j) t

private theorem extra_tick (j a : ℕ) (bound : j+1 ≤ 6000*(a+2)^2) :
    j+2 ≤ 6001*(a+2)^2 := by
  have h : 0 < (a+2)^2 := by positivity
  omega

theorem budget_clock (P : Program) {n : ℕ} (c : Timing n) (t j : ℕ) (hn : 0<n)
    (bound : j+1 ≤ 6000*(P.sigma+logN n+2)^2) :
    let u := clock P c t j
    u.parseConstants + u.recoverLength + u.writeBudget = t+2+(j+1) ∧
      u.writeBudget ≤ 6001*(P.sigma+logN n+2)^2 := by
  let u := clock P c t j
  have first : u.parseConstants + u.recoverLength = t+1 := publication_elapsed P (charged c j) t
  have actual : u.writeBudget = j+2 := by
    change (if n=0 then 0 else j+2) = j+2
    exact if_neg hn.ne'
  change u.parseConstants + u.recoverLength + u.writeBudget = _ ∧ u.writeBudget ≤ _
  rw [first,actual]
  exact ⟨by omega, extra_tick j (P.sigma+logN n) bound⟩

theorem empty_clock (P : Program) (c : Timing 0) (t : ℕ) :
    let u := clock P c t 0
    u.writeBudget = 0 ∧ u.setup = 0 ∧ u.emptyCleanup = 2 ∧
      u.parseConstants + u.recoverLength + u.emptyCleanup = t+3 := by
  refine ⟨rfl,rfl,rfl,?_⟩
  have h : (clock P c t 0).parseConstants + (clock P c t 0).recoverLength = t+1 :=
    publication_elapsed P (charged c 0) t
  exact congrArg (· + 2) h

end Coconut.PostC7BudgetSetup.BudgetTape

/-! ## The first setup instruction

Use callerRows, not the unwrapped microcode, at a feedback boundary.
The physical caller keeps π8 active. The private phase cells encode
the budget loop, setup and the empty branch. The deployed projections
below specialize to the Receipt of ba5dabe9. They do not identify the
hidden state, scale or history of a network with extra clock blocks.
-/

namespace Coconut.PostC7BudgetSetup.BudgetTape
noncomputable section
open C7FixedTrialToRecords FiniteCircuit C7SameNetworkBoot C7R9ReadyLayout
open C7R9Tap (base)
open C7R9Network (Live At History)
open F4ReciprocalBitStream (Glyph valueLE frame)
open C7RecoveredLengthRecords (payload payload_value)
open ConstantParserPrefixCost (binary sixPayloads FixedFields parserTicks)
open LoaderPrefixBudget (positionBudget)
set_option maxRecDepth 8500
set_option maxHeartbeats 1300000
set_option quotPrecheck false

def donePort : Fin W := (C7R6StackTable.regIndex Q 4 K)
    (C7R6StackTable.data (.inl (index .done)))

theorem done_read (s : State) :
    bank s donePort = if s.1 = .done then 1 else 0 := by
  simp [bank,donePort,C7R6StackTable.pack,FiniteCircuit.encode,C7R6StackTable.frame,
    C7R6StackTable.data,C7R6StackTable.values,Machine.oneHot,encode,eq_comm]

/-- Stop on the first completed write. Neither the outer PC nor the
timing witness is supplied by the caller. -/
theorem first_write (n σ : ℕ) :
    let init := initial (payload (n+2)) (binary σ)
    ∃ k y, k+1 ≤ 6000 * (σ + G5SharpLoadTime.logN n + 2)^2 ∧
      valueLE (true::y).reverse = positionBudget (n+2) σ ∧
      run init (k+1) = ready (true::y) ∧ ∀ j, j < k → (run init (j+1)).1 ≠ .done := by
  classical
  intro init
  obtain ⟨k,y,ht,hv,hk⟩ := word_steps n σ
  have someTime : ∃ j, run init (j+1) = ready (true::y) := ⟨k,hk⟩
  let a := Nat.find someTime
  have le : a ≤ k := Nat.find_min' someTime hk
  refine ⟨a,y,(Nat.succ_le_succ le).trans ht,hv,Nat.find_spec someTime,?_⟩
  intro j hj he
  have frozen : step (run init (j+1)) = run init (j+1) := by
    generalize run init (j+1) = z at he ⊢
    rcases z with ⟨pc,z⟩
    change pc = .done at he
    subst pc
    rfl
  apply Nat.find_min someTime hj
  have e := Nat.find_spec someTime
  change run init (a+1) = _ at e
  rw [show a+1=j+1+(a-j) by omega,run_add] at e
  exact (Function.iterate_fixed frozen (a-j)).symm.trans e

private theorem start_zero : Stack.encode (frame []) = 17/50 := by
  norm_num [Stack.encode,Stack.base,Stack.digit,frame,show (3 : Fin 4).val=3 by rfl]

@[local simp] private theorem relu_null : relu 0 = 0 := relu_of_nonpos le_rfl

private theorem nonneg_stack (xs : List Glyph) : 0 ≤ Stack.encode xs := by
  induction xs with
  | nil => exact le_rfl
  | cons i is ih => rw [Stack.encode,Stack.base,Stack.digit]; positivity

section Commit
variable (d : ℕ) (room : Room d)
local notation "f" => place d room
local notation "reg" => (place d room).reg
local notation "tap" => (place d room).reg donePort
local notation "src" => (place d room).reg (port .total)
local notation "unit" => (place d room).hdr 0

/-- First setup operation. D+24 receives a physical copy of V, D+26
the signed zero record for r. Move loader PC7 to PC6. These rows precede
the tape rows, so they see the previous feedback's done bit. -/
def commitGroup : Groups.Group (base d) (base d) where
  A i := basis i
  C i := if i.val=58 then basis src + (basis tap + basis ((f).hdr 32) - basis unit) - basis unit
    else basis tap + basis ((f).hdr 32) - basis unit
  D i := if i.val=31 ∨ i.val=58 then basis i else
    if i.val=32 then (-1 : ℚ) • basis i else
    if i.val=60 then (17/50 : ℚ) • basis i else 0

def setupRows := Round2Clock.pad H (commitGroup d room) :: suffix f

def put (x : Vec (base d)) (i : Fin (base d)) : ℝ :=
  if i.val=31 then 1 else if i.val=32 then 0 else
  if i.val=58 then x src else if i.val=60 then Stack.encode (frame []) else x i

theorem commit_off (x : Vec (base d)) (h : x tap + x ((f).hdr 32) ≤ 1) (u : x unit=1) (b : x src ≤ 1) :
    Groups.run (setupRows d room) x = Groups.run (suffix f) x := by
  have e : Groups.eval (commitGroup d room) x = x := by
    funext i
    have lim : x src + (x tap + x ((f).hdr 32) - 1) - 1 ≤ 0 := by linarith
    change dot (basis i) x + dot ((commitGroup d room).D i)
      (fun j => relu (dot ((commitGroup d room).C j) x)) = _
    simp only [commitGroup]
    by_cases atV : i.val=58 <;> split_ifs <;> simp [atV,u,relu_of_nonpos lim,relu_of_nonpos (sub_nonpos.mpr h)]
  rw [setupRows,Groups.run,Round2Clock.pad_eval,e]

variable (v : Vec 13)
local notation "orig" => packet d v

private theorem low_slot {x : Vec (base d)} {s : State} (hx : Holds d room v s x)
    (i : Fin 57) (hi : i.val ≠ 32) (hi' : i.val ≠ 33) :
    x ((f).hdr i) = orig ((f).hdr i) := by
  have hv : ((f).hdr i).val = i.val := rfl
  rw [hx.2 _ (no_overlap f _ (by omega)),posted,if_neg (by omega),if_neg (by omega)]

theorem commit_on {x : Vec (base d)} {y : List Bool} (hx : Holds d room v (ready y) x)
    (hu : v 10=1) (hs : 0 ≤ x src) :
    Groups.eval (commitGroup d room) x = put d room x := by
  have h : x tap=1 := (congrFun hx.1 donePort).trans ((done_read _).trans (if_pos rfl))
  have u : x unit=1 := (low_slot d room v hx 0 (by decide) (by decide)).trans hu
  have pc : x ((f).hdr 32)=1 := (holds_pc d room v hx 7).trans (if_pos rfl)
  funext i
  change dot (basis i) x + dot ((commitGroup d room).D i)
      (fun j => relu (dot ((commitGroup d room).C j) x)) = _
  simp only [commitGroup,put]
  by_cases a : i.val=31
  · have ei : i = control d 6 := Fin.ext a
    have lo : x i=0 := ei.symm ▸ (holds_pc d room v hx 6).trans (if_neg (by decide))
    norm_num [a,h,u,pc,lo,relu]
  by_cases b : i.val=32
  · have ei : i = control d 7 := Fin.ext b
    have hi : x i=1 := ei.symm ▸ (holds_pc d room v hx 7).trans (if_pos rfl)
    norm_num [b,h,u,pc,hi,relu]
  have hi (hh : i.val=58 ∨ i.val=60) : x i=0 := by
    rw [hx.2 _ (no_overlap f _ (by omega)),posted,if_neg b,if_neg (by omega)]
    exact above_clear d v i (by omega)
  by_cases c : i.val=58
  · norm_num [c,h,u,pc,hi (Or.inl c),relu_of_nonneg hs]
  by_cases e : i.val=60
  · norm_num [e,h,u,pc,hi (Or.inr e),start_zero,relu]
  simp [a,b,c,e]

private theorem put_low (x : Vec (base d)) (i : Fin (base d))
    (a : i.val ≠ 31) (b : i.val ≠ 32) (c : i.val ≤ 56) :
    put d room x i = x i := by
  simp [put,a,b,show i.val ≠ 58 by omega,show i.val ≠ 60 by omega]

theorem put_pc {x : Vec (base d)} {s : State} (hx : Holds d room v s x) (i : Fin 9) :
    put d room x (control d i) = if i=6 then 1 else 0 := by
  unfold put
  rw [holds_pc d room v hx]
  fin_cases i <;> rfl

theorem put_live {x : Vec (base d)} {s : State} (hx : Holds d room v s x)
    (good : Ordinary d orig) : Live d (put d room x) := by
  have l := holds_live d room v hx good
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
  · intro i hi
    rw [put_low d room x _ (by omega) (by omega) (by omega)]
    exact l.ready.1 i hi
  · change put d room x ((f).hdr 6) = put d room x unit
    exact l.ready.2
  · change put d room x ((f).hdr 9) = 0
    exact l.idle
  · simp [C7R9Tap.enabled,put_pc d room v hx]
  · intro i
    unfold put
    rw [start_zero]
    have small : |(17:ℝ) / 50| ≤ 1 := by rw [abs_of_pos (by norm_num : (0:ℝ)<17/50)]; norm_num
    split_ifs <;> first | exact small | exact l.box _ | norm_num
  · intro j
    let i := Fin.natAdd (readerWidth d) j
    have hi : 60 < i.val := by
      have e : i.val=readerWidth d+j.val := rfl
      have := reader_room d
      omega
    change put d room x i=0
    rw [put,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    exact l.clear j

theorem put_digital {x : Vec (base d)} {y : List Bool} (hx : Holds d room v (ready y) x)
    (good : Ordinary d orig) (i : Fin 35) :
    let j := NoPELayout.digital (C7R9ReadyLayout.layout d) i
    put d room x j = (if i=24 then Stack.encode (frame y)
      else if i=26 then Stack.encode (frame []) else orig j) ∧ ValidStack (put d room x j) := by
  intro j
  have hi : j.val = 34 + i.val := rfl
  have old : x j = orig j := holds_digital d room v hx i
  have hV : x src = Stack.encode (frame y) :=
    (congrFun hx.1 (port .total)).trans (bank_read _ _)
  rw [put,if_neg (by omega),if_neg (by omega),old,hV]
  by_cases a : i=24
  · rw [if_pos (by omega),if_pos a]
    exact ⟨rfl,_,rfl⟩
  rw [if_neg (by omega),if_neg a]
  by_cases b : i=26
  · rw [if_pos (by omega),if_pos b]
    exact ⟨rfl,_,rfl⟩
  rw [if_neg (by omega),if_neg b]
  exact ⟨rfl,good.digitalStack i⟩

theorem put_step {x : Vec (base d)} {y : List Bool} (hx : Holds d room v (ready y) x)
    (hu : v 10=1) (pos : sense (v 0)=0) (good : Ordinary d orig) :
    Groups.run (setupRows d room) x = put d room x := by
  have hs : x src = Stack.encode (frame y) :=
    (congrFun hx.1 (port .total)).trans (bank_read _ _)
  rw [setupRows,Groups.run,Round2Clock.pad_eval,
    commit_on d room v hx hu (hs.symm ▸ nonneg_stack _)]
  let z := put d room x
  have lo (i : Fin 57) (a : i.val ≠ 31) (b : i.val ≠ 32) (c : i.val ≠ 33) :
      z ((f).hdr i)=orig ((f).hdr i) :=
    (put_low d room x _ a b (show i.val ≤ 56 by omega)).trans (low_slot d room v hx i b c)
  have u : z unit = 1 := (lo 0 (by decide) (by decide) (by decide)).trans hu
  have clear : z ((f).hdr 35)=0 := (lo 35 (by decide) (by decide) (by decide)).trans rfl
  have off : sense (z ((f).hdr 7))=0 := by rw [lo 7 (by decide) (by decide) (by decide)]; exact pos
  have pulse : z ((f).hdr 33)=0 := put_pc d room v hx 8
  have bankEq : z ∘ reg = bank (ready y) := by
    rw [←hx.1]
    funext i
    have h := (f).high i
    change put d room x (reg i) = x (reg i)
    rw [put,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  have stay : kick f z ∘ reg = bank (ready y) := by
    rw [←bankEq]
    funext i
    have h := (inlet_box f orig (show orig unit=1 from hu) good.bounded i).2
    simp only [Function.comp_apply,kick_in f z u,pulse,off,sub_zero,add_zero,
      lo 50 (by decide) (by decide) (by decide),lo 48 (by decide) (by decide) (by decide),
      relu_of_nonpos (sub_nonpos.mpr h)]
  obtain ⟨inside,other⟩ := suffix_run f z
  rw [stay,group_step,show step (ready y)=ready y by rfl,←bankEq] at inside
  funext i
  by_cases h : ∃ j, reg j=i
  · obtain ⟨j,rfl⟩ := h
    exact congrFun inside j
  change Groups.run (suffix f) z i=z i
  rw [other i h,kick_out f z u clear off.ge i h,outside]
  rw [pulse,off]
  by_cases hp : i.val=33
  · have hi : i=(f).hdr 33 := Fin.ext hp
    rw [hi]
    exact pulse.symm
  by_cases hi : 34 ≤ i.val ∧ i.val ≤ 56
  · have keep : z i = orig i := by
      rw [show z i = x i from put_low d room x i (by omega) (by omega) hi.2,hx.2 _ h,
        posted,if_neg (by omega),if_neg hp]
    simp [hi,hp,keep,relu_of_nonneg (good.bounded i).1]
  simp [hp,hi]

theorem setup_first (unitV : v 10 = 1) :
    Groups.run (setupRows d room) orig = Groups.run (suffix f) orig := by
  have zero (i : Fin W) : orig (reg i)=0 := above_clear d v _ (by change 56 < 206+i.val;omega)
  have off : orig ((f).hdr 32)=0 := rfl
  exact commit_off d room _ (by rw [zero,off];norm_num) unitV (by rw [zero];exact zero_le_one)

/-- Through the first completion the composite program has the same
logical tape states. This equality is only for the lane programs.
The physical run below uses the composite rows from the outset. -/
theorem setup_prefix (hu : v 10=1) (pos : sense (v 0)=0) (good : Ordinary d orig)
    (w e : List Bool) (hN : v 8 = Stack.encode (frame w)) (hS : v 7 = Stack.encode (frame e))
    (k : ℕ) (first : ∀ i, i < k → (run (initial w e) (i+1)).1 ≠ .done)
    (i : ℕ) (hi : i ≤ k+1) :
    Coupled.logical (setupRows d room) orig i = Coupled.logical (suffix f) orig i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Coupled.logical,ih (by omega),Coupled.logical]
    cases i with
    | zero => exact setup_first d room v hu
    | succ a =>
      have h := holds_path d room v hu pos good w e hN hS a
      apply commit_off d room
      · have a0 := (congrFun h.1 donePort).trans ((done_read _).trans (if_neg (first _ (by omega))))
        simp only [Function.comp_apply] at a0
        rw [a0,zero_add]
        exact le_trans (le_abs_self _) ((holds_live d room v h good).box _)
      · exact (low_slot d room v h 0 (by decide) (by decide)).trans hu
      · have box := (holds_live d room v h good).box src
        exact le_trans (le_abs_self _) box

end Commit

end
end Coconut.PostC7BudgetSetup.BudgetTape

namespace Coconut.PostC7BudgetSetup.BudgetTape
noncomputable section
open C7FixedTrialToRecords FiniteCircuit C7SameNetworkBoot C7R9ReadyLayout
open C7R9Tap (base)
open C7R9Network (Live)
open F4ReciprocalBitStream (frame)
set_option maxRecDepth 9000
set_option maxHeartbeats 1200000
set_option quotPrecheck false

/-- The inner PCs 1,6,7 are private. At feedback boundaries keep
π0..π7 (including PREP and READY) free, with only π8 active. -/
def SafeRoom (d : ℕ) := 206+W+3 ≤ readerWidth d
theorem SafeRoom.room {d : ℕ} (a : SafeRoom d) : Room d :=
  le_trans (Nat.le_add_right _ 3) a

theorem safe_of_padding (m q : ℕ) (hm : 206+W+3 ≤ m) : SafeRoom (C7R4CommonRead.w m q+4) := by
  let a := C7R4CommonRead.w m q+4
  have cap : m ≤ a := by
    unfold a C7R4CommonRead.w C7R4CommonRead.d C7R4ArchiveWriter.Width Coupled.LW
      Entry.Width RawShort.K
    omega
  have fit : a ≤ readerWidth a := by
    unfold readerWidth
    have e : (a+76)*(a+76)=a*a+152*a+5776 := by ring
    omega
  exact hm.trans (cap.trans fit)

section Shield
variable (d : ℕ) (a : SafeRoom d)
local notation "atPC" => control d
local notation "work" => (place d a.room).reg

def tag (j : Fin 3) : Fin (base d) :=
  ⟨206+W+j.val,by unfold SafeRoom at a; unfold base; omega⟩

local notation "cell" => tag d a

def encPC : Groups.Group (base d) (base d+H) where
  A i := if i=cell 0 then basis (atPC 1) else if i=cell 1 then basis (atPC 6)
    else if i=cell 2 then basis (atPC 7)
    else if i.val=33 then basis (atPC 8) + basis (atPC 1) + basis (atPC 6) + basis (atPC 7)
    else if i.val=26 ∨ i.val=31 ∨ i.val=32 then 0 else basis i
  C _ := 0
  D _ := 0

def decPC : Groups.Group (base d) (base d+H) where
  A i := if i.val=26 then basis (cell 0) else if i.val=31 then basis (cell 1)
    else if i.val=32 then basis (cell 2)
    else if i.val=33 then basis i - basis (cell 0) - basis (cell 1) - basis (cell 2)
    else if i=cell 0 ∨ i=cell 1 ∨ i=cell 2 then 0 else basis i
  C _ := 0
  D _ := 0

def outer (x : Vec (base d)) := Groups.eval (encPC d a) x

theorem outer_eval (x : Vec (base d)) (i : Fin (base d)) :
    outer d a x i =
      if i=cell 0 then x (atPC 1) else if i=cell 1 then x (atPC 6)
      else if i=cell 2 then x (atPC 7)
      else if i.val=33 then x (atPC 8) + x (atPC 1) + x (atPC 6) + x (atPC 7)
      else if i.val=26 ∨ i.val=31 ∨ i.val=32 then 0 else x i := by
  change dot ((encPC d a).A i) x + dot ((encPC d a).D i) _ = _
  simp only [encPC]
  split_ifs <;> simp

theorem outer_tag (x : Vec (base d)) :
    outer d a x (cell 0) = x (atPC 1) ∧ outer d a x (cell 1) = x (atPC 6) ∧
    outer d a x (cell 2) = x (atPC 7) := by
  have inj : Function.Injective (cell) := by
    intro i j h
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
  simp [outer_eval,inj.eq_iff]

private theorem far (i : Fin (base d)) (hi : i.val < 205) (j : Fin 3) : i ≠ cell j := by
  intro h
  have hj : i.val=206+W+j.val := congrArg Fin.val h
  omega

theorem outer_low (x : Vec (base d)) (i : Fin (base d)) (hi : i.val < 205) :
    outer d a x i =
      if i.val=33 then x (atPC 8) + x (atPC 1) + x (atPC 6) + x (atPC 7)
      else if i.val=26 ∨ i.val=31 ∨ i.val=32 then 0 else x i := by
  simp only [outer_eval,if_neg (far d a i hi 0),if_neg (far d a i hi 1),if_neg (far d a i hi 2)]

def Free (x : Vec (base d)) := ∀ i, x (cell i) = 0

theorem roundtrip (x : Vec (base d)) (free : Free d a x) :
    Groups.eval (decPC d a) (outer d a x) = x := by
  funext i
  change dot ((decPC d a).A i) (outer d a x) + dot ((decPC d a).D i) _ = _
  obtain ⟨old,init,budget⟩ := outer_tag d a x
  simp only [decPC]
  by_cases h : i.val=26
  · have e : i=atPC 1 := Fin.ext h
    rw [if_pos h,dot_basis,old,dot_zero,add_zero,e]
  by_cases j : i.val=31
  · have e : i=atPC 6 := Fin.ext j
    rw [if_neg h,if_pos j,dot_basis,init,dot_zero,add_zero,e]
  by_cases k : i.val=32
  · have e : i=atPC 7 := Fin.ext k
    rw [if_neg h,if_neg j,if_pos k,dot_basis,budget,dot_zero,add_zero,e]
  by_cases m : i.val=33
  · have e : i=atPC 8 := Fin.ext m
    simp only [if_neg h,if_neg j,if_neg k,if_pos m,dot_sub,dot_basis,old,init,budget,
      outer_low d a x i (by omega),dot_zero,add_zero]
    rw [e]; ring
  simp only [if_neg h,if_neg j,if_neg k,if_neg m]
  by_cases u : i=cell 0 ∨ i=cell 1 ∨ i=cell 2
  · rw [if_pos u]
    rcases u with rfl|rfl|rfl <;> simp [free _]
  simp [outer_eval,h,j,k,m,show i≠cell 0 by tauto,show i≠cell 1 by tauto,
    show i≠cell 2 by tauto]

def LocalPC (d : ℕ) (x : Vec (base d)) :=
  ∃ j : Fin 9, (j=1 ∨ j=6 ∨ j=7 ∨ j=8) ∧ ∀ i, x (control d i) = if i=j then 1 else 0

theorem outer_pc (x : Vec (base d)) (pc : LocalPC d x) (i : Fin 9) :
    outer d a x (atPC i) = if i=8 then 1 else 0 := by
  obtain ⟨j,hj,h⟩ := pc
  rw [outer_low d a x _ (by change 25+i.val < 205;omega)]
  simp only [h]
  change (if 25+i.val=33 then _ else if 25+i.val=26 ∨ 25+i.val=31 ∨ 25+i.val=32 then _ else _) = _
  rcases hj with rfl|rfl|rfl|rfl <;> fin_cases i <;> norm_num [Fin.ext_iff,
    show (8:Fin 9).val=8 by rfl,show (7:Fin 9).val=7 by rfl,show (6:Fin 9).val=6 by rfl]

theorem outer_live (x : Vec (base d)) (pc : LocalPC d x) (ok : Live d x) :
    Live d (outer d a x) := by
  have low (i : Fin (base d)) (hi : i.val < 25) : outer d a x i=x i := by
    rw [outer_low d a x i (by omega),if_neg (by omega),if_neg (by omega)]
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
  · intro i hi
    rw [low i (by omega)]
    exact ok.ready.1 _ hi
  · rw [low _ (by change (6:ℕ)<25;decide),low _ (by change (0:ℕ)<25;decide)]
    exact ok.ready.2
  · rw [low _ (by change (9:ℕ)<25;decide)]
    exact ok.idle
  · simp [C7R9Tap.enabled,outer_pc d a x pc]
  · intro i
    by_cases hi : i.val=33
    · have h : i=atPC 8 := Fin.ext hi
      rw [h,outer_pc d a x pc]
      norm_num
    rw [outer_eval]
    split_ifs <;> first | exact ok.box _ | norm_num
  · intro j
    let i := Fin.natAdd (readerWidth d) j
    have h : i.val=readerWidth d+j.val := rfl
    have u : 33 < i.val := by have := reader_room d;omega
    have ne (k : Fin 3) : i≠cell k := by
      intro e
      have f : i.val=206+W+k.val := congrArg Fin.val e
      unfold SafeRoom at a
      omega
    change outer d a x i=0
    rw [outer_eval,if_neg (ne 0),if_neg (ne 1),if_neg (ne 2),if_neg (by omega),if_neg (by omega)]
    exact ok.clear j

theorem outer_digital (x : Vec (base d)) (i : Fin 35) :
    let j := NoPELayout.digital (C7R9ReadyLayout.layout d) i
    outer d a x j = x j := by
  intro j
  have h : j.val = 34+i.val := rfl
  rw [outer_low d a x j (by omega),if_neg (by omega),if_neg (by omega)]

theorem outer_packet (v : Vec 13) (one : v 10=1) :
    outer d a (packet d v) = packet d v := by
  have empty (j : Fin 3) : packet d v (cell j) = 0 := above_clear d v _
    (by change 56 < 206 + W + j.val;omega)
  funext i
  rw [outer_eval]
  by_cases e : i=cell 0 ∨ i=cell 1 ∨ i=cell 2
  · rcases e with rfl|rfl|rfl <;> simp [empty,pc_value]
  rw [if_neg (show i≠cell 0 by tauto),if_neg (show i≠cell 1 by tauto),
    if_neg (show i≠cell 2 by tauto)]
  by_cases h : i.val=33
  · have hi : i=atPC 8 := Fin.ext h
    rw [if_pos h,hi]
    simp [pc_value,one]
  rw [if_neg h]
  split_ifs with u
  · rcases u with u|u|u
    · rw [show i=atPC 1 from Fin.ext u];rfl
    · rw [show i=atPC 6 from Fin.ext u];rfl
    · rw [show i=atPC 7 from Fin.ext u];rfl
  · rfl

theorem free_holds (v : Vec 13) {s : State} {x : Vec (base d)} (hx : Holds d a.room v s x) :
    Free d a x := by
  intro j
  have lo : (cell j).val=206+W+j.val := rfl
  have outside : ¬ ∃ k, work k=cell j := by
    rintro ⟨k,e⟩
    have eq : 206+k.val=(cell j).val := congrArg Fin.val e
    omega
  rw [hx.2 _ outside,posted,if_neg (by omega),if_neg (by omega)]
  exact above_clear d v _ (by omega)

theorem free_packet (v : Vec 13) : Free d a (packet d v) :=
  fun j => above_clear d v _ (by change 56 < 206 + W + j.val;omega)

/-- The two linear row groups belong to the same pass as the
inner instruction. Neither group consumes a feedback position. -/
def callerRows := decPC d a :: (setupRows d a.room ++ [encPC d a])

theorem caller_first (v : Vec 13) (one : v 10=1) :
    Groups.run (callerRows d a) (packet d v) =
      outer d a (Groups.run (setupRows d a.room) (packet d v)) := by
  have h := roundtrip d a (packet d v) (free_packet d a v)
  rw [outer_packet d a v one] at h
  rw [callerRows,Groups.run,h,Groups.run_append]
  rfl

theorem caller_run (v : Vec 13) (one : v 10=1) (k : ℕ)
    (free : ∀ j, j < k → Free d a (Coupled.logical (setupRows d a.room) (packet d v) j)) :
    Coupled.logical (callerRows d a) (packet d v) k =
      outer d a (Coupled.logical (setupRows d a.room) (packet d v) k) := by
  induction k with
  | zero => exact (outer_packet d a v one).symm
  | succ k ih =>
    rw [Coupled.logical,ih (fun j hj => free j (by omega)),Coupled.logical,
      callerRows,Groups.run,roundtrip d a _ (free k (by omega)),Groups.run_append]
    rfl

end Shield
end
end Coconut.PostC7BudgetSetup.BudgetTape

namespace Coconut.PostC7BudgetSetup.BudgetTape
noncomputable section
open C7FixedTrialToRecords FiniteCircuit C7SameNetworkBoot C7R9ReadyLayout
open C7R9Tap (base)
open C7R9Network (Live At History)
open F4ReciprocalBitStream (Glyph valueLE frame)
open C7RecoveredLengthRecords (payload payload_value)
open ConstantParserPrefixCost (binary sixPayloads FixedFields parserTicks)
open LoaderPrefixBudget (positionBudget)
set_option maxRecDepth 8500
set_option maxHeartbeats 1400000
set_option quotPrecheck false

theorem holds_carrier (d : ℕ) (room : Room d) (v : Vec 13)
    {s : State} {x : Vec (base d)} (hx : Holds d room v s x) (hu : v 10=1) :
    x ((place d room).hdr 0) = 1 := by
  have e : ((place d room).hdr 0).val = 0 := rfl
  rw [hx.2 _ (no_overlap _ _ (by omega)),posted,if_neg (by omega),if_neg (by omega)]
  exact hu

section Current
variable {q h n : ℕ} (D : C7R6SearchBank.Ports q) (work : List (Groups.Group q h)) (m : ℕ)
local notation "d" => (C7R4CommonRead.w m q+4)
variable (safe : SafeRoom (C7R4CommonRead.w m q+4)) (eps gain : ℚ) (hp : 0 < eps)
  (fields : FixedFields) (σ : ℕ) (seed : Phys (C7R9Network.width (C7R4CommonRead.w m q+4))) (raw : Fin n → Bool)
local notation "fs" => sixPayloads fields σ
local notation "room" => SafeRoom.room safe
local notation "rows" => callerRows d safe
local notation "inner" => setupRows d room
local notation "net" => C7R9Handoff.program D work m rows
local notation "here" => At net eps gain hp fs seed raw
local notation "actual" => C7R9Handoff.Result D work m rows eps gain hp fs seed raw rfl
local notation "hist" => History net eps gain hp fs seed raw
variable {C t : ℕ} {b c : Bool} {v z : List Bool}
local notation "vals" => C7R9Tap.data n fs rfl b v (c::z)

theorem setup_empty (del : actual C t b c v z) (hn : n=0) :
    here (t+3) (outer d safe (cleared d vals)) 0 ∧ hist ∧
    t+3 ≤ parserTicks fs + (C+2)*(C7R5Sizes.L (n+2))^5 := by
  have empty : sense ((vals) 0)=1 := (sense_eq n).trans (if_pos hn)
  have eq := (setup_first d room vals rfl).trans
    (start_empty d room vals rfl empty (C7R9Tap.entry d n fs rfl b v (c::z)).bounded)
  have a := del.first
  rw [caller_first d safe vals rfl,eq] at a
  exact ⟨a,del.history,del.cost⟩

/-- The first setup tick, before dynamic precision records are generated.
The two private control cells and D+24, D+26 change. The physical
control stays on π8, with no activation of PREP or READY. -/
def Started (t k : ℕ) (b c : Bool) (v z y : List Bool) : Prop :=
  let V₀ := C7R9Tap.data n fs rfl b v (c::z)
  let u := Coupled.logical inner (packet d V₀)
  let w := Coupled.logical rows (packet d V₀)
  here (t+2+(k+1)) (w (k+1)) 0 ∧ here (t+2+(k+2)) (w (k+2)) 0 ∧ hist ∧
    Holds d room V₀ (ready (true::y)) (u (k+1)) ∧
    u (k+2) = put d room (u (k+1)) ∧
    (∀ j, j ≤ k+2 → w j = outer d safe (u j) ∧ Live d (w j) ∧
      w j ((place d room).hdr 0) = 1 ∧ ∀ i, w j (control d i) = if i=8 then 1 else 0) ∧
    (∀ j, j ≤ k → ∀ i : Fin 9, u (j+1) (control d i) = if i=7 then 1 else 0) ∧
    (∀ j, j ≤ k → ∀ i : Fin 35, let a := NoPELayout.digital (C7R9ReadyLayout.layout d) i
      w (j+1) a = packet d V₀ a ∧ ValidStack (w (j+1) a)) ∧
    (∀ i : Fin 9, u (k+2) (control d i) = if i=6 then 1 else 0) ∧
    (∀ i : Fin 35, let a := NoPELayout.digital (C7R9ReadyLayout.layout d) i
      w (k+2) a = (if i=24 then Stack.encode (frame (true::y))
        else if i=26 then Stack.encode (frame []) else packet d V₀ a) ∧ ValidStack (w (k+2) a))

theorem setup_start_time (hGain : 0 < gain) (del : actual C t b c v z) (hn : 0 < n) :
    ∃ k y, k+1 ≤ 6000 * (σ+G5SharpLoadTime.logN n+2)^2 ∧
      valueLE (true::y).reverse = positionBudget (n+2) σ ∧
      Started D work m safe eps gain hp fields σ seed raw t k b c v z y := by
  obtain ⟨k,y,bound,value,path,first⟩ := first_write n σ
  have orig := C7R9Tap.entry d n fs rfl b v (c::z)
  have pos : sense ((vals) 0)=0 := (sense_eq n).trans (if_neg hn.ne')
  have hw : (vals) 8 = Stack.encode (frame (payload (n+2))) :=
    congrArg (fun w => Stack.encode (frame w)) del.total
  have hs : (vals) 7 = Stack.encode (frame (binary σ)) := by
    change EncodedConstantParser.symbolStack (ConstantParserPrefixCost.signedRecord (binary σ)) = _
    exact signed_eq _
  let u := Coupled.logical inner (packet d vals)
  have walk (j : ℕ) (hj : j ≤ k) :
      Holds d room vals (run (initial (payload (n+2)) (binary σ)) (j+1)) (u (j+1)) := by
    unfold u
    rw [setup_prefix d room vals rfl pos orig _ _ hw hs k first (j+1) (by omega)]
    exact holds_path d room vals rfl pos orig _ _ hw hs j
  have live (j : ℕ) (hj : j ≤ k+1) : Live d (u j) := by
    cases j with
    | zero => exact C7R9Handoff.live_entry d vals rfl orig
    | succ i => exact holds_live d room vals (walk i (by omega)) orig
  have last := walk k le_rfl
  rw [path] at last
  have done : u (k+2) = put d room (u (k+1)) := put_step d room vals last rfl pos orig
  let w := Coupled.logical rows (packet d vals)
  have enc (j : ℕ) (hj : j ≤ k+2) : w j = outer d safe (u j) := by
    apply caller_run d safe vals rfl
    intro i hi
    cases i with
    | zero => exact free_packet d safe vals
    | succ i => exact free_holds d safe vals (walk i (by omega))
  have both (j : ℕ) (hj : j ≤ k+2) :
      Live d (u j) ∧ LocalPC d (u j) ∧ u j ((place d room).hdr 0)=1 := by
    by_cases h : j ≤ k+1
    · refine ⟨live j h,?_⟩
      cases j with
      | zero => exact ⟨⟨8,Or.inr (Or.inr (Or.inr rfl)),orig.control⟩,rfl⟩
      | succ i =>
        have Hx := walk i (by omega)
        refine ⟨⟨7,Or.inr (Or.inr (Or.inl rfl)),holds_pc d room vals Hx⟩,?_⟩
        exact (holds_carrier d room vals Hx rfl)
    rw [show j=k+2 by omega,done]
    exact ⟨put_live d room vals last orig,⟨6,Or.inr (Or.inl rfl),put_pc d room vals last⟩,
      holds_carrier d room vals (x := u (k+1)) last rfl⟩
  have ok (j : ℕ) (hj : j ≤ k+2) : Live d (w j) := by
    rw [enc j hj]
    exact outer_live d safe _ (both j hj).2.1 (both j hj).1
  have reach := C7R9Handoff.continue_rows D work m rows eps gain hp fs seed raw hGain rfl
    C t b c v z del
  refine ⟨k,y,bound,value,reach (k+1) (fun j hj => ok j (by omega)),
    reach (k+2) (fun j hj => ok j hj.le),del.history,last,done,?_,
    fun j hj => holds_pc d room vals (walk j hj),?_,?_,?_⟩
  · intro j hj
    refine ⟨enc j hj,ok j hj,?_⟩
    change w j ((place d room).hdr 0) = 1 ∧ _
    have pc := outer_pc d safe _ (both j hj).2.1
    unfold w at enc ⊢
    rw [enc j hj]
    refine ⟨?_,pc⟩
    rw [outer_low d safe _ _ (by change (0:ℕ)<205;decide)]
    exact (both j hj).2.2
  · intro j hj i
    let l := NoPELayout.digital (C7R9ReadyLayout.layout d) i
    have e : w (j+1) l = (packet d vals) l := (congrFun (enc (j+1) (by omega)) l).trans
      ((outer_digital d safe _ i).trans (holds_digital d room vals (walk j hj) i))
    exact ⟨e,(congrArg ValidStack e).mpr (orig.digitalStack i)⟩
  · exact fun i => (congrFun done (control d i)).trans (put_pc d room vals last i)
  · intro i
    let l := NoPELayout.digital (C7R9ReadyLayout.layout d) i
    have e : w (k+2) l = put d room (u (k+1)) l := (congrFun (enc (k+2) le_rfl) l).trans
      ((outer_digital d safe _ i).trans (congrFun done l))
    exact ⟨e.trans (put_digital d room vals last orig i).1,
      (congrArg ValidStack e).mpr (put_digital d room vals last orig i).2⟩
end Current
end
end Coconut.PostC7BudgetSetup.BudgetTape

namespace Coconut.PostC7BudgetSetup.BudgetTape
noncomputable section
open C7FixedTrialToRecords C7SameNetworkBoot C7R9ReadyLayout
open C7R9Tap (base)
open C7R9Network (At History)
open F4ReciprocalBitStream (valueLE)
open ConstantParserPrefixCost (sixPayloads parserTicks)
open C7R7BinaryPublish (rawWidth nativeBody radius)
open C7R6Recirculate (ports)
open C7R7Loader (publicationCoefficient)
open LoaderPrefixBudget (positionBudget)
set_option maxRecDepth 8500
set_option maxHeartbeats 1700000
set_option quotPrecheck false

section Whole
variable {q k : ℕ} (prog : C7R6StackTable.Program q 2 k) (st : Fin q) (pin pout : Fin k)
local notation "B" => nativeBody prog st pin pout
local notation "work" => C7R8Retire.rows B radius

/-- One choice of rows for every n. All the projections, including
the clock witness, are obtained from the same raw run. -/
def FromSetup : Prop :=
  ∀ (m : ℕ) (room : SafeRoom (rawWidth q k m+4)) (P : G5SharpLoadTime.Program)
      (eps gain : ℚ) (hp : 0 < eps) (_ : 0 < gain)
      (seed : Phys (C7R9Network.width (rawWidth q k m+4))) (n : ℕ) (raw : Fin n → Bool),
    let rs := callerRows (rawWidth q k m+4) room
    let net := C7R9Handoff.program (ports B) work m rs
    ∃ t b c v z,
      C7R9Handoff.Result (ports B) work m rs eps gain hp P.payloads seed raw rfl
        publicationCoefficient t b c v z ∧
      (n ≤ 1 → t=parserTicks P.payloads) ∧ Charge P n t ∧
      (n = 0 → At net eps gain hp P.payloads seed raw (t+3)
        (outer _ room (cleared _ (C7R9Tap.data n P.payloads rfl b v (c::z)))) 0) ∧
      (0 < n → ∃ j y, j+1 ≤ 6000*(P.sigma+G5SharpLoadTime.logN n+2)^2 ∧
        valueLE (true::y).reverse = positionBudget (n+2) P.sigma ∧
        Started (ports B) work m room eps gain hp P.fields P.sigma seed raw t j b c v z y)

private theorem setup_dispatch
    (r8 : C7R8Wide.Dispatch prog st pin pout publicationCoefficient)
    (r9 : C7R9Loader.Dispatch prog st pin pout publicationCoefficient) :
    FromSetup prog st pin pout := by
  intro m room P eps gain hp hK seed n raw rs net
  let T := parserTicks P.payloads
  have call := r9 m _ rs eps gain hp hK P.payloads rfl seed n raw
  have bound := r8 n m eps gain hp hK P.payloads rfl 0 raw
  have hit : ∃ t b c v z,
      C7R9Handoff.Result (ports B) work m rs eps gain hp P.payloads seed raw rfl
        publicationCoefficient t b c v z ∧
      (n ≤ 1 → t=T) ∧ t+1 ≤ T+publicationCoefficient*(C7R5Sizes.L (n+2))^5 := by
    by_cases hn : n ≤ 1
    · rw [if_pos hn] at call bound
      exact ⟨_,_,_,_,_,call,fun _ => rfl,bound.1.2.1⟩
    rw [if_neg hn] at call bound
    obtain ⟨tr,e,_,_,b,c,v,z,del⟩ := call
    obtain ⟨tr',e',path⟩ := bound
    have endTime := path.2.2.2.2.2.2.1
    obtain ⟨_,_,_,_,_,_,check⟩ := C7R9Loader.long B radius m rs eps gain hp P.payloads seed raw
      hK rfl (by omega) (C7R7BinaryPublish.engine_room q k) tr' e' publicationCoefficient path
    have first : T+e+C7R5WriterTiming.writerDelay n ≤ T+e'+C7R5WriterTiming.writerDelay n := by
      by_contra! early
      have bad : (0:ℝ) = 1 := (del.quiet _ early).symm.trans check.published.ordinary
      exact zero_ne_one bad
    exact ⟨_,_,_,_,_,del,fun h => (hn h).elim,(Nat.succ_le_succ first).trans endTime⟩
  obtain ⟨t,b,c,v,z,del,short,ht⟩ := hit
  refine ⟨_,_,_,_,_,del,short,charge_publication P n t ht,?_,?_⟩
  · intro hn
    exact (setup_empty (ports B) work m room eps gain hp P.fields P.sigma seed raw del hn).1
  · exact setup_start_time (ports B) work m room eps gain hp P.fields P.sigma seed raw hK del
end Whole

theorem setup_from_empty_kv : FromSetup C7R6ThresholdProgram.program C7R7ThresholdNative.entry
    C7R7ThresholdNative.inputPort C7R7ThresholdNative.outputPort :=
  setup_dispatch _ _ _ _ C7R8Wide.from_empty_kv C7R9Loader.from_empty_kv

end
end Coconut.PostC7BudgetSetup.BudgetTape

namespace Coconut.PostC7BudgetSetup.BudgetTape
noncomputable section
open C7FixedTrialToRecords C7SameNetworkBoot C7R9ReadyLayout
open C7R9Tap (base)
open C7DeployedLayout
open F4ReciprocalBitStream (valueLE frame)
open ConstantParserPrefixCost (sixPayloads FixedFields)
open LoaderPrefixBudget (positionBudget)
set_option maxRecDepth 8500
set_option maxHeartbeats 1500000
set_option quotPrecheck false

section Deployment
variable {p q h n : ℕ} {L : NoPELayout.Layout p}
  (D : C7R6SearchBank.Ports q) (work : List (Groups.Group q h)) (m : ℕ)
local notation "d" => (C7R4CommonRead.w m q+4)
variable (room : SafeRoom (C7R4CommonRead.w m q+4)) (fit : Fits (C7R4CommonRead.w m q+4) L)
  (eps gain : ℚ) (hp : 0 < eps) (fields : FixedFields) (σ : ℕ)
  (start : Phys (C7R9Network.width (C7R4CommonRead.w m q+4))) (seed : Phys p) (raw : Fin n → Bool)
local notation "fs" => sixPayloads fields σ
local notation "rows" => callerRows d room
local notation "net" => C7R9Handoff.program D work m rows
local notation "go" => C7DeployedLayout.run L (deployedRows fit net) eps gain hp fs seed raw
local notation "hist" => C7DeployedLayout.History L (deployedRows fit net) eps gain hp fs seed raw
variable {C t : ℕ} {b c : Bool} {v z : List Bool}
local notation "vals" => C7R9Tap.data n fs rfl b v (c::z)
local notation "actual" => C7DeployedLayout.Receipt D work m rows fit eps gain hp fs start seed raw rfl C t b c v z

/-- Read the deployed network at the first setup pass. The two histories
are separate. No equality of physical scales is used. -/
theorem deployed_start (hGain : 0 < gain) (src : actual) (hn : 0 < n) :
    hist ∧ ∃ k y, k+1 ≤ 6000 * (σ+G5SharpLoadTime.logN n+2)^2 ∧
      valueLE (true::y).reverse = positionBudget (n+2) σ ∧
      Started D work m room eps gain hp fields σ start raw t k b c v z y ∧
      let u := Coupled.logical rows (packet d vals)
      let x := (go (t+2+(k+2))).hidden
      (∀ i, i ≤ k+2 →
        SameFrame (move fit) (C7R9Network.stored d (u i) 0)
          (C7R9Network.run net eps gain hp fs start raw (t+2+i)).hidden (go (t+2+i)).hidden) ∧
      0 < x (.inl (Initialization.slot L.base 0)) ∧
      (∀ i : Fin 9, reads L x (controlAt L (i.castLE fit.controls)) (if i=8 then 1 else 0)) ∧
      (∀ j : Fin 35, reads L x (NoPELayout.digital L (j.castLE fit.digital))
        (if j=24 then Stack.encode (frame (true::y)) else
          if j=26 then Stack.encode (frame []) else packet d vals
            (NoPELayout.digital (C7R9ReadyLayout.layout d) j))) ∧
      ∀ i, reads L x (callerAt fit i) (u (k+2) i) := by
  obtain ⟨k,y,bound,value,done⟩ := setup_start_time D work m room eps gain hp fields σ
    start raw hGain src.reference hn
  refine ⟨src.history,k,y,bound,value,done,?_⟩
  intro u x
  obtain ⟨_,_,_,last,set,live,_,_,pc,digital⟩ := done
  have same (i : ℕ) (hi : i ≤ k+2) := src.following i (fun a ha => (live a (ha.le.trans hi)).2.1)
  have one : u (k+2) (Initialization.slot (C7SameNetworkBoot.layout d).base 0)=1 :=
    (live _ le_rfl).2.2.1
  obtain ⟨pos,all⟩ := caller_read fit _ 0 (same (k+2) le_rfl) one
  refine ⟨same,pos,?_,?_,all⟩
  · intro i
    have e : callerAt fit (control d i)=controlAt L (i.castLE fit.controls) :=
      Fin.ext (move_control fit i)
    have obs := all (control d i)
    rw [e,(live _ le_rfl).2.2.2 i] at obs
    exact obs
  · intro j
    have e : callerAt fit (NoPELayout.digital (C7R9ReadyLayout.layout d) j) =
        NoPELayout.digital L (j.castLE fit.digital) := move_digital fit j
    have obs := all (NoPELayout.digital (C7R9ReadyLayout.layout d) j)
    rw [e,(digital j).1] at obs
    exact obs

theorem deployed_empty (src : actual) (hn : n=0) :
    hist ∧
    let x := (go (t+3)).hidden
    0 < x (.inl (Initialization.slot L.base 0)) ∧
    (∀ i : Fin 9, reads L x (controlAt L (i.castLE fit.controls)) (if i=8 then 1 else 0)) ∧
    (∀ j : Fin 35, reads L x (NoPELayout.digital L (j.castLE fit.digital)) 0) ∧
    ∀ i, reads L x (callerAt fit i) (outer d room (cleared d vals) i) := by
  have empty : sense ((vals) 0)=1 := (sense_eq n).trans (if_pos hn)
  have eq := (setup_first d room.room vals rfl).trans
    (start_empty d room.room vals rfl empty (C7R9Tap.entry d n fs rfl b v (c::z)).bounded)
  have same := src.first
  rw [caller_first d room vals rfl,eq] at same
  have one : outer d room (cleared d vals)
      (Initialization.slot (C7SameNetworkBoot.layout d).base 0)=1 := by
    rw [outer_low _ _ _ _ (by change (0:ℕ)<205;decide)]
    rfl
  have localPC : LocalPC d (cleared d vals) := ⟨1,Or.inl rfl,cleared_pc d vals⟩
  obtain ⟨pos,all⟩ := caller_read fit _ 0 same one
  refine ⟨src.history,pos,?_,?_,all⟩
  · intro i
    have e : callerAt fit (control d i)=controlAt L (i.castLE fit.controls) :=
      Fin.ext (move_control fit i)
    have obs := all (control d i)
    rw [e,outer_pc d room _ localPC] at obs
    exact obs
  · intro j
    have e : callerAt fit (NoPELayout.digital (C7R9ReadyLayout.layout d) j) =
        NoPELayout.digital L (j.castLE fit.digital) := move_digital fit j
    have obs := all (NoPELayout.digital (C7R9ReadyLayout.layout d) j)
    rw [e,show outer d room (cleared d vals) (NoPELayout.digital (C7R9ReadyLayout.layout d) j) = _ from outer_digital d room _ j,cleared_data d vals _ (by change 34 ≤ 34+j.val;omega)] at obs
    exact obs
end Deployment
end
end Coconut.PostC7BudgetSetup.BudgetTape

namespace Coconut.PostC7BudgetSetup.BudgetTape
open G5SharpLoadTime
open ReferenceLoaderCost (Timing referenceSchedule)
open ConstantParserPrefixCost (parserTicks)

set_option maxRecDepth 8500
set_option maxHeartbeats 1100000

private theorem take_cost (P : Program) {n : ℕ} (c : Timing n) (t j : ℕ)
    (rate : 6001 ≤ P.rate) (bound : 0<n → j+1 ≤ 6000*(P.sigma+logN n+2)^2) :
    0<n → (clock P c t j).writeBudget ≤ P.rate * (P.sigma + logN n + 2)^2 := by
  intro hn
  exact Nat.le_trans (budget_clock P c t j hn (bound hn)).2 (Nat.mul_le_mul_right _ rate)

private theorem take_empty (P : Program) {n : ℕ} (c : Timing n) (t j : ℕ)
    (rate : 6001 ≤ P.rate) : n = 0 → (clock P c t j).emptyCleanup ≤ P.rate := by
  intro hn
  change (if n=0 then 2 else 0) ≤ P.rate
  rw [if_pos hn]
  exact Nat.le_trans (Nat.le_add_right 2 5999) rate

/-- Only clocks later than V remain to be supplied. In particular there
is no budget or empty-cleanup hypothesis in this consumer. -/
theorem local_after_write (P : Program) (s : ℕ) {n : ℕ} (nodes : Fin n → ℤ)
    (num bits : Fin n → ℕ) (c : Timing n) (t j : ℕ)
    (rate : 6001 ≤ P.rate)
    (bound : 0 < n → j+1 ≤ 6000*(P.sigma+logN n+2)^2)
    (setup : 0 < n → (clock P c t j).setup ≤ extra P n)
    (stages : ∀ r, RoundClocks P P.fields.width s nodes num bits r ((clock P c t j).moments r))
    (finishing : 0 < n → (clock P c t j).rescaleControl + (clock P c t j).offsetControl + (clock P c t j).releaseDecoder +
      (clock P c t j).cleanup ≤ extra P n)
    (decode : ∀ i, (clock P c t j).decodeControl i ≤ (n+2) * scan P n) :
    LocalClocks P P.fields.width s nodes num bits (clock P c t j) := by
  refine ⟨take_cost P c t j rate bound,setup,stages,finishing,decode,
    take_empty P c t j rate⟩

/-- One actual setup pass following the first completed budget write.
The caller's remaining clock is explicit, without any upper bound here. -/
def afterStart (P : Program) {n : ℕ} (c : Timing n) (t j rest : ℕ) :=
  clock P { c with setup := 1+rest } t j

theorem setup_clock (P : Program) {n : ℕ} (c : Timing n) (t j rest : ℕ) (hn : 0<n)
    (bound : j+1 ≤ 6000*(P.sigma+logN n+2)^2) :
    let u := afterStart P c t j rest
    u.parseConstants + u.recoverLength + u.writeBudget + 1 = t+2+(j+2) ∧
    u.setup = 1+rest := by
  have h := (budget_clock P {c with setup := 1+rest} t j hn bound).1
  refine ⟨congrArg (·+1) h,?_⟩
  change (if n=0 then 0 else 1+rest) = _
  exact if_neg hn.ne'

theorem sharp_after_start (P : Program) (s : ℕ) {n : ℕ} (nodes : Fin n → ℤ)
    (num bits : Fin n → ℕ) (c : Timing n) (t j rest : ℕ)
    (rate : 6001 ≤ P.rate) (published : Charge P n t)
    (bound : 0 < n → j+1 ≤ 6000*(P.sigma+logN n+2)^2) :
    let u := afterStart P c t j rest
    (0<n → u.setup ≤ extra P n) →
    (∀ r, RoundClocks P P.fields.width s nodes num bits r (u.moments r)) →
    (0<n → u.rescaleControl + u.offsetControl + u.releaseDecoder + u.cleanup ≤ extra P n) →
    (∀ i, u.decodeControl i ≤ (n+2) * scan P n) →
    (referenceSchedule P.fields.width s nodes u).handoffPosition - (n+2) ≤
      P.D P.fields.width * (n+2)^7 * logN n^2 := by
  intro u setup stages finishing dec
  exact (published (charged { c with setup := 1+rest } j)).2 s nodes num bits
    (local_after_write P s nodes num bits { c with setup := 1+rest } t j rate bound
      setup stages finishing dec)

end Coconut.PostC7BudgetSetup.BudgetTape

namespace Coconut.PostC7BudgetSetup.BudgetTape
noncomputable section
open C7FixedTrialToRecords FiniteCircuit C7SameNetworkBoot C7R9ReadyLayout
open C7R9Tap (base)
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

/-- Slots read by the two G.2 clock blocks. This is definitionally
G2DeployedParameters.LowIdle in the downstream module. -/
def ClockIdle (d : ℕ) (x : Vec (base d)) : Prop :=
  ∀ i : Fin 17, 10 ≤ i.val → i.val ≤ 14 →
    x (Initialization.slot (C7SameNetworkBoot.layout d).base i)=0

/-- A write-set theorem, valid even off the reference path. -/
theorem caller_low (d : ℕ) (safe : SafeRoom d) (x : Vec (base d))
    (i : Fin (base d)) (lo : 10 ≤ i.val) (hi : i.val ≤ 14) :
    Groups.run (callerRows d safe) x i = x i := by
  let f := place d safe.room
  have far (j : Fin 3) : i≠tag d safe j := by
    intro e
    have eq : i.val = 206+W+j.val := congrArg Fin.val e
    omega
  have outside : ¬∃ j, f.reg j=i := no_overlap f _ (by omega)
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
    have no : Function.extend f.reg (fun j => source f j + basis (f.hdr 33)
        - basis (f.hdr 35) - basis (f.hdr 0)) (fun _ => 0) i = 0 := by
      simp [Function.extend,outside]
    change dot (jumpA f i) y + dot (basis i) (fun j => relu (dot ((startGroup f).C j) y)) = _
    rw [dot_basis]
    simp only [startGroup,jumpA,if_neg (by omega : i.val ≠ 32),if_neg (by omega : i.val ≠ 26),
      if_neg (by omega : ¬(33 ≤ i.val ∧ i.val ≤ 56)),if_neg (by omega : ¬(34 ≤ i.val ∧ i.val ≤ 56)),
      no,dot_basis,dot_zero,h,relu_of_nonpos (le_refl (0:ℝ)),add_zero]
  have post (w : Vec (base d)) : outer d safe w i=w i := by
    rw [outer_low d safe w i (by omega),if_neg (by omega),if_neg (by omega)]
  rw [callerRows,Groups.run,Groups.run_append]
  change outer d safe (Groups.run (setupRows d safe.room) (Groups.eval (decPC d safe) x)) i=x i
  rw [post,setupRows,Groups.run,Round2Clock.pad_eval]
  exact ((suffix_run f _).2 i outside).trans ((off _).trans ((commit _).trans pre))

theorem caller_keeps (d : ℕ) (safe : SafeRoom d) (x : Vec (base d))
    (_live : C7R9Network.Live d x) (idle : ClockIdle d x) :
    ClockIdle d (Groups.run (callerRows d safe) x) := by
  intro i lo hi
  exact (caller_low d safe x (Initialization.slot (C7SameNetworkBoot.layout d).base i)
    lo hi).trans (idle i lo hi)

end
end Coconut.PostC7BudgetSetup.BudgetTape

namespace Coconut.PostC7BudgetSetup.BudgetTape
noncomputable section
open C7FixedTrialToRecords C7SameNetworkBoot C7R9ReadyLayout
open C7R9Tap (base)
open C7DeployedLayout
open F4ReciprocalBitStream (valueLE frame)
open ConstantParserPrefixCost (sixPayloads FixedFields)
open LoaderPrefixBudget (positionBudget)
set_option maxRecDepth 8500
set_option maxHeartbeats 1500000
set_option quotPrecheck false

section Clocked
variable {p q h n r : ℕ} {L : NoPELayout.Layout p}
  (D : C7R6SearchBank.Ports q) (work : List (Groups.Group q h)) (m : ℕ)
local notation "d" => (C7R4CommonRead.w m q+4)
variable (room : SafeRoom (C7R4CommonRead.w m q+4)) (fit : Fits (C7R4CommonRead.w m q+4) L)
  (eps gain : ℚ) (hp : 0 < eps) (fields : FixedFields) (σ : ℕ)
  (start : Phys (C7R9Network.width (C7R4CommonRead.w m q+4))) (seed : Phys p) (raw : Fin n → Bool) (gs : List (Groups.Group p r))
local notation "fs" => sixPayloads fields σ
local notation "rows" => callerRows d room
local notation "net" => C7R9Handoff.program D work m rows
local notation "go" => C7DeployedLayout.run L gs eps gain hp fs seed raw
local notation "hist" => C7DeployedLayout.History L gs eps gain hp fs seed raw
variable {C t : ℕ} {b c : Bool} {v z : List Bool}
local notation "vals" => C7R9Tap.data n fs rfl b v (c::z)
local notation "ref" => C7R9Network.run net eps gain hp fs start raw
local notation "actual" => C7R9Handoff.Result D work m rows eps gain hp fs start raw rfl C t b c v z
local notation "X" => Coupled.logical rows (packet d vals)
local notation "paired" => (fun j x => SameFrame (move fit) x (ref j).hidden (go j).hidden)

/-- The downstream G+5 execution supplies the general ordinary-step
rule Execution.follow_preserved. This file discharges both its domain
and clock obligations, avoiding an import cycle. -/
theorem clocked_start (hGain : 0 < gain) (src : actual) (history : hist)
    (follow : ∀ k, (∀ i<k, C7R9Network.Live d (X i)) →
      (∀ x, C7R9Network.Live d x → ClockIdle d x → ClockIdle d (Groups.run rows x)) →
      paired (t+2+k) (C7R9Network.stored d (X k) 0)) (hn : 0 < n) :
    hist ∧ ∃ k y, k+1 ≤ 6000 * (σ+G5SharpLoadTime.logN n+2)^2 ∧
      valueLE (true::y).reverse = positionBudget (n+2) σ ∧
      Started D work m room eps gain hp fields σ start raw t k b c v z y ∧
      let u := Coupled.logical rows (packet d vals)
      let x := (go (t+2+(k+2))).hidden
      (∀ i, i ≤ k+2 →
        SameFrame (move fit) (C7R9Network.stored d (u i) 0)
          (C7R9Network.run net eps gain hp fs start raw (t+2+i)).hidden (go (t+2+i)).hidden) ∧
      0 < x (.inl (Initialization.slot L.base 0)) ∧
      (∀ i : Fin 9, reads L x (controlAt L (i.castLE fit.controls)) (if i=8 then 1 else 0)) ∧
      (∀ j : Fin 35, reads L x (NoPELayout.digital L (j.castLE fit.digital))
        (if j=24 then Stack.encode (frame (true::y)) else
          if j=26 then Stack.encode (frame []) else packet d vals
            (NoPELayout.digital (C7R9ReadyLayout.layout d) j))) ∧
      ∀ i, reads L x (callerAt fit i) (u (k+2) i) := by
  obtain ⟨k,y,bound,value,done⟩ := setup_start_time D work m room eps gain hp fields σ
    start raw hGain src hn
  refine ⟨history,k,y,bound,value,done,?_⟩
  intro u x
  obtain ⟨_,_,_,last,set,live,_,_,pc,digital⟩ := done
  have same (i : ℕ) (hi : i ≤ k+2) := follow i
    (fun a ha => (live a (ha.le.trans hi)).2.1) (caller_keeps d room)
  have one : u (k+2) (Initialization.slot (C7SameNetworkBoot.layout d).base 0)=1 :=
    (live _ le_rfl).2.2.1
  obtain ⟨pos,all⟩ := caller_read fit _ 0 (same (k+2) le_rfl) one
  refine ⟨same,pos,?_,?_,all⟩
  · intro i
    have e : callerAt fit (control d i)=controlAt L (i.castLE fit.controls) :=
      Fin.ext (move_control fit i)
    have obs := all (control d i)
    rw [e,(live _ le_rfl).2.2.2 i] at obs
    exact obs
  · intro j
    have e : callerAt fit (NoPELayout.digital (C7R9ReadyLayout.layout d) j) =
        NoPELayout.digital L (j.castLE fit.digital) := move_digital fit j
    have obs := all (NoPELayout.digital (C7R9ReadyLayout.layout d) j)
    rw [e,(digital j).1] at obs
    exact obs

theorem clocked_empty (history : hist)
    (first : paired (t+3) (C7R9Network.stored d (Groups.run rows (packet d vals)) 0)) (hn : n=0) :
    hist ∧
    let x := (go (t+3)).hidden
    0 < x (.inl (Initialization.slot L.base 0)) ∧
    (∀ i : Fin 9, reads L x (controlAt L (i.castLE fit.controls)) (if i=8 then 1 else 0)) ∧
    (∀ j : Fin 35, reads L x (NoPELayout.digital L (j.castLE fit.digital)) 0) ∧
    ∀ i, reads L x (callerAt fit i) (outer d room (cleared d vals) i) := by
  have empty : sense ((vals) 0)=1 := (sense_eq n).trans (if_pos hn)
  have eq := (setup_first d room.room vals rfl).trans
    (start_empty d room.room vals rfl empty (C7R9Tap.entry d n fs rfl b v (c::z)).bounded)
  have same := first
  rw [caller_first d room vals rfl,eq] at same
  have one : outer d room (cleared d vals)
      (Initialization.slot (C7SameNetworkBoot.layout d).base 0)=1 := by
    rw [outer_low _ _ _ _ (by change (0:ℕ)<205;decide)]
    rfl
  have localPC : LocalPC d (cleared d vals) := ⟨1,Or.inl rfl,cleared_pc d vals⟩
  obtain ⟨pos,all⟩ := caller_read fit _ 0 same one
  refine ⟨history,pos,?_,?_,all⟩
  · intro i
    have e : callerAt fit (control d i)=controlAt L (i.castLE fit.controls) :=
      Fin.ext (move_control fit i)
    have obs := all (control d i)
    rw [e,outer_pc d room _ localPC] at obs
    exact obs
  · intro j
    have e : callerAt fit (NoPELayout.digital (C7R9ReadyLayout.layout d) j) =
        NoPELayout.digital L (j.castLE fit.digital) := move_digital fit j
    have obs := all (NoPELayout.digital (C7R9ReadyLayout.layout d) j)
    rw [e,show outer d room (cleared d vals) (NoPELayout.digital (C7R9ReadyLayout.layout d) j) = _ from outer_digital d room _ j,cleared_data d vals _ (by change 34 ≤ 34+j.val;omega)] at obs
    exact obs
end Clocked
end
end Coconut.PostC7BudgetSetup.BudgetTape
