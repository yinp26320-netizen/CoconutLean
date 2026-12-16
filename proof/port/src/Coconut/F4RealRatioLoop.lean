import Coconut.F4SquareProductGates
import Coconut.F4ClippedRatio
import Coconut.F4ReciprocalBitStream
import Coconut.DivisionConsumer

/-! Lemma F.4 at saved normalized real registers. The arithmetic groups are
fixed rational groups, and the saved digit frames are read and consumed.
Global dispatch, PC return, cache transport, and per-coordinate rounding
remain separate from this normalized execution. -/
namespace Coconut.F4RealRatioLoop

open FiniteCircuit F4SquareProductGates F4ClippedRatio


/-- The two return slots and the local workspace are overwritten in one group. -/
private def destinations {p : ℕ} (L : RoundLayout p) : Finset (Fin p) :=
  (Finset.univ.filter fun j : Fin 17 => 3 ≤ j.val).map L

private theorem mem_destinations {p : ℕ} (L : RoundLayout p) (i : Fin 17) :
    L i ∈ destinations L ↔ 3 ≤ i.val := by
  simp [destinations]

/-- Four ReLUs form the two clips. All matrix rows read the old candidate vector. -/
def commitGroup {p : ℕ} (L : RoundLayout p) : Groups.Group p 4 where
  A i := if i ∈ destinations L then 0 else basis i
  C j := if j = 0 then basis (L 5)
    else if j = 1 then basis (L 5) - basis (L 0)
    else if j = 2 then (2 : ℚ) • basis (L 6)
    else (2 : ℚ) • basis (L 6) - basis (L 0)
  D i := if i = L 3 then basis 0 - basis 1
    else if i = L 4 then basis 2 - basis 3
    else 0

private theorem reluClip (x : ℝ) : relu x - relu (x-1) = clip01 x := by
  rcases le_total x 0 with h | h
  · simp [relu_of_nonpos h, relu_of_nonpos (show x-1 ≤ 0 by linarith), clip01,
      max_eq_left h]
  rcases le_total x 1 with h1 | h1
  · simp [relu_of_nonneg h, relu_of_nonpos (show x-1 ≤ 0 by linarith), clip01,
      max_eq_right h, min_eq_right h1]
  · rw [relu_of_nonneg h, relu_of_nonneg (sub_nonneg.mpr h1), clip01,
      max_eq_right h, min_eq_left h1]
    ring

private theorem commit_eval {p : ℕ} (L : RoundLayout p) (w : Vec p)
    (hw : w (L 0) = 1) (j : Fin 17) :
    Groups.eval (commitGroup L) w (L j) =
      if j = 3 then clip01 (w (L 5)) else if j = 4 then clip01 (2*w (L 6))
      else if 5 ≤ j.val then 0 else w (L j) := by
  change dot ((commitGroup L).A (L j)) w +
    dot ((commitGroup L).D (L j)) (fun t => relu (dot ((commitGroup L).C t) w)) = _
  by_cases h3 : j = 3
  · subst j
    simp (config := { decide := true }) [commitGroup, mem_destinations,
      hw, reluClip]
  by_cases h4 : j = 4
  · subst j
    simp (config := { decide := true }) [commitGroup, mem_destinations, L.injective.eq_iff,
      hw, reluClip]
  have hcut : 3 ≤ j.val ↔ 5 ≤ j.val := by
    have h3' : j.val ≠ 3 := fun e => h3 (Fin.ext e)
    have h4' : j.val ≠ 4 := fun e => h4 (Fin.ext e)
    omega
  simp only [commitGroup, mem_destinations, L.injective.eq_iff, if_neg h3, if_neg h4,
    dot_zero, add_zero, hcut]
  split_ifs <;> simp

theorem commit_keeps_outside {p : ℕ} (L : RoundLayout p) (w : Vec p) (i : Fin p)
    (hi : ∀ j : Fin 17, i ≠ L j) : Groups.eval (commitGroup L) w i = w i := by
  have hnot : i ∉ destinations L := by
    intro h
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h
    exact hi j hj.symm
  change dot ((commitGroup L).A i) w +
    dot ((commitGroup L).D i) (fun j => relu (dot ((commitGroup L).C j) w)) = _
  simp [commitGroup, hnot, hi 3, hi 4]

noncomputable def realRound {p : ℕ} (L : RoundLayout p) (u : ℕ) (v : Vec p) : Vec p :=
  Groups.eval (commitGroup L) (Groups.run (f4RoundGroups L (squarePrecision u) (productPrecision u)) v)

theorem realRound_spec {p : ℕ} (L : RoundLayout p) (u : ℕ) (v : Vec p)
    (h0 : v (L 0) = 1) (hx : v (L 3) ∈ Set.Icc (0 : ℝ) 1)
    (hy : v (L 4) ∈ Set.Icc (0 : ℝ) 1) :
    let cand := Groups.run (f4RoundGroups L (squarePrecision u) (productPrecision u)) v
    let out := realRound L u v
    out (L 3) = clip01 (cand (L 5)) ∧ out (L 4) = clip01 (2*cand (L 6)) ∧
      (∀ j : Fin 17, j.val ≤ 2 → out (L j) = v (L j)) ∧
      (∀ j : Fin 17, 5 ≤ j.val → out (L j) = 0) ∧
      out (L 3) ∈ Set.Icc (0 : ℝ) 1 ∧ out (L 4) ∈ Set.Icc (0 : ℝ) 1 ∧
      |cand (L 5) - v (L 3)^2| ≤ (1/2 : ℝ)^u ∧
      |cand (L 6) - v (L 4)*((1+v (L 3))/2)| ≤ (1/2 : ℝ)^u/2 := by
  let cand := Groups.run (f4RoundGroups L (squarePrecision u) (productPrecision u)) v
  have hold := (f4_round_spec L (squarePrecision u) (productPrecision u) v h0 hx hy).1
  have hc : cand (L 0) = 1 := (hold 0 (by decide)).trans h0
  have hsem (j : Fin 17) := commit_eval L cand hc j
  have hX : realRound L u v (L 3) = clip01 (cand (L 5)) := by
    simpa only [realRound, if_true, ↓reduceIte] using hsem 3
  have hY : realRound L u v (L 4) = clip01 (2*cand (L 6)) := by
    simpa (config := { decide := true }) [realRound, cand] using hsem 4
  refine ⟨hX, hY, ?_, ?_, hX ▸ clip_range _, hY ▸ clip_range _,
    f4_precision_spec L u v h0 hx hy⟩
  · intro j hj
    have h3 : j ≠ 3 := by rintro rfl; contradiction
    have h4 : j ≠ 4 := by rintro rfl; contradiction
    exact (by simpa [realRound, cand, h3, h4, show ¬ 5 ≤ j.val by omega] using hsem j :
      realRound L u v (L j) = cand (L j)) |>.trans (hold j (by omega))
  · intro j hj
    have h3 : j ≠ 3 := by rintro rfl; contradiction
    have h4 : j ≠ 4 := by rintro rfl; contradiction
    simpa [realRound, cand, h3, h4, hj] using hsem j

private theorem unchanged_row {p : ℕ} (g : Groups.Group p 4) (w : Vec p) (i : Fin p)
    (hA : g.A i = basis i) (hD : g.D i = 0) : Groups.eval g w i = w i := by
  change dot (g.A i) w + dot (g.D i) _ = _
  simp [hA, hD]

/-- Arithmetic, clipping, and cleanup leave every coordinate outside the 17 slots unchanged. -/
theorem realRound_keeps_outside {p : ℕ} (L : RoundLayout p) (u : ℕ) (v : Vec p) (i : Fin p)
    (hi : ∀ j : Fin 17, i ≠ L j) : realRound L u v i = v i := by
  rw [realRound, commit_keeps_outside L _ i hi]
  simp only [f4RoundGroups, Groups.run_append, Groups.run]
  rw [unchanged_row _ _ i ?_ rfl, copy_keeps _ _ _ i (hi 6)]
  · rw [mul_run_keeps _ _ _ i (hi 7) (hi 13) (hi 9) (hi 10) (hi 11) (hi 12)
      (hi 14) (hi 15) (hi 16)]
    rw [unchanged_row _ _ i ?_ rfl, copy_keeps _ _ _ i (hi 5)]
    · exact square_run_keeps _ _ _ i (hi 7) (hi 14) (hi 15) (hi 16)
    · change (if i = L 8 then _ else basis i) = _
      exact if_neg (hi 8)
  · change (if i ∈ (Finset.univ.filter fun j : Fin 17 => 8 ≤ j.val).map L then 0 else basis i) = _
    apply if_neg
    intro hm
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hm
    exact hi j hj.symm

private theorem round_budget (n b t : ℕ) :
    (4:ℝ)^(rounds b t) * dyadic (workBits n b t) < dyadic t / 2 := by
  have hge : (1:ℝ) ≤ 2 ^ Nat.clog 2 n := one_le_pow₀ (by norm_num)
  simp only [workBits, dyadic, pow_add, pow_mul, show (2:ℝ)^2 = 4 by norm_num]
  have ht : (0:ℝ) < 2^t := by positivity
  have hl : (0:ℝ) < 4^(rounds b t) := by positivity
  have hn : (0:ℝ) < 2^Nat.clog 2 n := by positivity
  rw [mul_one_div, div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hge (mul_nonneg ht.le hl.le)]

private theorem ideal_tail {B y : ℝ} (b t : ℕ) (hB : dyadic b ≤ B) (hB1 : B ≤ 1)
    (_hy0 : 0 ≤ y) (hy1 : y ≤ 1/2) :
    y * (1-B)^((2:ℕ)^rounds b t) < dyadic t / 2 := by
  let M := (2:ℕ)^rounds b t
  have hcast : (M : ℝ) = 2^b * 2^(Nat.clog 2 (t+2)) := by
    simp [M, rounds, pow_add]
  have hclog : (t:ℝ)+2 ≤ (2:ℝ)^Nat.clog 2 (t+2) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (t+2)
  have hmass : (t:ℝ)+2 ≤ (M:ℝ)*B := by
    have hbase := (div_le_iff₀ (by positivity : (0:ℝ)<2^b)).mp hB
    rw [hcast]
    nlinarith [mul_le_mul_of_nonneg_right hbase (by positivity : 0 ≤ (2:ℝ)^Nat.clog 2 (t+2))]
  have hcmp : 1-B ≤ Real.exp (-B) := by linarith [Real.add_one_le_exp (-B)]
  have hpow : (1 - B)^M ≤ Real.exp (-((M:ℝ)*B)) := by
    simpa only [← Real.exp_nat_mul, mul_neg] using pow_le_pow_left₀ (sub_nonneg.mpr hB1) hcmp M
  have he : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hlt : (2:ℝ)^t < Real.exp ((M:ℝ)*B) := calc
    _ ≤ (Real.exp 1)^t := pow_le_pow_left₀ (by norm_num) he t
    _ = Real.exp (t:ℝ) := by rw [← Real.exp_nat_mul, mul_one]
    _ < _ := Real.exp_lt_exp.mpr (by linarith)
  have hstrict : (1-B)^M < dyadic t := by
    rw [Real.exp_neg, ← one_div] at hpow
    exact hpow.trans_lt ((one_div_lt_one_div (Real.exp_pos _) (by positivity : (0:ℝ)<2^t)).mpr hlt)
  change y * (1-B)^M < _
  nlinarith [mul_le_mul_of_nonneg_right hy1 (pow_nonneg (sub_nonneg.mpr hB1) M)]


def exactX (B : ℝ) (j : ℕ) : ℝ := (1 - B)^((2 : ℕ)^j)

def exactY (B target : ℝ) (j : ℕ) : ℝ := target * (1 - exactX B j)

theorem exact_step (B target : ℝ) (j : ℕ) :
    exactX B (j+1) = (exactX B j)^2 ∧
    exactY B target (j+1) = exactY B target j * (1 + exactX B j) := by
  have hx : exactX B (j+1) = (exactX B j)^2 := by
    simp only [exactX, pow_succ (2 : ℕ), pow_mul]
  exact ⟨hx, by simp only [exactY, hx]; ring⟩

theorem exact_box {B target : ℝ} (hB : B ∈ Set.Icc 0 1)
    (ht : target ∈ Set.Icc 0 (1/2)) (j : ℕ) :
    exactX B j ∈ Set.Icc 0 1 ∧ exactY B target j ∈ Set.Icc 0 1 := by
  have hx : exactX B j ∈ Set.Icc 0 1 :=
    ⟨pow_nonneg (sub_nonneg.mpr hB.2) _, pow_le_one₀ (sub_nonneg.mpr hB.2) (by linarith [hB.1])⟩
  refine ⟨hx, mul_nonneg ht.1 (sub_nonneg.mpr hx.2), ?_⟩
  exact (mul_le_of_le_one_right ht.1 (by linarith [hx.1])).trans (ht.2.trans (by norm_num))

theorem exactX_zero (B : ℝ) : exactX B 0 = 1 - B := by simp [exactX]

theorem exactY_zero (n : ℕ) (A B : ℝ) (hn : 0 < n) (hB : 0 < B) :
    exactY B (A / ((n : ℝ) * B)) 0 = A / (n : ℝ) := by
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [exactY, exactX_zero]
  field_simp
  ring

theorem growth_bound (u j : ℕ) :
    3 * ((4 : ℝ)^j * dyadic u) + dyadic u ≤ (4 : ℝ)^(j+1) * dyadic u := by
  have hd : 0 ≤ dyadic u := by unfold dyadic; positivity
  have h : dyadic u ≤ (4 : ℝ)^j * dyadic u := by
    simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4)) hd
  rw [pow_succ]
  nlinarith only [h]

theorem finish_error (n b t : ℕ) {B target out : ℝ} (hB : B ∈ Set.Icc 0 1)
    (hAnchor : dyadic b ≤ B) (ht : target ∈ Set.Icc 0 (1/2))
    (hout : |out - exactY B target (rounds b t)| ≤ (4:ℝ)^(rounds b t) * dyadic (workBits n b t)) :
    |out - target| < dyadic t := by
  have hTail : |exactY B target (rounds b t) - target| < dyadic t / 2 := by
    have hpos : 0 ≤ target * exactX B (rounds b t) :=
      mul_nonneg ht.1 (exact_box hB ht _).1.1
    rw [show exactY B target (rounds b t) - target =
      -(target * exactX B (rounds b t)) by unfold exactY; ring, abs_neg, abs_of_nonneg hpos]
    exact ideal_tail b t hAnchor hB.2 ht.1 ht.2
  calc
    |out - target| ≤ |out - exactY B target (rounds b t)| +
        |exactY B target (rounds b t) - target| := abs_sub_le _ _ _
    _ < dyadic t / 2 + dyadic t / 2 := add_lt_add (hout.trans_lt (round_budget n b t)) hTail
    _ = _ := by ring

/-- Consume the actual LSB-first stack. Each pop writes the digit port read by
the same fixed Horner group. The remaining stack is returned to the caller. -/
noncomputable def consume {p : ℕ} (D : ReturnSlots.Layout p) :
    ℕ → Vec p → List Bool → Vec p × List Bool
  | 0, v, bits => (v, bits)
  | k+1, v, bits =>
    match F4ReciprocalBitStream.popToPort (DivisionConsumer.digit D) v bits with
    | none => (v, bits)
    | some (_, next, rest) =>
      consume D k (Groups.eval (DivisionConsumer.hornerGroup D) next) rest

/-- The executed Horner groups use one pop per bit and leave every other
port unchanged, except for the digit input. -/
theorem consume_spec {p : ℕ} (D : ReturnSlots.Layout p) (bits : List Bool) (v : Vec p)
    (hh : v (DivisionConsumer.h D) = 1)
    (hA : 0 ≤ v (DivisionConsumer.obsA D) ∧ v (DivisionConsumer.obsA D) ≤ 1) :
    let out := consume D bits.length v bits
    out.2 = [] ∧
      out.1 (DivisionConsumer.y D) =
        (v (DivisionConsumer.y D) +
          v (DivisionConsumer.obsA D) * (F4ReciprocalBitStream.valueLE bits : ℝ)) /
          (2 : ℝ)^bits.length ∧
      ∀ i, i ≠ DivisionConsumer.digit D → i ≠ DivisionConsumer.y D → out.1 i = v i := by
  induction bits generalizing v with
  | nil => simp [consume, F4ReciprocalBitStream.valueLE]
  | cons bit bits ih =>
    obtain ⟨w, hw, hd, hkeep⟩ :=
      F4ReciprocalBitStream.popToPort_spec (DivisionConsumer.digit D) v bit bits
    let first := Groups.eval (DivisionConsumer.hornerGroup D) w
    have hfirstKeep (i : Fin p) (hDigit : i ≠ DivisionConsumer.digit D)
        (hY : i ≠ DivisionConsumer.y D) : first i = v i := by
      dsimp only [first]
      rw [DivisionConsumer.horner_eval, DivisionConsumer.horner_keeps _ _ _ hY,
        hkeep i hDigit]
    have hH : first (DivisionConsumer.h D) = v (DivisionConsumer.h D) :=
      hfirstKeep _ (DivisionConsumer.public_ne_slot D 0 5) (DivisionConsumer.public_ne_slot D 0 1)
    have hAkeep : first (DivisionConsumer.obsA D) = v (DivisionConsumer.obsA D) :=
      hfirstKeep _ (DivisionConsumer.public_ne_slot D 19 5) (DivisionConsumer.public_ne_slot D 19 1)
    have hwy : w (DivisionConsumer.y D) = v (DivisionConsumer.y D) :=
      hkeep _ (by
        change DivisionConsumer.slot D 1 ≠ DivisionConsumer.slot D 5
        exact fun h => (by decide : (1 : Fin 6) ≠ 5) ((DivisionConsumer.slot_inj D _ _).1 h))
    have hwh : w (DivisionConsumer.h D) = 1 :=
      (hkeep _ (DivisionConsumer.public_ne_slot D 0 5)).trans hh
    have hwA := hkeep _ (DivisionConsumer.public_ne_slot D 19 5)
    have hfirstY : first (DivisionConsumer.y D) =
        (v (DivisionConsumer.y D) + (if bit then 1 else 0)*v (DivisionConsumer.obsA D))/2 := by
      dsimp only [first]
      rw [DivisionConsumer.horner_eval,
        DivisionConsumer.horner_value D w hwh (by simpa only [hwA] using hA)
          (by cases bit <;> simp [hd]), hwy, hd, hwA]
    obtain ⟨hRest,hValue,hPreserve⟩ := ih first (hH.trans hh) (by simpa only [hAkeep] using hA)
    simp only [List.length_cons, consume, hw]
    refine ⟨hRest, ?_, fun i hDigit hY => (hPreserve i hDigit hY).trans (hfirstKeep i hDigit hY)⟩
    change (consume D bits.length first bits).1 (DivisionConsumer.y D) = _
    rw [hValue, hfirstY, hAkeep, pow_succ]
    cases bit <;> push_cast [F4ReciprocalBitStream.valueLE] <;> ring

private theorem ceilLog_matches (n : ℕ) : F4ReciprocalBitStream.ceilLog2 n = Nat.clog 2 n := by
  have htwo : 1 < (2 : ℕ) := by decide
  refine le_antisymm ((F4ReciprocalBitStream.ceilLog2_le_iff n _).2 (Nat.le_pow_clog htwo n)) ?_
  exact (Nat.clog_le_iff_le_pow htwo).2 ((F4ReciprocalBitStream.ceilLog2_le_iff n _).1 le_rfl)

private theorem precision_matches (b t : ℕ) :
    F4ReciprocalBitStream.precision b t = rounds b t := by
  simp [F4ReciprocalBitStream.precision, rounds, ceilLog_matches]

private theorem budget_matches (n b t : ℕ) :
    F4ReciprocalBitStream.digitBudget n b t = workBits n b t := by
  simp [F4ReciprocalBitStream.digitBudget, workBits, precision_matches, ceilLog_matches]

/-- Fixed linear port transfer from the Horner layout into the round layout.
Each destination reads the old vector. The true branch selects direct A. -/
def entryMatrix {p : ℕ} (D : ReturnSlots.Layout p) (L : RoundLayout p)
    (direct : Bool) (i : Fin p) : Fin p → ℚ :=
  if i = L 0 then basis (DivisionConsumer.h D)
  else if i = L 1 then basis (DivisionConsumer.obsA D)
  else if i = L 2 then basis (DivisionConsumer.obsB D)
  else if i = L 3 then basis (DivisionConsumer.x D)
  else if i = L 4 then basis (if direct then DivisionConsumer.obsA D else DivisionConsumer.y D)
  else if ∃ j : Fin 17, L j = i then 0
  else basis i

def entryGroup {p : ℕ} (D : ReturnSlots.Layout p) (L : RoundLayout p) (direct : Bool) :
    Groups.Group p 1 := ⟨entryMatrix D L direct, 0, 0⟩

private theorem entry_ports {p : ℕ} (D : ReturnSlots.Layout p) (L : RoundLayout p)
    (direct : Bool) (v : Vec p) :
    let w := Groups.eval (entryGroup D L direct) v
    w (L 0) = v (DivisionConsumer.h D) ∧
      w (L 1) = v (DivisionConsumer.obsA D) ∧ w (L 2) = v (DivisionConsumer.obsB D) ∧
      w (L 3) = v (DivisionConsumer.x D) ∧
      w (L 4) = (if direct then v (DivisionConsumer.obsA D) else v (DivisionConsumer.y D)) ∧
      ∀ j : Fin 17, 5 ≤ j.val → w (L j) = 0 := by
  have hEval (i : Fin p) : Groups.eval (entryGroup D L direct) v i =
      dot (entryMatrix D L direct i) v := by
    change dot (entryMatrix D L direct i) v + dot (0 : Fin 1 → ℚ) _ = _
    simp
  have hInj (a b : Fin 17) : L a = L b ↔ a = b := L.injective.eq_iff
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hEval, entryMatrix]
  · simp [hEval, entryMatrix, hInj]
  · simp [hEval, entryMatrix, hInj]
  · simp [hEval, entryMatrix, hInj]
  · cases direct <;> simp [hEval, entryMatrix, hInj]
  · intro i hi
    have h0 : i ≠ 0 := by intro h; subst i; contradiction
    have h1 : i ≠ 1 := by intro h; subst i; contradiction
    have h2 : i ≠ 2 := by intro h; subst i; contradiction
    have h3 : i ≠ 3 := by intro h; subst i; contradiction
    have h4 : i ≠ 4 := by intro h; subst i; contradiction
    simp [hEval, entryMatrix, hInj, h0, h1, h2, h3, h4]

/-- The actual initialization result, including the digit program's count
and precision from the same input records. -/
structure Start (p : ℕ) where
  registers : Vec p
  rounds : ℕ
  bits : ℕ

noncomputable def prepare {p : ℕ} (D : ReturnSlots.Layout p) (L : RoundLayout p)
    (n b t : List Bool) (tail : F4ReciprocalBitStream.Records) (v : Vec p) : Option (Start p) := do
  let mode ← F4ReciprocalBitStream.run (F4ReciprocalBitStream.framedRecords n b t tail)
  let w := Groups.eval (DivisionConsumer.initGroup D) v
  match mode with
  | .directA => return ⟨Groups.eval (entryGroup D L true) w,
      rounds (F4ReciprocalBitStream.valueLE b.reverse) (F4ReciprocalBitStream.valueLE t.reverse),
      workBits 1 (F4ReciprocalBitStream.valueLE b.reverse) (F4ReciprocalBitStream.valueLE t.reverse)⟩
  | .reciprocal digits =>
    let (fed, rest) := consume D digits.budget w digits.bits
    if rest.isEmpty then
      return ⟨Groups.eval (entryGroup D L false) fed, digits.precision, digits.budget⟩
    else none

noncomputable def truncatedStart (n u : ℕ) (A : ℝ) : ℝ :=
  if n = 1 then A else A * (((2^u / n : ℕ) : ℝ) / (2 : ℝ)^u)

/-- Legal saved length and precision frames produce an initialized real
register vector. For n>1 the value in y is the result of actual digit pops
and Horner groups, including an empty-stack exit. -/
theorem initialize_spec {p : ℕ} (D : ReturnSlots.Layout p) (L : RoundLayout p)
    (n b t : List Bool) (tail : F4ReciprocalBitStream.Records) (v : Vec p)
    (hn : 0 < F4ReciprocalBitStream.valueLE n.reverse)
    (hh : v (DivisionConsumer.h D) = 1)
    (hA : v (DivisionConsumer.obsA D) ∈ Set.Icc (0 : ℝ) 1) :
    let N := F4ReciprocalBitStream.valueLE n.reverse
    let B := F4ReciprocalBitStream.valueLE b.reverse
    let T := F4ReciprocalBitStream.valueLE t.reverse
    ∃ s, prepare D L n b t tail v = some s ∧ s.rounds = rounds B T ∧
      s.bits = workBits N B T ∧ s.registers (L 0) = 1 ∧
      s.registers (L 1) = v (DivisionConsumer.obsA D) ∧
      s.registers (L 2) = v (DivisionConsumer.obsB D) ∧
      s.registers (L 3) = 1 - v (DivisionConsumer.obsB D) ∧
      s.registers (L 4) = truncatedStart N s.bits (v (DivisionConsumer.obsA D)) ∧
      ∀ j : Fin 17, 5 ≤ j.val → s.registers (L j) = 0 := by
  dsimp only
  let N := F4ReciprocalBitStream.valueLE n.reverse
  let B := F4ReciprocalBitStream.valueLE b.reverse
  let T := F4ReciprocalBitStream.valueLE t.reverse
  let w := Groups.eval (DivisionConsumer.initGroup D) v
  have ports := DivisionConsumer.init_ports D v
  have wx : w (DivisionConsumer.x D) = 1 - v (DivisionConsumer.obsB D) := by
    simpa only [w, DivisionConsumer.init_eval, hh] using ports.1
  have wy : w (DivisionConsumer.y D) = 0 := by
    simpa only [w, DivisionConsumer.init_eval] using ports.2.1
  have wh : w (DivisionConsumer.h D) = 1 := by
    have h := ports.2.2 0
    rw [← DivisionConsumer.init_eval] at h
    exact h.trans hh
  have wa : w (DivisionConsumer.obsA D) = v (DivisionConsumer.obsA D) := by
    dsimp only [w]
    rw [DivisionConsumer.init_eval]
    exact ports.2.2 19
  have wb : w (DivisionConsumer.obsB D) = v (DivisionConsumer.obsB D) := by
    dsimp only [w]
    rw [DivisionConsumer.init_eval]
    exact ports.2.2 20
  by_cases hOne : N = 1
  · have hMode := F4ReciprocalBitStream.run_directA n b t tail hOne
    obtain ⟨hc, hpa, hpb, hpx, hpy, hclear⟩ := entry_ports D L true w
    refine ⟨⟨Groups.eval (entryGroup D L true) w, rounds B T, workBits 1 B T⟩,
      ?_, rfl, ?_, hc.trans wh, hpa.trans wa, hpb.trans wb, hpx.trans wx, ?_, hclear⟩
    · simp [prepare, hMode, w, B, T]
    · change workBits 1 B T = workBits N B T
      rw [hOne]
    · have hOne' : F4ReciprocalBitStream.valueLE n.reverse = 1 := hOne
      simpa [truncatedStart, hOne', wa] using hpy
  · have hGt : 1 < N := by change 0 < N at hn; omega
    obtain ⟨digits, hMode, hR, hU, hLen, _, hValue, _, _, _⟩ :=
      F4ReciprocalBitStream.run_framed n b t tail hGt
    have hL : digits.bits.length = digits.budget := hLen.trans hU.symm
    let fed := consume D digits.budget w digits.bits
    have hFromStack := consume_spec D digits.bits w wh (by rwa [wa])
    dsimp only at hFromStack
    rw [hL] at hFromStack
    obtain ⟨hEmpty, hHorner, hKeep⟩ := hFromStack
    have hSize : digits.budget = workBits N B T :=
      hU.trans (budget_matches N B T)
    have hRounds : digits.precision = rounds B T :=
      hR.trans (precision_matches B T)
    have hfh : fed.1 (DivisionConsumer.h D) = 1 :=
      (hKeep _ (DivisionConsumer.public_ne_slot D 0 5) (DivisionConsumer.public_ne_slot D 0 1)).trans wh
    have hfa : fed.1 (DivisionConsumer.obsA D) = v (DivisionConsumer.obsA D) :=
      (hKeep _ (DivisionConsumer.public_ne_slot D 19 5) (DivisionConsumer.public_ne_slot D 19 1)).trans wa
    have hfb : fed.1 (DivisionConsumer.obsB D) = v (DivisionConsumer.obsB D) :=
      (hKeep _ (DivisionConsumer.public_ne_slot D 20 5) (DivisionConsumer.public_ne_slot D 20 1)).trans wb
    have hfx : fed.1 (DivisionConsumer.x D) = 1 - v (DivisionConsumer.obsB D) := by
      have hne (i : Fin 6) (hi : (0 : Fin 6) ≠ i) :
          DivisionConsumer.slot D 0 ≠ DivisionConsumer.slot D i :=
        fun h => hi ((DivisionConsumer.slot_inj D _ _).1 h)
      exact (hKeep _ (hne 5 (by decide)) (hne 1 (by decide))).trans wx
    have hfy : fed.1 (DivisionConsumer.y D) =
        truncatedStart N digits.budget (v (DivisionConsumer.obsA D)) := by
      change (consume D digits.budget w digits.bits).1 (DivisionConsumer.y D) = _
      rw [hHorner, wy, wa, hValue, truncatedStart, if_neg hOne]
      rw [hU]
      ring
    obtain ⟨hc, hpa, hpb, hpx, hpy, hclear⟩ := entry_ports D L false fed.1
    refine ⟨⟨Groups.eval (entryGroup D L false) fed.1, digits.precision, digits.budget⟩,
      ?_, hRounds, hSize, hc.trans hfh, hpa.trans hfa, hpb.trans hfb, hpx.trans hfx, ?_, hclear⟩
    · simp only [prepare, hMode]
      change (if fed.2.isEmpty then some (⟨Groups.eval (entryGroup D L false) fed.1,
        digits.precision, digits.budget⟩ : Start p) else none) = _
      rw [show fed.2 = [] from hEmpty]
      rfl
    · exact hpy.trans hfy

private theorem truncatedStart_bounds (n u : ℕ) (A : ℝ) (hn : 0 < n)
    (hA : A ∈ Set.Icc (0 : ℝ) 1) :
    truncatedStart n u A ∈ Set.Icc (0 : ℝ) 1 ∧
      |truncatedStart n u A - A / (n : ℝ)| ≤ dyadic u := by
  by_cases hOne : n = 1
  · subst n
    simpa [truncatedStart, dyadic] using
      (show A ∈ Set.Icc (0 : ℝ) 1 ∧ (0 : ℝ) ≤ 1 / (2 : ℝ)^u from ⟨hA, by positivity⟩)
  let g := (2 : ℝ)^u
  let m := (2:ℕ)^u / n
  let c := (m : ℝ)/g
  have hg : 0 < g := by dsimp [g]; positivity
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hmLow : (m : ℝ) ≤ g/(n : ℝ) := by
    apply (le_div_iff₀ hnR).2
    dsimp only [m,g]
    exact_mod_cast (Nat.div_mul_le_self ((2:ℕ)^u) n)
  have hmHigh : g/(n : ℝ) < (m : ℝ)+1 := by
    apply (div_lt_iff₀ hnR).2
    rw [mul_comm]
    dsimp only [m,g]
    exact_mod_cast (Nat.lt_mul_div_succ ((2:ℕ)^u) hn)
  have hDiv : g/(n : ℝ)/g = 1/(n : ℝ) := by field_simp
  have hc0 : 0 ≤ c := div_nonneg (by positivity) hg.le
  have hc1 : c ≤ 1/(n : ℝ) := (div_le_div_of_nonneg_right hmLow hg.le).trans_eq hDiv
  have hRem : 1/(n : ℝ) - c ≤ 1/g := by
    have h := div_lt_div_of_pos_right hmHigh hg
    rw [add_div, hDiv] at h
    linarith
  rw [truncatedStart, if_neg hOne]
  change A*c ∈ Set.Icc (0 : ℝ) 1 ∧ |A*c-A/(n : ℝ)| ≤ 1/g
  constructor
  · exact ⟨mul_nonneg hA.1 hc0, by
      simpa using mul_le_mul hA.2 (hc1.trans (div_le_self zero_le_one hn1)) hc0 zero_le_one⟩
  · rw [show A*c-A/(n : ℝ) = -(A*(1/(n : ℝ)-c)) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg hA.1 (sub_nonneg.mpr hc1))]
    simpa using mul_le_mul hA.2 hRem (sub_nonneg.mpr hc1) zero_le_one

/-- Repeat the same real register transition with fixed rational group
parameters. The count is supplied by the initialized digit program. -/
noncomputable def realLoop {p : ℕ} (L : RoundLayout p) (u : ℕ) : ℕ → Vec p → Vec p
  | 0, v => v
  | j+1, v => realRound L u (realLoop L u j v)

/-- Every completed prefix preserves the input readings and cleared workspace.
The two errors are compared with the same ideal F.5 prefix. -/
theorem realLoop_spec {p : ℕ} (L : RoundLayout p) (u : ℕ) (v : Vec p)
    (B target : ℝ) (hB : B ∈ Set.Icc 0 1) (ht : target ∈ Set.Icc 0 (1/2))
    (h0 : v (L 0) = 1) (hx : v (L 3) ∈ Set.Icc (0 : ℝ) 1)
    (hy : v (L 4) ∈ Set.Icc (0 : ℝ) 1)
    (hclean : ∀ j : Fin 17, 5 ≤ j.val → v (L j) = 0)
    (hex : |v (L 3) - exactX B 0| ≤ dyadic u)
    (hey : |v (L 4) - exactY B target 0| ≤ dyadic u) (j : ℕ) :
    let out := realLoop L u j v
    (∀ i : Fin 17, i.val ≤ 2 → out (L i) = v (L i)) ∧
      (∀ i : Fin 17, 5 ≤ i.val → out (L i) = 0) ∧
      out (L 3) ∈ Set.Icc (0 : ℝ) 1 ∧ out (L 4) ∈ Set.Icc (0 : ℝ) 1 ∧
      |out (L 3) - exactX B j| ≤ (4 : ℝ)^j * dyadic u ∧
      |out (L 4) - exactY B target j| ≤ (4 : ℝ)^j * dyadic u := by
  induction j with
  | zero =>
    simpa only [realLoop, pow_zero, one_mul] using
      (show (∀ i : Fin 17, i.val ≤ 2 → v (L i) = v (L i)) ∧
        (∀ i : Fin 17, 5 ≤ i.val → v (L i) = 0) ∧ _ from
        ⟨fun _ _ => rfl, hclean, hx, hy, hex, hey⟩)
  | succ j ih =>
    let old := realLoop L u j v
    obtain ⟨keep, _, hxb, hyb, hxe, hye⟩ := ih
    have hOld : old (L 0) = 1 := (keep 0 (by decide)).trans h0
    obtain ⟨hX, hY, hKeep, hClear, hNewX, hNewY, hSq, hMul⟩ :=
      realRound_spec L u old hOld hxb hyb
    have hHalf : (1/2 : ℝ)^u = dyadic u := by simp [dyadic]
    rw [hHalf] at hSq hMul
    have hIdeal := exact_box hB ht j
    have hNext := (exact_box hB ht (j+1)).2
    have hEq := exact_step B target j
    rw [hEq.2] at hNext
    have hErrors := F4ClippedRatio.round_error hxb hIdeal.1 hIdeal.2 hNext hxe hye hSq hMul
    refine ⟨fun i hi => (hKeep i hi).trans (keep i hi), hClear, hNewX, hNewY, ?_, ?_⟩
    · change |realRound L u old (L 3) - exactX B (j+1)| ≤ _
      rw [hX, hEq.1]
      exact hErrors.1.trans (growth_bound u j)
    · change |realRound L u old (L 4) - exactY B target (j+1)| ≤ _
      rw [hY, hEq.2]
      exact hErrors.2.trans (growth_bound u j)

/-- Normalized coordinates outside the installed loop layout are kept. -/
theorem realLoop_keeps_outside {p : ℕ} (L : RoundLayout p) (u j : ℕ) (v : Vec p)
    (i : Fin p) (hi : ∀ k : Fin 17, i ≠ L k) :
    realLoop L u j v i = v i := by
  induction j with
  | zero => rfl
  | succ j ih => exact (realRound_keeps_outside L u _ i hi).trans ih

/-- Compose the actual divider and port consumption with the real register loop. -/
noncomputable def run {p : ℕ} (D : ReturnSlots.Layout p) (L : RoundLayout p)
    (n b t : List Bool) (tail : F4ReciprocalBitStream.Records) (v : Vec p) : Option (Vec p) :=
  (prepare D L n b t tail v).map fun s => realLoop L s.bits s.rounds s.registers

/-- F.4 at the real register boundary. The caller supplies the saved readings
on the same ordinary entry vector and the corresponding framed input records. -/
theorem run_spec {p : ℕ} (D : ReturnSlots.Layout p) (L : RoundLayout p)
    (n b t : List Bool) (tail : F4ReciprocalBitStream.Records) (v : Vec p)
    (hn : 0 < F4ReciprocalBitStream.valueLE n.reverse)
    (hh : v (DivisionConsumer.h D) = 1)
    (hA : v (DivisionConsumer.obsA D) ∈ Set.Icc (0 : ℝ) 1)
    (hB : v (DivisionConsumer.obsB D) ∈ Set.Icc (0 : ℝ) 1)
    (hAnchor : dyadic (F4ReciprocalBitStream.valueLE b.reverse) ≤ v (DivisionConsumer.obsB D))
    (hTarget : v (DivisionConsumer.obsA D) /
      ((F4ReciprocalBitStream.valueLE n.reverse : ℝ) * v (DivisionConsumer.obsB D))
        ∈ Set.Icc (0 : ℝ) (1/2)) :
    let A := v (DivisionConsumer.obsA D)
    let B := v (DivisionConsumer.obsB D)
    let target := A / ((F4ReciprocalBitStream.valueLE n.reverse : ℝ) * B)
    ∃ out, run D L n b t tail v = some out ∧ out (L 0) = 1 ∧
      out (L 1) = A ∧ out (L 2) = B ∧
      out (L 3) ∈ Set.Icc (0 : ℝ) 1 ∧ out (L 4) ∈ Set.Icc (0 : ℝ) 1 ∧
      (∀ j : Fin 17, 5 ≤ j.val → out (L j) = 0) ∧
      |out (L 4) - target| < dyadic (F4ReciprocalBitStream.valueLE t.reverse) := by
  let N := F4ReciprocalBitStream.valueLE n.reverse
  let anchor := F4ReciprocalBitStream.valueLE b.reverse
  let T := F4ReciprocalBitStream.valueLE t.reverse
  let A := v (DivisionConsumer.obsA D)
  let B := v (DivisionConsumer.obsB D)
  let target := A / ((N : ℝ) * B)
  let u := workBits N anchor T
  obtain ⟨s, hInit, hRounds, hBits, hH, hRA, hRB, hX, hY, hClean⟩ :=
    initialize_spec D L n b t tail v hn hh hA
  have hBpos : 0 < B := lt_of_lt_of_le (by unfold dyadic; positivity) hAnchor
  have hx : s.registers (L 3) ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hX]
    exact ⟨sub_nonneg.mpr hB.2, by linarith [hB.1]⟩
  have hex : |s.registers (L 3) - exactX B 0| ≤ dyadic u := by
    rw [hX, exactX_zero B]
    change |1-B-(1-B)| ≤ _
    rw [sub_self, abs_zero]
    unfold dyadic
    positivity
  obtain ⟨hy, hE⟩ := truncatedStart_bounds N u A hn hA
  have hInitY : s.registers (L 4) = truncatedStart N u A := by rw [hY, hBits]
  have hey : |s.registers (L 4) - exactY B target 0| ≤ dyadic u := by
    rw [hInitY, exactY_zero N A B hn hBpos]
    exact hE
  let out := realLoop L u (rounds anchor T) s.registers
  obtain ⟨hKeep, hClear, hxOut, hyOut, _, hBound⟩ :=
    realLoop_spec L u s.registers B target hB hTarget hH hx (hInitY.symm ▸ hy) hClean hex hey
      (rounds anchor T)
  refine ⟨out, ?_, (hKeep 0 (by decide)).trans hH, (hKeep 1 (by decide)).trans hRA,
    (hKeep 2 (by decide)).trans hRB, hxOut, hyOut, hClear,
    finish_error N anchor T hB hAnchor hTarget hBound⟩
  rw [run, hInit]
  change some (realLoop L s.bits s.rounds s.registers) = some out
  simp only [hRounds, hBits, out, u, anchor, T, N]


/-- A concrete irrational reading is accepted in the direct-A branch. -/
example {p : ℕ} (D : ReturnSlots.Layout p) (L : RoundLayout p)
    (tail : F4ReciprocalBitStream.Records) (v : Vec p)
    (hh : v (DivisionConsumer.h D) = 1)
    (hA : v (DivisionConsumer.obsA D) = Real.sqrt 2 / 4)
    (hB : v (DivisionConsumer.obsB D) = 1) :
    ∃ out, run D L [true] [] [] tail v = some out ∧
      |out (L 4) - Real.sqrt 2 / 4| < 1 := by
  have hs := Real.sqrt_nonneg (2 : ℝ)
  have hs2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hbnd : Real.sqrt (2 : ℝ) ≤ 2 := by nlinarith
  have hAb : v (DivisionConsumer.obsA D) ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hA]
    exact ⟨by linarith, by linarith⟩
  have hBb : v (DivisionConsumer.obsB D) ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hB]
    exact ⟨zero_le_one, le_rfl⟩
  have ht : v (DivisionConsumer.obsA D) /
      ((F4ReciprocalBitStream.valueLE [true].reverse : ℝ) * v (DivisionConsumer.obsB D))
        ∈ Set.Icc (0 : ℝ) (1/2) := by
    norm_num [hA, hB, F4ReciprocalBitStream.valueLE]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨out, hr, _, _, _, _, _, _, he⟩ :=
    run_spec D L [true] [] [] tail v (by decide) hh hAb hBb
      (by norm_num [dyadic, hB, F4ReciprocalBitStream.valueLE]) ht
  refine ⟨out, hr, ?_⟩
  simpa [dyadic, hA, hB, F4ReciprocalBitStream.valueLE] using he

/-- The length-three example uses genuine reciprocal digits at the anchor
boundary, with the target ratio one third. -/
example {p : ℕ} (D : ReturnSlots.Layout p) (L : RoundLayout p)
    (tail : F4ReciprocalBitStream.Records) (v : Vec p)
    (hh : v (DivisionConsumer.h D) = 1)
    (hA : v (DivisionConsumer.obsA D) = 1/4)
    (hB : v (DivisionConsumer.obsB D) = 1/4) :
    ∃ out, run D L [true,true] [true,false] [] tail v = some out ∧
      (∀ i : Fin 17, 5 ≤ i.val → out (L i) = 0) ∧ |out (L 4) - 1/3| < 1 := by
  obtain ⟨out, hr, _, _, _, _, _, hc, he⟩ :=
    run_spec D L [true,true] [true,false] [] tail v (by decide) hh
      (by norm_num [hA, Set.mem_Icc]) (by norm_num [hB, Set.mem_Icc])
      (by norm_num [dyadic, hB, F4ReciprocalBitStream.valueLE])
      (by norm_num [hA, hB, F4ReciprocalBitStream.valueLE, Set.mem_Icc])
  refine ⟨out, hr, hc, ?_⟩
  have he' : |out (L 4) - (1/4 : ℝ)/(3*(1/4))| < 1 := by
    simpa [dyadic, hA, hB, F4ReciprocalBitStream.valueLE] using he
  rw [show (1/4 : ℝ)/(3*(1/4)) = 1/3 by norm_num] at he'
  exact he'


end Coconut.F4RealRatioLoop
