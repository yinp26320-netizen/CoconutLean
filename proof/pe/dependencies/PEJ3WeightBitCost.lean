import PEJ3PhysicalWeightStream
import PEJ3ScoreWidth
import PEJ3BitMultiply
import PEJ3SignedCompare

/-! Intermediate sizes and Boolean arithmetic charges for the J.2 weight
computation. The production replay uses packed integers. The Boolean
replay starts with explicit words and metatheoretic scan counters. -/

namespace CoconutDecember.PEJ3WeightBitCost

/-- A prefix of the actual sought Horner scan. The seed is the first
retained coefficient and does not count as a Horner step. -/
def hornerPrefix (a : Int) (D M m t : Nat) : Int :=
  match (PEJ3WeightHornerMeter.seek (M-m) (PEJ3WeightHornerMeter.table D M)).1 with
  | [] => 0
  | c :: cs => (PEJ3WeightHornerMeter.scanFrom a c (cs.take t)).1

private theorem horner_table_at (D M i : Nat)
    (hi : i < (PEJ3WeightHornerMeter.table D M).length) :
    (PEJ3WeightHornerMeter.table D M)[i] = PEJ3Horner.seed D M i := by
  have hiM : i ≤ M := by simpa only [PEJ3WeightHornerMeter.table_length, Nat.lt_succ_iff] using hi
  have h := PEJ3WeightHornerMeter.table_entry D M i hiM
  rwa [List.getElem?_eq_getElem hi, Option.some.injEq] at h

private theorem horner_scanFrom_snoc (a seed c : Int) (cs : List Int) :
    (PEJ3WeightHornerMeter.scanFrom a seed (cs ++ [c])).1 =
      a * (PEJ3WeightHornerMeter.scanFrom a seed cs).1 + c := by
  induction cs generalizing seed with
  | nil => rfl
  | cons d cs ih => exact ih (a * seed + d)

private theorem horner_step_coefficient (a : Int) (D M m t : Nat) (hm : m ≤ M) :
    (PEJ3Horner.steps a D M m t).1 = PEJ3Horner.seed D M (M-m+t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have he : M-(M-m+t) = m-t := by omega
    change (D : Int) * (m-t : Nat) * (PEJ3Horner.steps a D M m t).1 =
      (D : Int) * (M-(M-m+t) : Nat) * PEJ3Horner.seed D M (M-m+t)
    rw [he, ih]

theorem hornerPrefix_eq_steps (a : Int) (D M m t : Nat) (hm : m ≤ M) (ht : t ≤ m) :
    hornerPrefix a D M m t = (PEJ3Horner.steps a D M m t).2 := by
  let coeffs := PEJ3WeightHornerMeter.table D M
  let skip := M-m
  have hs : skip < coeffs.length := by
    dsimp only [skip, coeffs]
    rw [PEJ3WeightHornerMeter.table_length]
    omega
  have hSeek : (PEJ3WeightHornerMeter.seek skip coeffs).1 =
      PEJ3Horner.seed D M skip :: coeffs.drop (skip+1) := by
    rw [PEJ3WeightHornerMeter.seek_value, List.drop_eq_getElem_cons hs, horner_table_at]
  unfold hornerPrefix
  change (match (PEJ3WeightHornerMeter.seek skip coeffs).1 with
    | [] => 0
    | c :: cs => (PEJ3WeightHornerMeter.scanFrom a c (cs.take t)).1) = _
  rw [hSeek]
  let tail := coeffs.drop (skip+1)
  change (PEJ3WeightHornerMeter.scanFrom a (PEJ3Horner.seed D M skip) (tail.take t)).1 = _
  have hLength : tail.length = m := by
    dsimp only [tail, coeffs, skip]
    rw [List.length_drop, PEJ3WeightHornerMeter.table_length]
    omega
  induction t with
  | zero => rfl
  | succ t ih =>
    have hi : t < tail.length := by omega
    rw [List.take_succ_eq_append_getElem hi, horner_scanFrom_snoc, ih (by omega)]
    have hc : tail[t] = PEJ3Horner.seed D M (skip+1+t) := by
      change (coeffs.drop (skip+1))[t] = _
      rw [List.getElem_drop, horner_table_at]
    have he : skip+1+t = (M-m+t)+1 := by dsimp only [skip]; omega
    have hgap : M-(M-m+t) = m-t := by omega
    rw [hc, he, PEJ3Horner.seed, hgap, ← horner_step_coefficient a D M m t hm]
    rfl

theorem hornerPrefix_full_eq (a : Int) (D M m : Nat) (hm : m ≤ M) :
    hornerPrefix a D M m m =
      (PEJ3WeightHornerMeter.fromTable a (M-m) (PEJ3WeightHornerMeter.table D M)).1 := by
  rw [hornerPrefix_eq_steps a D M m m hm le_rfl, PEJ3WeightHornerMeter.fromTable_eq a D M m hm]
  rfl

private theorem horner_power_budget (L M t e : Nat) (ht : t ≤ M) (he : e ≤ M) :
    (t+1)*(((2 : Nat)^L)^e * M.factorial) ≤ 2^PEJ3TaylorBits.prefixBits L M := by
  have hCount : t+1 ≤ 2^Nat.clog 2 (M+1) :=
    (Nat.succ_le_succ ht).trans (Nat.le_pow_clog (by decide) _)
  have hDen := PEJ3TaylorBits.commonDen_width (D := (2 : Nat)^L) le_rfl M
  have hExp : (((2 : Nat)^L)^e * M.factorial) ≤ 2^PEJ3TaylorBits.denominatorBits L M := by
    have hp := Nat.pow_le_pow_right (show 0 < (2 : Nat)^L by positivity) he
    exact (Nat.mul_le_mul_right M.factorial hp).trans hDen
  calc
    _ ≤ 2^Nat.clog 2 (M+1) * 2^PEJ3TaylorBits.denominatorBits L M := Nat.mul_le_mul hCount hExp
    _ = _ := by rw [PEJ3TaylorBits.prefixBits, pow_add, Nat.mul_comm]

theorem horner_trace_width (a : Int) (D M m t L : Nat) (hm : m ≤ M) (ht : t ≤ m)
    (ha : a.natAbs ≤ 2^L) (hD : D ≤ 2^L) :
    let acc := hornerPrefix a D M m t
    acc.natAbs ≤ 2^PEJ3TaylorBits.prefixBits L M ∧
      (t < m → (a*acc).natAbs ≤ 2^PEJ3TaylorBits.prefixBits L M) := by
  dsimp only
  rw [hornerPrefix_eq_steps a D M m t hm ht]
  have hStep := PEJ3Horner.steps_bound a D M m t (2^L) ha hD hm ht
  refine ⟨hStep.trans (horner_power_budget L M t _ (ht.trans hm) (by omega)), ?_⟩
  intro hnext
  rw [Int.natAbs_mul]
  calc
    _ ≤ 2^L * ((t+1)*(((2 : Nat)^L)^(M-(m-t)) * M.factorial)) :=
      Nat.mul_le_mul ha hStep
    _ = (t+1)*(((2 : Nat)^L)^(M-(m-t)+1) * M.factorial) := by rw [pow_succ]; ac_rfl
    _ ≤ _ := horner_power_budget L M t _ (ht.trans hm) (by omega)

#print axioms hornerPrefix_eq_steps
#print axioms hornerPrefix_full_eq
#print axioms horner_trace_width

private theorem factor_width {D L M u : ℕ} (hD : D ≤ 2^L) (hu : u ≤ M+1) :
    D*u ≤ 2^(L + Nat.clog 2 (M+1)) := by
  rw [pow_add]
  exact Nat.mul_le_mul hD (hu.trans (Nat.le_pow_clog (by decide : 1 < 2) _))

/-- The list entries expose both sides of the production recurrence.
Its first product uses the short exponent. Both products, the input
coefficient and the shared denominator fit the denominator exponent. -/
theorem table_step_width {D M L i : ℕ} (hD : 0 < D) (hbits : D ≤ 2^L) (hi : i < M) :
    let c := PEJ3Horner.seed D M i
    let short := (D : ℤ) * ((M-i : ℕ) : ℤ)
    let next := short*c
    let coeffs := PEJ3WeightHornerMeter.table D M
    let B := PEJ3TaylorBits.denominatorBits L M
    coeffs[i]? = some c ∧ coeffs[i+1]? = some next ∧
      short.natAbs ≤ 2^(L + Nat.clog 2 (M+1)) ∧
      c.natAbs ≤ 2^B ∧ next.natAbs ≤ 2^B ∧ short.natAbs ≤ 2^B ∧
      PEJ3WeightWords.tableDenominator coeffs ≤ 2^B := by
  let c := PEJ3Horner.seed D M i
  let short := (D : ℤ) * ((M-i : ℕ) : ℤ)
  let next := short*c
  let coeffs := PEJ3WeightHornerMeter.table D M
  let S := L + Nat.clog 2 (M+1)
  let B := PEJ3TaylorBits.denominatorBits L M
  have hc : coeffs[i]? = some c := PEJ3WeightHornerMeter.table_entry D M i hi.le
  have hnext : coeffs[i+1]? = some next := PEJ3WeightHornerMeter.table_entry D M (i+1) hi
  have hshort : short.natAbs ≤ 2^S := by
    simp only [S, short, Int.natAbs_mul, Int.natAbs_natCast]
    exact factor_width hbits (show M-i ≤ M+1 by omega)
  have hSB : S ≤ B := by
    change S ≤ S*M
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left S (show 1 ≤ M by omega)
  have hden : PEJ3WeightWords.tableDenominator coeffs ≤ 2^B := by
    rw [PEJ3WeightWords.tableDenominator_eq]
    exact PEJ3TaylorBits.commonDen_width hbits M
  exact ⟨hc, hnext, hshort,
    PEJ3WeightHornerMeter.table_word_width hD hbits (List.mem_of_getElem? hc),
    PEJ3WeightHornerMeter.table_word_width hD hbits (List.mem_of_getElem? hnext),
    hshort.trans (Nat.pow_le_pow_right (by decide) hSB), hden⟩

/-- The strict cutoff compares against a short signed integer on the
same score denominator. -/
theorem cutoff_width {b D M L : ℕ} (hbits : D ≤ 2^L) (hM : 6*b+2 ≤ M) :
    ((-(b : ℤ)) * (D : ℤ)).natAbs ≤ 2^(L + Nat.clog 2 (M+1)) := by
  simp only [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast, Nat.mul_comm b D]
  exact factor_width hbits (show b ≤ M+1 by omega)

#print axioms table_step_width
#print axioms cutoff_width

open PEJ3ScoreBitInput (SignedWord decodeSigned)

/-- The score supplies the multiplier cells of the shift-and-add pass. -/
def hornerProduct (acc score : SignedWord) : SignedWord :=
  (Bool.xor acc.1 score.1, PEJ3BitMultiply.mul acc.2 score.2)

def hornerStep (acc score coeff : SignedWord) : SignedWord :=
  let product := hornerProduct acc score
  PEJ3SignedSubtract.sub product.1 product.2 (!coeff.1) coeff.2

/-- Charge the multiplication, the signed add via subtraction, and one
Boolean operation for each of the two sign transformations. The
subtraction meter already charges its sign dispatch. -/
def hornerStepScans (acc score coeff : SignedWord) : ℕ :=
  let product := hornerProduct acc score
  PEJ3BitMultiply.mulScans acc.2 score.2 +
    (PEJ3SignedSubtract.scans product.1 product.2 (!coeff.1) coeff.2 + 2)

/-- The sign choice also works when one operand is a padded zero. -/
theorem horner_product_value (acc score : SignedWord) :
    decodeSigned (hornerProduct acc score) = decodeSigned acc * decodeSigned score := by
  obtain ⟨an, ab⟩ := acc
  obtain ⟨sn, sb⟩ := score
  cases an <;> cases sn <;>
    simp [hornerProduct, Bool.xor, decodeSigned, PEJ3BitDivision.signedWord,
      PEJ3BitMultiply.mul_value]

private theorem decode_flip (word : SignedWord) :
    decodeSigned (!word.1, word.2) = -decodeSigned word := by
  obtain ⟨negative, bits⟩ := word
  cases negative <;> simp [decodeSigned, PEJ3BitDivision.signedWord]

theorem horner_step_value (acc score coeff : SignedWord) :
    decodeSigned (hornerStep acc score coeff) =
      decodeSigned acc * decodeSigned score + decodeSigned coeff := by
  let product := hornerProduct acc score
  have h := (PEJ3SignedSubtract.sub_spec product.1 product.2 (!coeff.1) coeff.2).1
  change decodeSigned (hornerStep acc score coeff) =
    decodeSigned (hornerProduct acc score) - decodeSigned (!coeff.1, coeff.2) at h
  rw [horner_product_value, decode_flip, sub_neg_eq_add] at h
  exact h

theorem horner_product_length_le (acc score : SignedWord) :
    (hornerProduct acc score).2.length ≤ acc.2.length + 2*score.2.length :=
  PEJ3BitMultiply.mul_length_le acc.2 score.2

private theorem product_max_width (acc score coeff : SignedWord) :
    max (hornerProduct acc score).2.length coeff.2.length ≤
      max (acc.2.length + 2*score.2.length) coeff.2.length :=
  Nat.max_le.mpr ⟨(horner_product_length_le acc score).trans (Nat.le_max_left _ _),
    Nat.le_max_right _ _⟩

theorem horner_step_length_le (acc score coeff : SignedWord) :
    (hornerStep acc score coeff).2.length ≤
      max (acc.2.length + 2*score.2.length) coeff.2.length + 1 := by
  let product := hornerProduct acc score
  exact (PEJ3SignedSubtract.sub_spec product.1 product.2 (!coeff.1) coeff.2).2.1.trans
    (Nat.add_le_add_right (product_max_width acc score coeff) 1)

/-- The rectangle is controlled by score width, not the accumulator
width. The linear term covers the signed coefficient addition. -/
theorem horner_step_bit_scans (acc score coeff : SignedWord) :
    hornerStepScans acc score coeff ≤
      score.2.length * (acc.2.length + 2*score.2.length + 4) +
        (3*max (acc.2.length + 2*score.2.length) coeff.2.length + 4) := by
  let product := hornerProduct acc score
  have hsub := (PEJ3SignedSubtract.sub_spec product.1 product.2 (!coeff.1) coeff.2).2.2
  have hwide := Nat.mul_le_mul_left 3 (product_max_width acc score coeff)
  exact Nat.add_le_add (PEJ3BitMultiply.mul_scans_le acc.2 score.2)
    ((Nat.add_le_add_right hsub 2).trans (Nat.add_le_add_right hwide 4))

#print axioms horner_product_value
#print axioms horner_step_value
#print axioms horner_product_length_le
#print axioms horner_step_length_le
#print axioms horner_step_bit_scans

/-- Replay both coefficient multiplications on Boolean words. The
short product is used as the multiplier in the second pass. -/
def tableStepBits (d k c : List Bool) : List Bool × List Bool :=
  let short := PEJ3BitMultiply.mul d k
  (short, PEJ3BitMultiply.mul c short)

/-- Sum the modeled Boolean scans of the two multiplication passes. -/
def tableStepBitScans (d k c : List Bool) : Nat :=
  PEJ3BitMultiply.mulScans d k + PEJ3BitMultiply.mulScans c (PEJ3BitMultiply.mul d k)

theorem tableStepBits_spec (d k c : List Bool) :
    let out := tableStepBits d k c
    let s := d.length+2*k.length
    PEJ3BitSubtract.value out.1 = PEJ3BitSubtract.value d * PEJ3BitSubtract.value k ∧
      PEJ3BitSubtract.value out.2 =
        PEJ3BitSubtract.value d * PEJ3BitSubtract.value k * PEJ3BitSubtract.value c ∧
      out.1.length ≤ s ∧ out.2.length ≤ c.length+2*s ∧
      tableStepBitScans d k c ≤ k.length*(s+4) + s*(c.length+2*s+4) := by
  let short := PEJ3BitMultiply.mul d k
  let next := PEJ3BitMultiply.mul c short
  let s := d.length+2*k.length
  obtain ⟨hshort, hl, hs⟩ := PEJ3BitMultiply.mul_spec d k
  obtain ⟨hnext, hnl, hns⟩ := PEJ3BitMultiply.mul_spec c short
  have hshortWidth : short.length ≤ s := hl
  change PEJ3BitSubtract.value short = PEJ3BitSubtract.value d * PEJ3BitSubtract.value k at hshort
  change PEJ3BitSubtract.value next = PEJ3BitSubtract.value c * PEJ3BitSubtract.value short at hnext
  have hnextValue : PEJ3BitSubtract.value next =
      PEJ3BitSubtract.value d * PEJ3BitSubtract.value k * PEJ3BitSubtract.value c := by
    rw [hnext, hshort, Nat.mul_comm]
  have hnextLength : next.length ≤ c.length+2*s :=
    hnl.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hshortWidth) c.length)
  have hnextScans : PEJ3BitMultiply.mulScans c short ≤ s*(c.length+2*s+4) :=
    hns.trans (Nat.mul_le_mul hshortWidth (by omega))
  exact ⟨hshort, hnextValue, hshortWidth, hnextLength, Nat.add_le_add hs hnextScans⟩

/-- The supplied coefficient operands are canonical, so their magnitude
exponents give list lengths. The intermediate product may retain high
zeros. Its full output length is carried into the second scan bound. -/
theorem tableStepBits_width (d k c : List Bool) (L M : Nat)
    (hdCan : PEJ3BinaryWidths.Canonical d) (hkCan : PEJ3BinaryWidths.Canonical k)
    (hcCan : PEJ3BinaryWidths.Canonical c)
    (hd : PEJ3BitSubtract.value d ≤ 2^L) (hk : PEJ3BitSubtract.value k ≤ M+1)
    (hc : PEJ3BitSubtract.value c ≤ 2^(PEJ3TaylorBits.denominatorBits L M)) :
    let out := tableStepBits d k c
    let K := Nat.clog 2 (M+1)+1
    let B := PEJ3TaylorBits.denominatorBits L M+1
    let S := L+1+2*K
    out.1.length ≤ S ∧ out.2.length ≤ B+2*S ∧
      tableStepBitScans d k c ≤ K*(S+4) + S*(B+2*S+4) := by
  let K := Nat.clog 2 (M+1)+1
  let B := PEJ3TaylorBits.denominatorBits L M+1
  let S := L+1+2*K
  let s := d.length+2*k.length
  have hdLen := PEJ3BinaryWidths.length_le_of_value_le_pow hdCan hd
  have hkLen : k.length ≤ K := PEJ3BinaryWidths.length_le_of_value_le_pow hkCan
    (hk.trans (Nat.le_pow_clog (by decide : 1<2) _))
  have hcLen : c.length ≤ B := PEJ3BinaryWidths.length_le_of_value_le_pow hcCan hc
  have hs : s ≤ S := by
    change d.length+2*k.length ≤ L+1+2*K
    omega
  obtain ⟨_, _, hlen, hnext, hscans⟩ := tableStepBits_spec d k c
  exact ⟨hlen.trans hs, hnext.trans (by omega),
    hscans.trans (Nat.add_le_add (Nat.mul_le_mul hkLen (by omega))
      (Nat.mul_le_mul hs (by omega)))⟩

#print axioms tableStepBits_spec
#print axioms tableStepBits_width

open PEJ3BinaryWidths (Canonical value_append)
open PEJ3BitSubtract (value digit)

private def trimLowBit (bit : Bool) (high : List Bool) : List Bool :=
  if bit || !high.isEmpty then bit :: high else []

/-- Trim the high zero suffix of a little-endian word. Each input bit
contributes one visit, whether it is retained or discarded. -/
def trimBitsMeter : List Bool → List Bool × Nat
  | [] => ([], 0)
  | bit :: rest =>
    let (high, visits) := trimBitsMeter rest
    (trimLowBit bit high, visits+1)

def trimBits (bits : List Bool) : List Bool := (trimBitsMeter bits).1

def trimBitsScans (bits : List Bool) : Nat := (trimBitsMeter bits).2

private theorem trimBitsMeter_shape (bits : List Bool) :
    let result := trimBitsMeter bits
    Canonical result.1 ∧ result.2 = bits.length ∧
      ∃ removed : Nat, bits = result.1 ++ List.replicate removed false := by
  induction bits with
  | nil => exact ⟨Or.inl rfl, rfl, 0, rfl⟩
  | cons bit rest ih =>
    rcases hm : trimBitsMeter rest with ⟨high, visits⟩
    rw [hm] at ih
    change Canonical high ∧ visits = rest.length ∧
      ∃ removed : Nat, rest = high ++ List.replicate removed false at ih
    obtain ⟨hc, hv, removed, hs⟩ := ih
    simp only [trimBitsMeter, hm, List.length_cons]
    have hcounters : visits+1 = rest.length+1 := congrArg (· + 1) hv
    rcases hc with hempty | ⟨low, hlow⟩
    · subst high
      cases bit
      · exact ⟨Or.inl rfl, hcounters, removed+1, by
          simpa [trimLowBit, List.replicate_succ] using congrArg (List.cons false) hs⟩
      · exact ⟨Or.inr ⟨[], rfl⟩, hcounters, removed, by
          simpa [trimLowBit] using congrArg (List.cons true) hs⟩
    · subst high
      have hnotempty : (low ++ [true]).isEmpty = false := by cases low <;> rfl
      simp only [trimLowBit, hnotempty, Bool.not_false, Bool.or_true, if_true]
      exact ⟨Or.inr ⟨bit :: low, rfl⟩, hcounters, removed, by
        simpa only [List.cons_append] using congrArg (List.cons bit) hs⟩

/-- The discarded cells form exactly a suffix of high zeros. -/
theorem trimBits_suffix (bits : List Bool) :
    ∃ removed : Nat, bits = trimBits bits ++ List.replicate removed false :=
  (trimBitsMeter_shape bits).2.2

private theorem zeroSuffix_value (n : Nat) : value (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, value, digit, ih]

theorem trimBits_spec (bits : List Bool) :
    value (trimBits bits) = value bits ∧ Canonical (trimBits bits) ∧
      (trimBits bits).length ≤ bits.length ∧ trimBitsScans bits = bits.length := by
  have ⟨hc, hv, _⟩ := trimBitsMeter_shape bits
  obtain ⟨removed, hs⟩ := trimBits_suffix bits
  have hn : value bits = value (trimBits bits) := calc
    value bits = value (trimBits bits ++ List.replicate removed false) := congrArg value hs
    _ = value (trimBits bits) := by rw [value_append, zeroSuffix_value, Nat.mul_zero, Nat.add_zero]
  have hlen : bits.length = (trimBits bits).length + removed := by
    simpa only [List.length_append, List.length_replicate] using congrArg List.length hs
  exact ⟨hn.symm, hc, by omega, hv⟩

private theorem decode_abs (word : SignedWord) : (decodeSigned word).natAbs = value word.2 := by
  rcases word with ⟨negative, bits⟩
  cases negative <;> simp [decodeSigned, PEJ3BitDivision.signedWord]

/-- Keep the same numerical result while removing high zero magnitude
cells before the accumulator is used by the next stage. -/
def normalizedStep (acc score coeff : SignedWord) : SignedWord :=
  let result := hornerStep acc score coeff
  (result.1, trimBits result.2)

theorem normalizedStep_value (acc score coeff : SignedWord) :
    decodeSigned (normalizedStep acc score coeff) =
      decodeSigned score * decodeSigned acc + decodeSigned coeff := by
  have htrim := (trimBits_spec (hornerStep acc score coeff).2).1
  calc
    _ = decodeSigned (hornerStep acc score coeff) := by
      simp only [normalizedStep, decodeSigned, PEJ3BitDivision.signedWord, htrim]
    _ = _ := by rw [horner_step_value, Int.mul_comm]

/-- Run the Boolean Horner loop on already supplied score and coefficient
words. The normalization pass is part of the executable data path. -/
def scanBits (score : SignedWord) : SignedWord → List SignedWord → SignedWord
  | acc, [] => acc
  | acc, coeff :: rest => scanBits score (normalizedStep acc score coeff) rest

def scanBitsScans (score : SignedWord) : SignedWord → List SignedWord → Nat
  | _, [] => 0
  | acc, coeff :: rest =>
    hornerStepScans acc score coeff + trimBitsScans (hornerStep acc score coeff).2 +
      scanBitsScans score (normalizedStep acc score coeff) rest

theorem scanBits_decode (score acc : SignedWord) (coeffs : List SignedWord) :
    decodeSigned (scanBits score acc coeffs) =
      (PEJ3WeightHornerMeter.scanFrom (decodeSigned score) (decodeSigned acc)
        (coeffs.map decodeSigned)).1 := by
  induction coeffs generalizing acc with
  | nil => rfl
  | cons c cs ih =>
    rw [scanBits, ih, normalizedStep_value]
    rfl

/-- Rectangular shift-and-add, signed addition and one high-zero trim. -/
def stageBudget (short long : Nat) : Nat :=
  let wide := long + 2*short
  short*(wide+4) + (4*wide+5)

private theorem stageScans_le (acc score coeff : SignedWord) {short long : Nat}
    (hs : score.2.length ≤ short) (ha : acc.2.length ≤ long) (hc : coeff.2.length ≤ long) :
    hornerStepScans acc score coeff + trimBitsScans (hornerStep acc score coeff).2 ≤
      stageBudget short long := by
  have hw : max (acc.2.length+2*score.2.length) coeff.2.length ≤ long+2*short := by omega
  have hm : score.2.length*(acc.2.length+2*score.2.length+4) ≤ short*(long+2*short+4) :=
    Nat.mul_le_mul hs (by omega)
  have hsub := horner_step_bit_scans acc score coeff
  have ht := horner_step_length_le acc score coeff
  rw [(trimBits_spec (hornerStep acc score coeff).2).2.2.2]
  dsimp only [stageBudget]
  omega

/-- The signed accumulator starts canonical and stays canonical after
each step. A bound on every matching packed prefix supplies its word
length without charging a packed re-encoding in the loop. -/
theorem scanBitsScans_le (score acc : SignedWord) (coeffs : List SignedWord) (short H : Nat)
    (hs : score.2.length ≤ short) (ha : Canonical acc.2)
    (hc : ∀ c ∈ coeffs, c.2.length ≤ H+1)
    (hPrefix : ∀ t ≤ coeffs.length,
      (PEJ3WeightHornerMeter.scanFrom (decodeSigned score) (decodeSigned acc)
        ((coeffs.take t).map decodeSigned)).1.natAbs ≤ 2^H) :
    scanBitsScans score acc coeffs ≤ coeffs.length * stageBudget short (H+1) := by
  induction coeffs generalizing acc with
  | nil => simp [scanBitsScans]
  | cons c cs ih =>
    have h0 : (decodeSigned acc).natAbs ≤ 2^H := hPrefix 0 (Nat.zero_le _)
    have hwidth : acc.2.length ≤ H+1 := by
      apply PEJ3BinaryWidths.length_le_of_value_le_pow ha
      rwa [← decode_abs]
    have hstep := stageScans_le acc score c hs hwidth (hc c (List.mem_cons_self ..))
    have hnext : Canonical (normalizedStep acc score c).2 :=
      (trimBits_spec (hornerStep acc score c).2).2.1
    have htail := ih (normalizedStep acc score c) hnext
      (fun c' hc' => hc c' (List.mem_cons_of_mem _ hc')) (by
        intro t ht
        have hp := hPrefix (t+1) (Nat.succ_le_succ ht)
        rw [normalizedStep_value]
        exact hp)
    simp only [scanBitsScans, List.length_cons, Nat.succ_mul]
    omega

/-- First retained coefficient and tail, taken from the same table and
the same seek as the packed evaluator. This is an input representation
adapter. Its packed-to-bits conversions are outside the scan meter. -/
def retainedBits (D M m : Nat) : SignedWord × List SignedWord :=
  let cs := (PEJ3WeightHornerMeter.seek (M-m) (PEJ3WeightHornerMeter.table D M)).1
  (PEJ3ScoreBitInput.encodeSigned (cs.headD 0), cs.tail.map PEJ3ScoreBitInput.encodeSigned)

private theorem retained_length (D M m : Nat) (hm : m ≤ M) :
    (retainedBits D M m).2.length = m := by
  simp only [retainedBits, PEJ3WeightHornerMeter.seek_value, List.length_map,
    List.length_tail, List.length_drop, PEJ3WeightHornerMeter.table_length]
  omega

/-- The full Boolean loop simulates the result of the production
Horner scan, and its cumulative bit visits are rectangular per stage. -/
theorem retained_horner_bit_budget (a : Int) (D M m L : Nat) (hm : m ≤ M)
    (hD : 0 < D) (hd : D ≤ 2^L) (ha : a.natAbs ≤ 2^L) :
    let score := PEJ3ScoreBitInput.encodeSigned a
    let (seed, coeffs) := retainedBits D M m
    decodeSigned (scanBits score seed coeffs) =
        (PEJ3WeightHornerMeter.fromTable a (M-m) (PEJ3WeightHornerMeter.table D M)).1 ∧
      scanBitsScans score seed coeffs ≤ m * stageBudget (L+1) (PEJ3TaylorBits.prefixBits L M+1) := by
  let cs := (PEJ3WeightHornerMeter.seek (M-m) (PEJ3WeightHornerMeter.table D M)).1
  have hcs : cs.length = m+1 := by
    simp only [cs, PEJ3WeightHornerMeter.seek_value, List.length_drop, PEJ3WeightHornerMeter.table_length]
    omega
  have hprefix (t : Nat) :
      (PEJ3WeightHornerMeter.scanFrom a (cs.headD 0) (cs.tail.take t)).1 =
        hornerPrefix a D M m t := by
    cases he : cs with
    | nil => simp [he] at hcs
    | cons c rest =>
      unfold hornerPrefix
      rw [show (PEJ3WeightHornerMeter.seek (M-m) (PEJ3WeightHornerMeter.table D M)).1 = c :: rest from he]
      rfl
  have hcount := retained_length D M m hm
  dsimp only
  constructor
  · rw [scanBits_decode]
    simp only [retainedBits, PEJ3ScoreBitInput.encodeSigned_value, List.map_map,
      Function.comp_def, List.map_id_fun', id_eq]
    rw [← show cs.tail.take m = cs.tail by
      apply List.take_of_length_le
      rw [List.length_tail, hcs]
      omega, hprefix, hornerPrefix_full_eq a D M m hm]
  · refine (scanBitsScans_le _ _ _ (L+1) (PEJ3TaylorBits.prefixBits L M)
        (PEJ3ScoreBitInput.encodeSigned_length_le a L ha)
        (PEJ3ScoreBitInput.encodeSigned_canonical _) ?_ ?_).trans_eq ?_
    · intro c hc
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hc
      have hz' : z ∈ PEJ3WeightHornerMeter.table D M := by
        apply List.mem_of_mem_drop
        rw [← PEJ3WeightHornerMeter.seek_value]
        exact List.mem_of_mem_tail hz
      have hzBits := PEJ3WeightHornerMeter.table_word_width hD hd hz'
      exact PEJ3ScoreBitInput.encodeSigned_length_le _ _ (hzBits.trans
        (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)))
    · intro t ht
      rw [hcount] at ht
      simp only [retainedBits, PEJ3ScoreBitInput.encodeSigned_value, ← List.map_take,
        List.map_map, Function.comp_def, List.map_id_fun', id_eq]
      rw [hprefix]
      exact (horner_trace_width a D M m t L hm ht ha hd).1
    · rw [hcount]

/-- Per-source Boolean Horner replacement charges. Branches use the same
predicates as production. This meter excludes evaluating the predicates. -/
def rowHornerScans (b D M : Nat) (word : SignedWord) : Nat :=
  let a := decodeSigned word
  if a = 0 then 0
  else if a < -(b : Int)*(D : Int) then 0
  else
    let (seed, coeffs) := retainedBits D M (6*b+2)
    scanBitsScans (PEJ3ScoreBitInput.encodeSigned a) seed coeffs

theorem rowHornerScans_le (b D M L : Nat) (word : SignedWord)
    (hM : 6*b+2 ≤ M) (hD : 0 < D) (hd : D ≤ 2^L) (ha : (decodeSigned word).natAbs ≤ 2^L) :
    rowHornerScans b D M word ≤
      if decodeSigned word = 0 then 0
      else if decodeSigned word < -(b : Int)*(D : Int) then 0
      else (6*b+2)*stageBudget (L+1) (PEJ3TaylorBits.prefixBits L M+1) := by
  by_cases hz : decodeSigned word = 0
  · simp only [rowHornerScans, if_pos hz, le_refl]
  · by_cases hcut : decodeSigned word < -(b : Int)*(D : Int)
    · simp only [rowHornerScans, if_neg hz, if_pos hcut, le_refl]
    · simpa only [rowHornerScans, if_neg hz, if_neg hcut, retainedBits] using
        (retained_horner_bit_budget (decodeSigned word) D M (6*b+2) L hM hD hd ha).2

theorem hornerRowsScans_le (b D M L : Nat) (words : List SignedWord)
    (hM : 6*b+2 ≤ M) (hD : 0 < D) (hd : D ≤ 2^L)
    (ha : ∀ word ∈ words, (decodeSigned word).natAbs ≤ 2^L) :
    (words.map (rowHornerScans b D M)).sum ≤
      PEJ3PhysicalWeightStream.taylorRows b D words *
        ((6*b+2)*stageBudget (L+1) (PEJ3TaylorBits.prefixBits L M+1)) := by
  induction words with
  | nil => simp [PEJ3PhysicalWeightStream.taylorRows]
  | cons w ws ih =>
    have hr := rowHornerScans_le b D M L w hM hD hd (ha w (List.mem_cons_self ..))
    have ht := ih (fun word hm => ha word (List.mem_cons_of_mem _ hm))
    simp only [List.map_cons, List.sum_cons, PEJ3PhysicalWeightStream.taylorRows]
    by_cases hz : decodeSigned w = 0
    · simp only [if_pos hz, Nat.zero_add] at hr ⊢
      simpa only [Nat.zero_add] using Nat.add_le_add hr ht
    · by_cases hcut : decodeSigned w < -(b : Int)*(D : Int)
      · simp only [if_neg hz, if_pos hcut, Nat.zero_add] at hr ⊢
        simpa only [Nat.zero_add] using Nat.add_le_add hr ht
      · simp only [if_neg hz, if_neg hcut] at hr ⊢
        simpa only [Nat.add_mul, Nat.one_mul] using Nat.add_le_add hr ht

/-- One shared table pass over supplied canonical operand words. This
meter calls the two Boolean multiplication scans for each actual
production coefficient transition; word conversion and index setup are
outside the arithmetic meter. -/
def tableRowScans (D M i : Nat) : Nat :=
  tableStepBitScans (PEJ3WeightEncode.encode D) (PEJ3WeightEncode.encode (M-i))
    (PEJ3WeightEncode.encode (PEJ3Horner.seed D M i).natAbs)

def tableBudget (L M : Nat) : Nat :=
  let K := Nat.clog 2 (M+1)+1
  let S := L+1+2*K
  let B := PEJ3TaylorBits.denominatorBits L M+1
  K*(S+4) + S*(B+2*S+4)

theorem tableRowScans_le {D M L i : Nat} (hD : 0 < D) (hd : D ≤ 2^L) (hi : i < M) :
    tableRowScans D M i ≤ tableBudget L M := by
  have hcMem : PEJ3Horner.seed D M i ∈ PEJ3WeightHornerMeter.table D M :=
    List.mem_of_getElem? (PEJ3WeightHornerMeter.table_entry D M i hi.le)
  have hc := PEJ3WeightHornerMeter.table_word_width hD hd hcMem
  let d := PEJ3WeightEncode.encode D
  let k := PEJ3WeightEncode.encode (M-i)
  let c := PEJ3WeightEncode.encode (PEJ3Horner.seed D M i).natAbs
  have hvd : value d ≤ 2^L := by simpa [d, PEJ3WeightEncode.encode_value] using hd
  have hvk : value k ≤ M+1 := by simp [k, PEJ3WeightEncode.encode_value]; omega
  have hvc : value c ≤ 2^PEJ3TaylorBits.denominatorBits L M := by
    simpa [c, PEJ3WeightEncode.encode_value] using hc
  exact (tableStepBits_width d k c L M (PEJ3WeightEncode.encode_canonical _)
    (PEJ3WeightEncode.encode_canonical _) (PEJ3WeightEncode.encode_canonical _) hvd hvk hvc).2.2

theorem tablePassScans_le (D M L : Nat) (hD : 0 < D) (hd : D ≤ 2^L) :
    ((List.range M).map (tableRowScans D M)).sum ≤ M * tableBudget L M := by
  calc
    _ ≤ ((List.range M).map fun _ => tableBudget L M).sum := by
      apply List.sum_le_sum
      intro i hi
      exact tableRowScans_le hD hd (List.mem_range.mp hi)
    _ = _ := by simp

/-- The covered cost consists of actual source/destination movement and
coefficient-list visits, plus Boolean multiplication/addition/trim
bounds for an equivalent Horner and the coefficient products once per
table. Predicate evaluation, clipping, assembly of the shared table
and packed-word conversions are separate costs. -/
def coveredReplayScans (b D M : Nat) (words : List SignedWord)
    (out : PEJ3PhysicalWeightStream.Result) : Nat :=
  let counts := out.stream.counts
  out.rewindMoves + counts.readMoves + counts.writeMoves + counts.skips +
    counts.steps + counts.seedReads + ((List.range M).map (tableRowScans D M)).sum +
    (words.map (rowHornerScans b D M)).sum

theorem replay_bit_budget (b D M L : Nat) (words : List SignedWord)
    (hM : 6*b+2 ≤ M) (hD : 0 < D) (hd : D ≤ 2^L)
    (ha : ∀ word ∈ words, (decodeSigned word).natAbs ≤ 2^L)
    (hneg : ∀ word ∈ words, decodeSigned word ≤ 0)
    {out : PEJ3PhysicalWeightStream.Result}
    (hrun : PEJ3PhysicalWeightStream.replay b D M
      ⟨(PEJ3ScoreTape.encodeRows words ++ [PEJ3ScoreTape.Cell.endRows]).reverse, []⟩ = some out) :
    let T := PEJ3PhysicalWeightStream.taylorRows b D words
    coveredReplayScans b D M words out ≤
      2*(PEJ3ScoreTape.encodeRows words).length + 1 +
      (PEJ3PhysicalWeightStream.frameWeights out.stream.weights).length+1 +
      T*(M+1) + M*tableBudget L M +
      T*((6*b+2)*stageBudget (L+1) (PEJ3TaylorBits.prefixBits L M+1)) := by
  obtain ⟨hRewind, hRead, hWrite, _, hSkip, hStep, hSeed⟩ :=
    PEJ3PhysicalWeightStream.replay_cost b D M words hneg hM hrun
  dsimp only [coveredReplayScans]
  rw [hRewind, hRead, hWrite, hSkip, hStep, hSeed]
  have hVisits (T : Nat) : T*(M-(6*b+2)) + T*(6*b+2) + T = T*(M+1) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hM, Nat.mul_succ]
  have hTable := tablePassScans_le D M L hD hd
  have hHorner := hornerRowsScans_le b D M L words hM hD hd ha
  have hVisit := hVisits (PEJ3PhysicalWeightStream.taylorRows b D words)
  omega

/-- The same score-grid width certificate applies to the executable
Boolean Horner arithmetic for every inclusive source. -/
theorem scoreGrid_horner_bit_budget {n k d qNum qDen sNum sDen K : Nat} (q : Fin k → ℚ)
    (scale : ℚ) (stored : Fin (n+1) → I10.KV k d) (birth : Fin (n+1) → Nat)
    (hgrid : ∀ j, PEJ3ScoreBits.OnKVGrid (birth j) (stored j))
    (hn : ∀ l, (q l).num.natAbs ≤ 2^qNum) (hd : ∀ l, (q l).den ≤ 2^qDen)
    (hg : scale.num.natAbs ≤ 2^sNum) (he : scale.den ≤ 2^sDen)
    (hkey : ∀ j l, |(stored j).key l| ≤ (2 : ℚ)^K)
    (j : Fin (n+1)) (M m : Nat) (hm : m ≤ M) :
    let grid := PEJ3ScoreInput.scoreGrid q scale stored birth
    let L := PEJ3ScoreWidth.hornerExp k qNum qDen sNum sDen K grid.commonBirth
    let score := PEJ3ScoreBitInput.encodeSigned (grid.shifted j)
    let (seed, coeffs) := retainedBits grid.denominator M m
    decodeSigned (scanBits score seed coeffs) = (PEJ3WeightHornerMeter.fromTable
      (grid.shifted j) (M-m) (PEJ3WeightHornerMeter.table grid.denominator M)).1 ∧
      scanBitsScans score seed coeffs ≤ m * stageBudget (L+1) (PEJ3TaylorBits.prefixBits L M+1) := by
  let grid := PEJ3ScoreInput.scoreGrid q scale stored birth
  let L := PEJ3ScoreWidth.hornerExp k qNum qDen sNum sDen K grid.commonBirth
  obtain ⟨hDen, hScore, _, _⟩ :=
    PEJ3ScoreWidth.scoreGrid_horner_width q scale stored birth hgrid hn hd hg he hkey j M m hm
  exact retained_horner_bit_budget (grid.shifted j) grid.denominator M m L hm
    (PEJ3ScoreInput.scoreGrid_den_pos q scale stored birth) hDen hScore

/-- The physical output framing contributes two cells per weight
in addition to its bounded magnitude width. -/
theorem frameWeights_width (b D M L : Nat) (words : List SignedWord) (hD : D ≤ 2^L) :
    (PEJ3PhysicalWeightStream.frameWeights
      (words.map fun w => PEJ3WeightWords.word b (decodeSigned w) D M)).length ≤
      words.length*(PEJ3TaylorBits.denominatorBits L M+3) := by
  induction words with
  | nil => simp [PEJ3PhysicalWeightStream.frameWeights, PEJ3ScoreTape.encodeRows]
  | cons word words ih =>
    obtain ⟨hlen, hbound⟩ := PEJ3WeightWords.word_emission_bound b (decodeSigned word) (M := M) hD
    rw [hlen] at hbound
    simp only [List.map_cons, PEJ3PhysicalWeightStream.frameWeights, PEJ3ScoreTape.encodeRows_cons,
      List.length_append, PEJ3ScoreTape.encodeWord_length, List.length_cons, Nat.succ_mul]
    have hhead : (PEJ3WeightWords.word b (decodeSigned word) D M).length+2 ≤
        PEJ3TaylorBits.denominatorBits L M+3 := by omega
    exact (Nat.add_le_add hhead ih).trans_eq (Nat.add_comm ..)

open PEJ3BitSubtract (digit)

inductive WeightBranch where
  | unitWeight
  | cutoff
  | taylor
  deriving DecidableEq, Repr

/-- The all-zero magnitude selects the unit weight before considering the
signed cutoff. Equality to the cutoff stays in the Taylor branch. -/
def weightBranchBits (score cutoff : SignedWord) : WeightBranch :=
  if score.2.any id then
    if PEJ3SignedCompare.le cutoff score then .taylor else .cutoff
  else .unitWeight

private theorem value_zero_iff_any_false (bits : List Bool) :
    value bits = 0 ↔ bits.any id = false := by
  induction bits with
  | nil => simp [value]
  | cons bit bits ih => cases bit <;> simp [value, digit, ih]

theorem decode_zero_iff_any_false (word : SignedWord) :
    decodeSigned word = 0 ↔ word.2.any id = false := by
  obtain ⟨sign, bits⟩ := word
  cases sign <;> simp [decodeSigned, PEJ3BitDivision.signedWord, value_zero_iff_any_false]

private theorem bool_false_of_not_true (b : Bool) (h : b ≠ true) : b = false := by
  cases b <;> simp_all

private theorem bool_true_of_not_false (b : Bool) (h : b ≠ false) : b = true := by
  cases b <;> simp_all

theorem weightBranchBits_eq (score cutoff : SignedWord) :
    weightBranchBits score cutoff =
      if decodeSigned score = 0 then .unitWeight
      else if decodeSigned score < decodeSigned cutoff then .cutoff else .taylor := by
  have hle : PEJ3SignedCompare.le cutoff score = true ↔
      decodeSigned cutoff ≤ decodeSigned score := PEJ3SignedCompare.le_iff cutoff score
  unfold weightBranchBits
  by_cases hz : decodeSigned score = 0
  · simp only [if_pos hz, (decode_zero_iff_any_false score).mp hz, Bool.false_eq_true, if_false]
  · have hOne : score.2.any id = true := bool_true_of_not_false _
      (fun hf => hz ((decode_zero_iff_any_false score).mpr hf))
    rw [if_neg hz, if_pos hOne]
    by_cases hcut : decodeSigned score < decodeSigned cutoff
    · have hcmp : PEJ3SignedCompare.le cutoff score = false :=
        bool_false_of_not_true _ (fun h => (not_le_of_gt hcut) (hle.mp h))
      simp only [if_pos hcut, hcmp, Bool.false_eq_true, if_false]
    · rw [if_neg hcut, if_pos (hle.mpr (le_of_not_gt hcut))]

/-- `List.any id` visits through its first one, or all bits for zero. -/
private def anyOneScans : List Bool → ℕ
  | [] => 0
  | true :: _ => 1
  | false :: bits => anyOneScans bits + 1

private theorem anyOneScans_le (bits : List Bool) : anyOneScans bits ≤ bits.length := by
  induction bits with
  | nil => rfl
  | cons b bits ih => cases b <;> simp [anyOneScans, ih]

private theorem anyOneScans_zero (bits : List Bool) (h : bits.any id = false) :
    anyOneScans bits = bits.length := by
  induction bits with
  | nil => rfl
  | cons b bits ih => cases b <;> simp_all [anyOneScans]

/-- Charge the zero test and branch, then the signed comparison and its
use for dispatch only on a nonzero score. -/
def weightBranchScans (score cutoff : SignedWord) : ℕ :=
  anyOneScans score.2 + 1 +
    (if score.2.any id then PEJ3SignedCompare.scans cutoff score + 1 else 0)

theorem weightBranchScans_zero (score cutoff : SignedWord) (h : decodeSigned score = 0) :
    weightBranchScans score cutoff = score.2.length + 1 := by
  have hn := (decode_zero_iff_any_false score).mp h
  simp only [weightBranchScans, anyOneScans_zero score.2 hn, hn, Bool.false_eq_true,
    if_false, Nat.add_zero]

theorem weightBranchScans_le (score cutoff : SignedWord) :
    weightBranchScans score cutoff ≤
      score.2.length + max score.2.length cutoff.2.length + 3 := by
  unfold weightBranchScans
  have htest := anyOneScans_le score.2
  have hcmp := PEJ3SignedCompare.scans_eq cutoff score
  rw [Nat.max_comm] at hcmp
  split <;> omega

/-- Select an existing unsigned magnitude, or the empty zero word. The
output may retain high zero padding from a supplied word. -/
def clipBits (cap : List Bool) (acc : SignedWord) : List Bool :=
  if acc.1 then []
  else if PEJ3SignedCompare.le (false, acc.2) (false, cap) then acc.2
  else cap

theorem clipBits_value (cap : List Bool) (acc : SignedWord) :
    value (clipBits cap acc) = PEJ3WeightWords.clipNumerator (value cap) (decodeSigned acc) := by
  obtain ⟨negative, bits⟩ := acc
  cases negative with
  | false =>
    have hle : PEJ3SignedCompare.le (false, bits) (false, cap) = true ↔
        value bits ≤ value cap := by
      simpa [PEJ3SignedSubtract.decode] using PEJ3SignedCompare.le_iff (false,bits) (false,cap)
    by_cases h : value bits ≤ value cap
    · simp [clipBits, hle.mpr h, PEJ3WeightWords.clipNumerator,
        decodeSigned, PEJ3BitDivision.signedWord, Nat.min_eq_right h]
    · have hc := bool_false_of_not_true _ (fun ht => h (hle.mp ht))
      simp [clipBits, hc, PEJ3WeightWords.clipNumerator, decodeSigned,
        PEJ3BitDivision.signedWord, Nat.min_eq_left (Nat.le_of_not_ge h)]
  | true => simp [clipBits, PEJ3WeightWords.clipNumerator, decodeSigned,
      PEJ3BitDivision.signedWord, value]

theorem clipBits_length_le (cap : List Bool) (acc : SignedWord) :
    (clipBits cap acc).length ≤ max acc.2.length cap.length := by
  unfold clipBits
  split
  · exact Nat.zero_le _
  split
  · exact Nat.le_max_left _ _
  · exact Nat.le_max_right _ _

/-- Count the initial sign branch, and for the nonnegative sign the
comparison and result selection. Selecting a word shares its cells. -/
def clipBitsScans (cap : List Bool) (acc : SignedWord) : ℕ :=
  1 + (if acc.1 then 0 else PEJ3SignedCompare.scans (false, acc.2) (false, cap) + 1)

theorem clipBitsScans_le (cap : List Bool) (acc : SignedWord) :
    clipBitsScans cap acc ≤ max acc.2.length cap.length + 3 := by
  simp only [clipBitsScans, PEJ3SignedCompare.scans_eq]
  split <;> omega

#print axioms decode_zero_iff_any_false
#print axioms weightBranchBits_eq
#print axioms weightBranchScans_zero
#print axioms weightBranchScans_le
#print axioms clipBits_value
#print axioms clipBits_length_le
#print axioms clipBitsScans_le

/-- Direct arithmetic view of the matched table transition. The second
Boolean product represents the magnitude of the next actual entry. -/
theorem tableRow_replay {D M L i : Nat} (hD : 0 < D) (hd : D ≤ 2^L) (hi : i < M) :
    let c := PEJ3Horner.seed D M i
    let out := tableStepBits (PEJ3WeightEncode.encode D) (PEJ3WeightEncode.encode (M-i))
      (PEJ3WeightEncode.encode c.natAbs)
    value out.1 = D*(M-i) ∧
      (PEJ3WeightHornerMeter.table D M)[i+1]?.map Int.natAbs = some (value out.2) ∧
      tableRowScans D M i ≤ tableBudget L M := by
  have hwidth := table_step_width hD hd hi
  dsimp only at hwidth ⊢
  obtain ⟨hshort, hproduct, _⟩ := tableStepBits_spec (PEJ3WeightEncode.encode D)
    (PEJ3WeightEncode.encode (M-i)) (PEJ3WeightEncode.encode (PEJ3Horner.seed D M i).natAbs)
  rw [PEJ3WeightEncode.encode_value, PEJ3WeightEncode.encode_value] at hshort
  simp only [PEJ3WeightEncode.encode_value] at hproduct
  refine ⟨hshort, ?_, tableRowScans_le hD hd hi⟩
  rw [hwidth.2.1, Option.map_some, hproduct]
  simp [Int.natAbs_mul]

/-- On explicit words, choose the J.2 arm and clip the signed Horner
result on the shared denominator. No packed integer arithmetic is used
by this definition. -/
def bitWeightRow (score cutoff : SignedWord) (cap : List Bool)
    (seed : SignedWord) (coeffs : List SignedWord) : List Bool :=
  match weightBranchBits score cutoff with
  | .unitWeight => cap
  | .cutoff => []
  | .taylor => clipBits cap (scanBits score seed coeffs)

theorem bitWeightRow_value (b D M L : Nat) (a : Int) (hM : 6*b+2 ≤ M)
    (hD : 0 < D) (hd : D ≤ 2^L) (ha : a.natAbs ≤ 2^L) :
    let score := PEJ3ScoreBitInput.encodeSigned a
    let cutoff := PEJ3ScoreBitInput.encodeSigned (-(b : Int)*(D : Int))
    let cap := PEJ3WeightEncode.encode (PEJ3TaylorBits.commonDen D M)
    let (seed, coeffs) := retainedBits D M (6*b+2)
    value (bitWeightRow score cutoff cap seed coeffs) =
      value (PEJ3WeightWords.word b a D M) := by
  dsimp only
  have hn := (retained_horner_bit_budget a D M (6*b+2) L hM hD hd ha).1
  rw [bitWeightRow, weightBranchBits_eq]
  simp only [PEJ3ScoreBitInput.encodeSigned_value, PEJ3WeightWords.word,
    PEJ3WeightEncode.encode_value, PEJ3WeightWords.numerator, PEJ3WeightWords.tableDenominator_eq,
    PEJ3WeightWords.numeratorFromTable, PEJ3WeightWords.selectNumerator]
  by_cases hz : a = 0
  · simp only [if_pos hz, PEJ3WeightEncode.encode_value]
  · by_cases hc : a < -(b : Int)*(D : Int)
    · simp only [if_neg hz, if_pos hc, value]
    · simp only [if_neg hz, if_neg hc, clipBits_value, PEJ3WeightEncode.encode_value, retainedBits, hn]

/-- Actual zero and signed comparison scans on supplied canonical score
and cutoff words. Building the words is separate from their scans. -/
theorem weight_branch_width_cost (b D M L : Nat) (a : Int) (hM : 6*b+2 ≤ M)
    (hd : D ≤ 2^L) (ha : a.natAbs ≤ 2^L) :
    weightBranchScans (PEJ3ScoreBitInput.encodeSigned a)
        (PEJ3ScoreBitInput.encodeSigned (-(b : Int)*(D : Int))) ≤
      2*(L+1) + Nat.clog 2 (M+1) + 3 := by
  have hscore := PEJ3ScoreBitInput.encodeSigned_length_le a L ha
  have hcut := PEJ3ScoreBitInput.encodeSigned_length_le _ _
    (cutoff_width (b := b) hd hM)
  have hscan := weightBranchScans_le (PEJ3ScoreBitInput.encodeSigned a)
    (PEJ3ScoreBitInput.encodeSigned (-(b : Int)*(D : Int)))
  omega

private theorem scanBits_canonical (score acc : SignedWord) (coeffs : List SignedWord)
    (ha : Canonical acc.2) : Canonical (scanBits score acc coeffs).2 := by
  induction coeffs generalizing acc with
  | nil => exact ha
  | cons c cs ih =>
    exact ih (normalizedStep acc score c) (trimBits_spec (hornerStep acc score c).2).2.1

theorem weight_clip_width_cost (b D M L : Nat) (a : Int) (hM : 6*b+2 ≤ M)
    (hD : 0 < D) (hd : D ≤ 2^L) (ha : a.natAbs ≤ 2^L) :
    let cap := PEJ3WeightEncode.encode (PEJ3TaylorBits.commonDen D M)
    let (seed, coeffs) := retainedBits D M (6*b+2)
    clipBitsScans cap (scanBits (PEJ3ScoreBitInput.encodeSigned a) seed coeffs) ≤
      PEJ3TaylorBits.prefixBits L M+4 := by
  let cap := PEJ3WeightEncode.encode (PEJ3TaylorBits.commonDen D M)
  let seed := (retainedBits D M (6*b+2)).1
  let cs := (retainedBits D M (6*b+2)).2
  let score := PEJ3ScoreBitInput.encodeSigned a
  let acc := scanBits score seed cs
  have hCanon := scanBits_canonical score seed cs (PEJ3ScoreBitInput.encodeSigned_canonical _)
  have hValue : decodeSigned acc =
      (PEJ3WeightHornerMeter.fromTable a (M-(6*b+2)) (PEJ3WeightHornerMeter.table D M)).1 :=
    (retained_horner_bit_budget a D M (6*b+2) L hM hD hd ha).1
  have hNumeric :=
    (horner_trace_width a D M (6*b+2) (6*b+2) L hM le_rfl ha hd).1
  rw [hornerPrefix_full_eq a D M (6*b+2) hM, ← hValue, decode_abs] at hNumeric
  have haLen : acc.2.length ≤ PEJ3TaylorBits.prefixBits L M+1 :=
    PEJ3BinaryWidths.length_le_of_value_le_pow hCanon hNumeric
  have hcLen : cap.length ≤ PEJ3TaylorBits.denominatorBits L M+1 := by
    have hb := PEJ3WeightEncode.encode_scans_le (PEJ3TaylorBits.commonDen_width hd M)
    rwa [PEJ3WeightEncode.encode_scans] at hb
  have hBudget := clipBitsScans_le cap acc
  have hden : PEJ3TaylorBits.denominatorBits L M ≤ PEJ3TaylorBits.prefixBits L M :=
    Nat.le_add_right ..
  have hwide : max acc.2.length cap.length ≤ PEJ3TaylorBits.prefixBits L M+1 :=
    max_le haLen (hcLen.trans (Nat.add_le_add_right hden 1))
  exact hBudget.trans (Nat.add_le_add_right hwide 3)

/-- Boolean comparison and clipping charges for one row of the
replacement, starting with explicitly encoded operands. -/
def branchClipScans (b D M : Nat) (word : SignedWord) : Nat :=
  let score := PEJ3ScoreBitInput.encodeSigned (decodeSigned word)
  let cutoff := PEJ3ScoreBitInput.encodeSigned (-(b : Int)*(D : Int))
  let cap := PEJ3WeightEncode.encode (PEJ3TaylorBits.commonDen D M)
  let (seed, cs) := retainedBits D M (6*b+2)
  weightBranchScans score cutoff +
    match weightBranchBits score cutoff with
    | .taylor => clipBitsScans cap (scanBits score seed cs)
    | _ => 0

private theorem branchClipScans_le (b D M L : Nat) (word : SignedWord)
    (hM : 6*b+2 ≤ M) (hD : 0 < D) (hd : D ≤ 2^L) (ha : (decodeSigned word).natAbs ≤ 2^L) :
    branchClipScans b D M word ≤ 2*(L+1) + Nat.clog 2 (M+1) + 3 +
      (if decodeSigned word = 0 then 0 else if decodeSigned word < -(b : Int)*(D : Int) then 0
        else PEJ3TaylorBits.prefixBits L M+4) := by
  have hTest := weight_branch_width_cost b D M L (decodeSigned word) hM hd ha
  have hClip := weight_clip_width_cost b D M L (decodeSigned word) hM hD hd ha
  simp only [branchClipScans, weightBranchBits_eq, PEJ3ScoreBitInput.encodeSigned_value]
  by_cases hz : decodeSigned word = 0
  · simpa only [if_pos hz, Nat.add_zero] using hTest
  · by_cases hc : decodeSigned word < -(b : Int)*(D : Int)
    · simpa only [if_neg hz, if_pos hc, Nat.add_zero] using hTest
    · simp only [if_neg hz, if_neg hc, retainedBits]
      exact Nat.add_le_add hTest hClip

theorem branchClipScans_sum_le (b D M L : Nat) (words : List SignedWord)
    (hM : 6*b+2 ≤ M) (hD : 0 < D) (hd : D ≤ 2^L)
    (ha : ∀ word ∈ words, (decodeSigned word).natAbs ≤ 2^L) :
    (words.map (branchClipScans b D M)).sum ≤
      words.length*(2*(L+1) + Nat.clog 2 (M+1) + 3) +
      PEJ3PhysicalWeightStream.taylorRows b D words * (PEJ3TaylorBits.prefixBits L M+4) := by
  induction words with
  | nil => simp [PEJ3PhysicalWeightStream.taylorRows]
  | cons word ws ih =>
    have h := branchClipScans_le b D M L word hM hD hd (ha word (List.mem_cons_self ..))
    have hTail := ih (fun w hm => ha w (List.mem_cons_of_mem _ hm))
    simp only [List.map_cons, List.sum_cons, List.length_cons, PEJ3PhysicalWeightStream.taylorRows]
    rw [Nat.succ_mul ws.length]
    by_cases hz : decodeSigned word = 0
    · simp only [if_pos hz, Nat.add_zero, Nat.zero_add] at h ⊢
      omega
    · by_cases hc : decodeSigned word < -(b : Int)*(D : Int)
      · simp only [if_neg hz, if_pos hc, Nat.add_zero, Nat.zero_add] at h ⊢
        omega
      · simp only [if_neg hz, if_neg hc, Nat.add_mul, Nat.one_mul] at h ⊢
        omega

/-- Aggregate the verified local charges using only the input frame
length and table/score bounds. The encoding adapters, control words,
assembly of the shared table and a global tape schedule are additional
obligations for a bit-level implementation of the packed entry point. -/
theorem replay_arithmetic_budget (b D M L : Nat) (words : List SignedWord)
    (hM : 6*b+2 ≤ M) (hD : 0 < D) (hd : D ≤ 2^L)
    (ha : ∀ word ∈ words, (decodeSigned word).natAbs ≤ 2^L)
    (hneg : ∀ word ∈ words, decodeSigned word ≤ 0)
    {out : PEJ3PhysicalWeightStream.Result}
    (hrun : PEJ3PhysicalWeightStream.replay b D M
      ⟨(PEJ3ScoreTape.encodeRows words ++ [PEJ3ScoreTape.Cell.endRows]).reverse, []⟩ = some out) :
    let T := PEJ3PhysicalWeightStream.taylorRows b D words
    coveredReplayScans b D M words out + (words.map (branchClipScans b D M)).sum ≤
      2*(PEJ3ScoreTape.encodeRows words).length + 1 +
      words.length*(PEJ3TaylorBits.denominatorBits L M+3) + 1 +
      T*(M+1) + M*tableBudget L M +
      T*((6*b+2)*stageBudget (L+1) (PEJ3TaylorBits.prefixBits L M+1)) +
      words.length*(2*(L+1)+Nat.clog 2 (M+1)+3) + T*(PEJ3TaylorBits.prefixBits L M+4) := by
  have hCore := replay_bit_budget b D M L words hM hD hd ha hneg hrun
  have hExtra := branchClipScans_sum_le b D M L words hM hD hd ha
  have hOut : (PEJ3PhysicalWeightStream.frameWeights out.stream.weights).length ≤
      words.length*(PEJ3TaylorBits.denominatorBits L M+3) := by
    rw [PEJ3PhysicalWeightStream.replay_framed b D M words hneg] at hrun
    cases hrun
    exact frameWeights_width b D M L words hd
  dsimp only
  omega

#print axioms replay_arithmetic_budget

#print axioms weight_clip_width_cost
#print axioms branchClipScans_sum_le
#print axioms trimBits_suffix
#print axioms trimBits_spec
#print axioms normalizedStep_value
#print axioms scanBits_decode
#print axioms scanBitsScans_le
#print axioms retained_horner_bit_budget
#print axioms rowHornerScans_le
#print axioms hornerRowsScans_le
#print axioms tableRowScans_le
#print axioms tablePassScans_le
#print axioms replay_bit_budget
#print axioms scoreGrid_horner_bit_budget
#print axioms frameWeights_width
#print axioms tableRow_replay
#print axioms bitWeightRow_value
#print axioms weight_branch_width_cost

section Checks

#guard (List.range 3).map (hornerPrefix (-2) 3 3 2) = [9, 36, 90]
#guard hornerPrefix 7 3 3 0 0 = 162
#guard value (tableStepBits [false, true] [true, true] [true, false, true]).2 = 30
#guard trimBitsMeter [true, false, true, false, false] = ([true, false, true], 5)

private def rowExample (a : Int) : Nat :=
  let (seed, cs) := retainedBits 2 9 8
  value (bitWeightRow (PEJ3ScoreBitInput.encodeSigned a)
    (PEJ3ScoreBitInput.encodeSigned (-2)) (PEJ3WeightEncode.encode (PEJ3TaylorBits.commonDen 2 9)) seed cs)

#guard ([-3, -2, -1, 0] : List Int).map rowExample =
  ([-3, -2, -1, 0] : List Int).map fun a => value (PEJ3WeightWords.word 1 a 2 9)

private def replayWords : List SignedWord :=
  [(true, [false, false]), (true, [false, true, false]), (true, [true, true]), (true, [true])]
private def replayExample :=
  PEJ3PhysicalWeightStream.replay 1 2 9
    ⟨(PEJ3ScoreTape.encodeRows replayWords ++ [PEJ3ScoreTape.Cell.endRows]).reverse, []⟩

#guard (replayExample.map fun out => (out.stream.counts.rows, out.stream.counts.steps,
    out.stream.counts.seedReads)) = some (4, 16, 2)
#guard (replayExample.map fun out => decide (coveredReplayScans 1 2 9 replayWords out ≤
    2*(PEJ3ScoreTape.encodeRows replayWords).length+1 +
      (PEJ3PhysicalWeightStream.frameWeights out.stream.weights).length+1 + 2*(9+1) +
      9*tableBudget 2 9 + 2*(8*stageBudget 3 (PEJ3TaylorBits.prefixBits 2 9+1)))) = some true

end Checks

end CoconutDecember.PEJ3WeightBitCost
