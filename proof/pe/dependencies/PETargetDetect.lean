import PEGeometricReference

/-! A.7's buffered stack-top detector, with A.1 stack bounds. Index `i`
addresses threshold H*_(i+1), and `d` addresses indicator E*_d. The
homogeneous form uses the common carrier `h` and scaled stack `x`. -/

namespace CoconutDecember.PETargetDetect
open scoped BigOperators

section Coefficients
variable {F : Type*} [Field F]

def stackBase (m : ℕ) : F := 2 * (m : F) + 2
def stackCap (m : ℕ) : F := (m : F) / (stackBase m - 1)
def buffer (m : ℕ) : F := (1 - stackCap m) / 4
def gap (m : ℕ) : F := 1 - stackCap m - 2 * buffer m
def cutoff (m : ℕ) (i : Fin (m+1)) : F := (i.val : F) + stackCap m + buffer m
def stackCoeff (m : ℕ) : F := stackBase m / gap m
def carrierCoeff (m : ℕ) (i : Fin (m+1)) : F := cutoff m i / gap m

variable [LinearOrder F]

def preactivation (m : ℕ) (i : Fin (m+1)) (h x : F) : F :=
  stackCoeff m * x - carrierCoeff m i * h

/-- Two ReLU features, acting on the preactivation and on that same
preactivation minus the carrier. Both are rational affine forms over ℚ. -/
def threshold (m : ℕ) (i : Fin (m+1)) (h x : F) : F :=
  let y := preactivation m i h x
  max y 0 - max (y-h) 0

def indicator (m : ℕ) (d : Fin (m+1)) (h x : F) : F :=
  Fin.cases (h - threshold m 0 h x)
    (fun i => threshold m i.castSucc h x - threshold m i.succ h x) d

end Coefficients

theorem threshold_cast (m : ℕ) (i : Fin (m+1)) (h x : ℚ) :
    ((threshold m i h x : ℚ) : ℝ) = threshold m i (h : ℝ) (x : ℝ) := by
  simp [threshold, preactivation, stackCoeff, carrierCoeff, cutoff, gap, buffer,
    stackCap, stackBase, Rat.cast_max]

theorem indicator_cast (m : ℕ) (d : Fin (m+1)) (h x : ℚ) :
    ((indicator m d h x : ℚ) : ℝ) = indicator m d (h : ℝ) (x : ℝ) := by
  refine Fin.cases ?_ (fun i => ?_) d <;> simp [indicator, threshold_cast]

/-- The two A.7 rational ReLU rows for one threshold have only stack
and carrier coefficients. In the upper row subtract one extra carrier. -/
def featureRow {p : ℕ} {F : Type*} [Field F] (m : ℕ) (i : Fin (m+1)) (upper : Bool) (carrier stack : Fin p) :
    Fin p → F :=
  fun j => stackCoeff m * (if j = stack then 1 else 0) -
    (carrierCoeff m i + (if upper then 1 else 0)) * (if j = carrier then 1 else 0)

theorem featureRow_dot {p : ℕ} {F : Type*} [Field F] (m : ℕ) (i : Fin (m+1)) (upper : Bool)
    (carrier stack : Fin p) (v : Fin p → F) :
    (∑ j, featureRow m i upper carrier stack j * v j) =
      preactivation m i (v carrier) (v stack) - (if upper then 1 else 0)*v carrier := by
  simp only [featureRow, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, preactivation]
  split_ifs <;> ring

theorem threshold_fromRows {p : ℕ} {F : Type*} [Field F] [LinearOrder F] (m : ℕ) (i : Fin (m+1))
    (carrier stack : Fin p) (v : Fin p → F) :
    max (∑ j, featureRow m i false carrier stack j * v j) 0 -
      max (∑ j, featureRow m i true carrier stack j * v j) 0 =
        threshold m i (v carrier) (v stack) := by
  simp [featureRow_dot, threshold]

section Matrices
open Matrix

variable {p m : ℕ}

structure DetectorSlots (p m : ℕ) where
  carrier : Fin p
  stack : Fin 2 → Fin p
  out : Fin 2 × Fin (m+1) → Fin p
  injective : Function.Injective out

def outputSlots (w : DetectorSlots p m) : Finset (Fin p) := Finset.univ.image w.out

def featureCount (m : ℕ) : ℕ := (2*(m+1))*2

def featureIndex (m : ℕ) : ((Fin 2 × Fin (m+1)) × Fin 2) ≃ Fin (featureCount m) :=
  (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv

variable {F : Type*} [Field F] [LinearOrder F]

private def rowUnit (i : Fin p) : Fin p → F := fun k => if k = i then 1 else 0

omit [LinearOrder F] in
private theorem rowUnit_dot (i : Fin p) (v : Fin p → F) : ∑ k, rowUnit i k * v k = v i := by
  simp [rowUnit]

private def thresholdCoef (s : Fin 2) (i : Fin (m+1)) : Fin (featureCount m) → F :=
  fun k => rowUnit (featureIndex m ((s,i),0)) k - rowUnit (featureIndex m ((s,i),1)) k

private def indicatorCoef (t : Fin 2 × Fin (m+1)) (k : Fin (featureCount m)) : F :=
  Fin.cases (-(thresholdCoef t.1 0 k))
    (fun i => thresholdCoef t.1 i.castSucc k - thresholdCoef t.1 i.succ k) t.2

/-- All existing nonscratch slots are copied. The empty indicators get
one affine carrier term, to be combined with their negative threshold. -/
def detectorA (w : DetectorSlots p m) : Matrix (Fin p) (Fin p) F := fun j k =>
  if j ∈ outputSlots w then
    ∑ s : Fin 2, if j = w.out (s,0) then rowUnit w.carrier k else 0
  else rowUnit j k

def detectorC (w : DetectorSlots p m) : Matrix (Fin (featureCount m)) (Fin p) F := fun j =>
  let f := (featureIndex m).symm j
  featureRow m f.1.2 (decide (f.2 = 1)) w.carrier (w.stack f.1.1)

def detectorD (w : DetectorSlots p m) : Matrix (Fin p) (Fin (featureCount m)) F := fun j k =>
  ∑ t, if j = w.out t then indicatorCoef t k else 0

def detectorQ (w : DetectorSlots p m) (v : Fin p → F) : Fin p → F :=
  detectorA w *ᵥ v + detectorD w *ᵥ (fun j => max ((detectorC w *ᵥ v) j) 0)

private theorem outlet_mem (w : DetectorSlots p m) (s : Fin 2) (d : Fin (m+1)) :
    w.out (s,d) ∈ outputSlots w := Finset.mem_image_of_mem _ (Finset.mem_univ _)

omit [LinearOrder F] in
private theorem detectorA_slot (w : DetectorSlots p m) (s : Fin 2) (d : Fin (m+1))
    (v : Fin p → F) : (detectorA w *ᵥ v) (w.out (s,d)) = if d = 0 then v w.carrier else 0 := by
  have he (t : Fin 2) : w.out (s,d) = w.out (t,0) ↔ s = t ∧ d = 0 :=
    ⟨fun h => Prod.mk.inj (w.injective h), fun ⟨h₁,h₂⟩ => by rw [h₁,h₂]⟩
  by_cases hd : d = 0
  · have hs (k : Fin p) : (∑ t : Fin 2, if w.out (s,d) = w.out (t,0) then rowUnit (F := F) w.carrier k else 0) =
        rowUnit (F := F) w.carrier k := by
      calc
        _ = ∑ t : Fin 2, if s = t then rowUnit (F := F) w.carrier k else 0 := by
          apply Finset.sum_congr rfl
          intro t _
          simp only [he t]
          simp only [hd, and_true]
        _ = _ := by simp
    rw [if_pos hd]
    simp only [Matrix.mulVec, dotProduct, detectorA, outlet_mem, if_true, hs, rowUnit_dot]
  · simp [Matrix.mulVec, dotProduct, detectorA, outlet_mem, he, hd]

omit [LinearOrder F] in
private theorem detectorD_slot (w : DetectorSlots p m) (t : Fin 2 × Fin (m+1))
    (k : Fin (featureCount m)) : detectorD (F := F) w (w.out t) k = indicatorCoef t k := by
  have he (u) : w.out t = w.out u ↔ t = u := ⟨fun h => w.injective h, congrArg w.out⟩
  simp [detectorD, he]

private theorem thresholdCoef_eval (w : DetectorSlots p m) (s : Fin 2) (i : Fin (m+1))
    (v : Fin p → F) :
    (∑ k, thresholdCoef s i k * max ((detectorC w *ᵥ v) k) 0) =
      threshold m i (v w.carrier) (v (w.stack s)) := by
  simp only [thresholdCoef, sub_mul, Finset.sum_sub_distrib, rowUnit_dot]
  simpa [detectorC, Matrix.mulVec, dotProduct] using threshold_fromRows m i w.carrier (w.stack s) v

theorem detectorQ_slot (w : DetectorSlots p m) (s : Fin 2) (d : Fin (m+1)) (v : Fin p → F) :
    detectorQ w v (w.out (s,d)) = indicator m d (v w.carrier) (v (w.stack s)) := by
  let f := fun k => max ((detectorC w *ᵥ v) k) 0
  have hEval (i : Fin (m+1)) : (∑ k, thresholdCoef s i k * f k) =
      threshold m i (v w.carrier) (v (w.stack s)) := thresholdCoef_eval w s i v
  change (detectorA w *ᵥ v) (w.out (s,d)) + (detectorD w *ᵥ f) (w.out (s,d)) = _
  rw [detectorA_slot]
  refine Fin.cases ?_ (fun i => ?_) d
  · simp only [Matrix.mulVec, dotProduct, detectorD_slot, indicatorCoef, Fin.cases_zero,
      if_true, neg_mul, Finset.sum_neg_distrib, hEval, indicator]
    ring
  · have hi : i.succ ≠ (0 : Fin (m+1)) := Fin.succ_ne_zero i
    simp only [Matrix.mulVec, dotProduct, detectorD_slot, indicatorCoef, Fin.cases_succ,
      if_neg hi, sub_mul, Finset.sum_sub_distrib, hEval, zero_add, indicator]

theorem detectorQ_preserves (w : DetectorSlots p m) (v : Fin p → F) (j : Fin p)
    (hj : j ∉ outputSlots w) : detectorQ w v j = v j := by
  have hno (s) : j ≠ w.out s := fun he => hj (he.symm ▸ outlet_mem w s.1 s.2)
  change (detectorA w *ᵥ v) j + (detectorD w *ᵥ _) j = _
  simp [Matrix.mulVec, dotProduct, detectorA, detectorD, hj, hno, rowUnit_dot]

end Matrices

section MatrixCast
open Matrix
variable {p m : ℕ}

private theorem rowUnit_cast (i k : Fin p) :
    ((rowUnit (F := ℚ) i k : ℚ) : ℝ) = rowUnit (F := ℝ) i k := by
  by_cases h : k = i <;> simp [rowUnit, h]

private theorem thresholdCoef_cast (s : Fin 2) (i : Fin (m+1)) (k : Fin (featureCount m)) :
    ((thresholdCoef (F := ℚ) s i k : ℚ) : ℝ) = thresholdCoef (F := ℝ) s i k := by
  simp [thresholdCoef, rowUnit_cast]

private theorem indicatorCoef_cast (t : Fin 2 × Fin (m+1)) (k : Fin (featureCount m)) :
    ((indicatorCoef (F := ℚ) t k : ℚ) : ℝ) = indicatorCoef (F := ℝ) t k := by
  obtain ⟨s,d⟩ := t
  refine Fin.cases ?_ (fun j => ?_) d <;> simp [indicatorCoef, thresholdCoef_cast]

theorem detectorA_cast (w : DetectorSlots p m) (j k : Fin p) :
    (detectorA (F := ℚ) w j k : ℝ) = detectorA (F := ℝ) w j k := by
  by_cases h : j ∈ outputSlots w
  · simp only [detectorA, if_pos h, Rat.cast_sum]
    apply Finset.sum_congr rfl
    intro s _
    by_cases h' : j = w.out (s,0) <;> simp [h', rowUnit_cast]
  · simp [detectorA, h, rowUnit_cast]

theorem detectorC_cast (w : DetectorSlots p m) (j : Fin (featureCount m)) (k : Fin p) :
    (detectorC (F := ℚ) w j k : ℝ) = detectorC (F := ℝ) w j k := by
  unfold detectorC featureRow
  split_ifs <;> simp [stackCoeff, carrierCoeff, cutoff, gap, buffer, stackCap, stackBase]

theorem detectorD_cast (w : DetectorSlots p m) (j : Fin p) (k : Fin (featureCount m)) :
    (detectorD (F := ℚ) w j k : ℝ) = detectorD (F := ℝ) w j k := by
  simp only [detectorD, Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : j = w.out t <;> simp [h, indicatorCoef_cast]

/-- Cast the concrete rational matrices before evaluating on arbitrary
real inputs, including the scaled EOS reference. -/
theorem detectorLogical_eq (w : DetectorSlots p m) (v : Fin p → ℝ) :
    A7.logical ((detectorA (F := ℚ) w).map (fun x => (x : ℝ)))
      ((detectorC (F := ℚ) w).map (fun x => (x : ℝ)))
      ((detectorD (F := ℚ) w).map (fun x => (x : ℝ))) v = detectorQ w v := by
  have hA : (detectorA (F := ℚ) w).map (fun x => (x : ℝ)) = detectorA (F := ℝ) w := by
    ext j k
    exact detectorA_cast w j k
  have hC : (detectorC (F := ℚ) w).map (fun x => (x : ℝ)) = detectorC (F := ℝ) w := by
    ext j k
    exact detectorC_cast w j k
  have hD : (detectorD (F := ℚ) w).map (fun x => (x : ℝ)) = detectorD (F := ℝ) w := by
    ext j k
    exact detectorD_cast w j k
  rw [hA, hC, hD]
  rfl

end MatrixCast

theorem stackBase_pos (m : ℕ) : 0 < (stackBase m : ℝ) := by
  unfold stackBase
  positivity

theorem stackCap_nonneg (m : ℕ) : 0 ≤ (stackCap m : ℝ) := by
  unfold stackCap stackBase
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  exact div_nonneg hm (by linarith)

theorem stackCap_lt_half (m : ℕ) : (stackCap m : ℝ) < 1/2 := by
  unfold stackCap stackBase
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  exact (div_lt_iff₀ (by linarith)).2 (by linarith)

theorem stackBase_mul_cap (m : ℕ) : (stackBase m : ℝ) * stackCap m = m + stackCap m := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h : stackBase m - 1 ≠ (0 : ℝ) := by unfold stackBase; linarith
  unfold stackCap
  field_simp
  ring

theorem buffer_pos (m : ℕ) : 0 < (buffer m : ℝ) := by
  have h := stackCap_lt_half m
  unfold buffer
  linarith

theorem gap_pos (m : ℕ) : 0 < (gap m : ℝ) := by
  have h := stackCap_lt_half m
  unfold gap buffer
  linarith

def legalTop (m : ℕ) (S : ℝ) (d : Fin (m+1)) : Prop :=
  if d.val = 0 then S = 0
  else (d.val : ℝ) ≤ stackBase m * S ∧ stackBase m * S ≤ (d.val : ℝ) + stackCap m

theorem empty_legal (m : ℕ) : legalTop m 0 0 := by simp [legalTop]

theorem nonempty_legal (m : ℕ) (S : ℝ) (d : Fin (m+1)) (hd : d.val ≠ 0)
    (hlo : (d.val : ℝ) ≤ stackBase m * S)
    (hhi : stackBase m * S ≤ (d.val : ℝ) + stackCap m) : legalTop m S d := by
  simp [legalTop, hd, hlo, hhi]

private theorem clipping_zero (z : ℝ) (hz : z ≤ 0) : max z 0 - max (z-1) 0 = 0 := by
  have hz' : z-1 ≤ 0 := by linarith
  simp [max_eq_right hz, max_eq_right hz']

private theorem clipping_one (z : ℝ) (hz : 1 ≤ z) : max z 0 - max (z-1) 0 = 1 := by
  have h0 : 0 ≤ z := by linarith
  have h1 : 0 ≤ z-1 := by linarith
  rw [max_eq_left h0, max_eq_left h1]
  ring

theorem threshold_near (m : ℕ) (i d : Fin (m+1)) (S z : ℝ) (hS : legalTop m S d)
    (hz : |z-S| ≤ buffer m / (2 * stackBase m)) :
    threshold m i 1 z = if i.val < d.val then 1 else 0 := by
  let B : ℝ := stackBase m
  let U : ℝ := stackCap m
  let α : ℝ := buffer m
  let D : ℝ := gap m
  have hB : 0 < B := stackBase_pos m
  have hα : 0 < α := buffer_pos m
  have hD : 0 < D := gap_pos m
  have hδ : B * (α / (2*B)) = α / 2 := by field_simp
  obtain ⟨hlo, hhi⟩ := abs_le.mp hz
  have hlo' : -(α/2) ≤ B * (z-S) := by
    calc
      _ = B * -(α/(2*B)) := by rw [mul_neg, hδ]
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo hB.le
  have hhi' : B * (z-S) ≤ α/2 := by
    exact (mul_le_mul_of_nonneg_left hhi hB.le).trans_eq hδ
  have hp : preactivation m i 1 z = (B*z - ((i.val : ℝ)+U+α))/D := by
    simp only [preactivation, stackCoeff, carrierCoeff, cutoff, mul_one, B, U, α, D]
    ring
  unfold threshold
  dsimp only
  rw [hp]
  by_cases hi : i.val < d.val
  · rw [if_pos hi]
    have hd : d.val ≠ 0 := by omega
    have hlow := (show (d.val : ℝ) ≤ B*S ∧ B*S ≤ (d.val : ℝ)+U by
      simpa only [legalTop, if_neg hd, B, U] using hS).1
    have hcast : (i.val : ℝ)+1 ≤ (d.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hi
    apply clipping_one
    apply (le_div_iff₀ hD).2
    have hgap : D = 1-U-2*α := rfl
    nlinarith only [hlow, hcast, hlo', hα, hgap]
  · rw [if_neg hi]
    have htop : B*S ≤ (i.val : ℝ)+U := by
      by_cases hd : d.val = 0
      · have hs : S = 0 := by simpa only [legalTop, if_pos hd] using hS
        rw [hs, mul_zero]
        exact add_nonneg (Nat.cast_nonneg _) (stackCap_nonneg m)
      · have hhigh := (show (d.val : ℝ) ≤ B*S ∧ B*S ≤ (d.val : ℝ)+U by
          simpa only [legalTop, if_neg hd, B, U] using hS).2
        have hd' : (d.val : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast le_of_not_gt hi
        linarith
    apply clipping_zero
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith only [htop, hhi', hα]) hD.le

theorem indicator_near (m : ℕ) (i d : Fin (m+1)) (S z : ℝ) (hS : legalTop m S d)
    (hz : |z-S| ≤ buffer m / (2 * stackBase m)) :
    indicator m i 1 z = if i = d then 1 else 0 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [indicator, Fin.cases_zero, threshold_near _ _ _ _ _ hS hz]
    change 1 - (if (0 : ℕ) < d.val then (1 : ℝ) else 0) = if (0 : Fin (m+1)) = d then 1 else 0
    have heq : (0 : Fin (m+1)) = d ↔ (0 : ℕ) = d.val := Fin.ext_iff
    simp only [heq]
    split_ifs <;> (try omega) <;> norm_num
  · simp only [indicator, Fin.cases_succ, threshold_near _ _ _ _ _ hS hz, Fin.val_castSucc,
      Fin.val_succ, Fin.ext_iff]
    split_ifs <;> (try omega) <;> norm_num

private theorem max_scale (h x : ℝ) (hh : 0 ≤ h) : max (h*x) 0 = h * max x 0 := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx, max_eq_left (mul_nonneg hh hx)]
  · have hx' := le_of_not_ge hx
    rw [max_eq_right hx', max_eq_right (mul_nonpos_of_nonneg_of_nonpos hh hx'), mul_zero]

theorem threshold_scaled (m : ℕ) (i : Fin (m+1)) (h z : ℝ) (hh : 0 ≤ h) :
    threshold m i h (h*z) = h * threshold m i 1 z := by
  have hp : preactivation m i h (h*z) = h * preactivation m i 1 z := by
    unfold preactivation
    ring
  simp only [threshold, hp]
  rw [show h * preactivation m i 1 z - h = h * (preactivation m i 1 z - 1) by ring,
    max_scale h _ hh, max_scale h _ hh]
  ring

theorem indicator_scaled (m : ℕ) (i : Fin (m+1)) (h z : ℝ) (hh : 0 ≤ h) :
    indicator m i h (h*z) = h * indicator m i 1 z := by
  refine Fin.cases ?_ (fun j => ?_) i <;> simp only [indicator, Fin.cases_zero, Fin.cases_succ,
    threshold_scaled _ _ _ _ hh] <;> ring

theorem indicator_scaled_near (m : ℕ) (i d : Fin (m+1)) (h x S : ℝ) (hh : 0 < h)
    (hS : legalTop m S d) (hx : |x/h-S| ≤ buffer m / (2*stackBase m)) :
    indicator m i h x = if i = d then h else 0 := by
  have hrew : h * (x/h) = x := by field_simp
  rw [← hrew, indicator_scaled _ _ _ _ hh.le, indicator_near _ _ _ _ _ hS hx]
  split_ifs <;> simp

theorem threshold_scaled_near (m : ℕ) (i d : Fin (m+1)) (h x S : ℝ) (hh : 0 < h)
    (hS : legalTop m S d) (hx : |x/h-S| ≤ buffer m / (2*stackBase m)) :
    threshold m i h x = if i.val < d.val then h else 0 := by
  have hrew : h * (x/h) = x := by field_simp
  rw [← hrew, threshold_scaled _ _ _ _ hh.le, threshold_near _ _ _ _ _ hS hx]
  split_ifs <;> simp

open PEGeometricReference in
theorem stackEncoding_cons {n : ℕ} (B : ℝ) (w : Fin (n+1) → Bool) :
    stackEncoding B w = (digit (w 0) + stackEncoding B (fun j => w j.succ)) / B := by
  unfold stackEncoding
  rw [Fin.sum_univ_succ, add_div, Finset.sum_div]
  apply congrArg₂ (· + ·)
  · simp [div_eq_mul_inv]
  · apply Finset.sum_congr rfl
    intro i _
    simp only [Fin.val_succ, pow_succ, div_eq_mul_inv, mul_assoc]

open PEGeometricReference in
theorem wordStack_bound (m : ℕ) (hm : 2 ≤ m) {n : ℕ} (w : Fin n → Bool) :
    0 ≤ stackEncoding (stackBase m) w ∧ stackEncoding (stackBase m) w ≤ stackCap m := by
  induction n with
  | zero => simp [stackEncoding, stackCap_nonneg]
  | succ n ih =>
    have hB : 0 < (stackBase m : ℝ) := stackBase_pos m
    rw [stackEncoding_cons]
    obtain ⟨hl, hu⟩ := ih (fun j => w j.succ)
    have hd : 0 ≤ digit (w 0) ∧ digit (w 0) ≤ (m : ℝ) := by
      have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
      cases w 0 <;> simp [digit] <;> linarith
    exact ⟨div_nonneg (add_nonneg hd.1 hl) hB.le, (div_le_iff₀ hB).2 (by
      rw [mul_comm, stackBase_mul_cap]
      linarith [hd.2])⟩

def wordTop (m : ℕ) (hm : 2 ≤ m) : {n : ℕ} → (Fin n → Bool) → Fin (m+1)
  | 0, _ => 0
  | _+1, w => if w 0 then ⟨2, by omega⟩ else ⟨1, by omega⟩

open PEGeometricReference in
theorem wordStack_legal (m : ℕ) (hm : 2 ≤ m) {n : ℕ} (w : Fin n → Bool) :
    legalTop m (stackEncoding (stackBase m) w) (wordTop m hm w) := by
  cases n with
  | zero => simpa [wordTop, stackEncoding] using empty_legal m
  | succ n =>
    have hB : 0 < (stackBase m : ℝ) := stackBase_pos m
    obtain ⟨hl, hu⟩ := wordStack_bound m hm (fun j : Fin n => w j.succ)
    have hcast : ((wordTop m hm w).val : ℝ) = digit (w 0) := by
      cases h : w 0 <;> simp [wordTop, digit, h]
    have hn : (wordTop m hm w).val ≠ 0 := by cases h : w 0 <;> simp [wordTop, h]
    have hdec : stackBase m * ((digit (w 0) + stackEncoding (stackBase m) (fun j : Fin n => w j.succ)) /
        stackBase m) = digit (w 0) + stackEncoding (stackBase m) (fun j : Fin n => w j.succ) := by
      field_simp
    apply nonempty_legal m _ _ hn
    all_goals rw [stackEncoding_cons, hdec, hcast]
    · exact le_add_of_nonneg_right hl
    · linarith [hu]

open PEGeometricReference in
theorem eos_detector_exact (m : ℕ) (hm : 2 ≤ m) {n : ℕ} (w : Fin n → Bool)
    (i : Fin (m+1)) (h : ℝ) (hh : 0 < h) :
    indicator m i h 0 = (if i = 0 then h else 0) ∧
      indicator m i h (h * stackEncoding (stackBase m) w) =
        (if i = wordTop m hm w then h else 0) := by
  have hnear : (0 : ℝ) ≤ buffer m / (2 * stackBase m) :=
    div_nonneg (buffer_pos m).le (mul_nonneg two_pos.le (stackBase_pos m).le)
  constructor
  · exact indicator_scaled_near m i 0 h 0 0 hh (empty_legal m) (by simpa using hnear)
  · apply indicator_scaled_near m i _ h _ _ hh (wordStack_legal m hm w)
    simpa [mul_div_cancel_left₀ _ hh.ne'] using hnear

-- A.7 at m=3 and the paper's 110 stack, including the buffered radius.
#guard indicator 3 (0 : Fin 4) (1 : ℚ) 0 = 1
#guard indicator 3 (1 : Fin 4) (1 : ℚ) (-1/112) = 0
#guard indicator 3 (2 : Fin 4) (1 : ℚ) (145/512) = 1
#guard indicator 3 (2 : Fin 4) (3 : ℚ) (3*(145/512+1/112)) = 3

private def exampleSlots : DetectorSlots 16 3 where
  carrier := 0
  stack := fun s => ⟨s.val+1, by omega⟩
  out := fun t => ⟨(finProdFinEquiv t : Fin 8).val+3, by omega⟩
  injective := by
    intro s t h
    apply finProdFinEquiv.injective
    apply Fin.ext
    have h' := congrArg Fin.val h
    dsimp only at h'
    omega

private def exampleInput : Fin 16 → ℚ :=
  fun j => if j = 0 then 3 else if j = 2 then 3*(145/512) else 0

-- The executable matrix map writes the empty left marker, the right top
-- for 110, and leaves the carrier and the physical stack coordinate intact.
#guard detectorQ exampleSlots exampleInput (exampleSlots.out (0,0)) = 3
#guard detectorQ exampleSlots exampleInput (exampleSlots.out (1,2)) = 3
#guard detectorQ exampleSlots exampleInput (exampleSlots.out (1,0)) = 0
#guard detectorQ exampleSlots exampleInput 0 = 3 ∧
  detectorQ exampleSlots exampleInput 2 = exampleInput 2

#print axioms threshold_cast
#print axioms indicator_cast
#print axioms featureRow_dot
#print axioms threshold_fromRows
#print axioms detectorQ_slot
#print axioms detectorQ_preserves
#print axioms detectorLogical_eq
#print axioms threshold_near
#print axioms threshold_scaled_near
#print axioms indicator_near
#print axioms indicator_scaled_near
#print axioms wordStack_bound
#print axioms wordStack_legal
#print axioms eos_detector_exact

end CoconutDecember.PETargetDetect
