import PEJ5NativePlanHeader

/-!
Model and plan widths for the layer tail (§2, J.5–J.6).

The coefficient is fixed before choosing the word, deadline, row and layer.
The fixed rational data use the very same fractionOf as the installed panels.
For the varying data we keep the physical numerator and denominator returned
by the header, including any high padding. The hidden input and the incoming
score packets are separate, run-dependent obligations of the caller.
-/

namespace CoconutDecember.PEJ5LayerParameterWidth

open PEJ5WindowMachineTime GeometricClock LayerOutputResidual
open PEJ5NativePlanHeader
open PEJ5NativeLayerTail.Width (Params Weights)
open PEJ5FramedRowAndCache (fractionOf)
open PEJ3CacheRoundCodes (RationalWord)
open PEJ3BitSubtract (value)
open PEJ3WeightEncode (encode)
open I4 I10 J5

set_option autoImplicit false

variable {d D : ℕ} {net : Fin D → LayerWeights d}

/-- The width convention in Fits excludes the sign and field terminator. -/
def fixedBits (x : ℚ) : ℕ :=
  max (fractionOf x).numerator.2.length (fractionOf x).denominator.length

private def vectorBits {n : ℕ} (x : Fin n → ℚ) :=
  Finset.univ.sup fun i => fixedBits (x i)

private def matrixBits {n m : ℕ} (x : Matrix (Fin n) (Fin m) ℚ) :=
  Finset.univ.sup fun i => vectorBits (x i)

private theorem vector_fits {n B : ℕ} {x : Fin n → ℚ} (h : vectorBits x ≤ B)
    (i : Fin n) : Fits (fractionOf (x i)) B := by
  have hi : fixedBits (x i) ≤ vectorBits x :=
    Finset.le_sup (f := fun j => fixedBits (x j)) (Finset.mem_univ i)
  exact max_le_iff.mp (hi.trans h)

private theorem matrix_fits {n m B : ℕ} {x : Matrix (Fin n) (Fin m) ℚ}
    (h : matrixBits x ≤ B) (i : Fin n) (k : Fin m) : Fits (fractionOf (x i k)) B := by
  have hi : vectorBits (x i) ≤ matrixBits x :=
    Finset.le_sup (f := fun j => vectorBits (x j)) (Finset.mem_univ i)
  exact vector_fits (hi.trans h) k

def panelBits (W : LayerWeights d) (b : LayerBiases W) : ℕ :=
  max (max (matrixBits W.W1) (vectorBits b.b1))
    (max (max (matrixBits W.W2) (vectorBits b.b2))
      (max (matrixBits W.WO) (vectorBits b.bO)))

/-- All fixed fields of the two FFN affine maps and output projection. -/
theorem fixed_panels (W : LayerWeights d) (b : LayerBiases W) {B : ℕ}
    (h : panelBits W b ≤ B) :
    Weights W b B ∧
    (∀ i k, Fits (fractionOf (W.WO i k)) B) ∧
    ∀ i, Fits (fractionOf (b.bO i)) B := by
  simp only [panelBits,max_le_iff] at h
  obtain ⟨⟨h₁,b₁⟩,⟨h₂,b₂⟩,ho,bo⟩ := h
  exact ⟨⟨matrix_fits h₁,vector_fits b₁,matrix_fits h₂,vector_fits b₂⟩,
    matrix_fits ho,vector_fits bo⟩

private def layerBits (cfg : Recognizer net) (j : Fin D) :=
  max (panelBits (net j) (cfg.bias j)) ((blueprint cfg j).scale (baseWidth cfg j))

/-- Finite suprema of naturals have default zero, so no layer, head or
matrix entry has to be selected from a possibly empty index type. -/
def coefficient (cfg : Recognizer net) : ℕ :=
  max (max 1 (encode d).length)
    (max (max (fixedBits cfg.eps) (fixedBits (d : ℚ)⁻¹)) (Finset.univ.sup (layerBits cfg)))

theorem coefficient_pos (cfg : Recognizer net) : 0 < coefficient cfg :=
  (le_max_left 1 _).trans (le_max_left _ _)

theorem no_layers {empty : Fin 0 → LayerWeights d} (cfg : Recognizer empty) :
    coefficient cfg = max (max 1 (encode d).length)
      (max (fixedBits cfg.eps) (fixedBits (d : ℚ)⁻¹)) := by
  simp [coefficient]

private theorem scale_bound (cfg : Recognizer net) (j : Fin D) :
    panelBits (net j) (cfg.bias j) ≤ coefficient cfg ∧
    (blueprint cfg j).scale (baseWidth cfg j) ≤ coefficient cfg := by
  have h : layerBits cfg j ≤ Finset.univ.sup (layerBits cfg) :=
    Finset.le_sup (f := layerBits cfg) (Finset.mem_univ j)
  have le : layerBits cfg j ≤ coefficient cfg :=
    h.trans ((le_max_right _ _).trans (le_max_right _ _))
  exact max_le_iff.mp le

/-- Common bound for a window, with the model coefficient outside the row maximum. -/
def budget (cfg : Recognizer net) (w : List Bool) (H : ℕ) :=
  coefficient cfg * bits (windowLength w H) (Schedule145.peak cfg.encoding w cfg.a H)

theorem coefficient_le (cfg : Recognizer net) (w : List Bool) (H : ℕ) :
    coefficient cfg ≤ budget cfg w H :=
  Nat.le_mul_of_pos_right _ (by unfold bits; omega)

private theorem fits_up {x : RationalWord} {A B : ℕ} (h : Fits x A) (le : A ≤ B) :
    Fits x B := ⟨h.1.trans le,h.2.trans le⟩

/-- Group the exact argument types consumed by the layer tail and head blocks.
The variable words here are the original witnesses of Result. -/
def AtWidth (cfg : Recognizer net) (j : Fin D) (w : List Bool) (i : ℕ)
    (z : ScaleRoot.Word) (s : ℕ) (t : RationalWord)
    (v : Fin (net j).headCount → RationalWord) (B : ℕ) : Prop :=
  0 < value t.denominator ∧ 0 < t.getValue ∧
  Params d s cfg.eps t B ∧ Weights (net j) (cfg.bias j) B ∧
  (∀ u k, Fits (fractionOf ((net j).WO u k)) B) ∧
  (∀ u, Fits (fractionOf ((cfg.bias j).bO u)) B) ∧
  value z = s ∧ z.length ≤ B ∧ s ≤ B ∧
  ∀ h, 0 < value (v h).denominator ∧
    (v h).getValue = (((net j).heads h).bounds (radii cfg w i j)).V ∧ Fits (v h) B

variable {cfg : Recognizer net} {j : Fin D} {w : List Bool} {H i s ticks : ℕ}
    {z : ScaleRoot.Word} {t : RationalWord} {v : Fin (net j).headCount → RationalWord}

/-- No bound is inferred from rational equality. Widths for the plan come
from the actual padded words and grid of this call. -/
theorem of_result (h : Result cfg j w H i z s ticks t v) :
    AtWidth cfg j w i z s t v (budget cfg w H) := by
  obtain ⟨_,hz,lz,hs,_,pt,ht,ft,hv,_⟩ := h
  have u := coefficient_le cfg w H
  have a := u
  simp only [coefficient,max_le_iff] at a
  obtain ⟨⟨_,dim⟩,⟨eps,inv⟩,_⟩ := a
  have ⟨panel,scale⟩ := scale_bound cfg j
  have ⟨fw,fo,fb⟩ := fixed_panels (net j) (cfg.bias j) (panel.trans u)
  have le := Nat.mul_le_mul_right
    (bits (windowLength w H) (Schedule145.peak cfg.encoding w cfg.a H)) scale
  exact ⟨pt,ht,⟨dim,hs.trans le,max_le_iff.mp eps,fits_up ft le,max_le_iff.mp inv⟩,
    fw,fo,fb,hz,lz.trans le,hs.trans le,
    fun k => ⟨(hv k).1,(hv k).2.1,fits_up (hv k).2.2 le⟩⟩

/-- Combine independent width budgets by enlarging to the caller's B. -/
theorem of_result_le (h : Result cfg j w H i z s ticks t v)
    {B : ℕ} (le : budget cfg w H ≤ B) : AtWidth cfg j w i z s t v B := by
  obtain ⟨pt,ht,p,fw,fo,fb,hz,lz,hs,hv⟩ := of_result h
  exact ⟨pt,ht,p.mono le,fw.mono le,fun u k => fits_up (fo u k) le,
    fun u => fits_up (fb u) le,hz,lz.trans le,hs.trans le,
    fun k => ⟨(hv k).1,(hv k).2.1,fits_up (hv k).2.2 le⟩⟩

/-- In particular the same U works for all calls of all layers. -/
theorem of_result_factor (h : Result cfg j w H i z s ticks t v)
    {U : ℕ} (hu : coefficient cfg ≤ U) :
    AtWidth cfg j w i z s t v
      (U * bits (windowLength w H) (Schedule145.peak cfg.encoding w cfg.a H)) :=
  of_result_le h (Nat.mul_le_mul_right _ hu)

/-- For a legal recognizer the V word also carries the extra unit of
the value projection radius, even for zero matrices and biases. -/
theorem value_ge_one (h : Result cfg j w H i z s ticks t v)
    (valid : cfg.Valid) (k : Fin (net j).headCount) : 1 ≤ (v k).getValue := by
  have hr : 0 ≤ radii cfg w i j := by
    cases mode : cfg.encoding with
    | none =>
      simp only [radii,mode]
      exact (by positivity : (0 : ℚ) ≤ (d : ℚ) + 1).trans (normalizedRadius_le_noPERadius _ _)
    | geometric base =>
      have hb : 1 < base := by simpa only [Recognizer.Valid,mode] using valid
      have hn := baseline_nonneg cfg base hb w j
      simp only [radii,mode,PEJ6StandardOnlineTrajectory.standardRadius,
        PEJ6QuadraticWindowGain.windowRadius]
      split
      · exact mul_nonneg hn (Nat.cast_nonneg _)
      · exact hn
  obtain ⟨_,_,_,_,_,_,_,_,hv,_⟩ := h
  rw [(hv k).2.1]
  let W := (net j).heads k
  have m := mul_nonneg (matrixBound_nonneg W.WV) hr
  have b := biasBound_nonneg W.bV
  change 1 ≤ affineRadius W.WV W.bV (radii cfg w i j) 1
  unfold affineRadius
  linarith

end CoconutDecember.PEJ5LayerParameterWidth
