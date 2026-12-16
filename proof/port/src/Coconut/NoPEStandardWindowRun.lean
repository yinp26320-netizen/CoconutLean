import Coconut.T7FirstLower
import Mathlib.Data.Nat.Log

/-!
# Standard NoPE window on the rational `Reached` interface

145-page manuscript e882d36c, §2.2–2.3 and Appendices I.4–I.5, J.1–J.5.
The scalar rules below specialize the numerical declarations used by
`T5UniformSingleTape.numerical` at `.none` to the shared-width head shape.
They supply the data of the existing head and normalization certificates.
Indices inside `Reached` are zero based, so the first absolute position is 1.
-/

namespace Coconut.NoPEStandardWindowRun
open T7FirstLower T7FirstLower.Reached
open scoped BigOperators
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
variable {ι : Type} [Fintype ι] {a N g d i : ℕ}

/-- J.1, J.3 and J.4. These rational formulas follow DyadicGuard and
SqrtBisection on the 4.33 branch, with the same equality tests. -/
def rowUnit (q : ℕ) : ℚ := 1 / (2 : ℚ)^q
def guardBits (T : ℚ) : ℕ := Nat.clog 2 ⌈T⌉₊

theorem guardBits_le_iff (T : ℚ) (k : ℕ) :
    guardBits T ≤ k ↔ T ≤ (2 : ℚ)^k := by
  rw [guardBits, Nat.clog_le_iff_le_pow (by decide : 1 < 2), Nat.ceil_le]
  norm_cast

theorem guardBits_spec (T : ℚ) : T ≤ (2 : ℚ)^(guardBits T) :=
  (guardBits_le_iff T _).1 le_rfl

/-- Least precision for a strictly positive dyadic error budget. -/
def dyadicBits (tol : ℚ) : ℕ := guardBits (1/tol)

theorem dyadicBits_le_iff (tol : ℚ) (s : ℕ) (htol : 0 < tol) :
    dyadicBits tol ≤ s ↔ 1 / (2 : ℚ)^s ≤ tol := by
  rw [dyadicBits, guardBits_le_iff, div_le_iff₀ htol,
    div_le_iff₀ (by positivity : (0 : ℚ) < 2^s), mul_comm tol]

theorem dyadicBits_spec (tol : ℚ) (htol : 0 < tol) :
    1 / (2 : ℚ)^(dyadicBits tol) ≤ tol :=
  (dyadicBits_le_iff tol _ htol).1 le_rfl

/-- Least precision s for the vector write budget √d · 2⁻ˢ ≤ τ/2.
The constructor computes with the rational squared threshold 4d/τ². -/
def vectorBits (d : ℕ) (τ : ℚ) : ℕ :=
  (guardBits (4 * d / τ^2) + 1) / 2

theorem vectorBits_le_iff (d : ℕ) (τ : ℚ) (s : ℕ) (hτ : 0 < τ) :
    vectorBits d τ ≤ s ↔ Real.sqrt (d : ℝ) / 2^s ≤ (τ : ℝ) / 2 := by
  have hceil : vectorBits d τ ≤ s ↔ guardBits (4 * d / τ^2) ≤ 2*s := by
    unfold vectorBits
    omega
  have hpow : (2 : ℚ)^(2*s) = ((2 : ℚ)^s)^2 := by rw [Nat.mul_comm, pow_mul]
  have hnonneg : 0 ≤ ((τ : ℝ) / 2) * 2^s := by positivity
  rw [hceil, guardBits_le_iff, hpow, div_le_iff₀ (sq_pos_of_pos hτ),
    div_le_iff₀ (by positivity : (0 : ℝ) < 2^s), Real.sqrt_le_left hnonneg]
  norm_cast
  push_cast
  constructor <;> intro h <;> nlinarith only [h]

theorem vectorBits_spec (d : ℕ) (τ : ℚ) (hτ : 0 < τ) :
    Real.sqrt (d : ℝ) / 2^(vectorBits d τ) ≤ (τ : ℝ) / 2 :=
  (vectorBits_le_iff d τ _ hτ).1 le_rfl


def sqrtBracket (A δ L U : ℚ) (steps : ℕ) : ℚ × ℚ :=
  match steps with
  | 0 => (L, U)
  | n+1 =>
    if U - L ≤ δ then (L, U) else
    let m := (L + U) / 2
    if m^2 = A then (m, m) else
    if m^2 < A then sqrtBracket A δ m U n else sqrtBracket A δ L m n

theorem sqrtBracket_spec (A δ L U : ℚ) (steps : ℕ)
    (hL : 0 < L) (hLU : L ≤ U) (hlo : L^2 ≤ A) (hhi : A ≤ U^2)
    (hδ : 0 ≤ δ) (hsteps : (U - L) / 2^steps ≤ δ) :
    let b := sqrtBracket A δ L U steps
    L ≤ b.1 ∧ b.1 ≤ b.2 ∧ b.1^2 ≤ A ∧ A ≤ b.2^2 ∧ b.2 - b.1 ≤ δ := by
  induction steps generalizing L U with
  | zero =>
    exact ⟨le_rfl, hLU, hlo, hhi, by simpa only [sqrtBracket, pow_zero, div_one] using hsteps⟩
  | succ n ih =>
    let m := (L + U) / 2
    have hLm : L ≤ m := by dsimp [m]; linarith
    have hmU : m ≤ U := by dsimp [m]; linarith
    have hwidth : ((U - L) / 2) / 2^n ≤ δ := by
      simpa only [div_div, pow_succ'] using hsteps
    dsimp only [sqrtBracket]
    split
    · rename_i h
      exact ⟨le_rfl, hLU, hlo, hhi, h⟩
    · split
      · rename_i h
        exact ⟨hLm, le_rfl, h.le, h.ge, by simpa using hδ⟩
      · split
        · rename_i h
          have hstep' : (U-m) / 2^n ≤ δ := by
            have he : U-m = (U-L)/2 := by dsimp [m]; ring
            rwa [he]
          obtain ⟨hb, rest⟩ := ih m U (hL.trans_le hLm) hmU h.le hhi hstep'
          exact ⟨hLm.trans hb, rest⟩
        · rename_i h
          have hstep' : (m-L) / 2^n ≤ δ := by
            have he : m-L = (U-L)/2 := by dsimp [m]; ring
            rwa [he]
          exact ih L m hL hLm hlo (le_of_not_gt h) hstep'

/-- The upper rational endpoint overestimates the real square root by
at most the requested rational tolerance. -/
theorem sqrtBracket_upper (A δ L U : ℚ) (steps : ℕ)
    (hL : 0 < L) (hLU : L ≤ U) (hlo : L^2 ≤ A) (hhi : A ≤ U^2)
    (hδ : 0 ≤ δ) (hsteps : (U - L) / 2^steps ≤ δ) :
    let b := sqrtBracket A δ L U steps
    (L : ℝ) ≤ Real.sqrt A ∧ Real.sqrt A ≤ (b.2 : ℝ) ∧
      (b.2 : ℝ) - Real.sqrt A ≤ δ := by
  let b := sqrtBracket A δ L U steps
  obtain ⟨hbase, hord, h₁, h₂, hw⟩ := sqrtBracket_spec A δ L U steps hL hLU hlo hhi hδ hsteps
  change L ≤ b.1 at hbase
  change b.1 ≤ b.2 at hord
  change b.1^2 ≤ A at h₁
  change A ≤ b.2^2 at h₂
  change b.2 - b.1 ≤ δ at hw
  have hbase' : (L : ℝ) ≤ b.1 := by exact_mod_cast hbase
  have h₁' : (b.1 : ℝ)^2 ≤ A := by exact_mod_cast h₁
  have h₂' : (A : ℝ) ≤ (b.2 : ℝ)^2 := by exact_mod_cast h₂
  have hw' : (b.2 : ℝ) - (b.1 : ℝ) ≤ δ := by exact_mod_cast hw
  have hnonneg : 0 ≤ (b.2 : ℝ) := by exact_mod_cast hL.le.trans (hbase.trans hord)
  have hleft : (b.1 : ℝ) ≤ Real.sqrt A := Real.le_sqrt_of_sq_le h₁'
  have hright : Real.sqrt A ≤ (b.2 : ℝ) := (Real.sqrt_le_left hnonneg).2 h₂'
  exact ⟨hbase'.trans hleft, hright, by change (b.2 : ℝ) - Real.sqrt A ≤ _; linarith⟩

/-- The least sufficient worst-case number of halvings in (J.7), computed
on rational input without evaluating a transcendental logarithm. -/
def bisectionFuel (δ L U : ℚ) : ℕ := Nat.clog 2 ⌈(U-L) / δ⌉₊

theorem bisectionFuel_le_iff (δ L U : ℚ) (n : ℕ) (hδ : 0 < δ) :
    bisectionFuel δ L U ≤ n ↔ (U-L) / 2^n ≤ δ := by
  unfold bisectionFuel
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2), Nat.ceil_le]
  push_cast
  rw [div_le_iff₀ hδ, div_le_iff₀ (by positivity : (0:ℚ) < 2^n), mul_comm δ]

theorem bisectionFuel_sufficient (δ L U : ℚ) (hδ : 0 < δ) :
    (U-L) / 2^(bisectionFuel δ L U) ≤ δ :=
  (bisectionFuel_le_iff δ L U _ hδ).1 le_rfl



def bracket (A δ L U : ℚ) (hL : 0 < L) (hLU : L ≤ U)
    (hl : L^2 ≤ A) (hu : A ≤ U^2) (hδ : 0 < δ) : RootBracket (A:ℝ) (δ:ℝ) :=
  let t := bisectionFuel δ L U
  let p := sqrtBracket_upper A δ L U t hL hLU hl hu hδ.le (bisectionFuel_sufficient δ L U hδ)
  ⟨(sqrtBracket A δ L U t).2,p.2.1,p.2.2⟩

theorem sqrtBracket_exact {A δ L U : ℚ} (n : ℕ) (hw : δ < U-L)
    (he : ((L+U)/2)^2 = A) :
    sqrtBracket A δ L U (n+1) = ((L+U)/2,(L+U)/2) := by
  simp [sqrtBracket, not_le.mpr hw, he]

theorem grid_unit {k : ℕ} {τ : ℚ} (hk : 0 < k) (hτ : 0 < τ) :
    1 / (2:ℝ)^(vectorBits k τ) ≤ (τ:ℝ)/2 :=
  (div_le_div_of_nonneg_right (Real.one_le_sqrt.mpr (by exact_mod_cast hk)) (by positivity)).trans
    (vectorBits_spec k τ hτ)

end Coconut.NoPEStandardWindowRun

namespace Coconut.NoPEStandardWindowRun
open T7FirstLower T7FirstLower.Reached
open scoped BigOperators
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
variable {ι : Type} [Fintype ι] {a N g d i : ℕ}

open Fixed.Budget (amp bias amp_nonneg bias_nonneg residualFF)

/-- The common head shape is built into AffineHead. The persistent bound
covers the hidden stream and all key/value widths. -/
structure Shape (bs : List (Layer ι)) (eps : ℚ) (dmax : ℕ) : Prop where
  positive : 0 < eps
  uniform : ∀ B ∈ bs, B.eps = eps
  hidden : Fintype.card ι ≤ dmax
  heads : ∀ B ∈ bs, ∀ j, B.width j ≤ dmax

def normalized (ι : Type) [Fintype ι] : ℚ := Fintype.card ι + (1:ℚ)

def embeddingMax (T : Alphabet ι) :=
  max 0 (max (bias T.bos) (max (bias T.eos) (max (bias (T.bit false)) (bias (T.bit true)))))

def noPERadius (T : Alphabet ι) : ℚ := max (normalized ι) (embeddingMax T + 1)

theorem normalized_one (ι : Type) [Fintype ι] : 1 ≤ normalized ι :=
  le_add_of_nonneg_left (Nat.cast_nonneg _)

theorem coordinate_le (x : ι → ℚ) (k : ι) : |x k| ≤ bias x :=
  Finset.single_le_sum (f := fun i => |x i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)

theorem prompt_le (T : Alphabet ι) (w : List Bool) (i : ℕ) (k : ι) :
    |T.prompt w i k| ≤ noPERadius T := by
  apply (coordinate_le _ _).trans
  refine le_trans ?_ (le_max_right (normalized ι) (embeddingMax T + 1))
  apply le_trans _ (le_add_of_nonneg_right zero_le_one)
  unfold embeddingMax
  cases i with
  | zero => exact le_max_of_le_right (le_max_left _ _)
  | succ i =>
    simp only [Alphabet.prompt]
    cases w[i]? with
    | none => exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
    | some b =>
      apply le_max_of_le_right
      apply le_max_of_le_right
      apply le_max_of_le_right
      cases b
      · exact le_max_left _ _
      · exact le_max_right _ _

/-- I.5 matrix and bias sums are the existing rational amp and bias.
Only stored projections are enlarged by one. -/
def Q (R : ℚ) (h : AffineHead ι d) := amp h.WQ * R + bias h.bQ + 0
def K (R : ℚ) (h : AffineHead ι d) := amp h.WK * R + bias h.bK + 1
def V (R : ℚ) (h : AffineHead ι d) := amp h.WV * R + bias h.bV + 1

def D (R : ℚ) (h : AffineHead ι d) :=
  amp h.WV + 2 * V R h * (K R h * amp h.WQ + Q R h * amp h.WK)
def G (R : ℚ) (h : AffineHead ι d) := 1 + 2 * V R h * Q R h
def A (R : ℚ) (B : Layer ι) :=
  residualFF B / B.eps * (1 + amp B.WO * ∑ j, D R (B.heads j))
def M (R : ℚ) (B : Layer ι) :=
  3 + residualFF B / B.eps * amp B.WO * ((∑ j, G R (B.heads j)) + (B.H : ℚ))
    + max 1 (1 / B.eps) * residualFF B

theorem M_lower {R : ℚ} (hr : 0 ≤ R) (B : Layer ι) : 3 ≤ M R B := by
  have hG (j : Fin B.H) : 0 ≤ G R (B.heads j) := by
    let h := B.heads j
    have a := amp_nonneg h.WQ
    have b := bias_nonneg h.bQ
    have c := amp_nonneg h.WV
    have e := bias_nonneg h.bV
    change 0 ≤ G R h
    unfold G V Q
    positivity
  have hb := B.eps_pos
  have hr' : 0 ≤ residualFF B :=
    add_nonneg zero_le_one (mul_nonneg (amp_nonneg _) (amp_nonneg _))
  have ho := amp_nonneg B.WO
  have hs := Finset.sum_nonneg (s := Finset.univ) (fun j _ => hG j)
  unfold M
  exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))

def layerMax {n : ℕ} (v : Fin n → ℚ) : ℚ :=
  (insert 0 (Finset.univ.image v)).max' ⟨0,Finset.mem_insert_self ..⟩

/-- I.4: r is the incoming gain. Save both cache terms before stepping
to the next layer. Only the terminal hidden gain belongs to the maximum. -/
def recordMax (R r : ℚ) : List (Layer ι) → ℚ
  | [] => r
  | B :: bs =>
    max (layerMax (fun j => max (amp (B.heads j).WK*r+1) (amp (B.heads j).WV*r+1)))
      (recordMax (normalized ι) (A R B*r+1) bs)

def Cev (T : Alphabet ι) (bs : List (Layer ι)) := max 1 (recordMax (noPERadius T) 0 bs)

def peakM (R : ℚ) : List (Layer ι) → ℚ
  | [] => 0
  | B :: bs => max (M R B) (peakM (normalized ι) bs)

def noPEGuard (dmax : ℕ) (C m : ℚ) := vectorBits dmax (1 / (C*m))

def guard (T : Alphabet ι) (bs : List (Layer ι)) (dmax : ℕ) :=
  noPEGuard dmax (Cev T bs) (peakM (noPERadius T) bs)

/-- An exact dimensional guard suffices for the coordinate-level
obligations in Reached.Allocation. It is chosen before the word or horizon. -/
theorem store_bound {dmax : ℕ} {C m μ : ℚ} (hd : 0 < dmax)
    (hc : 1 ≤ C) (hm : 3 ≤ μ) (hl : μ ≤ m) :
    2 * C * μ ≤ (2:ℚ)^noPEGuard dmax C m := by
  have cp : 0 < C := by linarith
  have mp : 0 < m := by linarith
  let s := noPEGuard dmax C m
  have h : 1/(2:ℚ)^s ≤ 1/(C*m)/2 := by
    have u := grid_unit hd (show 0 < 1/(C*m) by positivity)
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast at u ⊢
    exact u
  rw [div_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,one_mul] at h
  change _ ≤ (2:ℚ)^s
  exact (show 2*C*μ ≤ C*m*2 by nlinarith).trans h

def allocation {dmax : ℕ} {R C m : ℚ} (B : Layer ι)
    (hd : 0 < dmax) (hr : 0 ≤ R) (hc : 1 ≤ C) (hm : M R B ≤ m) :
    Allocation (noPEGuard dmax C m) :=
  ⟨C,M R B,hc,M_lower hr B,store_bound hd hc (M_lower hr B) hm⟩

theorem allocation_row {dmax : ℕ} {R C m : ℚ} (B : Layer ι)
    (hd : 0 < dmax) (hr : 0 ≤ R) (hc : 1 ≤ C) (hm : M R B ≤ m)
    (a N i : ℕ) :
    (allocation B hd hr hc hm).zeta a N i = rowUnit (a * (N^8 + (i+1))) / C / M R B := rfl

end Coconut.NoPEStandardWindowRun

namespace Coconut.NoPEStandardWindowRun
open T7FirstLower T7FirstLower.Reached
open scoped BigOperators
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
variable {ι : Type} [Fintype ι] {a N g d i : ℕ}

open Fixed.Budget (amp bias)

theorem layerMax_le_iff {v : Fin d → ℚ} {x : ℚ} :
    layerMax v ≤ x ↔ 0 ≤ x ∧ ∀ j, v j ≤ x := by
  constructor
  · intro h
    refine ⟨le_trans (Finset.le_max' _ _ (Finset.mem_insert_self ..)) h,fun j => ?_⟩
    exact le_trans (Finset.le_max' _ _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem v (Finset.mem_univ j)))) h
  · rintro ⟨h,hv⟩
    apply Finset.max'_le
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hn
    · exact h
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hn
    exact hv j

theorem layerMax_zero (v : Fin 0 → ℚ) : layerMax v = 0 :=
  le_antisymm (layerMax_le_iff.mpr ⟨le_rfl,fun j => j.elim0⟩)
    (layerMax_le_iff.mp le_rfl).1

theorem layerMax_succ (v : Fin (d+1) → ℚ) :
    layerMax v = max (v 0) (layerMax fun j : Fin d => v j.succ) := by
  apply le_antisymm
  · refine layerMax_le_iff.mpr ⟨(layerMax_le_iff.mp le_rfl).1.trans (le_max_right ..),?_⟩
    intro j
    refine Fin.cases (le_max_left ..) (fun k => ?_) j
    exact ((layerMax_le_iff.mp le_rfl).2 k).trans (le_max_right ..)
  · obtain ⟨hn,hv⟩ := layerMax_le_iff.mp (le_refl (layerMax v))
    exact max_le (hv 0) (layerMax_le_iff.mpr ⟨hn,fun k => hv k.succ⟩)

def embedding (T : Alphabet ι) : Fin 4 → ι → ℚ := ![T.bos,T.bit false,T.bit true,T.eos]

theorem noPERadius_indexed (T : Alphabet ι) : noPERadius T =
    max ((Fintype.card ι:ℚ) + 1) (layerMax (fun j => bias (embedding T j)) + 1) := by
  have h : layerMax (fun j => bias (embedding T j)) = embeddingMax T := by
    rw [layerMax_succ,layerMax_succ,layerMax_succ,layerMax_succ,layerMax_zero]
    change max (bias T.bos) (max (bias (T.bit false)) (max (bias (T.bit true))
      (max (bias T.eos) 0))) = _
    unfold embeddingMax
    simp only [max_assoc,max_comm,max_left_comm]
  rw [h]
  rfl

/-- First layer vs subsequent layers, even at a feedback row. -/
def radiusAt {ι : Type} [Fintype ι] (R : ℚ) (j : Fin d) : ℚ :=
  if j.val = 0 then R else normalized ι

def modelFactors (R : ℚ) (net : Fin d → Layer ι) (j : Fin d) :=
  M (radiusAt (ι := ι) R j) (net j)

theorem peakM_indexed (R : ℚ) (net : Fin d → Layer ι) :
    peakM R (List.ofFn net) = layerMax (modelFactors R net) := by
  induction d generalizing R with
  | zero => rw [layerMax_zero,List.ofFn_zero,peakM]
  | succ n ih =>
    rw [List.ofFn_succ,peakM,layerMax_succ,ih]
    congr 1
    apply congrArg layerMax
    funext j
    simp [modelFactors,radiusAt]

def layerScale (f : Fin d → ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => (if h : n < d then f ⟨n,h⟩ else 0) * layerScale f n + 1

def gainAt (r : ℚ) (B : Layer ι) :=
  layerMax (fun j => max (amp (B.heads j).WK*r+1) (amp (B.heads j).WV*r+1))

theorem recordMax_indexed (R : ℚ) (net : Fin d → Layer ι) (r : ℕ → ℚ)
    (step : ∀ j : Fin d, r (j.val+1) =
      A (radiusAt (ι := ι) R j) (net j) * r j.val + 1) :
    max 1 (recordMax R (r 0) (List.ofFn net)) =
      max (max 1 (r d)) (layerMax fun j : Fin d => gainAt (r j.val) (net j)) := by
  induction d generalizing R r with
  | zero =>
    rw [layerMax_zero,List.ofFn_zero,recordMax]
    exact (max_eq_left (zero_le_one.trans (le_max_left ..))).symm
  | succ n ih =>
    have st : r 1 = A R (net 0) * r 0 + 1 := step 0
    have rest := ih (normalized ι) (fun j => net j.succ) (fun i => r (i+1))
      (fun j => by simpa [radiusAt] using step j.succ)
    rw [List.ofFn_succ,recordMax,← st,layerMax_succ]
    rw [← max_assoc, max_comm (1:ℚ),max_assoc]
    rw [rest]
    exact max_left_comm _ _ _

/-- The indexed I.4 constant has exactly the final hidden term and the
two birth terms for every head, with the incoming gain at that layer. -/
theorem Cev_indexed (T : Alphabet ι) (net : Fin d → Layer ι) :
    let r := layerScale (fun j => A (radiusAt (ι := ι) (noPERadius T) j) (net j))
    Cev T (List.ofFn net) =
      max (max 1 (r d)) (layerMax fun j : Fin d => gainAt (r j.val) (net j)) := by
  intro r
  have step (j : Fin d) : r (j.val+1) =
      A (radiusAt (ι := ι) (noPERadius T) j) (net j) * r j.val + 1 := by
    simp [r,layerScale,j.isLt]
  exact recordMax_indexed _ net r step

end Coconut.NoPEStandardWindowRun

namespace Coconut.NoPEStandardWindowRun
open T7FirstLower T7FirstLower.Reached
open scoped BigOperators
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
variable {ι : Type} [Fintype ι] {a N g d i : ℕ}

/-- J.4: the bound depends on the actual rational residual, not a model
box. All coordinates share the same returned upper endpoint. -/
def centeredBound (x : ι → ℚ) : ℚ := Fixed.Budget.bias (center x)
def lowerRoot (eps : ℚ) := rowUnit (dyadicBits eps)
def upperRoot (eps B : ℚ) := (2:ℚ) ^ guardBits (max 2 (eps + B^2))
def rootTolerance (eps B τ : ℚ) :=
  rowUnit (dyadicBits (τ * lowerRoot eps ^ 2 / (2 * max 1 B)))

def denominator (eps τ : ℚ) (x : ι → ℚ) :=
  let L := lowerRoot eps
  let U := upperRoot eps (centeredBound x)
  let δ := rootTolerance eps (centeredBound x) τ
  (sqrtBracket (radicand x eps) δ L U (bisectionFuel δ L U)).2

def layerGrid (last : Bool) (d : ℕ) (τ : ℚ) (s : ℕ) : ℕ :=
  if last then s else vectorBits d τ

def normalizeWithPlan (eps τ : ℚ) (s : ℕ) (last : Bool) (x : ι → ℚ) (j : ι) :=
  roundQ (layerGrid last (Fintype.card ι) τ s) (center x j / denominator eps τ x)

theorem lower_bounds (eps : ℚ) (he : 0 < eps) :
    0 < lowerRoot eps ∧ lowerRoot eps ≤ 1 ∧ lowerRoot eps ^ 2 ≤ eps := by
  have hl : 0 < lowerRoot eps := by unfold lowerRoot rowUnit; positivity
  have hu : lowerRoot eps ≤ 1 :=
    (div_le_self zero_le_one (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2)))
  refine ⟨hl,hu,le_trans ?_ (dyadicBits_spec eps he)⟩
  change lowerRoot eps ^ 2 ≤ lowerRoot eps
  nlinarith

theorem tolerance_spec (eps B τ : ℚ) (he : 0 < eps) (ht : 0 < τ) :
    0 < rootTolerance eps B τ ∧
      rootTolerance eps B τ ≤ τ * lowerRoot eps ^ 2 / (2 * max 1 B) := by
  have hl := (lower_bounds eps he).1
  exact ⟨by unfold rootTolerance rowUnit; positivity,dyadicBits_spec _ (by positivity)⟩

variable [Nonempty ι]

theorem upper_bounds (eps : ℚ) (x : ι → ℚ) :
    2 ≤ upperRoot eps (centeredBound x) ∧
    radicand x eps ≤ upperRoot eps (centeredBound x) ^ 2 := by
  let B := centeredBound x
  have hb (j : ι) : |center x j| ≤ B := coordinate_le _ _
  have hn : 0 ≤ B := Fixed.Budget.bias_nonneg _
  have hd : (0:ℚ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hs : (∑ j, (center x j)^2) / (Fintype.card ι:ℚ) ≤ B^2 := by
    rw [div_le_iff₀ hd]
    calc
      _ ≤ ∑ _ : ι, B^2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← sq_abs (center x j)]
        exact (sq_le_sq₀ (abs_nonneg _) hn).mpr (hb j)
      _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm]
  have h : max 2 (eps+B^2) ≤ upperRoot eps B := guardBits_spec _
  obtain ⟨h₂,h₃⟩ := max_le_iff.mp h
  refine ⟨h₂,?_⟩
  unfold radicand
  change _ ≤ upperRoot eps B ^ 2
  nlinarith only [hs,h₂,h₃]

/-- Package the actual shared endpoint as the existing J.4 certificate. -/
noncomputable def norm (p : Allocation g) (a N i : ℕ) (eps : ℚ) (he : 0 < eps)
    (last : Bool) (x : ι → ℚ) : NormCall x eps (rowError a N i) := by
  let τ := p.zeta a N i
  let B := centeredBound x
  let s := a * (N^8+(i+1)) + g
  have hp := (p.bounds a N i).1
  have hb := (p.bounds a N i).2.2.1
  have hg := (p.bounds a N i).2.2.2
  have hl := (lower_bounds eps he).1
  have h1 := (lower_bounds eps he).2.1
  have h2 := (lower_bounds eps he).2.2
  have hu := (upper_bounds eps x).1
  have h3 := (upper_bounds eps x).2
  have hd := (tolerance_spec eps B τ he hp).1
  have hw := (tolerance_spec eps B τ he hp).2
  have hlu : lowerRoot eps ≤ upperRoot eps B := h1.trans ((by norm_num : (1:ℚ) ≤ 2).trans hu)
  have hlo : lowerRoot eps ^ 2 ≤ radicand x eps :=
    h2.trans (le_add_of_nonneg_left
      (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)))
  refine {
    τ := τ, L := lowerRoot eps, U := B, δ := rootTolerance eps B τ,
    bits := layerGrid last (Fintype.card ι) τ s, budget := hb,
    pos := by exact_mod_cast hl, lower := by exact_mod_cast h2, range_bound := ?_,
    root := bracket _ _ _ _ hl hlu hlo h3 hd, root_guard := ?_, grid_guard := ?_ }
  · intro k
    exact_mod_cast coordinate_le (center x) k
  · have r := (Rat.cast_le (K := ℝ)).mpr hw
    push_cast at r
    exact r
  · cases last
    · exact grid_unit Fintype.card_pos hp
    · have r := (Rat.cast_le (K := ℝ)).mpr hg
      push_cast at r
      exact r

theorem norm_result (p : Allocation g) (a N i : ℕ) (eps : ℚ) (he : 0 < eps)
    (last : Bool) (x : ι → ℚ) :
    (norm p a N i eps he last x).result =
      normalizeWithPlan eps (p.zeta a N i) (a * (N^8+(i+1)) + g) last x := rfl

theorem norm_last (p : Allocation g) (a N i : ℕ) (eps : ℚ) (he : 0 < eps)
    (x : ι → ℚ) (j : ι) :
    (norm p a N i eps he true x).result j =
      grid a N g i (center x j / denominator eps (p.zeta a N i) x) := rfl

end Coconut.NoPEStandardWindowRun

namespace Coconut.NoPEStandardWindowRun
open T7FirstLower T7FirstLower.Reached
open scoped BigOperators
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
variable {ι : Type} [Fintype ι] {a N g d i : ℕ}

open Fixed (Rows raw)

def dotBound (q : Fin d → ℚ) (z : Fin (i+1) → Entry d) := ∑ j, |dotQ q (z j)|
def scoreTolerance (τ v : ℚ) := τ / (8 * max 1 v)
def scaleWidth (tol D₀ : ℚ) := rowUnit (dyadicBits (tol / max 1 D₀))
def scaleDen (d : ℕ) (δ : ℚ) : ℚ :=
  (sqrtBracket d δ 1 ((d : ℚ)+1) (bisectionFuel δ 1 ((d : ℚ)+1))).2
def exponentialBits (m : ℕ) (τ v : ℚ) := dyadicBits (τ / (8 * (m : ℚ) * max 1 v))

def scaleRoot (d : ℕ) (hd : 0 < d) (δ : ℚ) (hδ : 0 < δ) : RootBracket (d:ℝ) (δ:ℝ) := by
  have h : (1:ℚ) ≤ d := by exact_mod_cast hd
  let t := bracket (d:ℚ) δ 1 ((d:ℚ)+1) zero_lt_one (by linarith) (by simpa using h)
    (by nlinarith) hδ
  exact ⟨t.top,by simpa using t.above,by simpa using t.width⟩

theorem visible_value {R : ℚ} (hr : 0 ≤ R) (h : AffineHead ι d) (x : Rows ι R)
    (a N g i : ℕ) (j : Fin (i+1)) (k : Fin d) :
    |(visible a N g h (raw x) i j).value k| ≤ V R h := by
  let y := affine h.WV h.bV (raw x j.val) k
  have cap : |y| ≤ Fixed.affineCap h.WV h.bV R :=
    Fixed.affine_le _ _ hr (x j.val).property k
  have eq : Fixed.affineCap h.WV h.bV R = Fixed.Budget.amp h.WV * R + Fixed.Budget.bias h.bV :=
    by simp [Fixed.affineCap,Fixed.Budget.amp,Fixed.Budget.bias,Finset.sum_add_distrib,Finset.sum_mul]
  rw [eq] at cap
  change |grid a N g j.val y| ≤ _
  have hg : |grid a N g j.val y - y| ≤ (1:ℚ) := by
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    rw [grid_eq]
    exact (floorRow_error a N g j.val (y:ℝ)).trans (Fixed.error_unit a N j.val)
  unfold V
  linarith [abs_sub_abs_le_abs_sub (grid a N g j.val y) y]

/-- J.3 uses D₀ from this very prefix, not a layer-wide input cap.
The value radius and the tolerance are the ones of this head and layer. -/
noncomputable def head (p : Allocation g) (a N i : ℕ) (hd : 0 < d)
    (q : Fin d → ℚ) (z : Fin (i+1) → Entry d) (v : ℚ)
    (hv : ∀ j k, |(z j).value k| ≤ v) : HeadBudget q z (rowError a N i) := by
  let τ := p.zeta a N i
  let D₀ := dotBound q z
  have hp := (p.bounds a N i).1
  have hu := (p.bounds a N i).2.1
  have hη := (p.bounds a N i).2.2.1
  have ht : 0 < τ := hp
  have v1 : 1 ≤ max 1 v := le_max_left _ _
  have d1 : 1 ≤ max 1 D₀ := le_max_left _ _
  let tol := scoreTolerance τ v
  let δ := scaleWidth tol D₀
  let μ := τ / (8 * (((i+1:ℕ):ℚ)) * max 1 v)
  have hδ : 0 < δ := by unfold δ scaleWidth rowUnit; positivity
  have hδ' : δ ≤ tol / max 1 D₀ := dyadicBits_spec _ (by unfold tol scoreTolerance; positivity)
  have hμ : 0 < μ := by unfold μ; positivity
  have hlt : μ < 1 := by
    unfold μ
    rw [div_lt_iff₀ (by positivity)]
    have hz : (8:ℚ) ≤ 8 * ((i+1:ℕ):ℚ) := by push_cast; linarith [Nat.cast_nonneg (α := ℚ) i]
    change τ ≤ 1 at hu
    nlinarith
  let b := exponentialBits (i+1) τ v
  have hb : 1/(2:ℚ)^b ≤ μ := dyadicBits_spec _ hμ
  have hpos : 1 ≤ b := by
    by_contra! h
    have e : b = 0 := by omega
    rw [e,pow_zero,div_one] at hb
    exact not_lt_of_ge hb hlt
  refine {
    τ := τ, V := v, D := D₀, δ := δ, bits := vectorBits d τ, b := b,
    bpos := hpos, width_pos := hd, pos := by exact_mod_cast ht,
    unit := by exact_mod_cast hu, budget := hη, value_bound := ?_, dot_bound := ?_,
    root := scaleRoot d hd δ hδ, scale_guard := ?_, weight_guard := ?_,
    grid_guard := grid_unit hd ht }
  · intro j k
    exact_mod_cast hv j k
  · intro j
    have h : |dotQ q (z j)| ≤ D₀ :=
      Finset.single_le_sum (f := fun l => |dotQ q (z l)|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j)
    exact_mod_cast h
  · have r := (Rat.cast_le (K := ℝ)).mpr hδ'
    unfold tol scoreTolerance at r
    push_cast at r
    exact r
  · unfold μ at hb
    have r := (Rat.cast_le (K := ℝ)).mpr hb
    push_cast at r
    exact r

def scores (τ v : ℚ) (q : Fin d → ℚ) (z : Fin (i+1) → Entry d) (j : Fin (i+1)) :=
  (1 / scaleDen d (scaleWidth (scoreTolerance τ v) (dotBound q z))) * dotQ q (z j)

def maxScore (s : Fin (i+1) → ℚ) :=
  (Finset.univ.image s).max' (Finset.univ_nonempty.image s)

def expWeight (b : ℕ) (s : Fin (i+1) → ℚ) (j : Fin (i+1)) :=
  let x := s j - maxScore s
  if x = 0 then 1 else max 0 (j2exp b x)

/-- J.2 on the shifted scores, including the strict lower cutoff. -/
theorem j2_rule (b : ℕ) (x : ℚ) : j2exp b x =
    if x = 0 then 1 else if x < -(b:ℚ) then 0 else
      max 0 (min 1 (∑ j ∈ Finset.range (6*b+3), x^j / (j.factorial:ℚ))) := rfl

theorem peak_value {q : Fin d → ℚ} {z : Fin (i+1) → Entry d} {η : ℝ}
    (c : HeadBudget q z η) : c.scores c.evaluate.peak = maxScore c.scores := by
  apply le_antisymm
  · exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  · apply Finset.max'_le
    intro y hy
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    exact c.evaluate.maximal j

theorem weight_eq {q : Fin d → ℚ} {z : Fin (i+1) → Entry d} {η : ℝ}
    (c : HeadBudget q z η) :
    c.evaluate.weights = expWeight c.b c.scores := by
  funext j
  change j2exp c.b (c.scores j - c.scores c.evaluate.peak) = _
  rw [peak_value]
  simp only [expWeight,max_eq_right (j2exp_nonneg _ _)]
  split
  · rename_i e
    rw [e,j2exp_zero]
  · rfl

/-- Exact J.3 output, without an oracle for a maximum or for a query bound. -/
theorem head_result (p : Allocation g) (a N i : ℕ) (hd : 0 < d)
    (q : Fin d → ℚ) (z : Fin (i+1) → Entry d) (v : ℚ)
    (hv : ∀ j k, |(z j).value k| ≤ v) (k : Fin d) :
    let τ := p.zeta a N i
    let weights := expWeight (exponentialBits (i+1) τ v) (scores τ v q z)
    (head p a N i hd q z v hv).evaluate.result k =
      roundQ (vectorBits d τ) ((∑ j, weights j * (z j).value k) / ∑ j, weights j) := by
  dsimp only [HeadCall.result]
  rw [weight_eq]
  rfl

end Coconut.NoPEStandardWindowRun

namespace Coconut.NoPEStandardWindowRun
open T7FirstLower T7FirstLower.Reached
open scoped BigOperators
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
variable {ι : Type} [Fintype ι] {a N g d i : ℕ}

open Fixed (Rows raw)
variable {R : ℚ}

/-- The prefix view is exactly an append to the previous frozen records.
In the first row the left operand is the empty Fin 0 family. -/
theorem cache_snoc (a N g : ℕ) (h : AffineHead ι d) (x : ℕ → ι → ℚ) (i : ℕ) :
    visible a N g h x i =
      Fin.snoc (α := fun _ => Entry d) (fun j : Fin i => born a N g h x j.val)
        (born a N g h x i) := by
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · rw [Fin.snoc_last]; rfl
  · rw [Fin.snoc_castSucc]; rfl

theorem cache_birth (a N g : ℕ) (h : AffineHead ι d) (x : ℕ → ι → ℚ) (i : ℕ)
    (j : Fin (i+1)) (k : Fin d) :
    let s := a * (N^8 + (j.val+1)) + g
    (visible a N g h x i j).key k = roundQ s (affine h.WK h.bK (x j.val) k) ∧
    (visible a N g h x i j).value k = roundQ s (affine h.WV h.bV (x j.val) k) :=
  ⟨rfl,rfl⟩

noncomputable def plan (p : Allocation g) (a N : ℕ) (hr : 0 ≤ R)
    (h : AffineHead ι d) (x : Rows ι R) : Plan a N g h (raw x) :=
  fun i => head p a N i h.width_pos (affine h.WQ h.bQ (raw x i))
    (visible a N g h (raw x) i) (V R h) (visible_value hr h x a N g i)

theorem plan_data (p : Allocation g) (a N : ℕ) (hr : 0 ≤ R)
    (h : AffineHead ι d) (x : Rows ι R) (i : ℕ) :
    let c := plan p a N hr h x i
    let τ := p.zeta a N i
    let q := affine h.WQ h.bQ (raw x i)
    let z := visible a N g h (raw x) i
    let δ := scaleWidth (scoreTolerance τ (V R h)) (dotBound q z)
    c.τ = τ ∧ c.V = V R h ∧ c.D = dotBound q z ∧ c.δ = δ ∧
    c.root.top = scaleDen d δ ∧ c.scores = scores τ (V R h) q z ∧
    c.b = exponentialBits (i+1) τ (V R h) ∧ c.bits = vectorBits d τ :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem same_head (p : Allocation g) (a N i : ℕ) (hd : 0 < d) (v : ℚ)
    {q q' : Fin d → ℚ} {z z' : Fin (i+1) → Entry d}
    (hv : ∀ j k, |(z j).value k| ≤ v) (hv' : ∀ j k, |(z' j).value k| ≤ v)
    (eq : q = q') (ez : z = z') :
    (head p a N i hd q z v hv).evaluate.result = (head p a N i hd q' z' v hv').evaluate.result := by
  subst q' z'
  rfl

theorem plan_causal (p : Allocation g) (a N : ℕ) (hr : 0 ≤ R)
    (h : AffineHead ι d) (x y : Rows ι R) (i : ℕ)
    (he : ∀ j ≤ i, raw x j = raw y j) :
    (plan p a N hr h x i).evaluate.result = (plan p a N hr h y i).evaluate.result := by
  refine same_head p a N i h.width_pos (V R h) (visible_value hr h x a N g i)
    (visible_value hr h y a N g i) (congrArg _ (he i le_rfl)) ?_
  funext j
  unfold visible born
  rw [he j.val (Nat.le_of_lt_succ j.isLt)]

variable [Nonempty ι] (p : Allocation g) (a N : ℕ) (hr : 0 ≤ R) (B : Layer ι)

noncomputable def firstResidual (x : Rows ι R) (i : ℕ) : ι → ℚ :=
  residual₁ B (raw x i) (answers B (fun j => plan p a N hr (B.heads j) x) i)

noncomputable def middle (x : Rows ι R) (i : ℕ) : ι → ℚ :=
  (norm p a N i B.eps B.eps_pos false (firstResidual p a N hr B x i)).result

/-- The sole layer computation is the one used to construct Graph.cons.
Both certificates refer to the exact rational operands in (J.9). -/
noncomputable def stage (last : Bool) (x : Rows ι R) : Block a N g B last (raw x) where
  heads j := plan p a N hr (B.heads j) x
  mid := middle p a N hr B x
  output i := (norm p a N i B.eps B.eps_pos last
    (residual₂ B (middle p a N hr B x i))).result
  first i := ⟨norm p a N i B.eps B.eps_pos false (firstResidual p a N hr B x i),
    rfl,fun _ e => by cases e⟩
  second i := by
    refine ⟨norm p a N i B.eps B.eps_pos last (residual₂ B (middle p a N hr B x i)),rfl,?_⟩
    intro s h
    cases last
    · cases h
    · cases h; rfl

theorem stage_rule (last : Bool) (x : Rows ι R) (i : ℕ) :
    let c := stage p a N hr B last x
    let s := a * (N^8 + (i+1)) + g
    let τ := p.zeta a N i
    c.mid i = normalizeWithPlan B.eps τ s false
      (residual₁ B (raw x i) (answers B c.heads i)) ∧
    c.output i = normalizeWithPlan B.eps τ s last (residual₂ B (c.mid i)) :=
  ⟨rfl,rfl⟩

theorem stage_bound (last : Bool) (x : Rows ι R) (i : ℕ) (k : ι) :
    |(stage p a N hr B last x).output i k| ≤ normalized ι := by
  obtain ⟨c,e,_⟩ := (stage p a N hr B last x).second i
  rw [e]
  exact Fixed.normBound c (Fixed.error_unit a N i) B.eps_pos k

theorem stage_causal (last : Bool) (x y : Rows ι R) (i : ℕ)
    (he : ∀ j ≤ i, raw x j = raw y j) :
    (stage p a N hr B last x).output i = (stage p a N hr B last y).output i := by
  have ha : answers B (fun j => plan p a N hr (B.heads j) x) i =
      answers B (fun j => plan p a N hr (B.heads j) y) i :=
    funext fun j => plan_causal p a N hr (B.heads j) x y i he
  have eq : firstResidual p a N hr B x i = firstResidual p a N hr B y i := by
    unfold firstResidual
    rw [he i le_rfl,ha]
  have hm : middle p a N hr B x i = middle p a N hr B y i := by
    unfold middle
    rw [eq]
  change (norm p a N i B.eps B.eps_pos last (residual₂ B (middle p a N hr B x i))).result =
    (norm p a N i B.eps B.eps_pos last (residual₂ B (middle p a N hr B y i))).result
  rw [hm]

end Coconut.NoPEStandardWindowRun

namespace Coconut.NoPEStandardWindowRun
open T7FirstLower T7FirstLower.Reached
open scoped BigOperators
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
variable {ι : Type} [Fintype ι] {a N g d i : ℕ}

open Fixed (Row Rows raw PrefixCausal)
variable [Nonempty ι] {R C m : ℚ} {bs : List (Layer ι)} {dmax : ℕ}

/-- A trace exposes the actual plan constructor at every layer. The
ordinary Reached.Graph is its projection, without a second evaluation. -/
inductive Execution (a N g : ℕ) (C : ℚ) :
    ℚ → List (Layer ι) → (ℕ → ι → ℚ) → (ℕ → ι → ℚ) → Prop where
  | nil (R : ℚ) (x : ℕ → ι → ℚ) : Execution a N g C R [] x x
  | cons {B : Layer ι} {bs : List (Layer ι)} {R : ℚ}
      {z : ℕ → ι → ℚ} (hr : 0 ≤ R) (x : Rows ι R)
      (p : Allocation g) (hc : p.Cev = C) (hm : p.M = M R B)
      (rest : Execution a N g C (normalized ι) bs (stage p a N hr B bs.isEmpty x).output z) :
      Execution a N g C R (B :: bs) (raw x) z

theorem Execution.graph {x z : ℕ → ι → ℚ} (h : Execution a N g C R bs x z) :
    Graph a N g bs x z := by
  induction h with
  | nil => exact .nil _
  | @cons B bs R z hr x p _ _ _ ih => exact .cons (stage p a N hr B bs.isEmpty x) ih

structure Pipeline (ι : Type) [Fintype ι] [Nonempty ι] (a N g : ℕ)
    (C R : ℚ) (bs : List (Layer ι)) where
  eval : Rows ι R → Rows ι R
  causal : PrefixCausal eval
  exec : ∀ x, Execution a N g C R bs (raw x) (raw (eval x))

def resetRadius (h : normalized ι ≤ R) (x : Rows ι (normalized ι)) : Rows ι R :=
  fun i => ⟨raw x i,fun j => ((x i).property j).trans h⟩

noncomputable def connect (B : Layer ι) (p : Allocation g) (hr : normalized ι ≤ R)
    (hc : p.Cev = C) (hm : p.M = M R B)
    (tail : Pipeline ι a N g C (normalized ι) bs) : Pipeline ι a N g C R (B :: bs) :=
  let hn : 0 ≤ R := zero_le_one.trans ((normalized_one ι).trans hr)
  let step : Rows ι R → Rows ι (normalized ι) := fun x i =>
    ⟨(stage p a N hn B bs.isEmpty x).output i, stage_bound p a N hn B bs.isEmpty x i⟩
  { eval := fun x => resetRadius hr (tail.eval (step x))
    causal := fun x y i e => tail.causal (step x) (step y) i
      (fun j hj => stage_causal p a N hn B bs.isEmpty x y j (fun k hk => e k (hk.trans hj)))
    exec := fun x => .cons hn x p hc hm (tail.exec (step x)) }

/-- R is the actual layer radius. At the recursive call it becomes d+1.
The C and persistent guard of the whole model are kept unchanged. -/
noncomputable def compile (a N : ℕ) (hd : 0 < dmax) (hc : 1 ≤ C) :
    (bs : List (Layer ι)) → (R : ℚ) → normalized ι ≤ R → peakM R bs ≤ m →
      Pipeline ι a N (noPEGuard dmax C m) C R bs
  | [], _, _, _ => ⟨id,fun _ _ i h => h i le_rfl,fun _ => .nil _ _⟩
  | B :: bs, R, hr, hm =>
    let hn : 0 ≤ R := zero_le_one.trans ((normalized_one ι).trans hr)
    let p := allocation B hd hn hc ((le_max_left _ _).trans hm)
    let tail := compile a N hd hc bs (normalized ι) le_rfl ((le_max_right _ _).trans hm)
    connect B p hr rfl rfl tail

variable (T : Alphabet ι) (w : List Bool)

omit [Nonempty ι] in
theorem initial_nonneg : 0 ≤ noPERadius T :=
  (zero_le_one.trans (normalized_one ι)).trans (le_max_left _ _)

/-- Same prefix recursion as Fixed.feed, indexed by the actual initial
radius. At row i only genuine earlier rows are supplied to the pipeline. -/
noncomputable def feed
    (F : Rows ι (noPERadius T) → Rows ι (noPERadius T)) (i : ℕ) : Row ι (noPERadius T) :=
  if i ≤ w.length + 1 then ⟨T.prompt w i, prompt_le T w i⟩
  else F (fun j => if _hj : j < i then feed F j
        else ⟨0,fun _ => by simpa using initial_nonneg T⟩) (i - 1)
termination_by i

omit [Nonempty ι] in
theorem feed_prompt (F : Rows ι (noPERadius T) → Rows ι (noPERadius T))
    (i : ℕ) (hi : i ≤ w.length + 1) : raw (feed T w F) i = T.prompt w i := by
  unfold raw
  rw [feed.eq_def, if_pos hi]

omit [Nonempty ι] in
theorem feed_feedback (F : Rows ι (noPERadius T) → Rows ι (noPERadius T))
    (hf : PrefixCausal F) (i : ℕ) (hi : w.length + 1 ≤ i) :
    raw (feed T w F) (i+1) = raw (F (feed T w F)) i := by
  unfold raw
  rw [feed.eq_def, if_neg (show ¬i+1 ≤ w.length+1 by omega), Nat.add_sub_cancel]
  apply hf
  intro j hj
  simp [raw, Nat.lt_succ_of_le hj]

variable {eps : ℚ}

noncomputable def pipeline (bs : List (Layer ι)) (a N dmax : ℕ) (hs : Shape bs eps dmax) :
    Pipeline ι a N (guard T bs dmax) (Cev T bs) (noPERadius T) bs :=
  compile a N (Fintype.card_pos.trans_le hs.hidden) (le_max_left _ _)
    bs (noPERadius T) (le_max_left _ _) le_rfl

/-- The coefficients are fixed before the raw word. No oracle supplies
a cache, a precision, a target state or a deadline. -/
noncomputable def run (bs : List (Layer ι)) (a dmax : ℕ) (hs : Shape bs eps dmax)
    (rawWord : List Bool) : Run T bs a (guard T bs dmax) rawWord :=
  let s := pipeline T bs a (rawWord.length+2) dmax hs
  let x := feed T rawWord s.eval
  { input := raw x
    output := raw (s.eval x)
    graph := (s.exec x).graph
    prompt := feed_prompt T rawWord s.eval
    feedback := feed_feedback T rawWord s.eval s.causal }

theorem run_exact (bs : List (Layer ι)) (a dmax : ℕ) (hs : Shape bs eps dmax)
    (rawWord : List Bool) :
    let r := run T bs a dmax hs rawWord
    Execution a (rawWord.length+2) (guard T bs dmax) (Cev T bs) (noPERadius T) bs
      r.input r.output :=
  let s := pipeline T bs a (rawWord.length+2) dmax hs
  s.exec (feed T rawWord s.eval)

/-- EOS itself is s=0. This is the stored output of the very run whose
whole vector is used at the next position. -/
theorem stored_feedback (bs : List (Layer ι)) (a dmax : ℕ) (hs : Shape bs eps dmax)
    (rawWord : List Bool) (s : ℕ) :
    let r := run T bs a dmax hs rawWord
    r.input (rawWord.length + 1 + s + 1) = r.output (rawWord.length + 1 + s) :=
  (run T bs a dmax hs rawWord).feedback _ (by omega)

end Coconut.NoPEStandardWindowRun

namespace Coconut.NoPEStandardWindowRun
open T7FirstLower T7FirstLower.Reached
open scoped BigOperators
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
variable {ι : Type} [Fintype ι] {a N g d i : ℕ}

open Fixed (Rows raw)
variable {eps R C : ℚ} {bs pre : List (Layer ι)} {B : Layer ι} {dmax : ℕ}

/-- J.5 storage using the same indexed I.4 recurrence as the finite
4.33 model. The shape bound covers every persistent vector. -/
theorem guard_indexed (T : Alphabet ι) (net : Fin d → Layer ι) (dmax : ℕ) :
    let R := noPERadius T
    let r := layerScale (fun j => A (radiusAt (ι := ι) R j) (net j))
    let c := max (max 1 (r d)) (layerMax fun j : Fin d => gainAt (r j.val) (net j))
    guard T (List.ofFn net) dmax =
      vectorBits dmax (1 / (c * layerMax (modelFactors R net))) := by
  dsimp only
  unfold guard
  rw [Cev_indexed,peakM_indexed]
  rfl

theorem birth_guard (T : Alphabet ι) (hs : Shape bs eps dmax)
    (hB : B ∈ bs) (j : Fin B.H) :
    Fintype.card ι ≤ dmax ∧ B.width j ≤ dmax ∧
      guard T bs dmax = vectorBits dmax (1/(Cev T bs * peakM (noPERadius T) bs)) :=
  ⟨hs.hidden,hs.heads B hB j,rfl⟩

variable [Nonempty ι]

/-- Expose the actual final block of a nonempty stack. In particular
the scale and tolerance can be recovered without choosing a new graph. -/
theorem Execution.last {x z : ℕ → ι → ℚ}
    (h : Execution a N g C R (pre ++ [B]) x z) :
    ∃ (r : ℚ) (hr : 0 ≤ r) (y : Rows ι r) (p : Allocation g),
      r = (if pre.isEmpty then R else normalized ι) ∧
      p.Cev = C ∧ p.M = M r B ∧ z = (stage p a N hr B true y).output := by
  induction pre generalizing R x with
  | nil =>
    cases h with
    | cons hr y p hc hm rest =>
      cases rest
      exact ⟨_,hr,y,p,rfl,hc,hm,rfl⟩
  | cons F pre ih =>
    cases h with
    | cons _ _ _ _ _ rest =>
      obtain ⟨r,hr,y,p,e,hc,hm,hz⟩ := ih rest
      exact ⟨r,hr,y,p,by simpa using e,hc,hm,hz⟩

/-- All the rational operations after the last head evaluation. In
particular no hidden temporary rounding precedes the persistent write. -/
theorem terminal (T : Alphabet ι) (hs : Shape (pre ++ [B]) eps dmax)
    (a : ℕ) (w : List Bool) :
    let bs := pre ++ [B]
    let g := guard T bs dmax
    let N := w.length + 2
    let r := run T bs a dmax hs w
    ∃ (R : ℚ) (hr : 0 ≤ R) (y : Rows ι R) (p : Allocation g),
      R = (if pre.isEmpty then noPERadius T else normalized ι) ∧
      p.Cev = Cev T bs ∧ p.M = M R B ∧
      ∀ i, let c := stage p a N hr B true y
           let τ := rowUnit (a * (N^8 + (i+1))) / Cev T bs / M R B
           c.mid i = normalizeWithPlan eps τ (a * (N^8 + (i+1))+g) false
             (residual₁ B (raw y i) (answers B c.heads i)) ∧
           ∀ k, r.output i k = grid a N g i
             (center (residual₂ B (c.mid i)) k / denominator eps τ (residual₂ B (c.mid i))) := by
  intro bs g N r
  obtain ⟨R,hr,y,p,er,hc,hm,hz⟩ := (run_exact T (pre ++ [B]) a dmax hs w).last
  have he := hs.uniform B (by simp)
  refine ⟨R,hr,y,p,er,hc,hm,?_⟩
  intro i
  have hp : p.zeta a N i = rowUnit (a * (N^8 + (i+1))) / Cev T bs / M R B := by
    unfold Allocation.zeta
    rw [hc,hm]
    rfl
  dsimp only
  rw [← hp,← he]
  refine ⟨(stage_rule p a N hr B true y i).1,?_⟩
  intro k
  change (run T (pre ++ [B]) a dmax hs w).output i k = _
  rw [hz]
  rfl

variable (T : Alphabet ι) (hs : Shape bs eps dmax)

/-- The stored-coordinate comparison is inclusive and ranges from EOS
through the supplied horizon. It has no role in generating the run. -/
noncomputable def readAt (a : ℕ) (j : ι) (threshold : ℚ) (w : List Bool) (s : ℕ) : Bool :=
  decide (threshold ≤ (run T bs a dmax hs w).output (w.length+1+s) j)

noncomputable def windowBit (a : ℕ) (j : ι) (threshold : ℚ) (w : List Bool) (H : ℕ) : Bool :=
  (List.range (H+1)).any (readAt T hs a j threshold w)

theorem windowBit_iff (a : ℕ) (j : ι) (threshold : ℚ) (w : List Bool) (H : ℕ) :
    windowBit T hs a j threshold w H = true ↔
      ∃ s ≤ H, threshold ≤ (run T bs a dmax hs w).output (w.length+1+s) j := by
  simp [windowBit,readAt]

theorem eos_equal (a : ℕ) (j : ι) (w : List Bool) :
    windowBit T hs a j ((run T bs a dmax hs w).output (w.length+1) j) w 0 = true :=
  (windowBit_iff T hs _ _ _ _ _).mpr ⟨0,le_rfl,le_rfl⟩

end Coconut.NoPEStandardWindowRun
