import Coconut.LengthGap
import Coconut.EosSources
import Coconut.MomentCoefficientBound
import Coconut.MomentNodePerturbation

/-! # True interpolation nodes for the NoPE loader

Lemma C.1, pp. 65–66, equation (C.5), bounds the feature, key and node
separations. The implementation uses the existing zero-based raw positions.
-/

namespace Coconut.ExponentialMomentNodes

open FiniteCircuit
open scoped BigOperators

private theorem fingerprint_formula_gap {N i j : ℕ}
    (hi : i < N) (hj : j < N) (hne : i ≠ j) {e : ℝ}
    (heL : (8:ℝ)/3 < e) (heU : e < (11:ℝ)/4) :
    20 / (363 * (N : ℝ)^4) ≤
      |(e / (e + i) - 1 / ((i : ℝ) + 1)) - (e / (e + j) - 1 / ((j : ℝ) + 1))| := by
  have he : 0 < e := by linarith
  have he1 : 0 ≤ e-1 := by linarith
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn : (0:ℝ) < N := by linarith
  have hiN : (i:ℝ) + 1 ≤ N := by exact_mod_cast (show i+1 ≤ N from hi)
  have hjN : (j:ℝ) + 1 ≤ N := by exact_mod_cast (show j+1 ≤ N from hj)
  have hdiff : (1:ℝ) ≤ |(j:ℝ) - i| := by
    rcases lt_or_gt_of_ne hne with h | h
    · have h' : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j from h)
      exact (show 1 ≤ (j:ℝ)-i by linarith).trans (le_abs_self _)
    · have h' : (j:ℝ)+1 ≤ i := by exact_mod_cast (show j+1 ≤ i from h)
      exact (show 1 ≤ -((j:ℝ)-i) by linarith).trans (neg_le_abs _)
  have hsep : (1:ℝ)/4 ≤ |(i:ℝ)*j-e| := by
    by_cases hs : i*j ≤ 2
    · have h' : (i:ℝ)*j ≤ 2 := by exact_mod_cast hs
      exact (show 1/4 ≤ -((i:ℝ)*j-e) by linarith).trans (neg_le_abs _)
    · have h' : (3:ℝ) ≤ (i:ℝ)*j := by exact_mod_cast (show 3 ≤ i*j by omega)
      exact (show 1/4 ≤ (i:ℝ)*j-e by linarith).trans (le_abs_self _)
  have hnum : (5:ℝ)/12 ≤ (e-1) * |(j:ℝ)-i| * |(i:ℝ)*j-e| := by
    calc
      (5:ℝ)/12 = ((5:ℝ)/3 * 1)*(1/4) := by norm_num
      _ ≤ _ := mul_le_mul
        (mul_le_mul (show (5:ℝ)/3 ≤ e-1 by linarith) hdiff (by norm_num) he1)
        hsep (by norm_num) (mul_nonneg he1 (abs_nonneg _))
  let D := ((i:ℝ)+1)*(e+i)*(((j:ℝ)+1)*(e+j))
  have hD : 0 < D := by dsimp [D]; positivity
  have hden : D ≤ ((11:ℝ)/4)^2 * (N:ℝ)^4 := by
    have hi' : e+i ≤ (11:ℝ)/4 * N := by linarith
    have hj' : e+j ≤ (11:ℝ)/4 * N := by linarith
    calc
      D ≤ ((N:ℝ)*(11/4*N)) * ((N:ℝ)*(11/4*N)) := mul_le_mul
        (mul_le_mul hiN hi' (by positivity) hn.le)
        (mul_le_mul hjN hj' (by positivity) hn.le) (by positivity) (by positivity)
      _ = _ := by ring
  have hf :
      (e/(e+i) - 1/((i:ℝ)+1)) - (e/(e+j) - 1/((j:ℝ)+1))
      = (e-1)*((j:ℝ)-i)*((i:ℝ)*j-e)/D := by
    apply (eq_div_iff hD.ne').2
    dsimp [D]
    field_simp
    ring
  rw [hf, abs_div, abs_of_pos hD, abs_mul, abs_mul, abs_of_nonneg he1]
  calc
    20 / (363 * (N:ℝ)^4) = (5/12) / (((11:ℝ)/4)^2 * (N:ℝ)^4) := by
      field_simp
      ring
    _ ≤ (5/12) / D := div_le_div_of_nonneg_left (by norm_num) hD hden
    _ ≤ _ := div_le_div_of_nonneg_right hnum hD.le

theorem fingerprint_gap {N i j : ℕ} (hi : i < N) (hj : j < N) (hne : i ≠ j) :
    20 / (363 * (N : ℝ)^4) ≤ |BosRead.fingerprint i - BosRead.fingerprint j| := by
  have he := LengthGap.exp_interval
  exact fingerprint_formula_gap hi hj hne (e := Real.exp 1) (by linarith [he.1]) (by linarith [he.2])

-- Rationalize the difference of square roots. This uses the scale bound
-- at the larger endpoint, the monotonicity of the square root, and no
-- differentiability hypothesis on a realized position feature.
private theorem keySlope_ordered {p A D g u v su sv : ℝ}
    (hp : 0 < p) (hA : 0 ≤ A) (hDA : 2*A ≤ D)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1/4)
    (hsu : 0 < su) (hsv : 0 < sv) (hroot : su ≤ sv)
    (hsqU : su^2 = D + A*u^2) (hsqV : sv^2 = D + A*v^2)
    (hscale : 1 ≤ g/sv) :
    (32 / (33*p)) * (v-u) ≤ (g/sv)*v/p - (g/su)*u/p := by
  have hv0 : 0 ≤ v := hu.trans huv
  have hquarter : u ≤ 1/4 := huv.trans hv
  have huv16 : u*v ≤ 1/16 := by
    calc
      u*v ≤ (1/4:ℝ)*(1/4) := mul_le_mul hquarter hv hv0 (by norm_num)
      _ = _ := by norm_num
  have huu16 : u*u ≤ 1/16 := by
    calc
      u*u ≤ (1/4:ℝ)*(1/4) := mul_le_mul hquarter hquarter hu (by norm_num)
      _ = _ := by norm_num
  have hpoly : 33*u*(v+u) ≤ 4 + 2*u^2 := by nlinarith only [huv16, huu16]
  have hden : 33*(A*u*(v+u)) ≤ su*(sv+su) := calc
    _ = A*(33*u*(v+u)) := by ring
    _ ≤ A*(4+2*u^2) := mul_le_mul_of_nonneg_left hpoly hA
    _ ≤ 2*su^2 := by rw [hsqU]; linarith only [hDA]
    _ ≤ su*(sv+su) := by
      calc
        2*su^2 = su*(su+su) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_left hroot su) hsu.le
  have hsmall : 33*(u*(sv-su)) ≤ su*(v-u) := by
    apply (le_of_mul_le_mul_right ?_ (add_pos hsv hsu))
    calc
      _ = 33*u*(sv^2-su^2) := by ring
      _ = (v-u)*(33*(A*u*(v+u))) := by rw [hsqU, hsqV]; ring
      _ ≤ (v-u)*(su*(sv+su)) := mul_le_mul_of_nonneg_left hden (sub_nonneg.mpr huv)
      _ = _ := by ring
  have hnum : (32/33 : ℝ)*(v-u)*su ≤ v*su-u*sv := by nlinarith only [hsmall]
  have hratio : (32/33 : ℝ)*(v-u) ≤ (v*su-u*sv)/su := (le_div_iff₀ hsu).2 hnum
  have hnonneg : 0 ≤ (32/33 : ℝ)*(v-u) := mul_nonneg (by norm_num) (sub_nonneg.mpr huv)
  calc
    _ = (1 : ℝ) * ((32/33)*(v-u)) / p := by ring
    _ ≤ (g/sv)*((v*su-u*sv)/su)/p := by
      apply div_le_div_of_nonneg_right _ hp.le
      exact mul_le_mul hscale hratio hnonneg (by linarith)
    _ = _ := by
      field_simp [ne_of_gt hsu, ne_of_gt hsv, ne_of_gt hp]

theorem expNode_interval {q k : ℝ} (hq : 1 ≤ q)
    (hk0 : 0 ≤ k) (hk1 : k ≤ 1/8) :
    Real.exp (-k/(8*q)) ∈ Set.Icc (1/2 : ℝ) 1 := by
  have hden : 0 < 8 * q := by linarith
  have hsmall : -(1/2 : ℝ) ≤ -k / (8*q) := by
    apply (le_div_iff₀ hden).2
    linarith
  constructor
  · linarith only [Real.add_one_le_exp (-k/(8*q)), hsmall]
  · exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk0) hden.le)

theorem expNode_gap {q a b : ℝ} (hq : 1 ≤ q)
    (ha : a ∈ Set.Icc (0:ℝ) (1/8)) (hb : b ∈ Set.Icc (0:ℝ) (1/8)) :
    |a-b|/(16*q) ≤ |Real.exp (-a/(8*q)) - Real.exp (-b/(8*q))| := by
  have hden : 0 < 8*q := by linarith
  have directed (x y : ℝ) (hxy : x ≤ y) (hy : y ∈ Set.Icc (0:ℝ) (1/8)) :
      (y-x)/(16*q) ≤ Real.exp (-x/(8*q)) - Real.exp (-y/(8*q)) := by
    let d := (y-x)/(8*q)
    have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr hxy) hden.le
    have hlow := (expNode_interval hq hy.1 hy.2).1
    have hmul := mul_le_mul_of_nonneg_left (Real.add_one_le_exp d)
      (Real.exp_pos (-y/(8*q))).le
    have hadd : -y/(8*q) + d = -x/(8*q) := by dsimp [d]; ring
    rw [← Real.exp_add, hadd] at hmul
    have hhalf : (y-x)/(16*q) = d/2 := by
      dsimp [d]
      rw [div_div, show (8*q)*2 = 16*q by ring]
    rw [hhalf]
    nlinarith only [hmul, mul_nonneg hd (sub_nonneg.mpr hlow)]
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
    exact (directed a b hab hb).trans (le_abs_self _)
  · rw [abs_of_nonneg (sub_nonneg.mpr hba), abs_sub_comm (Real.exp _) (Real.exp _)]
    exact (directed b a hba ha).trans (le_abs_self _)

private theorem positionKey_ordered {p i j : ℕ} (L : BosRead.Layout p) {eps K : ℚ}
    (heps : 0 < eps) (hK : BosBounds.GainBudget eps K)
    (hij : BosRead.fingerprint i ≤ BosRead.fingerprint j) :
    (32/(33*(p : ℝ))) * (BosRead.fingerprint j - BosRead.fingerprint i) ≤
      BosBounds.positionKey p eps K j - BosBounds.positionKey p eps K i := by
  let A := ((K : ℝ)^2 + (eps : ℝ)) / (p : ℝ)
  let D := 2*A + (eps : ℝ)^2
  have hp : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by have := L.room; omega)
  have he : (0 : ℝ) < eps := by exact_mod_cast heps
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hD : 2*A ≤ D := le_add_of_nonneg_right (sq_nonneg _)
  have hkeyDen (j : ℕ) : BosBounds.denominator p eps K j = D + A*(BosRead.fingerprint j)^2 := by
    unfold BosBounds.denominator
    dsimp [D, A]
    ring
  have hpi := BosBounds.denominator_pos (p := p) (K := K) heps i
  have hpj := BosBounds.denominator_pos (p := p) (K := K) heps j
  have hs := Real.sqrt_le_sqrt (show BosBounds.denominator p eps K i ≤
      BosBounds.denominator p eps K j by
    rw [hkeyDen, hkeyDen]
    exact add_le_add_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (BosBounds.fingerprint_nonneg i) hij 2) hA) _)
  unfold BosBounds.positionKey
  exact keySlope_ordered hp hA hD (BosBounds.fingerprint_nonneg i) hij
    (BosBounds.fingerprint_lt_quarter j).le (Real.sqrt_pos.2 hpi) (Real.sqrt_pos.2 hpj) hs
    ((Real.sq_sqrt hpi.le).trans (hkeyDen i)) ((Real.sq_sqrt hpj.le).trans (hkeyDen j))
    (BosBounds.kappa_interval L heps hK j).1.le

theorem positionKey_gap {p N i j : ℕ} (L : BosRead.Layout p) {eps K : ℚ}
    (heps : 0 < eps) (hK : BosBounds.GainBudget eps K) (hi : i < N) (hj : j < N)
    (hne : i ≠ j) :
    1/(20*(p : ℝ)*(N : ℝ)^4) ≤ |BosBounds.positionKey p eps K i - BosBounds.positionKey p eps K j| := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by have := L.room; omega)
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hs (u v : ℕ) (h : BosRead.fingerprint u ≤ BosRead.fingerprint v) :
      (32/(33*(p : ℝ))) * |BosRead.fingerprint u - BosRead.fingerprint v| ≤
        |BosBounds.positionKey p eps K u - BosBounds.positionKey p eps K v| := by
    have hh := positionKey_ordered L heps hK h
    rw [abs_sub_comm (BosRead.fingerprint u), abs_of_nonneg (sub_nonneg.mpr h)]
    exact hh.trans ((le_abs_self _).trans_eq (abs_sub_comm _ _))
  have hkey : (32/(33*(p : ℝ))) * |BosRead.fingerprint i - BosRead.fingerprint j| ≤
      |BosBounds.positionKey p eps K i - BosBounds.positionKey p eps K j| := by
    rcases le_total (BosRead.fingerprint i) (BosRead.fingerprint j) with h | h
    · exact hs i j h
    · simpa only [abs_sub_comm (BosRead.fingerprint j),
        abs_sub_comm (BosBounds.positionKey p eps K j)] using hs j i h
  calc
    _ = (1/20 : ℝ) / ((p : ℝ)*(N : ℝ)^4) := by
      field_simp [ne_of_gt hp, ne_of_gt hN]
    _ ≤ (640/11979 : ℝ) / ((p : ℝ)*(N : ℝ)^4) :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    _ = (32/(33*(p : ℝ))) * (20/(363*(N : ℝ)^4)) := by
      field_simp [ne_of_gt hp, ne_of_gt hN]
      norm_num
    _ ≤ _ := (mul_le_mul_of_nonneg_left (fingerprint_gap hi hj hne) (by positivity)).trans hkey

/-- The query lattice uses the least power of two above the nonempty input length. -/
def queryGrid (n : ℕ) : ℕ := 2^(Nat.clog 2 n)

theorem queryGrid_pow_two (k : ℕ) : queryGrid (2^k) = 2^k := by
  rw [queryGrid, Nat.clog_pow 2 k (by decide)]

theorem queryGrid_bounds (n : ℕ) :
    1 ≤ queryGrid n ∧ n ≤ queryGrid n ∧ queryGrid n ≤ 2*(n+2) := by
  refine ⟨Nat.two_pow_pos _, Nat.le_pow_clog (by decide : 1 < 2) _, ?_⟩
  unfold queryGrid
  cases h : Nat.clog 2 n with
  | zero => simp; omega
  | succ k =>
    have hn : 2^k < n := Nat.pow_lt_of_lt_clog (by omega)
    rw [Nat.pow_succ]
    omega

noncomputable def rawNode (p : ℕ) (eps K : ℚ) (n i : ℕ) : ℝ :=
  Real.exp (-BosBounds.positionKey p eps K i / (8 * (queryGrid n : ℝ)))

/-- Interpolation uses the input positions only. Position zero is BOS, and
position n+1 is EOS in the zero-based key tables. -/
noncomputable def momentNodes (p : ℕ) (eps K : ℚ) (n : ℕ) (j : Fin n) : ℝ :=
  rawNode p eps K n (j.val + 1)

/-- The scalar node uses the first key coordinate born from the actual first-block
prefill at this raw position. The indexing of the prefix ends at `i`. -/
theorem rawNode_prefill_birth {p r i : ℕ} (L : EosRead.Layout p) (eps K : ℚ)
    (heps : 0 < eps) (hK : 0 < K) (seed : Phys p)
    (tokens : Fin (i + 1) → BosProtocol.Token)
    (ht : ∀ j, tokens j = .bos ↔ j.val = 0) (enhanced : Bool) (n : ℕ) :
    let current := (Prefill.prefill [BosRead.parameters (r := r) L.base eps K heps] seed
      (fun j => BosProtocol.embed L.base (tokens j))).hidden
    Real.exp (-(bornKV (EosRead.head L enhanced) current).key (EosRead.slot L 0) /
      (8 * (queryGrid n : ℝ))) = rawNode p eps K n i := by
  dsimp only
  rw [(EosSources.prefill_birth (r := r) L eps K heps hK seed tokens ht enhanced).1,
    EosRead.channel_zero]
  rfl

noncomputable def spacing (p n : ℕ) : ℝ := 1/(640*(p : ℝ)*((n : ℝ)+2)^5)

theorem spacing_pos {p n : ℕ} (hp : 0 < p) : 0 < spacing p n := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  unfold spacing
  positivity

theorem rawNode_spec {p : ℕ} (L : BosRead.Layout p) {eps K : ℚ}
    (heps : 0 < eps) (hK : BosBounds.GainBudget eps K) (n : ℕ) :
    (∀ i, rawNode p eps K n i ∈ Set.Icc (1/2 : ℝ) 1) ∧
    (∀ i j, i < n+2 → j < n+2 → i ≠ j →
      spacing p n ≤ |rawNode p eps K n i - rawNode p eps K n j|) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by have := L.room; omega)
  have hN : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hq : (1 : ℝ) ≤ queryGrid n := by exact_mod_cast (queryGrid_bounds n).1
  have hqu : (queryGrid n : ℝ) ≤ 2*((n : ℝ)+2) := by exact_mod_cast (queryGrid_bounds n).2.2
  have hkp (i : ℕ) : BosBounds.positionKey p eps K i ∈ Set.Icc (0 : ℝ) (1/8) :=
    let hk := BosBounds.positionKey_interval L heps hK i
    ⟨hk.1, hk.2.1.trans hk.2.2⟩
  refine ⟨fun i => expNode_interval hq (hkp i).1 (hkp i).2, ?_⟩
  intro i j hi hj hne
  have hgap := positionKey_gap L heps hK hi hj hne
  push_cast at hgap
  have hge := expNode_gap hq (hkp i) (hkp j)
  have hqpos : (0 : ℝ) < queryGrid n := by linarith
  have hqmul : 320 * (p : ℝ) * (queryGrid n : ℝ) * ((n : ℝ)+2)^4 ≤
      640*(p : ℝ)*((n : ℝ)+2)^5 := by
    calc
      _ = (queryGrid n : ℝ) * (320*(p : ℝ)*((n : ℝ)+2)^4) := by ring
      _ ≤ (2*((n : ℝ)+2)) * (320*(p : ℝ)*((n : ℝ)+2)^4) :=
        mul_le_mul_of_nonneg_right hqu (by positivity)
      _ = _ := by ring
  change spacing p n ≤ _
  calc
    _ ≤ 1/(320*(p : ℝ)*(queryGrid n : ℝ)*((n : ℝ)+2)^4) :=
      one_div_le_one_div_of_le (by positivity) hqmul
    _ = (1/(20*(p : ℝ)*((n : ℝ)+2)^4))/(16*(queryGrid n : ℝ)) := by
      field_simp [ne_of_gt hp, ne_of_gt hN, ne_of_gt hqpos]
      ring
    _ ≤ _ := (div_le_div_of_nonneg_right hgap (by positivity)).trans hge

theorem momentNodes_spec {p n : ℕ} (L : BosRead.Layout p) {eps K : ℚ}
    (heps : 0 < eps) (hK : BosBounds.GainBudget eps K) :
    let x := momentNodes p eps K n
    (∀ i, x i ∈ Set.Icc (1/2 : ℝ) 1) ∧
    (∀ i j, i ≠ j → spacing p n ≤ |x i - x j|) ∧ Function.Injective x := by
  have hp : 0 < p := by have := L.room; omega
  obtain ⟨hRange, hGap⟩ := rawNode_spec L heps hK n
  have hsep (i j : Fin n) (h : i ≠ j) : spacing p n ≤
      |momentNodes p eps K n i - momentNodes p eps K n j| := by
    apply hGap (i.val + 1) (j.val + 1) (by have := i.isLt; omega) (by have := j.isLt; omega)
    intro he
    exact h (Fin.ext (by omega))
  refine ⟨fun i => hRange (i.val + 1), hsep, ?_⟩
  intro i j he
  by_contra hn
  have hs := hsep i j hn
  rw [he, sub_self, abs_zero] at hs
  exact (not_lt_of_ge hs) (spacing_pos hp)

theorem codeCoeff_mass_le {p n : ℕ} (L : BosRead.Layout p) {eps K : ℚ}
    (heps : 0 < eps) (hK : BosBounds.GainBudget eps K) (ω : Fin n → ℝ)
    (hω : ∀ j, (1/3 : ℝ) ≤ ω j) :
    (∑ r ∈ Finset.range n, |MomentReconstruction.codeCoeff (momentNodes p eps K n) ω r|) ≤
      (DecodePrecisionSchedule.coefficientBound p n : ℝ) := by
  obtain ⟨hRange, hGap, _⟩ := momentNodes_spec (n := n) L heps hK
  exact MomentCoefficientBound.codeCoeff_mass_le_schedule
    (show 0 < p by have := L.room; omega) _ ω hRange hGap hω


/-- The F.3 approximation error depends on the certified evaluator. Its
node-separation input comes from the true keys and the chosen query lattice. -/
theorem approxMomentNodes_spec {p n : ℕ} (L : BosRead.Layout p) {eps K : ℚ}
    (heps : 0 < eps) (hK : BosBounds.GainBudget eps K) (y : Fin n → ℝ) (ζ : ℝ)
    (hnear : ∀ i, |y i - momentNodes p eps K n i| ≤ ζ)
    (hquarter : ζ ≤ spacing p n / 4) :
    (∀ i j, i ≠ j → spacing p n / 2 ≤ |y i - y j|) ∧ Function.Injective y :=
  MomentNodePerturbation.approx_separation _ y _ ζ
    (spacing_pos (show 0 < p by have := L.room; omega))
    (momentNodes_spec L heps hK).2.1 hnear hquarter

theorem lagrangeCoeff_sub_le_budget {p n : ℕ} (L : BosRead.Layout p) {eps K : ℚ}
    (heps : 0 < eps) (hK : BosBounds.GainBudget eps K) (hn : 2 ≤ n)
    (y : Fin n → ℝ) (ζ θ : ℝ) (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1)
    (hnear : ∀ i, |y i - momentNodes p eps K n i| ≤ ζ)
    (hprec : ζ ≤ min (spacing p n / 4) (θ / (640 * (n : ℝ)^2 * (4/spacing p n)^(n+1))))
    (i : Fin n) (r : ℕ) (hr : r < n) :
    |MomentReconstruction.lagrangeCoeff y i r -
      MomentReconstruction.lagrangeCoeff (momentNodes p eps K n) i r| ≤ θ / (64 * (n : ℝ)) := by
  obtain ⟨hRange, hGap, _⟩ := momentNodes_spec (n := n) L heps hK
  exact MomentNodePerturbation.lagrangeCoeff_sub_le_budget hn _ y _ ζ θ
    (spacing_pos (show 0 < p by have := L.room; omega))
    (fun k => ⟨by linarith [(hRange k).1], (hRange k).2⟩) hy hGap hnear hprec i r hr

end Coconut.ExponentialMomentNodes
