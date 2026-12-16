import Coconut.GroupBudget

/-! A fixed rational gain chosen from a proved intermediate-register budget.
The inverse-square estimate treats both complete POST-LN residuals. -/
namespace Coconut.ScaleBudget

open scoped BigOperators
open ScaleBounds

def gain (B eps : ℚ) : ℚ := 4 * B * (eps + 1)

theorem gain_pos {B eps : ℚ} (hB : 1 ≤ B) (heps : 0 < eps) : 0 < gain B eps := by
  unfold gain
  have : 0 < B := by linarith
  positivity

theorem reader_budget {B eps : ℚ} (hB : 1 ≤ B) (heps : 0 < eps) : BosBounds.GainBudget eps (gain B eps) := by
  have hp := gain_pos hB heps
  have hg : 4 * (eps + 1) ≤ gain B eps := by unfold gain; nlinarith
  have hs : (4 * (eps + 1)) ^ 2 ≤ (gain B eps) ^ 2 := (sq_le_sq₀ (by positivity) hp.le).mpr hg
  refine ⟨hp, ?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (3 * eps - 1)]

theorem coefficients {B eps : ℚ} (hB : 1 ≤ B) (heps : 0 < eps) :
    0 ≤ (eps : ℝ) / (gain B eps : ℝ)^2 ∧
    (eps : ℝ) / (gain B eps : ℝ)^2 * (B : ℝ)^2 ≤ 1 / 16 ∧
    (eps : ℝ)^2 / (gain B eps : ℝ)^2 * (B : ℝ)^2 ≤ 1 / 16 := by
  have he : (0 : ℝ) < eps := by exact_mod_cast heps
  have hk : (0 : ℝ) < gain B eps := by exact_mod_cast gain_pos hB heps
  have h1 : (eps : ℝ) ≤ ((eps : ℝ)+1)^2 := by nlinarith [sq_nonneg (eps : ℝ)]
  have h2 : (eps : ℝ)^2 ≤ ((eps : ℝ)+1)^2 := by nlinarith
  have h1' := mul_le_mul_of_nonneg_right h1 (sq_nonneg (B : ℝ))
  have h2' := mul_le_mul_of_nonneg_right h2 (sq_nonneg (B : ℝ))
  refine ⟨by positivity, ?_, ?_⟩ <;>
    rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hk)] <;>
    norm_num [gain] <;> nlinarith

theorem inverse_energy {p r : ℕ} {B eps : ℚ} (hB : 1 ≤ B) (heps : 0 < eps)
    (g : Groups.Group p r) (v : Vec p) (hev : energy v ≤ (B : ℝ)^2) {c : ℝ} (hc : 0 < c)
    (hr : c⁻¹^2 ≤ 4*(B : ℝ)^2) :
    (nextScale eps (gain B eps) g.A g.C g.D c v)⁻¹^2 ≤ energy (Groups.eval g v) + 5/16 := by
  have hcoef := coefficients hB heps
  have ha := (mul_le_mul_of_nonneg_left hev hcoef.1).trans hcoef.2.1
  have hbeta : 0 ≤ (eps : ℝ)^2/(gain B eps : ℝ)^2 := by positivity
  have hbnd := mul_le_mul_of_nonneg_left hr hbeta
  have ht : (eps : ℝ)^2/(gain B eps : ℝ)^2*c⁻¹^2 ≤ 1/4 := by nlinarith [hcoef.2.2]
  rw [nextScale_inverse_square heps (gain_pos hB heps) g.A g.C g.D hc v]
  change energy (Groups.eval g v) + _ ≤ _
  calc
    _ = energy (Groups.eval g v) + ((eps : ℝ)/(gain B eps : ℝ)^2)*energy v +
      ((eps : ℝ)^2/(gain B eps : ℝ)^2)*c⁻¹^2 := by ring
    _ ≤ _ := by linarith

theorem inverse_bound {p r : ℕ} (hp : 0 < p) {B eps : ℚ} (hB : 1 ≤ B) (heps : 0 < eps)
    (g : Groups.Group p r) (v : Vec p) (hv : Bounded (B : ℝ) v) {c : ℝ} (hc : 0 < c)
    (hr : c⁻¹^2 ≤ 4*(B : ℝ)^2) :
    (nextScale eps (gain B eps) g.A g.C g.D c v)⁻¹^2 ≤ energy (Groups.eval g v) + 5/16 :=
  inverse_energy hB heps g v
    (energy_bound hp (by exact_mod_cast le_trans (by norm_num : (0 : ℚ) ≤ 1) hB) v hv) hc hr

theorem next_invariant {p r : ℕ} (hp : 0 < p) {B eps : ℚ} (hB : 1 ≤ B) (heps : 0 < eps)
    (g : Groups.Group p r) (h : Fin p) (v : Vec p) (hv : Bounded (B : ℝ) v)
    (hw : Bounded (B : ℝ) (Groups.eval g v)) (hh : Groups.eval g v h = 1)
    {c : ℝ} (hc : Invariant p (B : ℝ) c) :
    Invariant p (B : ℝ) (nextScale eps (gain B eps) g.A g.C g.D c v) := by
  have hb : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have he : (0 : ℝ) < eps := by exact_mod_cast heps
  have hi := inverse_bound hp hB heps g v hv hc.1 hc.2.2
  have hw' := energy_bound hp (by linarith) _ hw
  refine ⟨nextScale_pos heps (gain_pos hB heps) _ _ _ hc.1 v, ?_, by nlinarith⟩
  rw [nextScale_inverse_square heps (gain_pos hB heps) g.A g.C g.D hc.1 v]
  exact (carrier_energy h _ hh).trans (le_add_of_nonneg_right
    (mul_nonneg (coefficients hB heps).1 (add_nonneg (energy_nonneg v) (mul_nonneg he.le (sq_nonneg _)))))

theorem scale_append {p r : ℕ} (eps K : ℚ) (xs ys : List (Groups.Group p r)) (c : ℝ) (v : Vec p) :
    Groups.runScale eps K (xs ++ ys) c v =
      Groups.runScale eps K ys (Groups.runScale eps K xs c v) (Groups.run xs v) := by
  induction xs generalizing c v with
  | nil => rfl
  | cons g gs ih => exact ih _ _

theorem run_invariant {p r : ℕ} (hp : 0 < p) {B eps : ℚ} (hB : 1 ≤ B) (heps : 0 < eps)
    (gs : List (Groups.Group p r)) (h : Fin p) (v : Vec p)
    (hprefix : ∀ n, Bounded (B : ℝ) (Groups.run (gs.take n) v) ∧ Groups.run (gs.take n) v h = 1)
    {c : ℝ} (hc : Invariant p (B : ℝ) c) :
    Invariant p (B : ℝ) (Groups.runScale eps (gain B eps) gs c v) := by
  induction gs generalizing v c with
  | nil => exact hc
  | cons g gs ih =>
    apply ih (Groups.eval g v)
    · intro n
      simpa [Groups.run] using hprefix (n+1)
    · exact next_invariant hp hB heps g h v
        (by simpa [Groups.run] using (hprefix 0).1)
        (by simpa [Groups.run] using (hprefix 1).1)
        (by simpa [Groups.run] using (hprefix 1).2) hc

theorem run_commit_bound {p r : ℕ} (hp : 0 < p) {B eps : ℚ} (hB : 1 ≤ B) (heps : 0 < eps)
    (gs : List (Groups.Group p r)) (g : Groups.Group p r) (h : Fin p) (v : Vec p)
    (hprefix : ∀ n, Bounded (B : ℝ) (Groups.run (gs.take n) v) ∧ Groups.run (gs.take n) v h = 1)
    (hw : WaitClock.Box (Groups.eval g (Groups.run gs v)))
    {c : ℝ} (hc : Invariant p (B : ℝ) c) :
    (Groups.runScale eps (gain B eps) (gs ++ [g]) c v)⁻¹^2 ≤ 2 := by
  have hc' := run_invariant hp hB heps gs h v hprefix hc
  have hv : Bounded (B : ℝ) (Groups.run gs v) := by simpa using (hprefix gs.length).1
  have hi := inverse_bound hp hB heps g (Groups.run gs v) hv hc'.1 hc'.2.2
  have he := energy_bound hp (R := 1) (by norm_num) _ (fun i => abs_le.mpr (hw i))
  rw [scale_append]
  change (nextScale _ _ _ _ _ _ _)⁻¹^2 ≤ 2
  linarith

theorem full_residual_bounds {p r : ℕ} (hp : 0 < p) {B eps : ℚ} (hB : 1 ≤ B) (heps : 0 < eps)
    (g : Groups.Group p r) (h : Fin p) (v : Vec p)
    (hv : Bounded (B : ℝ) v) (hw : Bounded (B : ℝ) (Groups.eval g v)) (hh : v h = 1)
    {c : ℝ} (hc : Invariant p (B : ℝ) c) :
    (∑ i, ((c • pair v) i)^2) ≤ (2*p : ℝ)*((p : ℝ)*(B : ℝ))^2 ∧
    (let y := layerNorm eps (c • pair v)
      ∑ i, (y + ffn (gain B eps) g.A g.C g.D y) i^2) ≤
        (2*p : ℝ)*((p : ℝ)*(gain B eps : ℝ)*(B : ℝ))^2 := by
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hb : (0 : ℝ) ≤ B := by exact_mod_cast le_trans (by norm_num : (0 : ℚ) ≤ 1) hB
  have hk : (0 : ℝ) < gain B eps := by exact_mod_cast gain_pos hB heps
  have hcu := upper_of_inverse_square hp hc.1 hc.2.1
  have hlu := first_scale_upper hp heps h v hh hc.1
  constructor
  · have ha : ∀ i, |(c • pair v) i| ≤ (p : ℝ)*(B : ℝ) := fun i =>
      (pair_coordinate_bound hb hc.1.le v hv i).trans (mul_le_mul_of_nonneg_right hcu hb)
    simpa [Fintype.card_sum,Fintype.card_fin,two_mul] using square_sum_bound (mul_nonneg hp0 hb) _ ha
  · dsimp only
    rw [second_residual hp heps (gain B eps) g hc.1 v]
    have hl := (mul_pos (scale_pos heps hc.1 v) hk).le
    have ha : ∀ i, |((scale eps c v * (gain B eps : ℝ)) • pair (Groups.eval g v)) i| ≤
        (p : ℝ)*(gain B eps : ℝ)*(B : ℝ) := fun i =>
      (pair_coordinate_bound hb hl _ hw i).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlu hk.le) hb)
    simpa [Fintype.card_sum,Fintype.card_fin,two_mul] using square_sum_bound (mul_nonneg (mul_nonneg hp0 hk.le) hb) _ ha

end Coconut.ScaleBudget
