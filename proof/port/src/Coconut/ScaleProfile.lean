import Coconut.WaitProfile

/-! Exact inverse-square recurrences for the full physical POST-LN blocks.
All tabulated offsets and accumulated coefficients are rational. -/
namespace Coconut.ScaleProfile

open WaitNorm

def b (eps K : ℚ) : ℚ := eps / K ^ 2
def beta (eps K : ℚ) : ℚ := eps ^ 2 / K ^ 2
def coefficients (p : ℕ) (eps K : ℚ) : List (ℚ × ℚ) → ℚ × ℚ
  | [] => (0, 0)
  | d :: ds =>
    let c := coefficients p eps K ds
    (c.1 + beta eps K ^ ds.length * (1 + b eps K) / p,
     c.2 + beta eps K ^ ds.length * (d.2 + b eps K * d.1) / p)

noncomputable def row (X : ℝ) (d : ℚ × ℚ) : ℝ × ℝ := (X + d.1, X + d.2)
noncomputable def advance (p : ℕ) (eps K : ℚ) (s : ℝ × ℝ) (c : ℝ) : ℝ :=
  (beta eps K : ℝ) * c + (s.2 + (b eps K : ℝ) * s.1) / p
noncomputable def evolve (p : ℕ) (eps K : ℚ) : List (ℝ × ℝ) → ℝ → ℝ
  | [], c => c
  | s :: ss, c => evolve p eps K ss (advance p eps K s c)

noncomputable def trace {p r : ℕ} : List (Groups.Group p r) → Vec p → List (ℝ × ℝ)
  | [], _ => []
  | g :: gs, v => (squareSum v, squareSum (Groups.eval g v)) :: trace gs (Groups.eval g v)

theorem evolve_append (p : ℕ) (eps K : ℚ) (xs ys : List (ℝ × ℝ)) (c : ℝ) :
    evolve p eps K (xs ++ ys) c = evolve p eps K ys (evolve p eps K xs c) := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih => exact ih (advance p eps K x c)

theorem evolve_coefficients (p : ℕ) (eps K : ℚ) (ds : List (ℚ × ℚ)) (X c : ℝ) :
    evolve p eps K (ds.map (row X)) c =
      (coefficients p eps K ds).1 * X + (coefficients p eps K ds).2 +
        (beta eps K : ℝ) ^ ds.length * c := by
  induction ds generalizing c with
  | nil => simp [evolve,coefficients]
  | cons d ds ih =>
    simp only [List.map_cons,evolve,ih,coefficients,List.length_cons]
    push_cast
    simp only [advance,row,pow_succ]
    ring

theorem trace_length {p r : ℕ} (gs : List (Groups.Group p r)) (v : Vec p) :
    (trace gs v).length = gs.length := by
  induction gs generalizing v with
  | nil => rfl
  | cons g gs ih => simp only [trace,List.length_cons,ih]

theorem trace_append {p r : ℕ} (xs ys : List (Groups.Group p r)) (v : Vec p) :
    trace (xs ++ ys) v = trace xs v ++ trace ys (Groups.run xs v) := by
  induction xs generalizing v with
  | nil => rfl
  | cons g gs ih => simp only [List.cons_append,trace,Groups.run,ih]

theorem next_inverse {p r : ℕ} (eps K : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (g : Groups.Group p r) {a : ℝ} (ha : 0 < a) (v : Vec p) :
    (nextScale eps K g.A g.C g.D a v)⁻¹ ^ 2 =
      advance p eps K (squareSum v, squareSum (Groups.eval g v)) (a⁻¹ ^ 2) := by
  rw [nextScale_inverse_square heps hK _ _ _ ha]
  simp only [advance,b,beta,Rat.cast_div,Rat.cast_pow,Groups.eval,squareSum,energy]
  ring

theorem gain_inverse {p : ℕ} (eps K : ℚ) (heps : 0 < eps) (hK : 0 < K)
    {a : ℝ} (ha : 0 < a) (v : Vec p) :
    (BosProtocol.gainScale eps K a v)⁻¹ ^ 2 =
      advance p eps K (squareSum v,squareSum v) (a⁻¹ ^ 2) := by
  have h := next_inverse eps K heps hK (Groups.Group.mk 1 (0 : Matrix (Fin 2) (Fin p) ℚ) 0) ha v
  simpa only [nextScale,Groups.eval,BosProtocol.source_identity,BosProtocol.gainScale] using h

theorem inverse_trace {p r : ℕ} (eps K : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (gs : List (Groups.Group p r)) {a : ℝ} (ha : 0 < a) (v : Vec p) :
    (Groups.runScale eps K gs a v)⁻¹ ^ 2 = evolve p eps K (trace gs v) (a⁻¹ ^ 2) := by
  induction gs generalizing a v with
  | nil => rfl
  | cons g gs ih =>
    simp only [Groups.runScale,trace,evolve]
    rw [ih (nextScale_pos heps hK _ _ _ ha v),next_inverse eps K heps hK g ha v]

theorem trace_quiet {p r : ℕ} (gs : List (Groups.Group p r)) (v : Vec p)
    (hv : ∀ n, Groups.run (gs.take n) v = v) :
    trace gs v = List.replicate gs.length (squareSum v,squareSum v) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have hg : Groups.eval g v = v := by simpa only [List.take_succ_cons,List.take_zero,Groups.run] using hv 1
    have ht (n : ℕ) : Groups.run (gs.take n) v = v := by
      have h := hv (n+1)
      simpa only [List.take_succ_cons,Groups.run,hg] using h
    simp only [trace,hg,ih ht,List.length_cons,List.replicate_succ]

theorem beta_pos (eps K : ℚ) (heps : 0 < eps) (hK : 0 < K) : 0 < beta eps K :=
  div_pos (sq_pos_of_pos heps) (sq_pos_of_pos hK)

theorem residual_nonneg (eps K : ℚ) (heps : 0 < eps) (hK : 0 < K) (n : ℕ) (a : ℝ) :
    0 ≤ (beta eps K : ℝ)^n * a⁻¹^2 := by
  have hb : (0 : ℝ) < beta eps K := by exact_mod_cast beta_pos eps K heps hK
  exact mul_nonneg (pow_nonneg hb.le _) (sq_nonneg _)

end Coconut.ScaleProfile
