import Coconut.FiniteCircuit

/-! D.5, D.6 and the arithmetic subcall of F.4 in the 139-page manuscript
(pp. 81–84 and 104). All ReLU groups have fixed rational entries and
simultaneous old-state reads. The host selects the finite sequence of
groups from the two proved precision counts. The standard execution
uses zero attention output; its old histories are inputs to that call. -/

namespace Coconut.F4SquareProductGates

noncomputable section

/-- Correction from the two ReLUs in the square refinement. -/
def fold (a h : ℝ) : ℝ := h / 2 - relu (h - a / 2) + relu (h - a) / 2

theorem fold_low {a h : ℝ} (ha : 0 ≤ a) (hh : h ≤ a / 2) : fold a h = h / 2 := by
  unfold fold
  rw [relu_of_nonpos (sub_nonpos.mpr hh), relu_of_nonpos (show h - a ≤ 0 by linarith)]
  ring

theorem fold_high {a h : ℝ} (hl : a / 2 ≤ h) (hu : h ≤ a) : fold a h = (a - h) / 2 := by
  unfold fold
  rw [relu_of_nonneg (sub_nonneg.mpr hl), relu_of_nonpos (sub_nonpos.mpr hu)]
  ring

theorem fold_above {a h : ℝ} (ha : 0 ≤ a) (hh : a ≤ h) : fold a h = 0 := by
  unfold fold
  rw [relu_of_nonneg (show 0 ≤ h - a / 2 by linarith), relu_of_nonneg (sub_nonneg.mpr hh)]
  ring

/-- Also applies to an inactive candidate whose input slots vary independently. -/
theorem fold_bounds {a h : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) : 0 ≤ fold a h ∧ fold a h ≤ a / 4 := by
  rcases le_total h (a / 2) with hl | hl
  · rw [fold_low ha hl]
    constructor <;> linarith
  · rcases le_total h a with hu | hu
    · rw [fold_high hl hu]
      constructor <;> linarith
    · rw [fold_above ha hu]
      constructor <;> linarith

structure SquareState where
  a : ℝ
  h : ℝ
  f : ℝ

def squareInit (x : ℝ) : SquareState := ⟨1, x, x⟩

def squareStep (s : SquareState) : SquareState :=
  let q := fold s.a s.h
  ⟨s.a / 4, q, s.f - q⟩

def squareTrace (x : ℝ) : ℕ → SquareState
  | 0 => squareInit x
  | k + 1 => squareStep (squareTrace x k)

/-- The squared-spacing factor avoids a division in the exact interpolation error. -/
theorem squareTrace_invariant (x : ℝ) (k : ℕ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    let s := squareTrace x k
    s.a = (1 / 4 : ℝ) ^ k ∧ 0 ≤ s.h ∧ s.h ≤ s.a ∧ s.f ≤ 1 ∧
      s.a * (s.f - x ^ 2) = s.h * (s.a - s.h) := by
  induction k with
  | zero =>
    exact ⟨by norm_num [squareTrace, squareInit], hx0, hx1, hx1, by dsimp [squareTrace, squareInit]; ring⟩
  | succ k ih =>
    let s := squareTrace x k
    obtain ⟨has, hh, hha, hf, he⟩ := ih
    change s.a = (1 / 4 : ℝ) ^ k at has
    change 0 ≤ s.h at hh
    change s.h ≤ s.a at hha
    change s.f ≤ 1 at hf
    change s.a * (s.f - x ^ 2) = s.h * (s.a - s.h) at he
    have ha : 0 ≤ s.a := hh.trans hha
    obtain ⟨hq, hqa⟩ := fold_bounds ha hh
    change s.a / 4 = _ ∧ 0 ≤ fold s.a s.h ∧ fold s.a s.h ≤ s.a / 4 ∧
      s.f - fold s.a s.h ≤ 1 ∧
      s.a / 4 * (s.f - fold s.a s.h - x ^ 2) = fold s.a s.h * (s.a / 4 - fold s.a s.h)
    refine ⟨by rw [has, pow_succ]; ring, hq, hqa, by linarith, ?_⟩
    rcases le_total s.h (s.a / 2) with hl | hl
    · rw [fold_low ha hl]
      linarith only [he]
    · rw [fold_high hl hha]
      linarith only [he]

theorem squareTrace_spec (x : ℝ) (k : ℕ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    let s := squareTrace x k
    s.a = (1 / 4 : ℝ) ^ k ∧ 0 ≤ s.h ∧ s.h ≤ s.a ∧ 0 ≤ s.f ∧ s.f ≤ 1 ∧
      0 ≤ s.f - x ^ 2 ∧ s.f - x ^ 2 ≤ (1 / 4 : ℝ) ^ k / 4 := by
  intro s
  obtain ⟨has, hh, hha, hf, he⟩ := squareTrace_invariant x k hx0 hx1
  change s.a = (1 / 4 : ℝ) ^ k at has
  change s.a * (s.f - x ^ 2) = s.h * (s.a - s.h) at he
  have ha : 0 < s.a := by rw [has]; positivity
  have hpos : 0 ≤ s.f - x ^ 2 := by
    apply (mul_le_mul_iff_right₀ ha).mp
    rw [mul_zero, he]
    exact mul_nonneg hh (sub_nonneg.mpr hha)
  refine ⟨has, hh, hha, by nlinarith only [hpos, sq_nonneg x], hf, hpos, ?_⟩
  rw [← has]
  apply (mul_le_mul_iff_right₀ ha).mp
  rw [he]
  nlinarith only [sq_nonneg (s.a / 2 - s.h)]

private theorem fold_reflected {a h : ℝ} (hh : 0 ≤ h) (hu : h ≤ a) :
    fold a (a - h) = fold a h := by
  have ha := hh.trans hu
  rcases le_total h (a / 2) with hl | hl
  · rw [fold_low ha hl, fold_high (show a / 2 ≤ a - h by linarith) (by linarith)]
    ring
  · rw [fold_high hl hu, fold_low ha (by linarith)]

private theorem scale_sq (k : ℕ) : (1 / 4 : ℝ) ^ k = ((1 / 2 : ℝ) ^ k) ^ 2 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

/-- On each refinement, select the child cell containing the input and retain
the orientation of its linearly varying tent register. -/
private theorem trace_cell (x : ℝ) (k : ℕ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    let d := (1 / 2 : ℝ) ^ k
    ∃ j : ℕ, j < 2 ^ k ∧ ∃ t : ℝ, 0 ≤ t ∧ t ≤ d ∧ x = j * d + t ∧
      ((squareTrace x k).h = d * t ∨ (squareTrace x k).h = d * (d - t)) := by
  induction k with
  | zero => exact ⟨0, by norm_num, x, hx0, by simpa using hx1, by simp, Or.inl (by simp [squareTrace, squareInit])⟩
  | succ k ih =>
    let d := (1 / 2 : ℝ) ^ k
    have hd : 0 ≤ d := by dsimp [d]; positivity
    obtain ⟨j, hj, t, ht, htd, hxt, hor⟩ := ih
    change t ≤ d at htd
    change x = j * d + t at hxt
    change (squareTrace x k).h = d * t ∨ (squareTrace x k).h = d * (d - t) at hor
    have has : (squareTrace x k).a = d ^ 2 :=
      (squareTrace_invariant x k hx0 hx1).1.trans (scale_sq k)
    have hh : (squareTrace x (k+1)).h = fold (d^2) (d*t) := by
      change fold (squareTrace x k).a (squareTrace x k).h = _
      rw [has]
      rcases hor with h | h
      · rw [h]
      · rw [h, show d*(d-t) = d^2 - d*t by ring]
        exact fold_reflected (mul_nonneg hd ht) (by nlinarith only [mul_nonneg hd (sub_nonneg.mpr htd)])
    have hwidth : (1 / 2 : ℝ) ^ (k+1) = d / 2 := by rw [pow_succ]; dsimp [d]; ring
    dsimp only
    rw [hwidth]
    rw [pow_succ (2 : ℕ)]
    rcases le_total t (d / 2) with hl | hl
    · refine ⟨2*j, by omega, t, ht, hl, ?_, Or.inl ?_⟩
      · rw [hxt]
        push_cast
        ring
      · rw [hh, fold_low (sq_nonneg d) (by nlinarith only [mul_nonneg hd (sub_nonneg.mpr hl)])]
        ring
    · refine ⟨2*j+1, by omega, t-d/2, sub_nonneg.mpr hl, by linarith, ?_, Or.inr ?_⟩
      · rw [hxt]
        push_cast
        ring
      · rw [hh, fold_high (by nlinarith only [mul_nonneg hd (sub_nonneg.mpr hl)])
            (by nlinarith only [mul_nonneg hd (sub_nonneg.mpr htd)])]
        ring

/-- The returned value on its level-k dyadic cell has exactly the error of
linear interpolation between the endpoint squares. -/
theorem squareTrace_cell_error (x : ℝ) (k : ℕ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    let d := (1 / 2 : ℝ) ^ k
    ∃ j : ℕ, j < 2 ^ k ∧ j*d ≤ x ∧ x ≤ (j+1:ℝ)*d ∧
      (squareTrace x k).f - x^2 = (x-j*d) * ((j+1:ℝ)*d-x) := by
  intro d
  obtain ⟨j, hj, t, ht, htd, hxt, hor⟩ := trace_cell x k hx0 hx1
  change t ≤ d at htd
  change x = j * d + t at hxt
  change (squareTrace x k).h = d * t ∨ (squareTrace x k).h = d * (d - t) at hor
  obtain ⟨ha, _, _, _, he⟩ := squareTrace_invariant x k hx0 hx1
  rw [scale_sq] at ha
  change (squareTrace x k).a = d^2 at ha
  rw [ha] at he
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨j, hj, by linarith, by linarith, ?_⟩
  apply (mul_left_cancel₀ (pow_ne_zero 2 hd.ne'))
  rw [he, show x - j*d = t by linarith, show (j+1:ℝ)*d - x = d-t by linarith]
  rcases hor with h | h <;> rw [h] <;> ring

/-- The midpoint of the first cell attains the stated worst-case error. -/
theorem squareTrace_error_sharp (k : ℕ) :
    let x := (1 / 2 : ℝ) ^ k / 2
    (squareTrace x k).f - x ^ 2 = (1 / 4 : ℝ) ^ k / 4 := by
  let d := (1 / 2 : ℝ) ^ k
  have hd : 0 < d := by dsimp [d]; positivity
  have hd1 : d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨j, _, hj, _, he⟩ := squareTrace_cell_error (d / 2) k (by linarith) (by linarith)
  change (j : ℝ) * d ≤ d / 2 at hj
  have hj0 : j = 0 := by
    by_contra hn
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    linarith [mul_le_mul_of_nonneg_right hj1 hd.le]
  rw [hj0] at he
  change (squareTrace (d / 2) k).f - (d / 2) ^ 2 = _
  rw [he, scale_sq]
  dsimp [d]
  ring

end

end Coconut.F4SquareProductGates

namespace Coconut.F4SquareProductGates

open FiniteCircuit

/-- Carrier, X, Z, a_s, h_s, f_s, in that order. -/
abbrev SquareLayout (p : ℕ) := Fin 6 ↪ Fin p

/-- Both hinges act on the old h_s and a_s. -/
noncomputable def squareGateQ (a h : ℝ) : ℝ :=
  h/2 - relu (h - a/2) + relu (h - a)/2

def squareInitGroup {p : ℕ} (L : SquareLayout p) : Groups.Group p 4 where
  A i := if i = L 3 then basis (L 0)
    else if i = L 4 ∨ i = L 5 then basis (L 1) else basis i
  C := 0
  D := 0

def squareRoundGroup {p : ℕ} (L : SquareLayout p) : Groups.Group p 4 where
  A i := if i = L 3 then (1/4 : ℚ) • basis (L 3)
    else if i = L 4 then (1/2 : ℚ) • basis (L 4)
    else if i = L 5 then basis (L 5) - (1/2 : ℚ) • basis (L 4)
    else basis i
  C j := if j = 0 then basis (L 4) - (1/2 : ℚ) • basis (L 3)
    else if j = 1 then basis (L 4) - basis (L 3) else 0
  D i := if i = L 4 then (1/2 : ℚ) • basis 1 - basis 0
    else if i = L 5 then basis 0 - (1/2 : ℚ) • basis 1
    else 0

def squareReturnGroup {p : ℕ} (L : SquareLayout p) : Groups.Group p 4 where
  A i := if i = L 2 then basis (L 5) else basis i
  C := 0
  D := 0

theorem squareInit_eval {p : ℕ} (L : SquareLayout p) (v : Vec p) (i : Fin p) :
    Groups.eval (squareInitGroup L) v i =
      if i = L 3 then v (L 0) else if i = L 4 ∨ i = L 5 then v (L 1) else v i := by
  change dot ((squareInitGroup L).A i) v + dot 0 _ = _
  simp only [squareInitGroup, dot_zero, add_zero]
  split_ifs <;> simp

theorem squareRound_eval {p : ℕ} (L : SquareLayout p) (v : Vec p) (i : Fin p) :
    Groups.eval (squareRoundGroup L) v i =
      if i = L 3 then v (L 3)/4
      else if i = L 4 then squareGateQ (v (L 3)) (v (L 4))
      else if i = L 5 then v (L 5) - squareGateQ (v (L 3)) (v (L 4))
      else v i := by
  change dot ((squareRoundGroup L).A i) v +
    dot ((squareRoundGroup L).D i) (fun j => relu (dot ((squareRoundGroup L).C j) v)) = _
  by_cases ha : i = L 3
  · subst i
    simp (config := { decide := true }) [squareRoundGroup, L.injective.eq_iff, div_eq_mul_inv, mul_comm]
  by_cases hh : i = L 4
  · subst i
    simp (config := { decide := true }) [squareRoundGroup, squareGateQ, L.injective.eq_iff, div_eq_mul_inv, mul_comm]
    ring
  by_cases hf : i = L 5
  · subst i
    simp (config := { decide := true }) [squareRoundGroup, squareGateQ, L.injective.eq_iff, div_eq_mul_inv, mul_comm]
    ring
  simp [squareRoundGroup, ha, hh, hf]

theorem squareReturn_eval {p : ℕ} (L : SquareLayout p) (v : Vec p) (i : Fin p) :
    Groups.eval (squareReturnGroup L) v i = if i = L 2 then v (L 5) else v i := by
  change dot ((squareReturnGroup L).A i) v + dot 0 _ = _
  simp only [squareReturnGroup, dot_zero, add_zero]
  split_ifs <;> simp

theorem squareInit_writes {p : ℕ} (L : SquareLayout p) (v : Vec p) :
    let out := Groups.eval (squareInitGroup L) v
    out (L 3) = v (L 0) ∧ out (L 4) = v (L 1) ∧ out (L 5) = v (L 1) := by
  simp (config := { decide := true }) [squareInit_eval, L.injective.eq_iff]

theorem squareRound_writes {p : ℕ} (L : SquareLayout p) (v : Vec p) :
    let out := Groups.eval (squareRoundGroup L) v
    let q := squareGateQ (v (L 3)) (v (L 4))
    out (L 3) = v (L 3)/4 ∧ out (L 4) = q ∧ out (L 5) = v (L 5) - q := by
  simp (config := { decide := true }) [squareRound_eval, L.injective.eq_iff]

theorem squareReturn_writes {p : ℕ} (L : SquareLayout p) (v : Vec p) :
    Groups.eval (squareReturnGroup L) v (L 2) = v (L 5) := by
  simp [squareReturn_eval]

theorem squareInit_keeps {p : ℕ} (L : SquareLayout p) (v : Vec p) (i : Fin p)
    (ha : i ≠ L 3) (hh : i ≠ L 4) (hf : i ≠ L 5) :
    Groups.eval (squareInitGroup L) v i = v i := by simp [squareInit_eval, ha, hh, hf]

theorem squareRound_keeps {p : ℕ} (L : SquareLayout p) (v : Vec p) (i : Fin p)
    (ha : i ≠ L 3) (hh : i ≠ L 4) (hf : i ≠ L 5) :
    Groups.eval (squareRoundGroup L) v i = v i := by simp [squareRound_eval, ha, hh, hf]

theorem squareReturn_keeps {p : ℕ} (L : SquareLayout p) (v : Vec p) (i : Fin p)
    (hz : i ≠ L 2) : Groups.eval (squareReturnGroup L) v i = v i := by
  simp [squareReturn_eval, hz]

end Coconut.F4SquareProductGates

namespace Coconut.F4SquareProductGates

open FiniteCircuit

/-- The precision is a host schedule. Every refinement uses the same
rational group, independently of the number of calls. -/
noncomputable def squareGroups {p : ℕ} (L : SquareLayout p) (k : ℕ) : List (Groups.Group p 4) :=
  [squareInitGroup L] ++ List.replicate k (squareRoundGroup L) ++ [squareReturnGroup L]

private def readSquare {p : ℕ} (L : SquareLayout p) (v : Vec p) : SquareState :=
  ⟨v (L 3), v (L 4), v (L 5)⟩

private theorem readSquare_init {p : ℕ} (L : SquareLayout p) (v : Vec p) (hc : v (L 0) = 1) :
    readSquare L (Groups.eval (squareInitGroup L) v) = squareInit (v (L 1)) := by
  obtain ⟨ha, hh, hf⟩ := squareInit_writes L v
  simp [readSquare, squareInit, ha, hh, hf, hc]

private theorem readSquare_step {p : ℕ} (L : SquareLayout p) (v : Vec p) :
    readSquare L (Groups.eval (squareRoundGroup L) v) = squareStep (readSquare L v) := by
  obtain ⟨ha, hh, hf⟩ := squareRound_writes L v
  simp [readSquare, squareStep, ha, hh, hf, squareGateQ, fold]

private theorem refineReadSquare {p : ℕ} (L : SquareLayout p) (v : Vec p) (x : ℝ)
    (hv : readSquare L v = squareInit x) (k : ℕ) :
    readSquare L (Groups.run (List.replicate k (squareRoundGroup L)) v) = squareTrace x k := by
  induction k with
  | zero => exact hv
  | succ k ih =>
    rw [show List.replicate (k + 1) (squareRoundGroup L) =
      List.replicate k (squareRoundGroup L) ++ [squareRoundGroup L] by
        rw [List.replicate_add]; rfl, Groups.run_append]
    change readSquare L (Groups.eval (squareRoundGroup L) _) = squareStep (squareTrace x k)
    rw [readSquare_step, ih]

private theorem run_replicate_keeps {p r : ℕ} (G : Groups.Group p r) (v : Vec p) (i : Fin p)
    (h : ∀ w, Groups.eval G w i = w i) (k : ℕ) :
    Groups.run (List.replicate k G) v i = v i := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => simpa only [List.replicate_succ, Groups.run, ih] using h v

theorem square_run_keeps {p : ℕ} (L : SquareLayout p) (k : ℕ) (v : Vec p) (i : Fin p)
    (hz : i ≠ L 2) (ha : i ≠ L 3) (hh : i ≠ L 4) (hf : i ≠ L 5) :
    Groups.run (squareGroups L k) v i = v i := by
  simp only [squareGroups, Groups.run_append, Groups.run]
  rw [squareReturn_keeps L _ i hz,
    run_replicate_keeps _ _ i (fun w => squareRound_keeps L w i ha hh hf),
    squareInit_keeps L v i ha hh hf]

/-- The actual returned Z and the three tracked scratch values. This
also gives the nonnegative (one-sided) interpolation error. -/
theorem square_run_spec {p : ℕ} (L : SquareLayout p) (k : ℕ) (v : Vec p)
    (hc : v (L 0) = 1) (hx0 : 0 ≤ v (L 1)) (hx1 : v (L 1) ≤ 1) :
    let out := Groups.run (squareGroups L k) v
    let x := v (L 1)
    out (L 2) = (squareTrace x k).f ∧
      out (L 3) = (1 / 4 : ℝ)^k ∧ 0 ≤ out (L 4) ∧ out (L 4) ≤ out (L 3) ∧
      out (L 5) = out (L 2) ∧ out (L 0) = 1 ∧
      0 ≤ out (L 2) ∧ out (L 2) ≤ 1 ∧
      0 ≤ out (L 2) - x^2 ∧ out (L 2) - x^2 ≤ (1 / 4 : ℝ)^k / 4 := by
  dsimp only
  let x := v (L 1)
  let t := squareTrace x k
  let before := Groups.run (List.replicate k (squareRoundGroup L)) (Groups.eval (squareInitGroup L) v)
  have hv : readSquare L before = t :=
    refineReadSquare L _ x (readSquare_init L v hc) k
  have ha : before (L 3) = t.a := congrArg SquareState.a hv
  have hh : before (L 4) = t.h := congrArg SquareState.h hv
  have hf : before (L 5) = t.f := congrArg SquareState.f hv
  have hr : Groups.run (squareGroups L k) v = Groups.eval (squareReturnGroup L) before := by
    simp [squareGroups, Groups.run_append, Groups.run, before]
  obtain ⟨ta, th0, tha, tf0, tf1, te0, te1⟩ := squareTrace_spec x k hx0 hx1
  have h03 : L 3 ≠ L 2 := L.injective.ne (by decide)
  have h04 : L 4 ≠ L 2 := L.injective.ne (by decide)
  have h05 : L 5 ≠ L 2 := L.injective.ne (by decide)
  have hcarrier : Groups.run (squareGroups L k) v (L 0) = 1 :=
    (square_run_keeps L k v _ (L.injective.ne (by decide)) (L.injective.ne (by decide))
      (L.injective.ne (by decide)) (L.injective.ne (by decide))).trans hc
  rw [hr] at hcarrier ⊢
  rw [squareReturn_writes L before, squareReturn_keeps L before _ h03,
    squareReturn_keeps L before _ h04, squareReturn_keeps L before _ h05, ha, hh, hf]
  exact ⟨rfl, ta, th0, tha, rfl, hcarrier, tf0, tf1, te0, te1⟩

/-- Exact two-normalization evaluation of the actual fixed square-group
schedule at a positive common carrier. -/
theorem square_physical {p : ℕ} (L : SquareLayout p) (k : ℕ) (eps K : ℚ)
    (heps : 0 < eps) (hK : 0 < K) {c : ℝ} (hc : 0 < c) (v : Vec p) :
    ∃ c' : ℝ, 0 < c' ∧ Groups.runBlocks eps K (squareGroups L k) (c • pair v) =
      c' • pair (Groups.run (squareGroups L k) v) := by
  have hp : 0 < p := lt_of_le_of_lt (Nat.zero_le (L 0).val) (L 0).isLt
  exact ⟨_, Groups.runScale_pos eps K heps hK _ hc v,
    Groups.runBlocks_pair hp eps K heps hK _ hc v⟩

end Coconut.F4SquareProductGates

namespace Coconut.F4SquareProductGates

open FiniteCircuit

/-- Replace one logical coordinate by a fixed rational row applied to the old vector. -/
def writeGroup {p : ℕ} (dst : Fin p) (row : Fin p → ℚ) : Groups.Group p 4 where
  A i := if i = dst then row else basis i
  C := 0
  D := 0

theorem writeGroup_eval {p : ℕ} (dst : Fin p) (row : Fin p → ℚ) (v : Vec p) (i : Fin p) :
    Groups.eval (writeGroup dst row) v i = if i = dst then dot row v else v i := by
  change dot ((writeGroup dst row).A i) v + dot (0 : Fin 4 → ℚ) _ = _
  by_cases h : i = dst <;> simp [writeGroup, h]

/-- Compute the two unsigned polarization inputs in parallel from the old vector. -/
def productPrepareGroup {p : ℕ} (x y plus minus : Fin p) : Groups.Group p 4 where
  A i := if i = plus ∨ i = minus then 0 else basis i
  C k := if k = 0 then basis x + basis y
         else if k = 1 then -(basis x + basis y)
         else if k = 2 then basis x - basis y
         else -(basis x - basis y)
  D i := if i = plus then (1 / 2 : ℚ) • (basis 0 + basis 1)
         else if i = minus then (1 / 2 : ℚ) • (basis 2 + basis 3) else 0

private theorem relu_add_relu_neg (z : ℝ) : relu z + relu (-z) = |z| := by
  rcases le_total 0 z with h | h
  · rw [relu_of_nonneg h, relu_of_nonpos (neg_nonpos.mpr h), abs_of_nonneg h, add_zero]
  · rw [relu_of_nonpos h, relu_of_nonneg (neg_nonneg.mpr h), abs_of_nonpos h, zero_add]

theorem productPrepare_eval {p : ℕ} (x y plus minus : Fin p) (v : Vec p) (i : Fin p) :
    Groups.eval (productPrepareGroup x y plus minus) v i =
      if i = plus then |v x + v y| / 2 else if i = minus then |v x - v y| / 2 else v i := by
  change dot ((productPrepareGroup x y plus minus).A i) v +
    dot ((productPrepareGroup x y plus minus).D i)
      (fun k => relu (dot ((productPrepareGroup x y plus minus).C k) v)) = _
  by_cases hp : i = plus
  · simp [productPrepareGroup, hp, div_eq_mul_inv, mul_comm]
    rw [← add_mul, show -v y + -v x = -(v x + v y) by ring, relu_add_relu_neg]
  · by_cases hm : i = minus
    · subst i
      simp [productPrepareGroup, hp, div_eq_mul_inv, mul_comm]
      rw [← add_mul, show v y - v x = -(v x - v y) by ring, relu_add_relu_neg]
    · simp [productPrepareGroup, hp, hm]

theorem productPrepare_plus {p : ℕ} (x y plus minus : Fin p) (v : Vec p) :
    Groups.eval (productPrepareGroup x y plus minus) v plus = |v x + v y| / 2 := by
  simp [productPrepare_eval]

theorem productPrepare_minus {p : ℕ} (x y plus minus : Fin p) (v : Vec p) (hne : plus ≠ minus) :
    Groups.eval (productPrepareGroup x y plus minus) v minus = |v x - v y| / 2 := by
  simp [productPrepare_eval, Ne.symm hne]

theorem productPrepare_keeps {p : ℕ} (x y plus minus : Fin p) (v : Vec p) (i : Fin p)
    (hp : i ≠ plus) (hm : i ≠ minus) :
    Groups.eval (productPrepareGroup x y plus minus) v i = v i := by
  simp [productPrepare_eval, hp, hm]

theorem polarized_squares (x y : ℝ) : (|x + y| / 2)^2 - (|x - y| / 2)^2 = x * y := by
  rw [div_pow, div_pow, sq_abs, sq_abs]
  ring

/-- The difference of two upper approximants incurs at most one absolute error budget. -/
theorem product_error {x y zp zm δ : ℝ}
    (hp : 0 ≤ zp - (|x + y| / 2)^2 ∧ zp - (|x + y| / 2)^2 ≤ δ)
    (hm : 0 ≤ zm - (|x - y| / 2)^2 ∧ zm - (|x - y| / 2)^2 ≤ δ) :
    |(zp - zm) - x * y| ≤ δ := by
  rw [← polarized_squares x y, abs_le]
  constructor <;> linarith [hp.1, hp.2, hm.1, hm.2]

end Coconut.F4SquareProductGates

namespace Coconut.F4SquareProductGates

open FiniteCircuit

/-- Carrier, X, Y, Z, product, unsigned inputs, saved squares, and square work. -/
abbrev ProductLayout (p : ℕ) := Fin 12 ↪ Fin p

def copyGroup {p : ℕ} (dst src : Fin p) : Groups.Group p 4 := writeGroup dst (basis src)

theorem copy_writes {p : ℕ} (dst src : Fin p) (v : Vec p) :
    Groups.eval (copyGroup dst src) v dst = v src := by simp [copyGroup, writeGroup_eval]

theorem copy_keeps {p : ℕ} (dst src : Fin p) (v : Vec p) (i : Fin p) (hi : i ≠ dst) :
    Groups.eval (copyGroup dst src) v i = v i := by simp [copyGroup, writeGroup_eval, hi]

private def squarePorts (minus : Bool) : Fin 6 ↪ Fin 12 where
  toFun := ![0, if minus then 6 else 5, 3, 9, 10, 11]
  inj' := by cases minus <;> decide

private def productSquareLayout {p : ℕ} (L : ProductLayout p) (minus : Bool) : SquareLayout p :=
  (squarePorts minus).trans L

noncomputable def mulGroups {p : ℕ} (L : ProductLayout p) (k : ℕ) : List (Groups.Group p 4) :=
  [productPrepareGroup (L 1) (L 2) (L 5) (L 6)] ++ squareGroups (productSquareLayout L false) k ++
  [copyGroup (L 7) (L 3)] ++ squareGroups (productSquareLayout L true) k ++
  [copyGroup (L 8) (L 3), writeGroup (L 4) (basis (L 7) - basis (L 8)), copyGroup (L 3) (L 4)]

private theorem productSquare_keeps {p : ℕ} (L : ProductLayout p) (b : Bool) (k : ℕ) (v : Vec p)
    (i : Fin p) (h3 : i ≠ L 3) (h9 : i ≠ L 9) (h10 : i ≠ L 10) (h11 : i ≠ L 11) :
    Groups.run (squareGroups (productSquareLayout L b) k) v i = v i :=
  square_run_keeps _ _ _ _ h3 h9 h10 h11

theorem mul_run_keeps {p : ℕ} (L : ProductLayout p) (k : ℕ) (v : Vec p) (i : Fin p)
    (h3 : i ≠ L 3) (h4 : i ≠ L 4) (h5 : i ≠ L 5) (h6 : i ≠ L 6)
    (h7 : i ≠ L 7) (h8 : i ≠ L 8) (h9 : i ≠ L 9) (h10 : i ≠ L 10) (h11 : i ≠ L 11) :
    Groups.run (mulGroups L k) v i = v i := by
  simp only [mulGroups, Groups.run_append, Groups.run, copy_keeps _ _ _ i h3,
    writeGroup_eval, if_neg h4, copy_keeps _ _ _ i h8, copy_keeps _ _ _ i h7,
    productSquare_keeps L _ k _ i h3 h9 h10 h11, productPrepare_keeps _ _ _ _ _ i h5 h6]

private theorem signedInputBounds {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |x + y| / 2 ≤ 1 ∧ |x - y| / 2 ≤ 1 := by
  constructor
  · linarith [abs_add_le x y]
  · have h := abs_add_le x (-y)
    rw [abs_neg, ← sub_eq_add_neg] at h
    linarith

/-- Two calls sharing Z and the square workspace. F+ is saved before the next call. -/
theorem mul_twoSquares_spec {p : ℕ} (L : ProductLayout p) (k : ℕ) (v : Vec p)
    (hc : v (L 0) = 1) (hx : |v (L 1)| ≤ 1) (hy : |v (L 2)| ≤ 1) :
    let out := Groups.run (mulGroups L k) v
    let uPlus := |v (L 1) + v (L 2)| / 2
    let uMinus := |v (L 1) - v (L 2)| / 2
    out (L 3) = out (L 4) ∧ out (L 3) = (squareTrace uPlus k).f - (squareTrace uMinus k).f ∧
    out (L 0) = 1 ∧ out (L 1) = v (L 1) ∧ out (L 2) = v (L 2) ∧ |out (L 3)| ≤ 1 ∧
    |out (L 3) - v (L 1) * v (L 2)| ≤ (1 / 4 : ℝ)^k / 4 := by
  dsimp only
  let prep := Groups.eval (productPrepareGroup (L 1) (L 2) (L 5) (L 6)) v
  let first := Groups.run (squareGroups (productSquareLayout L false) k) prep
  let saved := Groups.eval (copyGroup (L 7) (L 3)) first
  let second := Groups.run (squareGroups (productSquareLayout L true) k) saved
  let savedBoth := Groups.eval (copyGroup (L 8) (L 3)) second
  let diff := Groups.eval (writeGroup (L 4) (basis (L 7) - basis (L 8))) savedBoth
  have hneq {a b : Fin 12} (hab : a ≠ b) : L a ≠ L b := L.injective.ne hab
  have hp : prep (L 5) = |v (L 1) + v (L 2)| / 2 := productPrepare_plus _ _ _ _ _
  have hm : prep (L 6) = |v (L 1) - v (L 2)| / 2 :=
    productPrepare_minus _ _ _ _ _ (hneq (by decide))
  have hpc : prep (L 0) = 1 :=
    (productPrepare_keeps _ _ _ _ _ _ (hneq (by decide)) (hneq (by decide))).trans hc
  obtain ⟨hub, hvb⟩ := signedInputBounds hx hy
  have h1 := square_run_spec (productSquareLayout L false) k prep hpc
    (show 0 ≤ prep (L 5) by rw [hp]; positivity) (hp.trans_le hub)
  change first (L 3) = (squareTrace (prep (L 5)) k).f ∧ _ at h1
  obtain ⟨h1z, _, _, _, _, h1c, h1lo, h1hi, he1lo, he1hi⟩ := h1
  have hmc : saved (L 0) = 1 := (copy_keeps _ _ _ _ (hneq (by decide))).trans h1c
  have hs6 : saved (L 6) = |v (L 1) - v (L 2)| / 2 := by
    change Groups.eval (copyGroup (L 7) (L 3)) first (L 6) = _
    rw [copy_keeps _ _ _ _ (hneq (by decide))]
    exact (productSquare_keeps L false k prep _ (hneq (by decide)) (hneq (by decide))
      (hneq (by decide)) (hneq (by decide))).trans hm
  have h2 := square_run_spec (productSquareLayout L true) k saved hmc
    (show 0 ≤ saved (L 6) by rw [hs6]; positivity) (hs6.trans_le hvb)
  change second (L 3) = (squareTrace (saved (L 6)) k).f ∧ _ at h2
  obtain ⟨h2z, _, _, _, _, _, h2lo, h2hi, he2lo, he2hi⟩ := h2
  have hs7 : savedBoth (L 7) = first (L 3) := by
    change Groups.eval (copyGroup (L 8) (L 3)) second (L 7) = _
    rw [copy_keeps _ _ _ _ (hneq (by decide))]
    exact (productSquare_keeps L true k saved _ (hneq (by decide)) (hneq (by decide))
      (hneq (by decide)) (hneq (by decide))).trans (copy_writes _ _ _)
  have hs8 : savedBoth (L 8) = second (L 3) := copy_writes _ _ _
  have hd : diff (L 4) = first (L 3) - second (L 3) := by
    simp [diff, writeGroup_eval, hs7, hs8]
  let out := Groups.run (mulGroups L k) v
  have hout : out = Groups.eval (copyGroup (L 3) (L 4)) diff := by
    simp [out, mulGroups, Groups.run_append, Groups.run, diff, savedBoth, second, saved, first, prep]
  have hz : out (L 3) = first (L 3) - second (L 3) := by rw [hout, copy_writes, hd]
  have hstar : out (L 4) = first (L 3) - second (L 3) := by
    rw [hout, copy_keeps _ _ _ _ (hneq (by decide)), hd]
  have hlow (j : Fin 12) (hj : j.val < 3) : out (L j) = v (L j) := by
    apply mul_run_keeps <;> apply hneq <;> intro h <;> subst j <;> contradiction
  refine ⟨hz.trans hstar.symm, ?_, (hlow 0 (by decide)).trans hc,
    hlow 1 (by decide), hlow 2 (by decide), ?_, ?_⟩
  · rw [show Groups.run (mulGroups L k) v (L 3) = _ from hz, h1z, h2z, hp, hs6]
  · change |out (L 3)| ≤ 1
    rw [hz, abs_le]
    change 0 ≤ first (L 3) at h1lo
    change first (L 3) ≤ 1 at h1hi
    change 0 ≤ second (L 3) at h2lo
    change second (L 3) ≤ 1 at h2hi
    constructor <;> linarith
  · change |out (L 3) - _| ≤ _
    rw [hz]
    apply product_error
    · rw [← hp]
      exact ⟨he1lo, he1hi⟩
    · rw [← hs6]
      exact ⟨he2lo, he2hi⟩

end Coconut.F4SquareProductGates

namespace Coconut.F4SquareProductGates

open FiniteCircuit

/-- Slots are carrier, A, B, x_d, y_d, X_d, Y_d, Z, v_d, u+, u−,
F+, F−, P*, a_s, h_s, f_s. -/
abbrev RoundLayout (p : ℕ) := Fin 17 ↪ Fin p

private def roundSquareSlots : Fin 6 ↪ Fin 17 := ⟨![0, 3, 7, 14, 15, 16], by decide⟩
private def roundMulSlots : Fin 12 ↪ Fin 17 :=
  ⟨![0, 4, 8, 7, 13, 9, 10, 11, 12, 14, 15, 16], by decide⟩

private def roundSquare {p : ℕ} (L : RoundLayout p) : SquareLayout p := roundSquareSlots.trans L
private def roundMul {p : ℕ} (L : RoundLayout p) : ProductLayout p := roundMulSlots.trans L

private def halfShiftGroup {p : ℕ} (L : RoundLayout p) : Groups.Group p 4 :=
  writeGroup (L 8) ((1 / 2 : ℚ) • (basis (L 0) + basis (L 3)))

private theorem halfShift_eval {p : ℕ} (L : RoundLayout p) (v : Vec p) (i : Fin p) :
    Groups.eval (halfShiftGroup L) v i = if i = L 8 then (v (L 0) + v (L 3)) / 2 else v i := by
  rw [halfShiftGroup, writeGroup_eval]
  split_ifs <;> simp
  ring

private def roundScratch {p : ℕ} (L : RoundLayout p) : Finset (Fin p) :=
  (Finset.univ.filter fun j : Fin 17 => 8 ≤ j.val).map L

private theorem mem_roundScratch {p : ℕ} (L : RoundLayout p) (j : Fin 17) :
    L j ∈ roundScratch L ↔ 8 ≤ j.val := by
  simp [roundScratch]

private def clearRoundScratch {p : ℕ} (L : RoundLayout p) : Groups.Group p 4 where
  A i := if i ∈ roundScratch L then 0 else basis i
  C := 0
  D := 0

private theorem clearRound_eval {p : ℕ} (L : RoundLayout p) (v : Vec p) (i : Fin 17) :
    Groups.eval (clearRoundScratch L) v (L i) = if 8 ≤ i.val then 0 else v (L i) := by
  change dot (if L i ∈ roundScratch L then (0 : Fin p → ℚ) else basis (L i)) v +
    dot (0 : Fin 4 → ℚ) (fun _ => relu (dot (0 : Fin p → ℚ) v)) = _
  simp only [mem_roundScratch, dot_zero, add_zero]
  split_ifs <;> simp

/-- Complete local arithmetic prefix. The stored X_d and Y_d are inputs
to the caller's later simultaneous clip of the old x_d and y_d. -/
noncomputable def f4RoundGroups {p : ℕ} (L : RoundLayout p) (ks km : ℕ) : List (Groups.Group p 4) :=
  squareGroups (roundSquare L) ks ++ [copyGroup (L 5) (L 7), halfShiftGroup L] ++
  mulGroups (roundMul L) km ++ [copyGroup (L 6) (L 7), clearRoundScratch L]

theorem f4_round_spec {p : ℕ} (L : RoundLayout p) (ks km : ℕ) (v : Vec p)
    (hc : v (L 0) = 1) (hx : 0 ≤ v (L 3) ∧ v (L 3) ≤ 1) (hy : 0 ≤ v (L 4) ∧ v (L 4) ≤ 1) :
    let out := Groups.run (f4RoundGroups L ks km) v
    let x := v (L 3)
    let y := v (L 4)
    (∀ j : Fin 17, j.val ≤ 4 → out (L j) = v (L j)) ∧
      (∀ j : Fin 17, 8 ≤ j.val → out (L j) = 0) ∧
      out (L 7) = out (L 6) ∧ out (L 5) = (squareTrace x ks).f ∧
      0 ≤ out (L 5) ∧ out (L 5) ≤ 1 ∧ |out (L 6)| ≤ 1 ∧
      0 ≤ out (L 5) - x^2 ∧ out (L 5) - x^2 ≤ (1/4 : ℝ)^ks / 4 ∧
      |out (L 6) - y*((1 + x)/2)| ≤ (1/4 : ℝ)^km / 4 := by
  dsimp only
  let x := v (L 3)
  let y := v (L 4)
  let squared := Groups.run (squareGroups (roundSquare L) ks) v
  let saved := Groups.eval (copyGroup (L 5) (L 7)) squared
  let shifted := Groups.eval (halfShiftGroup L) saved
  let prod := Groups.run (mulGroups (roundMul L) km) shifted
  let committed := Groups.eval (copyGroup (L 6) (L 7)) prod
  let out := Groups.eval (clearRoundScratch L) committed
  have hrun : Groups.run (f4RoundGroups L ks km) v = out := by
    simp [f4RoundGroups, Groups.run_append, Groups.run, out, committed, prod, shifted, saved, squared]
  have before (j m : Fin 17) (hj : j.val ≤ 5) (hm : 5 < m.val) : L j ≠ L m := by
    intro h
    have he := congrArg Fin.val (L.injective h)
    omega
  have early (j : Fin 17) (hj : j.val ≤ 4) : saved (L j) = v (L j) := by
    change Groups.eval (copyGroup (L 5) (L 7)) squared (L j) = _
    have h5 : L j ≠ L 5 := by
      intro h
      have he := congrArg Fin.val (L.injective h)
      change j.val = 5 at he
      omega
    rw [copy_keeps _ _ _ _ h5]
    exact square_run_keeps (roundSquare L) ks v (L j)
      (before j 7 (by omega) (by decide)) (before j 14 (by omega) (by decide))
      (before j 15 (by omega) (by decide)) (before j 16 (by omega) (by decide))
  have shiftedEarly (j : Fin 17) (hj : j.val ≤ 4) : shifted (L j) = v (L j) := by
    change Groups.eval (halfShiftGroup L) saved (L j) = _
    rw [halfShift_eval, if_neg (before j 8 (by omega) (by decide)), early j hj]
  have hshift : shifted (L 8) = (1 + x)/2 := by
    change Groups.eval (halfShiftGroup L) saved (L 8) = _
    rw [halfShift_eval, if_pos rfl, early 0 (by decide), early 3 (by decide), hc]
  have hmulC : shifted (L 0) = 1 := (shiftedEarly 0 (by decide)).trans hc
  have hmulX : |shifted (L 4)| ≤ 1 := by
    rw [shiftedEarly 4 (by decide), abs_of_nonneg hy.1]
    exact hy.2
  have hmulY : |shifted (L 8)| ≤ 1 := by
    rw [hshift, abs_le]
    dsimp [x]
    constructor <;> linarith [hx.1, hx.2]
  obtain ⟨hSq, _, _, _, _, _, hSqlo, hSqhi, hSerr0, hSerr1⟩ :=
    square_run_spec (roundSquare L) ks v hc hx.1 hx.2
  obtain ⟨_, _, _, _, _, hPbound, hPerr⟩ := mul_twoSquares_spec (roundMul L) km shifted hmulC hmulX hmulY
  have productKeeps (j : Fin 17) (hj : j.val ≤ 5) : prod (L j) = shifted (L j) :=
    mul_run_keeps (roundMul L) km shifted (L j)
      (before j 7 hj (by decide)) (before j 13 hj (by decide))
      (before j 9 hj (by decide)) (before j 10 hj (by decide))
      (before j 11 hj (by decide)) (before j 12 hj (by decide))
      (before j 14 hj (by decide)) (before j 15 hj (by decide)) (before j 16 hj (by decide))
  have hCommX : committed (L 5) = squared (L 7) := by
    change Groups.eval (copyGroup (L 6) (L 7)) prod (L 5) = _
    rw [copy_keeps _ _ _ _ (L.injective.ne (by decide)), productKeeps 5 (by decide)]
    change Groups.eval (halfShiftGroup L) saved (L 5) = _
    rw [halfShift_eval, if_neg (L.injective.ne (by decide))]
    exact copy_writes _ _ _
  have hCommY : committed (L 6) = prod (L 7) := copy_writes _ _ _
  have hCommZ : committed (L 7) = prod (L 7) :=
    copy_keeps _ _ _ _ (L.injective.ne (by decide))
  have outAt (j : Fin 17) (hj : j.val < 8) : out (L j) = committed (L j) := by
    change Groups.eval (clearRoundScratch L) committed (L j) = _
    rw [clearRound_eval, if_neg (Nat.not_le_of_lt hj)]
  have hOutX := (outAt 5 (by decide)).trans hCommX
  have hOutY := (outAt 6 (by decide)).trans hCommY
  have hOutZ := (outAt 7 (by decide)).trans hCommZ
  rw [hrun]
  refine ⟨?_, ?_, hOutZ.trans hOutY.symm, hOutX.trans hSq,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [outAt j (by omega)]
    change Groups.eval (copyGroup (L 6) (L 7)) prod (L j) = v (L j)
    rw [copy_keeps _ _ _ _ (before j 6 (by omega) (by decide)),
      productKeeps j (by omega), shiftedEarly j hj]
  · intro j hj
    change Groups.eval (clearRoundScratch L) committed (L j) = 0
    rw [clearRound_eval, if_pos hj]
  · rwa [hOutX]
  · rwa [hOutX]
  · rwa [hOutY]
  · rwa [hOutX]
  · rwa [hOutX]
  · rw [hOutY]
    change |prod (L 7) - shifted (L 4) * shifted (L 8)| ≤ _ at hPerr
    rwa [shiftedEarly 4 (by decide), hshift] at hPerr

end Coconut.F4SquareProductGates

namespace Coconut.F4SquareProductGates

open FiniteCircuit

theorem f4_round_group_count {p : ℕ} (L : RoundLayout p) (ks km : ℕ) :
    (f4RoundGroups L ks km).length = ks + 2*km + 15 := by
  simp [f4RoundGroups, mulGroups, squareGroups]
  omega

/-- Actual standard execution of the host-selected sequence. Each
arithmetic group has zero attention projection and uses both POST-LNs. -/
noncomputable def executeF4Round {p t : ℕ} (L : RoundLayout p) (ks km : ℕ) (eps K : ℚ)
    (past : ℕ → Cache t 1) (input : Phys p) : Phys p × List (Cache (t + 1) 1) :=
  Groups.runStandard eps K (fun _ => Circuit.computationHead p) past (f4RoundGroups L ks km) 0 input

theorem f4_round_physical {p t : ℕ} (L : RoundLayout p) (ks km : ℕ) (eps K : ℚ)
    (heps : 0 < eps) (hK : 0 < K) (past : ℕ → Cache t 1)
    {c : ℝ} (hc : 0 < c) (v : Vec p) (h0 : v (L 0) = 1)
    (hx : 0 ≤ v (L 3) ∧ v (L 3) ≤ 1) (hy : 0 ≤ v (L 4) ∧ v (L 4) ≤ 1) :
    let result := executeF4Round L ks km eps K past (c • pair v)
    let expected := Groups.run (f4RoundGroups L ks km) v
    (∃ scale : ℝ, 0 < scale ∧ result.1 = scale • pair expected) ∧
      result.2.length = ks + 2*km + 15 ∧
      0 < result.1 (.inl (L 0)) ∧
      ∀ i, result.1 (.inl i) / result.1 (.inl (L 0)) = expected i := by
  dsimp only
  let gs := f4RoundGroups L ks km
  let scale := Groups.runScale eps K gs c v
  have hp : 0 < p := lt_of_le_of_lt (Nat.zero_le (L 0).val) (L 0).isLt
  have hs : 0 < scale := Groups.runScale_pos eps K heps hK gs hc v
  have hout : (executeF4Round L ks km eps K past (c • pair v)).1 =
      scale • pair (Groups.run gs v) :=
    Groups.runStandard_pair hp eps K heps hK _ _ gs 0 hc v
  have hcount : (executeF4Round L ks km eps K past (c • pair v)).2.length = gs.length :=
    Groups.runStandard_cache_count eps K _ _ gs 0 _
  have hcarrier : Groups.run gs v (L 0) = 1 :=
    ((f4_round_spec L ks km v h0 hx hy).1 0 (by decide)).trans h0
  refine ⟨⟨scale, hs, hout⟩, hcount.trans (f4_round_group_count L ks km), ?_⟩
  rw [hout]
  constructor
  · simpa [Pi.smul_apply, smul_eq_mul, hcarrier] using hs
  · intro i
    simp [Pi.smul_apply, smul_eq_mul, hcarrier, ne_of_gt hs, gs]

end Coconut.F4SquareProductGates

namespace Coconut.F4SquareProductGates

def squarePrecision (u : ℕ) : ℕ := (u-1)/2
def productPrecision (u : ℕ) : ℕ := u/2

private theorem halfPow_le_iff (i j : ℕ) : (1/2 : ℝ)^i ≤ (1/2 : ℝ)^j ↔ j ≤ i := by
  constructor
  · intro h
    by_contra hn
    have hlt : i < j := by omega
    exact (not_lt_of_ge h) (pow_right_strictAnti₀
      (by norm_num : (0 : ℝ) < 1/2) (by norm_num : (1/2 : ℝ) < 1) hlt)
  · intro hj
    exact pow_right_anti₀ (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) ≤ 1) hj

private theorem squareError_halfPow (k : ℕ) : (1/4 : ℝ)^k / 4 = (1/2 : ℝ)^(2*k+2) := by
  rw [pow_add, pow_mul]
  norm_num
  ring

theorem square_precision_min (u k : ℕ) : (1/4 : ℝ)^k / 4 ≤ (1/2 : ℝ)^u ↔ squarePrecision u ≤ k := by
  rw [squareError_halfPow, halfPow_le_iff]
  unfold squarePrecision
  omega

theorem product_precision_min (u k : ℕ) :
    (1/4 : ℝ)^k / 4 ≤ (1/2 : ℝ)^u / 2 ↔ productPrecision u ≤ k := by
  rw [show (1/2 : ℝ)^u / 2 = (1/2 : ℝ)^(u+1) by rw [pow_succ]; ring,
    squareError_halfPow, halfPow_le_iff]
  unfold productPrecision
  omega

/-- The caller supplies u, which determines the two smallest host
refinement counts. The two output bounds use the same old x_d and y_d. -/
theorem f4_precision_spec {p : ℕ} (L : RoundLayout p) (u : ℕ) (v : Vec p)
    (hc : v (L 0) = 1) (hx : 0 ≤ v (L 3) ∧ v (L 3) ≤ 1) (hy : 0 ≤ v (L 4) ∧ v (L 4) ≤ 1) :
    let out := Groups.run (f4RoundGroups L (squarePrecision u) (productPrecision u)) v
    |out (L 5) - v (L 3)^2| ≤ (1/2 : ℝ)^u ∧
      |out (L 6) - v (L 4)*((1 + v (L 3))/2)| ≤ (1/2 : ℝ)^u / 2 := by
  dsimp only
  obtain ⟨_, _, _, _, _, _, _, hnonneg, hs, hm⟩ :=
    f4_round_spec L (squarePrecision u) (productPrecision u) v hc hx hy
  rw [abs_of_nonneg hnonneg]
  exact ⟨hs.trans ((square_precision_min u (squarePrecision u)).2 le_rfl),
    hm.trans ((product_precision_min u (productPrecision u)).2 le_rfl)⟩

end Coconut.F4SquareProductGates

namespace Coconut.F4SquareProductGates

private def squareSample (x : ℝ) : Vec 6 := ![1, x, 9, 4, 3, 2]

private theorem sampleSquare (x : ℝ) (k : ℕ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Groups.run (squareGroups (Function.Embedding.refl (Fin 6)) k) (squareSample x) 2 =
      (squareTrace x k).f :=
  (square_run_spec (Function.Embedding.refl (Fin 6)) k (squareSample x) rfl hx0 hx1).1

example :
    Groups.run (squareGroups (Function.Embedding.refl (Fin 6)) 0) (squareSample (3/8)) 2 = 3/8 := by
  rw [sampleSquare _ _ (by norm_num) (by norm_num)]
  rfl

example :
    Groups.run (squareGroups (Function.Embedding.refl (Fin 6)) 1) (squareSample 0) 2 = 0 ∧
    Groups.run (squareGroups (Function.Embedding.refl (Fin 6)) 1) (squareSample 1) 2 = 1 ∧
    Groups.run (squareGroups (Function.Embedding.refl (Fin 6)) 1) (squareSample (1/4)) 2 = 1/8 := by
  rw [sampleSquare 0 _ (by norm_num) (by norm_num),
    sampleSquare 1 _ (by norm_num) (by norm_num), sampleSquare (1/4) _ (by norm_num) (by norm_num)]
  norm_num [squareTrace, squareStep, squareInit, fold, relu, max_def]

private noncomputable def productSample : Vec 12 := ![1, -1, 1/2, 2, 3, 4, 5, 6, 7, 8, 9, 10]

example : Groups.run (mulGroups (Function.Embedding.refl (Fin 12)) 1) productSample 3 = -(1/2) := by
  have h := mul_twoSquares_spec (Function.Embedding.refl (Fin 12)) 1 productSample rfl
    (by change |(-1 : ℝ)| ≤ 1; norm_num)
    (by change |(1/2 : ℝ)| ≤ 1; rw [abs_of_nonneg (by norm_num)]; norm_num)
  have hz : Groups.run (mulGroups (Function.Embedding.refl (Fin 12)) 1) productSample 3 =
      (squareTrace (|(-1 : ℝ) + 1/2|/2) 1).f -
        (squareTrace (|(-1 : ℝ) - 1/2|/2) 1).f := h.2.1
  have hplus : |(-1 : ℝ) + 1/2| / 2 = 1/4 := by
    rw [abs_of_nonpos (by norm_num)]
    norm_num
  have hminus : |(-1 : ℝ) - 1/2| / 2 = 3/4 := by
    rw [abs_of_nonpos (by norm_num)]
    norm_num
  rw [hz, hplus, hminus]
  norm_num [squareTrace, squareStep, squareInit, fold, relu, max_def]

private noncomputable def roundSample : Vec 17 :=
  ![1, 3/8, 1/4, 1/2, 1/2, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9]

example :
    let out := Groups.run (f4RoundGroups (Function.Embedding.refl (Fin 17)) 1 1) roundSample
    out 0 = 1 ∧ out 1 = 3/8 ∧ out 2 = 1/4 ∧ out 3 = 1/2 ∧ out 4 = 1/2 ∧
      out 5 = 1/4 ∧ out 7 = out 6 ∧ (∀ j : Fin 17, 8 ≤ j.val → out j = 0) ∧
      |out 6 - 3/8| ≤ 1/16 := by
  dsimp only
  have hbox : 0 ≤ (1/2 : ℝ) ∧ (1/2 : ℝ) ≤ 1 := by norm_num
  obtain ⟨hkeep, hclear, hz, hx, _, _, _, _, _, hy⟩ :=
    f4_round_spec (Function.Embedding.refl (Fin 17)) 1 1 roundSample rfl hbox hbox
  refine ⟨hkeep 0 (by decide), hkeep 1 (by decide), hkeep 2 (by decide),
    hkeep 3 (by decide), hkeep 4 (by decide), hx.trans ?_, hz, hclear, ?_⟩
  · change (squareTrace (1/2) 1).f = _
    norm_num [squareTrace, squareStep, squareInit, fold, relu, max_def]
  · change |Groups.run (f4RoundGroups (Function.Embedding.refl (Fin 17)) 1 1)
      roundSample 6 - (1/2 : ℝ)*((1+1/2)/2)| ≤ (1/4 : ℝ)^1 / 4 at hy
    norm_num at hy ⊢
    exact hy

end Coconut.F4SquareProductGates
