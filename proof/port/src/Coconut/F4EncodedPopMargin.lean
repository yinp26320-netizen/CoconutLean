import Coconut.F4EncodedPopGate

/-! Positive decision margin for the logical base-10 stack. The error model
is additive disturbance in the logical stack coordinate only. It does not
claim that a rounded, normalized decoder supplies these disturbances. -/
namespace Coconut.F4EncodedPopMargin
open Coconut
open Coconut.F4EncodedPopGate (Output encode glyph)

noncomputable def threshold (k : ℕ) (s : ℝ) : ℝ :=
  clip (4*(10*s-(k:ℝ)+1/2))

theorem encoded_interval (ds : List (Fin 4)) :
    (Stack.top ds : ℝ) ≤ 10 * Stack.encode ds ∧
    10 * Stack.encode ds ≤ (Stack.top ds : ℝ) + 4/9 := by
  cases ds with
  | nil => norm_num [Stack.encode, Stack.top]
  | cons d ds =>
    have h := Stack.encode_cons d ds
    have hh := Stack.encode_bounds ds
    norm_num [Stack.base, Stack.digit] at h
    norm_num [Stack.cap, Stack.base] at hh
    simp only [Stack.top, Nat.cast_add, Nat.cast_one]
    constructor <;> linarith [hh.1, hh.2]

theorem threshold_error (k : ℕ) (ds : List (Fin 4)) {e : ℝ}
    (he : |e| ≤ 1/180) :
    threshold k (Stack.encode ds+e) = if k ≤ Stack.top ds then 1 else 0 := by
  have hi := encoded_interval ds
  have ee := abs_le.mp he
  unfold threshold
  split_ifs with hk
  · have hc : (k : ℝ) ≤ (Stack.top ds : ℝ) := by exact_mod_cast hk
    apply clip_of_one_le
    linarith [hi.1, ee.1]
  · have h : Stack.top ds + 1 ≤ k := by omega
    have hc : (Stack.top ds : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h
    apply clip_of_nonpos
    linarith [hi.2, ee.2]

noncomputable def run (s A y : ℝ) : Output :=
  let z := threshold 1 s - threshold 2 s
  let o := threshold 2 s - threshold 3 s
  let active := z+o
  ⟨10*s-z-2*o, o, active, y + (relu (A+o-1) - relu (y+active-1))/2⟩

theorem run_shift (bits : List Bool) (A y : ℝ) {e : ℝ} (he : |e| ≤ 1/180) :
    run (encode bits+e) A y =
      let ideal := F4EncodedPopGate.run (encode bits) A y
      {ideal with stack := ideal.stack + 10*e} := by
  have h (k : ℕ) := threshold_error k (bits.map glyph) he
  have hn (k : ℕ) (hk : 1 ≤ k) := Stack.threshold_encode hk (bits.map glyph)
  unfold run F4EncodedPopGate.run F4EncodedPopGate.zeroTag F4EncodedPopGate.oneTag
  simp only [encode]
  rw [h 1, h 2, h 3]
  simp only [Stack.detector, show (1:ℕ) ≠ 0 by decide, show (2:ℕ) ≠ 0 by decide, if_false]
  rw [hn 1 (by decide), hn 2 (by decide), hn 3 (by decide)]
  congr 1
  ring

theorem run_cons (b : Bool) (bits : List Bool) {A y e : ℝ}
    (hA : 0 ≤ A ∧ A ≤ 1) (hy : 0 ≤ y) (he : |e| ≤ 1/180) :
    run (encode (b::bits)+e) A y =
      ⟨encode bits+10*e, (if b then 1 else 0), 1, (y+(if b then A else 0))/2⟩ := by
  rw [run_shift _ _ _ he, F4EncodedPopGate.run_cons b bits hA hy]

theorem run_empty {A y e : ℝ} (hA : A ≤ 1) (hy : y ≤ 1) (he : |e| ≤ 1/180) :
    run (encode []+e) A y = ⟨10*e,0,0,y⟩ := by
  rw [run_shift _ _ _ he, F4EncodedPopGate.run_empty hA hy]
  simp

def budget (k : ℕ) (η e : ℝ) : Prop :=
  (|e| + η/9)*10^k ≤ 1/180

theorem budget_margin {k : ℕ} {η e : ℝ} (hη : 0 ≤ η) (h : budget k η e) :
    |e| ≤ 1/180 := by
  unfold budget at h
  have hp : (1:ℝ) ≤ 10^k := one_le_pow₀ (by norm_num)
  have hne : 0 ≤ |e| + η/9 := by linarith [abs_nonneg e]
  nlinarith [mul_nonneg hne (sub_nonneg.mpr hp)]

theorem budget_step {k : ℕ} {η e noise : ℝ} (hn : |noise| ≤ η)
    (h : budget (k+1) η e) : budget k η (10*e+noise) := by
  unfold budget at *
  have ht := abs_add_le (10*e) noise
  rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 10)] at ht
  have hh : |10*e+noise| + η/9 ≤ 10*(|e|+η/9) := by linarith
  calc
    _ ≤ (10*(|e|+η/9))*10^k := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = (|e|+η/9)*10^(k+1) := by rw [pow_succ]; ring
    _ ≤ _ := h

theorem budget_uniform {k : ℕ} {η e : ℝ} (he : |e| ≤ η)
    (hη : η * 10^k ≤ 1/360) : budget k η e := by
  unfold budget
  have hn : 0 ≤ η := le_trans (abs_nonneg _) he
  have hh : |e|+η/9 ≤ 2*η := by linarith
  calc
    _ ≤ (2*η)*10^k := mul_le_mul_of_nonneg_right hh (by positivity)
    _ ≤ _ := by linarith only [hη, show (2*η)*10^k=2*(η*10^k) by ring]

noncomputable def drive (A : ℝ) (noise : ℕ → ℝ) :
    ℕ → ℕ → ℝ → ℝ → ℝ × ℝ
  | 0, _, s, y => (s,y)
  | k+1, j, s, y =>
    let out := run s A y
    drive A noise k (j+1) (out.stack+noise j) out.accum

/-- After exactly the number of encoded bits, the stack's residual is
inside the empty decision margin and y is the undisturbed Horner result.
The noise applies only to the stack coordinate after each step. -/
theorem drive_to_exit (bits : List Bool) (noise : ℕ → ℝ) (j : ℕ)
    {A y e η : ℝ} (hA : 0 ≤ A ∧ A ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) (hη : 0 ≤ η)
    (hn : ∀ i, |noise i| ≤ η) (h : budget bits.length η e) :
    ∃ residual, |residual| ≤ 1/180 ∧
      drive A noise bits.length j (encode bits+e) y =
        (encode []+residual, F4EncodedPopGate.reference A bits y) ∧
      0 ≤ F4EncodedPopGate.reference A bits y ∧ F4EncodedPopGate.reference A bits y ≤ 1 := by
  induction bits generalizing e y j with
  | nil =>
    refine ⟨e, budget_margin hη h, ?_, ?_⟩
    · rfl
    · exact hy
  | cons b bs ih =>
    have hbit : 0 ≤ (if b then A else 0) ∧ (if b then A else 0) ≤ 1 := by
      cases b <;> simp [hA.1,hA.2]
    have hy' : 0 ≤ (y+(if b then A else 0))/2 ∧ (y+(if b then A else 0))/2 ≤ 1 :=
      ⟨by linarith [hy.1,hbit.1], by linarith [hy.2,hbit.2]⟩
    have h' : budget bs.length η (10*e+noise j) := budget_step (hn j) h
    obtain ⟨res, hm, hd, hb⟩ := ih (j+1) hy' h'
    refine ⟨res, hm, ?_, hb⟩
    simpa [drive, run_cons b bs hA hy.1 (budget_margin hη h),
      F4EncodedPopGate.reference, F4EncodedPopGate.bitValue, add_assoc] using hd

example : run (encode [true] - 1/1280) 1 0 =
    ⟨encode [] - 1/128, 1, 1, 1/2⟩ := by
  have he : |(-(1/1280):ℝ)| ≤ 1/180 := by
    rw [abs_neg, abs_of_nonneg (by positivity)]
    norm_num
  have hc : (10:ℝ)*-(1/1280) = -(1/128) := by norm_num
  rw [sub_eq_add_neg, run_cons true [] (A := 1) (y := 0) (e := -(1/1280)) (by norm_num) (by norm_num) he, hc]
  norm_num [sub_eq_add_neg]

example : run (encode []+1/180) 1 (1/2) = ⟨1/18, 0, 0, 1/2⟩ := by
  have he : |(1/180:ℝ)| ≤ 1/180 := by
    rw [abs_of_nonneg (by positivity)]
  have hc : (10:ℝ)*(1/180) = 1/18 := by norm_num
  rw [run_empty (A := 1) (y := 1/2) (e := 1/180) (by norm_num) (by norm_num) he, hc]

end Coconut.F4EncodedPopMargin
