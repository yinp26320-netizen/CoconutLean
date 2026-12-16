import Coconut.Basic

/-! Section 3.1, PDF page 11 of the 88-page 2026-10-21 manuscript.
The symbol `Fin m` is stored using digit `val + 1`; zero denotes only the empty stack.
All theorems concern exact real execution. -/
namespace Coconut.Stack

def base (m : ℕ) : ℝ := 2 * (m : ℝ) + 2
noncomputable def cap (m : ℕ) : ℝ := (m : ℝ) / (base m - 1)
def digit {m : ℕ} (d : Fin m) : ℝ := (d.val : ℝ) + 1

noncomputable def encode {m : ℕ} : List (Fin m) → ℝ
  | [] => 0
  | d :: ds => (digit d + encode ds) / base m

def top {m : ℕ} : List (Fin m) → ℕ
  | [] => 0
  | d :: _ => d.val + 1

theorem base_pos (m : ℕ) : 0 < base m := by unfold base; positivity
theorem base_gt_one (m : ℕ) : 1 < base m := by
  unfold base
  have := Nat.cast_nonneg (α := ℝ) m
  linarith

theorem cap_nonneg (m : ℕ) : 0 ≤ cap m :=
  div_nonneg (Nat.cast_nonneg m) (le_of_lt (sub_pos.mpr (base_gt_one m)))

theorem cap_lt_half (m : ℕ) : cap m < 1 / 2 := by
  rw [cap, div_lt_iff₀ (sub_pos.mpr (base_gt_one m))]
  unfold base
  linarith

theorem cap_relation (m : ℕ) : base m * cap m = (m : ℝ) + cap m := by
  have hb : base m - 1 ≠ 0 := ne_of_gt (sub_pos.mpr (base_gt_one m))
  unfold cap
  field_simp
  ring

theorem digit_pos {m : ℕ} (d : Fin m) : 0 < digit d := by unfold digit; positivity

theorem digit_le {m : ℕ} (d : Fin m) : digit d ≤ (m : ℝ) := by
  have h : d.val + 1 ≤ m := d.isLt
  unfold digit
  exact_mod_cast h

theorem encode_bounds {m : ℕ} (ds : List (Fin m)) :
    0 ≤ encode ds ∧ encode ds ≤ cap m := by
  induction ds with
  | nil => exact ⟨le_rfl, cap_nonneg m⟩
  | cons d ds ih =>
    constructor
    · exact div_nonneg (add_nonneg (le_of_lt (digit_pos d)) ih.1) (le_of_lt (base_pos m))
    · rw [encode, div_le_iff₀ (base_pos m)]
      have hd := digit_le d
      have hc := cap_relation m
      nlinarith [ih.2]

theorem encode_cons {m : ℕ} (d : Fin m) (ds : List (Fin m)) :
    base m * encode (d :: ds) = digit d + encode ds := by
  change base m * ((digit d + encode ds) / base m) = digit d + encode ds
  field_simp [ne_of_gt (base_pos m)]

theorem pop_cons {m : ℕ} (d : Fin m) (ds : List (Fin m)) :
    base m * encode (d :: ds) - digit d = encode ds := by
  rw [encode_cons]
  ring

theorem nonempty_not_empty {m : ℕ} (d : Fin m) (ds : List (Fin m)) :
    0 < encode (d :: ds) :=
  div_pos (add_pos_of_pos_of_nonneg (digit_pos d) (encode_bounds ds).1) (base_pos m)

noncomputable def threshold (m k : ℕ) (s : ℝ) : ℝ :=
  clip ((base m * s - ((k : ℝ) - 1 + cap m)) / (1 - cap m))

noncomputable def detector (m k : ℕ) (s : ℝ) : ℝ :=
  if k = 0 then 1 - threshold m 1 s else threshold m k s - threshold m (k + 1) s

theorem threshold_encode {m k : ℕ} (hk : 1 ≤ k) (ds : List (Fin m)) :
    threshold m k (encode ds) = if k ≤ top ds then 1 else 0 := by
  have hden : 0 < 1 - cap m := by linarith [cap_lt_half m]
  cases ds with
  | nil =>
    have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hn : (k : ℝ) - 1 + cap m ≥ 0 := by linarith [cap_nonneg m]
    simp only [top, encode, threshold, mul_zero, zero_sub]
    rw [clip_of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn) (le_of_lt hden))]
    simp [show ¬ k ≤ 0 by omega]
  | cons d ds =>
    simp only [threshold, encode_cons]
    by_cases hkd : k ≤ d.val + 1
    · rw [if_pos (show k ≤ top (d :: ds) from hkd)]
      apply clip_of_one_le
      rw [le_div_iff₀ hden]
      have hkr : (k : ℝ) ≤ digit d := by
        unfold digit
        exact_mod_cast hkd
      linarith [(encode_bounds ds).1]
    · rw [if_neg (show ¬ k ≤ top (d :: ds) from hkd)]
      apply clip_of_nonpos
      apply div_nonpos_of_nonpos_of_nonneg _ (le_of_lt hden)
      have hnat : d.val + 2 ≤ k := by omega
      have hcast : (d.val : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hnat
      have hkr : digit d + 1 ≤ (k : ℝ) := by unfold digit; linarith
      linarith [(encode_bounds ds).2]

theorem detector_encode {m : ℕ} (k : ℕ) (ds : List (Fin m)) :
    detector m k (encode ds) = if k = top ds then 1 else 0 := by
  cases k with
  | zero =>
    simp only [detector, threshold_encode (by omega : 1 ≤ 1)]
    split_ifs <;> norm_num <;> omega
  | succ k =>
    simp only [detector, Nat.succ_ne_zero, if_false]
    rw [threshold_encode (by omega), threshold_encode (by omega)]
    split_ifs <;> norm_num <;> omega

theorem top_le {m : ℕ} (ds : List (Fin m)) : top ds ≤ m := by
  cases ds with
  | nil => simp [top]
  | cons d ds => exact d.isLt

theorem detector_one_hot {m : ℕ} (ds : List (Fin m)) :
    ∃! k : Fin (m + 1), detector m k.val (encode ds) = 1 := by
  refine ⟨⟨top ds, Nat.lt_succ_of_le (top_le ds)⟩, ?_, ?_⟩
  · simp [detector_encode]
  · intro k hk
    apply Fin.ext
    by_contra h
    simp [detector_encode, h] at hk

theorem top_eq_of_encode_eq {m : ℕ} {xs ys : List (Fin m)} (h : encode xs = encode ys) :
    top xs = top ys := by
  have hd : detector m (top xs) (encode ys) = 1 := by
    rw [← h, detector_encode, if_pos rfl]
  rw [detector_encode] at hd
  split_ifs at hd with ht
  · exact ht
  · norm_num at hd

theorem encode_injective {m : ℕ} : Function.Injective (@encode m) := by
  intro xs ys
  induction xs generalizing ys with
  | nil =>
    intro h
    cases ys with
    | nil => rfl
    | cons b ys =>
      change 0 = encode (b :: ys) at h
      linarith [nonempty_not_empty b ys]
  | cons a xs ih =>
    intro h
    cases ys with
    | nil =>
      change encode (a :: xs) = 0 at h
      linarith [nonempty_not_empty a xs]
    | cons b ys =>
      have ht := top_eq_of_encode_eq h
      have hab : a = b := by
        apply Fin.ext
        simp only [top] at ht
        omega
      subst b
      have htail := congrArg (fun s => base m * s - digit a) h
      simp only [pop_cons] at htail
      exact congrArg (List.cons a) (ih htail)

theorem example_110 :
    encode ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] : List (Fin 3)) = 145 / 512 := by
  norm_num [encode, digit, base]

end Coconut.Stack
