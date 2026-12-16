import Coconut.PrepareFeedback
import Mathlib.Data.Nat.Log

/-! A legal unary digital stack controls a finite seed loop. The loop tests
its encoded stack, pops a symbol and halves a real register; the natural
indices are proof witnesses, never run-time control inputs. -/
namespace Coconut.SeedCounter

def word (n : ℕ) : List (Fin 4) := List.replicate n 0
def rational (n : ℕ) : ℚ := BootstrapConstant.encode (word n)
noncomputable def code (n : ℕ) : ℝ := Stack.encode (word n)
noncomputable def nonempty (x : ℝ) : ℝ := clip (18 * x - 4 / 5)
def rounds (p t : ℕ) := t + Nat.clog 2 p + 4

theorem rational_cast (n : ℕ) : (rational n : ℝ) = code n := BootstrapConstant.cast_encode _
theorem rational_bounds (n : ℕ) : 0 ≤ rational n ∧ rational n < 1 / 2 := BootstrapConstant.encode_interval _
theorem code_bounds (n : ℕ) : 0 ≤ code n ∧ code n < 1 / 2 :=
  ⟨(Stack.encode_bounds _).1, ((Stack.encode_bounds _).2).trans_lt (Stack.cap_lt_half 4)⟩
@[simp] theorem code_zero : code 0 = 0 := rfl

theorem nonempty_threshold (x : ℝ) : nonempty x = Stack.threshold 4 1 x := by
  unfold nonempty Stack.threshold Stack.cap Stack.base
  congr 1
  norm_num
  ring

theorem nonempty_zero : nonempty 0 = 0 := by norm_num [nonempty, clip, relu]
theorem nonempty_succ (n : ℕ) : nonempty (code (n + 1)) = 1 := by
  rw [nonempty_threshold]
  change Stack.threshold 4 1 (Stack.encode (List.replicate (n + 1) (0 : Fin 4))) = 1
  rw [List.replicate_succ, Stack.threshold_encode (le_refl 1)]
  norm_num [Stack.top]

theorem pop (n : ℕ) : 10 * code (n + 1) - 1 = code n := by
  have h := Stack.pop_cons (0 : Fin 4) (word n)
  norm_num [code, word, List.replicate_succ, Stack.base, Stack.digit] at h ⊢
  exact h

theorem ceil_log_spec (p : ℕ) : p ≤ 2 ^ Nat.clog 2 p := Nat.le_pow_clog (by decide) p

theorem example_rounds : rounds 289 0 = 13 := by
  have hu : Nat.clog 2 289 ≤ 9 := (Nat.clog_le_iff_le_pow (by decide)).mpr (by norm_num)
  have hl : 8 < Nat.clog 2 289 := (Nat.lt_clog_iff_pow_lt (by decide)).mpr (by norm_num)
  unfold rounds
  omega

theorem final_seed (p t : ℕ) : WaitClock.seed (rounds p t) = (1 / 2 : ℝ) ^ (t + Nat.clog 2 p + 6) := by
  unfold WaitClock.seed rounds
  congr 1

theorem example_seed : WaitClock.seed (rounds 289 0) = 1 / 32768 := by
  rw [example_rounds]
  norm_num [WaitClock.seed]

end Coconut.SeedCounter
