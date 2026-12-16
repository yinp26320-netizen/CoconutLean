import Coconut.Initialization
import Coconut.Stack

/-! A fixed finite digital word yields an actual rational initialization entry.
The word may carry the serialized loader and parameters; neither a parser nor
correctness of a loader program is supplied by this encoding result. -/
namespace Coconut.BootstrapConstant

def encode {m : ℕ} : List (Fin m) → ℚ
  | [] => 0
  | d :: ds => ((d.val : ℚ) + 1 + encode ds) / (2 * (m : ℚ) + 2)

theorem cast_encode {m : ℕ} (word : List (Fin m)) : (encode word : ℝ) = Stack.encode word := by
  induction word with
  | nil => simp [encode, Stack.encode]
  | cons d ds ih => simp [encode, Stack.encode, Stack.digit, Stack.base, ih]

theorem encode_interval {m : ℕ} (word : List (Fin m)) : 0 ≤ encode word ∧ encode word < 1 / 2 := by
  have hl := (Stack.encode_bounds word).1
  have hu := lt_of_le_of_lt (Stack.encode_bounds word).2 (Stack.cap_lt_half m)
  rw [← cast_encode] at hl hu
  have hh : ((1 / 2 : ℚ) : ℝ) = 1 / 2 := by norm_num
  rw [← hh] at hu
  constructor
  · exact_mod_cast hl
  · exact_mod_cast hu

theorem encode_positive {m : ℕ} (d : Fin m) (word : List (Fin m)) : 0 < encode (d :: word) := by
  have h := Stack.nonempty_not_empty d word
  rw [← cast_encode] at h
  exact_mod_cast h

def parameters {p m : ℕ} (L : Initialization.Layout p) (eps K : ℚ) (heps : 0 < eps)
    (word : List (Fin m)) : AttentionBlock.Parameters p 2 p 0 :=
  Initialization.parameters L eps K (encode word) heps

end Coconut.BootstrapConstant
