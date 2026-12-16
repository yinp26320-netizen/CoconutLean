import PEJ3BinaryWidths
import Mathlib.Data.Nat.BinaryRec

/-! Emit a canonical little-endian Boolean word from a natural magnitude.
The scan count charges one emitted word cell in each nonzero binary recursion
step. The source of the magnitude, the representation of the host `Nat`, and
the costs of its parity and right shift are outside this cell count. -/

namespace CoconutDecember.PEJ3WeightEncode

open PEJ3BitSubtract PEJ3BinaryWidths

/-- Emit the low bit, then reuse the encoding of the remaining bits. -/
def encode (n : ℕ) : List Bool :=
  Nat.binaryRec [] (fun b _ bits => b :: bits) n

/-- Charge one emitted cell, independently of the implementation of the host
natural-number operations used to obtain the low bit and its remaining word. -/
def encodeScans (n : ℕ) : ℕ :=
  Nat.binaryRec 0 (fun _ _ scans => scans + 1) n

@[simp] theorem encode_zero : encode 0 = [] := rfl

private theorem encode_bit (b : Bool) (n : ℕ) (h : n = 0 → b = true) :
    encode (Nat.bit b n) = b :: encode n :=
  Nat.binaryRec_eq b n (Or.inr h)

theorem encode_value (n : ℕ) : value (encode n) = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n h ih =>
    rw [encode_bit b n h, value, ih]
    cases b <;> simp [digit, Nat.add_comm]

theorem encode_canonical (n : ℕ) : Canonical (encode n) := by
  induction n using Nat.binaryRec' with
  | zero => exact Or.inl rfl
  | bit b n h ih =>
    rw [encode_bit b n h]
    rcases ih with hn | ⟨low, hl⟩
    · have hzero : n = 0 := by rw [← encode_value n, hn, value]
      exact Or.inr ⟨[], by rw [h hzero, hn]; rfl⟩
    · exact Or.inr ⟨b :: low, by rw [hl]; rfl⟩

theorem encode_scans (n : ℕ) : encodeScans n = (encode n).length := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n h ih =>
    rw [encode_bit b n h]
    have hstep : encodeScans (Nat.bit b n) = encodeScans n + 1 :=
      Nat.binaryRec_eq b n (Or.inr h)
    rw [hstep, ih, List.length_cons]

/-- Binary magnitudes within an inclusive power-of-two bound emit at most
one cell beyond its exponent, allowing the endpoint itself. -/
theorem encode_scans_le {n b : ℕ} (h : n ≤ 2^b) : encodeScans n ≤ b+1 := by
  rw [encode_scans]
  exact length_le_of_value_le_pow (encode_canonical n) (by rwa [encode_value])

/-- For a nonzero input the count is exactly its binary word length. -/
theorem encode_scans_eq_log2 {n : ℕ} (hn : n ≠ 0) : encodeScans n = n.log2 + 1 := by
  obtain hnil | ⟨low, hlow⟩ := encode_canonical n
  · exact (hn (by rw [← encode_value n, hnil, value])).elim
  · have hlowBound : 2^low.length ≤ n := by
      rw [← encode_value n, hlow, value_append]
      simp only [value, digit, Nat.mul_zero, Nat.add_zero, Nat.mul_one]
      omega
    have hhighBound : n < 2^(low.length+1) := by
      have hb := value_lt_pow (encode n)
      rw [encode_value n, hlow] at hb
      simpa using hb
    have hlog := (Nat.log2_eq_iff hn).2 ⟨hlowBound, hhighBound⟩
    rw [encode_scans, hlow, hlog]
    simp

#print axioms encode_value
#print axioms encode_canonical
#print axioms encode_scans
#print axioms encode_scans_le
#print axioms encode_scans_eq_log2

end CoconutDecember.PEJ3WeightEncode
