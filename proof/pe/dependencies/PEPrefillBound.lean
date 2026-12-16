import RowBudget
import Mathlib.Tactic.Ring

/-! Finite PE prefill amplification (H.4, J.6) and fixed quadratic
precision through the EOS handoff (B.4, K). The numerical step supplies
its local error certificate and a uniform amplification envelope. -/

namespace CoconutDecember.PEPrefillBound
open J5

private theorem nat_le_binary (k : ℕ) : (k : ℝ) ≤ (2 : ℝ)^k := by
  exact_mod_cast k.lt_two_pow_self.le

/-- The zero-based prefill update number i runs at paper row i+1. -/
theorem row_error_unit_le (a n i : ℕ) :
    (rowUnit (rowPrecision a 2 n (i+1)) : ℝ) ≤ 1 / (2 : ℝ)^(a*(n+2)^2) := by
  have hm : a*(n+2)^2 ≤ rowPrecision a 2 n (i+1) := by
    unfold rowPrecision
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    omega
  have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hm
  simp only [rowUnit, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat]
  exact one_div_le_one_div_of_le (by positivity) hp

/-- Iterate a full-record Lipschitz estimate under a uniform local tolerance.
The bound is valid at the empty prefix, independently of any handoff invariant. -/
theorem prefix_amplification (E : ℕ → ℝ) (N : ℕ) (K δ : ℝ)
    (hK : 1 ≤ K) (hδ : 0 ≤ δ) (h0 : E 0 = 0)
    (hstep : ∀ i < N, E (i+1) ≤ K * E i + δ) :
    ∀ i ≤ N, E i ≤ (i : ℝ) * K^i * δ := by
  have hK0 := zero_le_one.trans hK
  intro i
  induction i with
  | zero => intro _; simp [h0]
  | succ i ih =>
      intro hi
      have hpow : 1 ≤ K^(i+1) := one_le_pow₀ hK
      calc
        E (i+1) ≤ K * E i + δ := hstep i (by omega)
        _ ≤ K * ((i : ℝ) * K^i * δ) + δ :=
          add_le_add_left (mul_le_mul_of_nonneg_left (ih (by omega)) hK0) _
        _ ≤ K * ((i : ℝ) * K^i * δ) + K^(i+1) * δ := by
          apply add_le_add_right
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hpow hδ
        _ = ((i+1 : ℕ) : ℝ) * K^(i+1) * δ := by
          rw [Nat.cast_add, Nat.cast_one, pow_succ]
          ring

/-- Appendix J.10's amplification polynomial, using an integer majorant
of the model-dependent quadratic factor. -/
def amplifier (C N : ℕ) : ℕ := C * (N+1)^2

/-- Taking a single integer majorant of the coefficient also accounts for
the ceiling and the lower bound of two in (J.10). -/
theorem amplifier_bounds_J10 (C₀ : ℝ) (N : ℕ) :
    max 2 ⌈C₀ * ((N+1 : ℕ) : ℝ)^2⌉₊ ≤ amplifier (max 2 ⌈C₀⌉₊) N := by
  have hN : 1 ≤ (N+1)^2 := Nat.pow_pos (by omega)
  apply max_le
  · simpa only [amplifier, mul_one] using
      Nat.mul_le_mul (le_max_left 2 ⌈C₀⌉₊) hN
  · apply Nat.ceil_le.2
    simp only [amplifier, Nat.cast_mul, Nat.cast_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact (Nat.le_ceil C₀).trans (by exact_mod_cast le_max_right 2 ⌈C₀⌉₊)

/-- Full-record finite prefix bound on the actual online base schedule. -/
theorem prefill_record_bound (E : ℕ → ℝ) (a n C : ℕ) (hC : 1 ≤ C)
    (h0 : E 0 = 0)
    (hstep : ∀ i < n+2, E (i+1) ≤ (amplifier C (n+2) : ℝ) * E i +
      (rowUnit (rowPrecision a 2 n (i+1)) : ℝ)) :
    ∀ i ≤ n+2,
      E i ≤ (i : ℝ) * (amplifier C (n+2) : ℝ)^i * (1 / (2 : ℝ)^(a*(n+2)^2)) := by
  have hb : 1 ≤ amplifier C (n+2) := by
    have h : 1 ≤ (n+2+1)^2 := Nat.pow_pos (by omega)
    simpa only [amplifier, one_mul] using Nat.mul_le_mul hC h
  apply prefix_amplification E (n+2) _ _ (by exact_mod_cast hb) (by positivity) h0
  intro i hi
  exact (hstep i hi).trans (add_le_add_right (row_error_unit_le a n i) _)

/-- Coarse but effective quadratic majorant. Here b is an integer exponent
with B ≤ 2^b, D bounds the coefficient of a final observation or partial
block comparison, and d bounds its degree in the horizon. -/
def majorantExponent (C D d b : ℕ) : ℕ := D + 2*(d+1) + C + 4 + 2*b

private theorem quadratic_envelope (C D d b n : ℕ) (B : ℝ)
    (hB0 : 0 ≤ B) (hB : B ≤ (2:ℝ)^b) :
    (D : ℝ) * ((n+2+1 : ℕ) : ℝ)^(d+1) * (amplifier C (n+2) : ℝ)^(n+2) * B^(n+4) ≤
      (2:ℝ)^(majorantExponent C D d b * (n+2)^2) := by
  let N := n+2
  let M := N+1
  have hK : (amplifier C N : ℝ) ≤ (2:ℝ)^(C+2*M) := by
    unfold amplifier
    change ((C * M^2 : ℕ) : ℝ) ≤ _
    push_cast
    rw [pow_add, Nat.mul_comm 2 M, pow_mul]
    exact mul_le_mul (nat_le_binary C)
      (pow_le_pow_left₀ (Nat.cast_nonneg M) (nat_le_binary M) 2)
      (by positivity) (by positivity)
  have hN : N ≤ N^2 := by dsimp [N]; nlinarith
  have h1 : 1 ≤ N^2 := by omega
  have hM : M ≤ 2*N := by dsimp [M, N]; omega
  have hM' : M ≤ 2*N^2 := hM.trans (Nat.mul_le_mul_left 2 hN)
  have hL : n+4 ≤ 2*N^2 := (show n+4 ≤ 2*N by dsimp [N]; omega).trans
    (Nat.mul_le_mul_left 2 hN)
  have hD : D ≤ D*N^2 := by simpa only [mul_one] using Nat.mul_le_mul_left D h1
  have hMN : M*(d+1) ≤ (2*(d+1))*N^2 := by
    calc
      _ ≤ (2*N^2)*(d+1) := Nat.mul_le_mul_right _ hM'
      _ = _ := by ring
  have hKN : (C+2*M)*N ≤ (C+4)*N^2 := by
    calc
      _ = C*N + 2*(M*N) := by ring
      _ ≤ C*N^2 + 2*((2*N)*N) :=
        Nat.add_le_add (Nat.mul_le_mul_left C hN)
          (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right N hM))
      _ = _ := by ring
  have hBN : b*(n+4) ≤ (2*b)*N^2 := by
    calc
      _ ≤ b*(2*N^2) := Nat.mul_le_mul_left b hL
      _ = _ := by ring
  have hexp : D + M*(d+1) + (C+2*M)*N + b*(n+4) ≤
      majorantExponent C D d b * N^2 := by
    unfold majorantExponent
    calc
      _ ≤ D*N^2 + (2*(d+1))*N^2 + (C+4)*N^2 + (2*b)*N^2 :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hD hMN) hKN) hBN
      _ = _ := by ring
  change (D : ℝ) * (M : ℝ)^(d+1) * (amplifier C N : ℝ)^N * B^(n+4) ≤ _
  calc
    _ ≤ (2:ℝ)^D * ((2:ℝ)^M)^(d+1) * ((2:ℝ)^(C+2*M))^N * ((2:ℝ)^b)^(n+4) := by
      exact mul_le_mul
        (mul_le_mul
          (mul_le_mul (nat_le_binary D)
            (pow_le_pow_left₀ (Nat.cast_nonneg M) (nat_le_binary M) _) (by positivity)
            (by positivity))
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hK _) (by positivity) (by positivity))
        (pow_le_pow_left₀ hB0 hB _) (by positivity) (by positivity)
    _ = (2:ℝ)^(D + M*(d+1) + (C+2*M)*N + b*(n+4)) := by
      simp only [pow_add, pow_mul, mul_assoc]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hexp

/-- One fixed integer chosen from model coefficients and the rational
handoff target. It is independent of the prompt and all row numbers. -/
def handoffCoefficient (C D d : ℕ) (B target : ℚ) : ℕ :=
  majorantExponent C D d (guardBits B) + dyadicBits target

theorem handoffCoefficient_pos (C D d : ℕ) (B target : ℚ) :
    0 < handoffCoefficient C D d B target := by
  unfold handoffCoefficient majorantExponent
  omega

/-- The EOS output or the entrance of its last FFN may use a different
polynomial amplification from the full record. The terminal comparison
bounds it by the error of a previous prefix and a current row error.
The same coefficient works at every n, including the empty prompt. -/
theorem handoff_error (E : ℕ → ℝ) (err : ℝ) (n C D d e j : ℕ)
    (B target : ℚ) (hB : 0 < B) (htarget : 0 < target)
    (hC : 1 ≤ C) (he : e ≤ n+2) (h0 : E 0 = 0)
    (hstep : ∀ i < n+2, E (i+1) ≤ (amplifier C (n+2) : ℝ) * E i +
      (rowUnit (rowPrecision (handoffCoefficient C D d B target) 2 n (i+1)) : ℝ))
    (hterminal : err ≤ (D : ℝ) * ((n+2+1 : ℕ) : ℝ)^d *
      (E e + (rowUnit (rowPrecision (handoffCoefficient C D d B target) 2 n (j+1)) : ℝ))) :
    err ≤ (target : ℝ) / (B : ℝ)^(n+4) := by
  let a := handoffCoefficient C D d B target
  let A := majorantExponent C D d (guardBits B)
  let c := dyadicBits target
  let N := n+2
  let K : ℝ := (amplifier C N : ℝ)
  let δ := 1 / (2 : ℝ)^(a*N^2)
  have hb : 1 ≤ amplifier C N := by
    have hp : 1 ≤ (N+1)^2 := Nat.pow_pos (by omega)
    simpa only [amplifier, one_mul] using Nat.mul_le_mul hC hp
  have hK : 1 ≤ K := by
    change (1:ℝ) ≤ (amplifier C N : ℝ)
    exact_mod_cast hb
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hpK : K^e ≤ K^N := pow_le_pow_right₀ hK he
  have hpK₁ : 1 ≤ K^N := one_le_pow₀ hK
  have hE := prefill_record_bound E a n C hC h0 hstep e he
  change E e ≤ (e : ℝ)*K^e*δ at hE
  have hE' : E e ≤ (N : ℝ)*K^N*δ :=
    hE.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (by exact_mod_cast he) hpK (le_trans zero_le_one (one_le_pow₀ hK))
        (Nat.cast_nonneg _)) hδ)
  have hterm : err ≤ (D : ℝ) * ((N+1 : ℕ) : ℝ)^(d+1) * K^N * δ := by
    calc
      _ ≤ (D : ℝ) * ((N+1 : ℕ) : ℝ)^d * ((N : ℝ)*K^N*δ + δ) :=
        hterminal.trans (mul_le_mul_of_nonneg_left
          (add_le_add hE' (row_error_unit_le a n j)) (by positivity))
      _ ≤ (D : ℝ) * ((N+1 : ℕ) : ℝ)^d * ((N : ℝ)*K^N*δ + K^N*δ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact add_le_add_right (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hpK₁ hδ) _
      _ = _ := by rw [pow_succ, Nat.cast_add, Nat.cast_one]; ring
  have hB0 : 0 < (B : ℝ) := by exact_mod_cast hB
  have hB' : (B : ℝ) ≤ (2:ℝ)^(guardBits B) := by exact_mod_cast guardBits_spec B
  have hcap := quadratic_envelope C D d (guardBits B) n (B : ℝ) hB0.le hB'
  change (D : ℝ) * ((N+1 : ℕ) : ℝ)^(d+1) * K^N * (B : ℝ)^(n+4) ≤
    (2:ℝ)^(A*N^2) at hcap
  have hbudget : (1 : ℝ) / (2 : ℝ)^c ≤ (target : ℝ) := by
    have hc : ((1 / (2 : ℚ)^c : ℚ) : ℝ) ≤ (target : ℝ) :=
      Rat.cast_le.2 (dyadicBits_spec target htarget)
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] using hc
  have hs : A*N^2 + c ≤ a*N^2 := by
    change A*N^2 + c ≤ (A+c)*N^2
    rw [Nat.add_mul]
    apply Nat.add_le_add_left
    have h1 : 1 ≤ N^2 := Nat.pow_pos (by dsimp [N]; omega)
    simpa only [mul_one] using Nat.mul_le_mul_left c h1
  have hratio : (2:ℝ)^(A*N^2) * δ ≤ 1 / (2:ℝ)^c := by
    have hpow := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hs
    dsimp only [δ]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
    exact hpow
  apply (le_div_iff₀ (pow_pos hB0 _)).2
  calc
    _ ≤ ((D : ℝ) * ((N+1 : ℕ) : ℝ)^(d+1) * K^N * δ) * (B : ℝ)^(n+4) :=
      mul_le_mul_of_nonneg_right hterm (by positivity)
    _ = ((D : ℝ) * ((N+1 : ℕ) : ℝ)^(d+1) * K^N * (B : ℝ)^(n+4)) * δ := by ring
    _ ≤ (2:ℝ)^(A*N^2)*δ := mul_le_mul_of_nonneg_right hcap hδ
    _ ≤ _ := hratio.trans hbudget

#print axioms row_error_unit_le
#print axioms prefix_amplification
#print axioms amplifier_bounds_J10
#print axioms prefill_record_bound
#print axioms handoffCoefficient_pos
#print axioms handoff_error

end CoconutDecember.PEPrefillBound
