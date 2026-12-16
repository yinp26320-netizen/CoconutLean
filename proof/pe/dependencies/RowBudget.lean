import DyadicGuard

/-! §§J.5–J.6, pp. 130–131, 133 of the 136-page PDF.
At a PE row the caller passes the evaluated Cev(i), Mℓ(i); in NoPE these
bounds are fixed. Old cache entries retain the grid of their writing row.
This module allocates storage precision from supplied rational bounds. -/
namespace CoconutDecember.J5

/-- Full-record precision determined solely by the prompt length and row. -/
def rowPrecision (a k0 n i : ℕ) : ℕ := a * (n + i + 2) ^ k0

def rowUnit (q : ℕ) : ℚ := 1 / (2 : ℚ) ^ q

def noPEBudget (q : ℕ) (C Ml : ℚ) : ℚ := rowUnit q / C / Ml

def peBudget (q : ℕ) (C Ml : ℚ) : ℚ := rowUnit q / 2 / C / Ml

/-- Actual finite maximum for positive nonempty layer factors, totalized
by adjoining zero (including the empty architecture). -/
def layerMax {ℓ : ℕ} (M : Fin ℓ → ℚ) : ℚ :=
  (insert 0 (Finset.univ.image M)).max' ⟨0, Finset.mem_insert_self ..⟩

theorem layer_le_max {ℓ : ℕ} (M : Fin ℓ → ℚ) (j : Fin ℓ) : M j ≤ layerMax M := by
  apply Finset.le_max'
  simp [Finset.mem_image]

theorem layerMax_le {ℓ : ℕ} (M : Fin ℓ → ℚ) {x : ℚ} (hx : 0 ≤ x)
    (hM : ∀ j, M j ≤ x) : layerMax M ≤ x := by
  apply Finset.max'_le
  intro y hy
  rcases Finset.mem_insert.mp hy with rfl | hy
  · exact hx
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact hM j

/-- A single guard for every persistent vector written at this precision.
The square test in vectorBits implements the NoPE square-root threshold
on rational data. -/
def noPEGuard {ℓ : ℕ} (dmax : ℕ) (C : ℚ) (M : Fin ℓ → ℚ) : ℕ :=
  vectorBits dmax (1 / (C * layerMax M))

def peGuard {ℓ : ℕ} (dmax : ℕ) (C : ℚ) (M : Fin ℓ → ℚ) : ℕ :=
  guardBits (4 * dmax * C * layerMax M)

def noPEStorageBits {ℓ : ℕ} (q dmax : ℕ) (C : ℚ) (M : Fin ℓ → ℚ) : ℕ :=
  q + noPEGuard dmax C M

def peStorageBits {ℓ : ℕ} (q dmax : ℕ) (C : ℚ) (M : Fin ℓ → ℚ) : ℕ :=
  q + peGuard dmax C M

theorem noPEGuard_le_iff {ℓ : ℕ} (dmax : ℕ) (C : ℚ) (M : Fin ℓ → ℚ) (g : ℕ)
    (hC : 0 < C) (hmax : 0 < layerMax M) :
    noPEGuard dmax C M ≤ g ↔
      2 * Real.sqrt dmax * (C : ℝ) * (layerMax M : ℝ) ≤ (2 : ℝ)^g := by
  have hprod : 0 < (C : ℝ) * (layerMax M : ℝ) := by exact_mod_cast mul_pos hC hmax
  rw [noPEGuard, vectorBits_le_iff dmax _ g (by positivity)]
  push_cast
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  constructor <;> intro h <;> linarith only [h]

theorem peGuard_le_iff {ℓ : ℕ} (dmax : ℕ) (C : ℚ) (M : Fin ℓ → ℚ) (g : ℕ) :
    peGuard dmax C M ≤ g ↔ 4 * dmax * C * layerMax M ≤ (2 : ℚ)^g := by
  exact guardBits_le_iff _ _

private theorem storageBound (q g : ℕ) {x m : ℝ} (hm : 0 < m)
    (h : x * m ≤ (2 : ℝ)^g) :
    x / (2 : ℝ)^(q+g) ≤ 1 / (2 : ℝ)^q / m := by
  rw [pow_add, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2 : ℝ)^q)]

theorem noPEStorageBits_halfBudget {ℓ : ℕ} (q d dmax : ℕ) (C : ℚ) (M : Fin ℓ → ℚ)
    (j : Fin ℓ) (hd : d ≤ dmax) (hC : 0 < C) (hM : ∀ j, 0 < M j) :
    Real.sqrt d / (2 : ℝ)^(noPEStorageBits q dmax C M) ≤
      ((noPEBudget q C (M j) : ℚ) : ℝ) / 2 := by
  have hmax := layer_le_max M j
  have hg := (noPEGuard_le_iff dmax C M _ hC ((hM j).trans_le hmax)).mp le_rfl
  have hd' : Real.sqrt d ≤ Real.sqrt dmax := Real.sqrt_le_sqrt (by exact_mod_cast hd)
  have hj : (M j : ℝ) ≤ (layerMax M : ℝ) := by exact_mod_cast hmax
  have hC' : 0 < (C : ℝ) := by exact_mod_cast hC
  have hMj : 0 < (M j : ℝ) := by exact_mod_cast hM j
  have hh : Real.sqrt d * (2 * (C : ℝ) * (M j : ℝ)) ≤ (2 : ℝ)^(noPEGuard dmax C M) := by
    calc
      _ = (2 * Real.sqrt d * (C : ℝ)) * (M j : ℝ) := by ring
      _ ≤ (2 * Real.sqrt dmax * (C : ℝ)) * (layerMax M : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [hd']) hC'.le)
          hj hMj.le (by positivity)
      _ ≤ _ := hg
  have hb := storageBound q _ (by positivity) hh
  unfold noPEStorageBits noPEBudget rowUnit
  push_cast
  convert hb using 1
  ring

theorem peStorageBits_halfBudget {ℓ : ℕ} (q d dmax : ℕ) (C : ℚ) (M : Fin ℓ → ℚ)
    (j : Fin ℓ) (hd : d ≤ dmax) (hC : 0 < C) (hM : ∀ j, 0 < M j) :
    Real.sqrt d / (2 : ℝ)^(peStorageBits q dmax C M) ≤
      ((peBudget q C (M j) : ℚ) : ℝ) / 2 := by
  have hmax := layer_le_max M j
  have hg : 4 * (dmax : ℝ) * (C : ℝ) * (layerMax M : ℝ) ≤ (2 : ℝ)^(peGuard dmax C M) := by
    exact_mod_cast (peGuard_le_iff dmax C M _).mp le_rfl
  have hd' : Real.sqrt d ≤ (dmax : ℝ) := by
    have hsq : d ≤ dmax * dmax := hd.trans (by nlinarith [Nat.zero_le dmax])
    calc
      _ ≤ Real.sqrt ((dmax : ℝ)^2) := Real.sqrt_le_sqrt (by exact_mod_cast (by simpa [pow_two] using hsq : d ≤ dmax ^ 2))
      _ = _ := Real.sqrt_sq (by positivity)
  have hj : (M j : ℝ) ≤ (layerMax M : ℝ) := by exact_mod_cast hmax
  have hC' : 0 < (C : ℝ) := by exact_mod_cast hC
  have hMj : 0 < (M j : ℝ) := by exact_mod_cast hM j
  have hh : Real.sqrt d * (4 * (C : ℝ) * (M j : ℝ)) ≤ (2 : ℝ)^(peGuard dmax C M) := by
    calc
      _ = (4 * Real.sqrt d * (C : ℝ)) * (M j : ℝ) := by ring
      _ ≤ (4 * (dmax : ℝ) * (C : ℝ)) * (layerMax M : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [hd']) hC'.le)
          hj hMj.le (by positivity)
      _ ≤ _ := hg
  have hb := storageBound q _ (by positivity) hh
  unfold peStorageBits peBudget rowUnit
  push_cast
  convert hb using 1
  ring

/-- Conditional form of the PE guard growth estimate on p. 131. The
actual row's factor product must obey the stated polynomial envelope. -/
theorem peGuard_le_of_poly_envelope {ℓ : ℕ} (dmax : ℕ) (C : ℚ) (M : Fin ℓ → ℚ)
    (i c k : ℕ) (h : 4 * dmax * C * layerMax M ≤ (2 : ℚ)^c * (↑(i+1) : ℚ)^k) :
    peGuard dmax C M ≤ c + k * Nat.clog 2 (i+1) := by
  apply (peGuard_le_iff ..).2
  apply h.trans
  rw [pow_add, Nat.mul_comm k, pow_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (i+1)

#print axioms peGuard_le_of_poly_envelope
#print axioms layer_le_max
#print axioms layerMax_le
#print axioms noPEGuard_le_iff
#print axioms peGuard_le_iff
#print axioms noPEStorageBits_halfBudget
#print axioms peStorageBits_halfBudget

end CoconutDecember.J5
