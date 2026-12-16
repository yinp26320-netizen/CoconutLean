import Coconut.EosProtocol

/-! Connect the actual first reading-block output to the second block's
birth KV table. Generated-zero KV remains an explicit coordinate condition. -/
namespace Coconut.EosSources

open EosRead

theorem raw_key {p : ℕ} (L : Layout p) (eps K : ℚ) (t : BosProtocol.Token) (n : ℕ) (h : Bool) :
    (bornKV (head L h) (BosBounds.kappa p eps K n • pair (BosBounds.profile L.base t n))).key =
      channels L (BosBounds.positionKey p eps K n)
        (if t = .eos then BosBounds.kappa p eps K n / p else 0) := by
  rw [born_key]
  cases t <;> simp [BosBounds.positionKey, BosBounds.profile, BosProtocol.half,
    BosRead.unit, pos, slot, BosRead.slot, BosProtocol.tag, pair, Fin.coe_ofNat_eq_mod]

theorem raw_value {p : ℕ} (L : Layout p) (eps K : ℚ) (t : BosProtocol.Token) (n : ℕ) (h : Bool) :
    (bornKV (head L h) (BosBounds.kappa p eps K n • pair (BosBounds.profile L.base t n))).value =
      channels L (if t = .bit1 then BosBounds.kappa p eps K n / (2 * p) else 0)
        (if t = .bos then BosBounds.kappa p eps K n / p else 0) := by
  rw [born_value]
  cases t <;> simp [BosBounds.profile, BosProtocol.half, BosRead.unit,
    pos, slot, BosRead.slot, BosProtocol.tag, pair, Fin.coe_ofNat_eq_mod]

/-- This is the KV born from the genuine first-block finite prefill output,
before any second-block FFN or later cleanup has run. -/
theorem prefill_birth {p r n : ℕ} (L : Layout p) (eps K : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (tokens : Fin (n + 1) → BosProtocol.Token)
    (ht : ∀ j, tokens j = .bos ↔ j.val = 0) (h : Bool) :
    let current := (Prefill.prefill [BosRead.parameters (r := r) L.base eps K heps] seed
      (fun j => BosProtocol.embed L.base (tokens j))).hidden
    (bornKV (head L h) current).key = channels L (BosBounds.positionKey p eps K n)
      (if tokens (Fin.last n) = .eos then BosBounds.kappa p eps K n / p else 0) ∧
    (bornKV (head L h) current).value = channels L
      (if tokens (Fin.last n) = .bit1 then BosBounds.kappa p eps K n / (2 * p) else 0)
      (if tokens (Fin.last n) = .bos then BosBounds.kappa p eps K n / p else 0) := by
  dsimp only
  rw [BosBounds.prefill_exact_scale L.base eps K heps hK seed tokens ht]
  exact ⟨raw_key L eps K _ n h, raw_value L eps K _ n h⟩

theorem bos_key_zero {p : ℕ} (L : Layout p) (eps K : ℚ) (h : Bool) :
    (bornKV (head L h) (BosBounds.kappa p eps K 0 • pair (BosBounds.profile L.base .bos 0))).key = 0 := by
  rw [raw_key]
  simp only [BosBounds.positionKey, BosRead.fingerprint_zero, mul_zero, zero_div]
  funext i
  simp [channels]

theorem bos_value_positive {p : ℕ} (L : Layout p) (eps K : ℚ) (heps : 0 < eps) (hK : 0 < K) (h : Bool) :
    0 < (bornKV (head L h) (BosBounds.kappa p eps K 0 • pair (BosBounds.profile L.base .bos 0))).value (slot L 1) := by
  rw [raw_value, channel_one]
  simp only [ite_true]
  exact div_pos (BosBounds.kappa_pos heps hK 0)
    (by exact_mod_cast (show 0 < p by have := L.room; omega))

theorem eos_value_zero {p : ℕ} (L : Layout p) (eps K : ℚ) (n : ℕ) (h : Bool) :
    (bornKV (head L h) (BosBounds.kappa p eps K n • pair (BosBounds.profile L.base .eos n))).value = 0 := by
  rw [raw_value]
  funext i
  simp [channels]

/-- Four selected physical coordinates suffice for zero KV. This theorem does
not assert a reachable protocol has cleared them. All other coordinates may vary. -/
theorem generated_zero {p : ℕ} (L : Layout p) (h : Bool) (x : Phys p)
    (hu : x (pos L 5) = 0) (heos : x (pos L 4) = 0)
    (hbit : x (pos L 3) = 0) (hbos : x (pos L 1) = 0) :
    (bornKV (head L h) x).key = 0 ∧ (bornKV (head L h) x).value = 0 := by
  have hz : channels L 0 0 = 0 := by funext i; simp [channels]
  simp [born_key, born_value, hu, heos, hbit, hbos, hz]

end Coconut.EosSources
