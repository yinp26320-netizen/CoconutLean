import Coconut.DispatchMergeHistory

/-! Marker and position coordinates of the genuine reader-input history.
Raw markers are obtained from the first block; every later zero is obtained
from the full network's cleanup invariant, not imposed on a supplied cache. -/
namespace Coconut.DispatchMergeMarkers

open ReturnSlots DispatchMergeHistory

abbrev reg {p : ℕ} (L : Layout p) (j : Fin 17) : Fin p := SeedSlots.reg L.base j

theorem raw_bos {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (tokens : Fin (n+1) → BosProtocol.Token)
    (ht : ∀ j, tokens j = .bos ↔ j.val = 0) (j : Fin (n+1)) :
    inputs L eps K c theta q heps seed tokens j.val (EosRead.pos (nl L).base.reader 1) =
      if tokens j = .bos then BosBounds.kappa p eps K j.val else 0 := by
  rw [raw L eps K c theta q heps hK seed tokens ht j]
  cases tokens j <;> simp [BosBounds.profile,BosProtocol.half,BosProtocol.tag,
    BosRead.unit,EosRead.pos,EosRead.slot,BosRead.slot,pair,Fin.coe_ofNat_eq_mod]

theorem raw_eos {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (tokens : Fin (n+1) → BosProtocol.Token)
    (ht : ∀ j, tokens j = .bos ↔ j.val = 0) (j : Fin (n+1)) :
    inputs L eps K c theta q heps seed tokens j.val (EosRead.pos (nl L).base.reader 4) =
      if tokens j = .eos then BosBounds.kappa p eps K j.val else 0 := by
  rw [raw L eps K c theta q heps hK seed tokens ht j]
  cases tokens j <;> simp [BosBounds.profile,BosProtocol.half,BosProtocol.tag,
    BosRead.unit,EosRead.pos,EosRead.slot,BosRead.slot,pair,Fin.coe_ofNat_eq_mod]

theorem raw_bit {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (tokens : Fin (n+1) → BosProtocol.Token)
    (ht : ∀ j, tokens j = .bos ↔ j.val = 0) (j : Fin (n+1)) :
    inputs L eps K c theta q heps seed tokens j.val (EosRead.pos (nl L).base.reader 3) =
      if tokens j = .bit1 then BosBounds.kappa p eps K j.val else 0 := by
  rw [raw L eps K c theta q heps hK seed tokens ht j]
  cases tokens j <;> simp [BosBounds.profile,BosProtocol.half,BosProtocol.tag,
    BosRead.unit,EosRead.pos,EosRead.slot,BosRead.slot,pair,Fin.coe_ofNat_eq_mod]

theorem raw_position {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (tokens : Fin (n+1) → BosProtocol.Token)
    (ht : ∀ j, tokens j = .bos ↔ j.val = 0) (j : Fin (n+1)) :
    inputs L eps K c theta q heps seed tokens j.val (EosRead.pos (nl L).base.reader 5) =
      BosBounds.kappa p eps K j.val * BosRead.fingerprint j.val := by
  rw [raw L eps K c theta q heps hK seed tokens ht j]
  cases tokens j <;> simp [BosBounds.profile,BosProtocol.half,BosProtocol.tag,
    BosRead.unit,EosRead.pos,EosRead.slot,BosRead.slot,pair,Fin.coe_ofNat_eq_mod]

theorem bos_coordinate {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (tokens : Fin (n+1) → BosProtocol.Token)
    (ht : ∀ j, tokens j = .bos ↔ j.val = 0) (j : ℕ) :
    inputs L eps K c theta q heps seed tokens j (EosRead.pos (nl L).base.reader 1) =
      if j = 0 then BosBounds.kappa p eps K 0 else 0 := by
  by_cases hj : j < n+1
  · rw [raw_bos L eps K c theta q heps hK seed tokens ht ⟨j,hj⟩]
    simp only [ht]
    by_cases hz : j = 0 <;> simp [hz]
  · rw [generated_coordinate L eps K c theta q heps hK seed tokens j (by omega) 1 (by decide)]
    simp [show j ≠ 0 by omega]

theorem eos_coordinate {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (tokens : Fin (n+1) → BosProtocol.Token)
    (ht : ∀ j, tokens j = .bos ↔ j.val = 0) (e : Fin (n+1))
    (he : ∀ j, tokens j = .eos ↔ j = e) (j : ℕ) :
    inputs L eps K c theta q heps seed tokens j (EosRead.pos (nl L).base.reader 4) =
      if j = e.val then BosBounds.kappa p eps K e.val else 0 := by
  by_cases hj : j < n+1
  · rw [raw_eos L eps K c theta q heps hK seed tokens ht ⟨j,hj⟩]
    simp only [he,Fin.ext_iff]
    by_cases hz : j = e.val <;> simp [hz]
  · rw [generated_coordinate L eps K c theta q heps hK seed tokens j (by omega) 4 (by decide)]
    simp [show j ≠ e.val by have := e.isLt; omega]

def eosIndex {n : ℕ} (e : Fin (n+1)) (k : ℕ) : Fin (n+1+k+1) := ⟨e.val,by have := e.isLt; omega⟩
def bosIndex (n k : ℕ) : Fin (n+1+k+1) := ⟨0,by omega⟩

theorem unique_eos {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (tokens : Fin (n+1) → BosProtocol.Token)
    (ht : ∀ j, tokens j = .bos ↔ j.val = 0) (e : Fin (n+1))
    (he : ∀ j, tokens j = .eos ↔ j = e) (k : ℕ) :
    EosProtocol.UniqueEOS (nl L).base.reader (inputs L eps K c theta q heps seed tokens)
      (n+1+k) (eosIndex e k) := by
  intro j
  simp only [eos_coordinate L eps K c theta q heps hK seed tokens ht e he,
    Fin.ext_iff,eosIndex,Fin.val_mk,ite_true]

theorem unique_bos {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (tokens : Fin (n+1) → BosProtocol.Token)
    (ht : ∀ j, tokens j = .bos ↔ j.val = 0) (k : ℕ) :
    ∀ j : Fin (n+1+k+1), inputs L eps K c theta q heps seed tokens j.val (EosRead.pos (nl L).base.reader 1) =
      if j = bosIndex n k then inputs L eps K c theta q heps seed tokens 0 (EosRead.pos (nl L).base.reader 1) else 0 := by
  intro j
  simp only [bos_coordinate L eps K c theta q heps hK seed tokens ht,
    Fin.ext_iff,bosIndex,ite_true]

theorem eos_values {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (tokens : Fin (n+1) → BosProtocol.Token)
    (ht : ∀ j, tokens j = .bos ↔ j.val = 0) (e : Fin (n+1)) (he : tokens e = .eos) :
    inputs L eps K c theta q heps seed tokens e.val (EosRead.pos (nl L).base.reader 3) = 0 ∧
    inputs L eps K c theta q heps seed tokens e.val (EosRead.pos (nl L).base.reader 1) = 0 := by
  rw [raw_bit L eps K c theta q heps hK seed tokens ht e,raw_bos L eps K c theta q heps hK seed tokens ht e,he]
  simp only [show BosProtocol.Token.eos ≠ .bit1 by decide,
    show BosProtocol.Token.eos ≠ .bos by decide,if_false,and_self]

theorem bos_key {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (tokens : Fin (n+1) → BosProtocol.Token)
    (ht : ∀ j, tokens j = .bos ↔ j.val = 0) :
    inputs L eps K c theta q heps seed tokens 0 (EosRead.pos (nl L).base.reader 5) = 0 := by
  rw [raw_position L eps K c theta q heps hK seed tokens ht ⟨0,by omega⟩]
  simp [BosRead.fingerprint_zero]

end Coconut.DispatchMergeMarkers
