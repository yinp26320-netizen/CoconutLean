import Coconut.SeedReadout

/-! The inclusive denominator keeps every generated zero-key source.
At feedback index k it is the raw-prefix partition plus exactly k+1.
The finite raw numerator has support only on input-one tokens. -/
namespace Coconut.SeedPartition

open scoped BigOperators
open SeedSlots SeedHistory

noncomputable def rawPartition {p n : ℕ} (eps K : ℚ) (q : ℝ) : ℝ :=
  ∑ j : Fin (n+1), Real.exp (q * BosBounds.positionKey p eps K j.val)

noncomputable def rawNumerator {p n : ℕ} (eps K : ℚ) (q : ℝ) (tokens : Fin (n+1) → BosProtocol.Token) : ℝ :=
  ∑ j : Fin (n+1), Real.exp (q * BosBounds.positionKey p eps K j.val) *
    (if tokens j = .bit1 then BosBounds.kappa p eps K j.val / (2*p) else 0)

theorem raw_score {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (tokens : Fin (n+1) → BosProtocol.Token)
    (ht : ∀ j, tokens j = .bos ↔ j.val = 0) (k : ℕ) (j : Fin (n+1)) :
    EosProtocol.baseScores (nl L).base.reader (inputs L eps K c theta heps seed tokens) (n+1+k) (j.castAdd (k+1)) =
      inputs L eps K c theta heps seed tokens (n+1+k) (EosRead.pos (nl L).base.reader 8) * BosBounds.positionKey p eps K j.val := by
  unfold EosProtocol.baseScores
  simp only [Fin.val_castAdd]
  rw [SeedMarkers.raw_position L eps K c theta heps hK seed tokens ht j]
  rfl

theorem generated_score {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (tokens : Fin (n+1) → BosProtocol.Token) (k : ℕ) (j : Fin (k+1)) :
    EosProtocol.baseScores (nl L).base.reader (inputs L eps K c theta heps seed tokens) (n+1+k) (j.natAdd (n+1)) = 0 := by
  unfold EosProtocol.baseScores
  rw [generated_coordinate L eps K c theta heps hK seed tokens _ (by simp) 5 (by decide)]
  simp

theorem partition_formula {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (tokens : Fin (n+1) → BosProtocol.Token)
    (ht : ∀ j, tokens j = .bos ↔ j.val = 0) (k : ℕ) :
    partition (EosProtocol.baseScores (nl L).base.reader (inputs L eps K c theta heps seed tokens) (n+1+k)) =
      rawPartition (p := p) (n := n) eps K
        (inputs L eps K c theta heps seed tokens (n+1+k) (EosRead.pos (nl L).base.reader 8)) + (k+1) := by
  unfold partition
  erw [Fin.sum_univ_add (a := n+1) (b := k+1) (fun j => Real.exp
    (EosProtocol.baseScores (nl L).base.reader (inputs L eps K c theta heps seed tokens) (n+1+k) j))]
  simp only [raw_score L eps K c theta heps hK seed tokens ht k,
    generated_score L eps K c theta heps hK seed tokens k,Real.exp_zero]
  simp [rawPartition]

theorem numerator_formula {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (tokens : Fin (n+1) → BosProtocol.Token)
    (ht : ∀ j, tokens j = .bos ↔ j.val = 0) (k : ℕ) :
    SoftmaxBoost.numerator (EosProtocol.baseScores (nl L).base.reader (inputs L eps K c theta heps seed tokens) (n+1+k))
      (EosProtocol.valueA (nl L).base.reader (inputs L eps K c theta heps seed tokens) (n+1+k)) =
      rawNumerator (p := p) eps K
        (inputs L eps K c theta heps seed tokens (n+1+k) (EosRead.pos (nl L).base.reader 8)) tokens := by
  have hz (j : Fin (k+1)) : EosProtocol.valueA (nl L).base.reader
      (inputs L eps K c theta heps seed tokens) (n+1+k) (j.natAdd (n+1)) = 0 := by
    unfold EosProtocol.valueA
    rw [generated_coordinate L eps K c theta heps hK seed tokens _ (by simp) 3 (by decide),zero_div]
  unfold SoftmaxBoost.numerator
  erw [Fin.sum_univ_add (a := n+1) (b := k+1) (fun j => Real.exp
    (EosProtocol.baseScores (nl L).base.reader (inputs L eps K c theta heps seed tokens) (n+1+k) j) *
    EosProtocol.valueA (nl L).base.reader (inputs L eps K c theta heps seed tokens) (n+1+k) j)]
  simp only [hz,mul_zero,Finset.sum_const_zero,add_zero,rawNumerator]
  apply Finset.sum_congr rfl
  intro j _
  rw [raw_score L eps K c theta heps hK seed tokens ht k j]
  congr 1
  unfold EosProtocol.valueA
  simp only [Fin.val_castAdd]
  rw [SeedMarkers.raw_bit L eps K c theta heps hK seed tokens ht j]
  split_ifs <;> simp

end Coconut.SeedPartition
