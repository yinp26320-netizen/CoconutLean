import Coconut.DispatchMergeObservation

/-! Exact EOS/BOS observations from the actual merged network's history.
Every raw word supplies uniqueness itself. Positive CAPTURE control is only
needed for positivity, not for the exact reading formula. -/
namespace Coconut.DispatchMergeReadout

open ReturnSlots DispatchMergeHistory DispatchMergeMarkers

theorem observed_formula {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (tokens : Fin (n+1) → BosProtocol.Token)
    (ht : ∀ j, tokens j = .bos ↔ j.val = 0) (e : Fin (n+1))
    (he : ∀ j, tokens j = .eos ↔ j = e) (k : ℕ) :
    DispatchMergeObservation.observed L eps K c theta q heps (state L eps K c theta q heps seed tokens k) =
      EosProtocol.observationVector (nl L).base.reader (inputs L eps K c theta q heps seed tokens)
        (n+1+k) (eosIndex e k) := by
  obtain ⟨ha,hb⟩ := eos_values L eps K c theta q heps hK seed tokens ht e ((he e).mpr rfl)
  unfold DispatchMergeObservation.observed
  rw [outputs_full]
  exact EosProtocol.observations_formula _ eps K heps _ _ _ _ _ _
    (unique_eos L eps K c theta q heps hK seed tokens ht e he k) ha hb

theorem anchor {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (tokens : Fin (n+1) → BosProtocol.Token)
    (ht : ∀ j, tokens j = .bos ↔ j.val = 0) (k : ℕ) :
    SoftmaxBoost.numerator (EosProtocol.baseScores (nl L).base.reader (inputs L eps K c theta q heps seed tokens) (n+1+k))
      (EosProtocol.valueB (nl L).base.reader (inputs L eps K c theta q heps seed tokens) (n+1+k)) =
      BosBounds.kappa p eps K 0 / p := by
  rw [EosProtocol.anchor_numerator _ _ _ (bosIndex n k)
    (unique_bos L eps K c theta q heps hK seed tokens ht k) (bos_key L eps K c theta q heps hK seed tokens ht)]
  simp only [bosIndex,Fin.val_mk,bos_coordinate L eps K c theta q heps hK seed tokens ht,ite_true]

theorem anchor_positive {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (tokens : Fin (n+1) → BosProtocol.Token)
    (ht : ∀ j, tokens j = .bos ↔ j.val = 0) (e : Fin (n+1))
    (he : ∀ j, tokens j = .eos ↔ j = e) (k : ℕ)
    (hC : 0 < DispatchMergeNetwork.readInput L eps K c theta q heps (state L eps K c theta q heps seed tokens k)
      (EosRead.pos (nl L).base.reader 9)) :
    0 < EosProtocol.observationB (nl L).base.reader (inputs L eps K c theta q heps seed tokens)
      (n+1+k) (eosIndex e k) := by
  rw [current] at hC
  apply EosProtocol.anchor_positive _ _ _ (eosIndex e k) (bosIndex n k) hC
  · simpa only [eosIndex,Fin.val_mk,eos_coordinate L eps K c theta q heps hK seed tokens ht e he,ite_true]
      using BosBounds.kappa_pos (p := p) heps hK e.val
  · exact unique_bos L eps K c theta q heps hK seed tokens ht k
  · exact bos_key L eps K c theta q heps hK seed tokens ht
  · simpa only [bosIndex,Fin.val_mk,bos_coordinate L eps K c theta q heps hK seed tokens ht,ite_true]
      using BosBounds.kappa_pos (p := p) heps hK 0

theorem word_formula {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (bits : Fin n → Bool) (k : ℕ) :
    DispatchMergeObservation.observed L eps K c theta q heps (state L eps K c theta q heps seed (BootSampleInput.prompt bits) k) =
      EosProtocol.observationVector (nl L).base.reader (inputs L eps K c theta q heps seed (BootSampleInput.prompt bits))
        (n+2+k) (eosIndex (Fin.last (n+1)) k) := by
  apply observed_formula L eps K c theta q heps hK seed _ (BootSampleInput.prompt_bos bits) (Fin.last (n+1))
  intro j
  rw [BootSampleInput.prompt_eos]
  simp [Fin.ext_iff]

theorem result_formula {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (bits : Fin n → Bool) (k : ℕ) :
    ∃ v : Vec p, Initialization.Ready (nl L).base v ∧
      DispatchMergeNetwork.readInput L eps K c theta q heps (state L eps K c theta q heps seed (BootSampleInput.prompt bits) k) = pair v ∧
      ∃ d : ℝ, 0 < d ∧ DispatchMergeNetwork.result L eps K c theta q heps
        (state L eps K c theta q heps seed (BootSampleInput.prompt bits) k) =
          d • pair (v + EosProtocol.observationVector (nl L).base.reader
            (inputs L eps K c theta q heps seed (BootSampleInput.prompt bits)) (n+2+k) (eosIndex (Fin.last (n+1)) k)) := by
  obtain ⟨v,hv,he⟩ := DispatchMergeHistory.read_ready L eps K c theta q heps hK seed (BootSampleInput.prompt bits) k
  refine ⟨v,hv,he,?_⟩
  obtain ⟨d,hd,hout,_⟩ := DispatchMergeObservation.result_pair L eps K c theta q heps hK
    (state L eps K c theta q heps seed (BootSampleInput.prompt bits) k) v hv 1 (by simpa using! he)
  rw [one_smul,word_formula L eps K c theta q heps hK seed bits k] at hout
  exact ⟨d,hd,hout⟩

end Coconut.DispatchMergeReadout
