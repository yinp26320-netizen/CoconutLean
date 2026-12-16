import Coconut.FeedbackComposition

/-! The fixed zero-query caller's genuine CAPTURE read uses the same complete
history as the global raw-prefill trajectory. Its positive C latch is reached
by the existing seed loop and WAIT execution, not a new input assumption. -/
namespace Coconut.CaptureHistory

open SeedSlots SeedHistory SeedMarkers

def steps (p : ℕ) : ℕ := (SeedCounter.rounds p 0+9)+(1+(SeedCounter.rounds p 0+1))

noncomputable def terminal {p n : ℕ} (L : Layout p) (eps K c : ℚ) (heps : 0 < eps)
    (seed : Phys p) (bits : Fin n → Bool) :=
  let bs := SeedNetwork.network L eps K c (23/100) heps
  let prepared := Prefill.continueRun bs (Prefill.prefill bs seed
    (fun j => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits j))) (SeedCounter.rounds p 0+9)
  Prefill.continueRun bs (Prefill.continueRun bs prepared 1) (SeedCounter.rounds p 0+1)

theorem terminal_state {p n : ℕ} (L : Layout p) (eps K c : ℚ) (heps : 0 < eps)
    (seed : Phys p) (bits : Fin n → Bool) :
    HEq (terminal L eps K c heps seed bits)
      (state L eps K c (23/100) heps seed (BootSampleInput.prompt bits) (steps p)) :=
  FeedbackComposition.continue_three _ _ _ _ _

theorem read_as_state {p n : ℕ} (L : Layout p) (eps K c : ℚ) (heps : 0 < eps)
    (seed : Phys p) (bits : Fin n → Bool) :
    CaptureScale.readInput L eps K c (23/100) heps (terminal L eps K c heps seed bits) =
      CaptureScale.readInput L eps K c (23/100) heps
        (state L eps K c (23/100) heps seed (BootSampleInput.prompt bits) (steps p)) :=
  FeedbackComposition.observe_eq _ (fun _ => CaptureScale.readInput L eps K c (23/100) heps)
    (by unfold steps; omega) _ _ (terminal_state L eps K c heps seed bits)

theorem observed_formula {p n : ℕ} (L : Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (bits : Fin n → Bool) :
    CaptureObservation.observed L eps K c (23/100) heps (terminal L eps K c heps seed bits) =
      EosProtocol.observationVector (nl L).base.reader
        (inputs L eps K c (23/100) heps seed (BootSampleInput.prompt bits))
        (n+2+steps p) (eosIndex (Fin.last (n+1)) (steps p)) := by
  have hs := FeedbackComposition.observe_eq _ (fun _ => CaptureObservation.observed L eps K c (23/100) heps)
    (by unfold steps; omega) _ _ (terminal_state L eps K c heps seed bits)
  exact hs.trans (SeedReadout.word_formula L eps K c (23/100) heps hK seed bits (steps p))

theorem control_positive {p n : ℕ} (L : Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    0 < CaptureScale.readInput L eps K c (23/100) heps
      (state L eps K c (23/100) heps seed (BootSampleInput.prompt bits) (steps p))
        (EosRead.pos (nl L).base.reader 9) := by
  rw [← read_as_state]
  obtain ⟨a,r,_,hr,_,he,_,_,_,_,hw⟩ := CaptureEntry.raw_entry L eps K c heps hK hc hn seed bits
  change CaptureScale.readInput L eps K c (23/100) heps (terminal L eps K c heps seed bits) = _ at he
  rw [he]
  change 0 < r * WaitFeedback.run (sl L) (ReadyReset.reset (rl L) (SeedEntry.endpoint L c n))
    (SeedCounter.rounds p 0+1) (reg L 9)
  rw [hw.capture,mul_one]
  exact hr

theorem anchor_positive {p n : ℕ} (L : Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    0 < EosProtocol.observationB (nl L).base.reader
      (inputs L eps K c (23/100) heps seed (BootSampleInput.prompt bits))
      (n+2+steps p) (eosIndex (Fin.last (n+1)) (steps p)) := by
  apply SeedReadout.anchor_positive L eps K c (23/100) heps hK seed _
    (BootSampleInput.prompt_bos bits) (Fin.last (n+1)) ?_ (steps p)
    (control_positive L eps K c heps hK hc hn seed bits)
  intro j
  simp [BootSampleInput.prompt_eos,Fin.ext_iff]

theorem actual_anchor_positive {p n : ℕ} (L : Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    0 < CaptureObservation.observed L eps K c (23/100) heps
      (terminal L eps K c heps seed bits) (reg L 16) := by
  rw [observed_formula L eps K c heps hK seed bits]
  have h := anchor_positive L eps K c heps hK hc hn seed bits
  simpa [EosProtocol.observationVector,BosRead.unit,EosRead.slot,reg,SampleSlots.reg,
    Initialization.slot,Fin.ext_iff,Fin.coe_ofNat_eq_mod] using h

theorem physical_anchor_positive {p n : ℕ} (L : Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    0 < CaptureObservation.result L eps K c (23/100) heps
      (terminal L eps K c heps seed bits) (Sum.inl (reg L 16)) := by
  obtain ⟨a,r,d,_,_,hd,_,_,_,_,_,he⟩ := CaptureObservation.raw_read L eps K c heps hK hc hn seed bits
  change CaptureObservation.result L eps K c (23/100) heps
    (terminal L eps K c heps seed bits) (Sum.inl (reg L 16)) =
      d * CaptureObservation.observed L eps K c (23/100) heps (terminal L eps K c heps seed bits) (reg L 16) at he
  rw [he]
  exact mul_pos hd (actual_anchor_positive L eps K c heps hK hc hn seed bits)

end Coconut.CaptureHistory
