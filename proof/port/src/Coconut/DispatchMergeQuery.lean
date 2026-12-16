import Coconut.DispatchMergeReadout
import Coconut.DispatchMergeReadEntry

/-! Query, control and EOS boost of the new complete network's actual raw run.
The zero query is derived from the executed seed caller, not supplied to attention. -/
namespace Coconut.DispatchMergeQuery

open ReturnSlots DispatchMergeBudget DispatchMergeNetwork DispatchMergeHistory DispatchMergeMarkers

set_option maxHeartbeats 1000000

theorem raw_profile {p n : ℕ} (L : Layout p) (eps c : ℚ) (q : Fin 15) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    ∃ r : ℝ, 1/2 ≤ r ∧ r ≤ (p : ℝ) ∧
      readInput L eps (gain L (23/100) eps q) c (23/100) q heps
        (DispatchMergeReadEntry.terminal L eps (gain L (23/100) eps q) c q heps seed bits) =
          r • pair (DispatchMergeReadEntry.logical L c n) ∧
      WaitState.CaptureReady (sl L) (DispatchMergeReadEntry.logical L c n) := by
  obtain ⟨r,_,hlo,hhi,he,hw,_,_⟩ := DispatchMergeReadEntry.raw_read L eps c q heps hc hn seed bits
  exact ⟨r,hlo,hhi,he,hw⟩

theorem logical_query {p : ℕ} (L : Layout p) (c : ℚ) (n : ℕ) :
    DispatchMergeReadEntry.logical L c n (reg L 8) = 0 := by
  have h (k : ℕ) : WaitFeedback.run (sl L) (ReadyReset.reset (rl L) (SeedEntry.endpoint L.base c n)) k (reg L 8) = 0 := by
    induction k with
    | zero => simp [WaitFeedback.run,ReadyReset.reset_reg,CaptureQuery.endpoint_query,reg,SeedSlots.reg]
    | succ k ih => simpa only [WaitFeedback.run,WaitClock.step_reg,Fin.reduceEq,ite_false,false_or] using ih
  exact h _

theorem raw_query_zero {p n : ℕ} (L : Layout p) (eps c : ℚ) (q : Fin 15) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    readInput L eps (gain L (23/100) eps q) c (23/100) q heps
      (DispatchMergeReadEntry.terminal L eps (gain L (23/100) eps q) c q heps seed bits)
      (EosRead.pos (nl L).base.reader 8) = 0 := by
  obtain ⟨r,_,_,he,_⟩ := raw_profile L eps c q heps hc hn seed bits
  rw [he]
  change r * DispatchMergeReadEntry.logical L c n (reg L 8) = 0
  rw [logical_query,mul_zero]

theorem control_lower {p n : ℕ} (L : Layout p) (eps c : ℚ) (q : Fin 15) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    1/2 ≤ readInput L eps (gain L (23/100) eps q) c (23/100) q heps
      (DispatchMergeReadEntry.terminal L eps (gain L (23/100) eps q) c q heps seed bits)
      (EosRead.pos (nl L).base.reader 9) := by
  obtain ⟨r,hr,_,he,hw⟩ := raw_profile L eps c q heps hc hn seed bits
  rw [he]
  change 1/2 ≤ r * DispatchMergeReadEntry.logical L c n (reg L 9)
  rw [hw.capture,mul_one]
  exact hr

theorem stream_query_zero {p n : ℕ} (L : Layout p) (eps c : ℚ) (q : Fin 15) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    inputs L eps (gain L (23/100) eps q) c (23/100) q heps seed (BootSampleInput.prompt bits)
      (n+2+DispatchMergeReadEntry.steps p) (EosRead.pos (nl L).base.reader 8) = 0 := by
  rw [← current]
  exact raw_query_zero L eps c q heps hc hn seed bits

theorem scores_zero {p n : ℕ} (L : Layout p) (eps c : ℚ) (q : Fin 15) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    EosProtocol.baseScores (nl L).base.reader
      (inputs L eps (gain L (23/100) eps q) c (23/100) q heps seed (BootSampleInput.prompt bits))
      (n+2+DispatchMergeReadEntry.steps p) = fun _ => 0 := by
  funext j
  simp [EosProtocol.baseScores,stream_query_zero L eps c q heps hc hn seed bits]

theorem eos_value {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (bits : Fin n → Bool) (k : ℕ) :
    inputs L eps K c theta q heps seed (BootSampleInput.prompt bits)
      (eosIndex (Fin.last (n+1)) k).val (EosRead.pos (nl L).base.reader 4) = BosBounds.kappa p eps K (n+1) := by
  rw [eos_coordinate L eps K c theta q heps hK seed _ (BootSampleInput.prompt_bos bits) (Fin.last (n+1))
    (by intro j; simp [BootSampleInput.prompt_eos,Fin.ext_iff])]
  simp [eosIndex]

theorem boost_lower {p n : ℕ} (L : Layout p) (eps c : ℚ) (q : Fin 15) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    1/(2*(p : ℝ)) ≤ EosProtocol.boost (nl L).base.reader
      (inputs L eps (gain L (23/100) eps q) c (23/100) q heps seed (BootSampleInput.prompt bits))
      (n+2+DispatchMergeReadEntry.steps p) (eosIndex (Fin.last (n+1)) (DispatchMergeReadEntry.steps p)) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by have := (nl L).base.room; omega)
  have hk := DispatchMergeBudget.reader_budget L (23/100) eps q heps
  have hv := (BosBounds.kappa_interval (nl L).base.reader.base heps hk (n+1)).1.le
  have hc' := control_lower L eps c q heps hc hn seed bits
  change 1/2 ≤ readInput L eps (gain L (23/100) eps q) c (23/100) q heps
    (state L eps (gain L (23/100) eps q) c (23/100) q heps seed (BootSampleInput.prompt bits) (DispatchMergeReadEntry.steps p)) _ at hc'
  rw [current] at hc'
  unfold EosProtocol.boost
  rw [eos_value L eps (gain L (23/100) eps q) c (23/100) q heps (gain_pos L (23/100) eps q heps) seed bits]
  have hc0 := le_trans (by norm_num : (0 : ℝ) ≤ 1/2) hc'
  have hm := mul_le_mul hc' (div_le_div_of_nonneg_right hv hp.le) (by positivity : 0 ≤ 1/(p : ℝ)) hc0
  convert! hm using 1; ring

theorem observed_formula {p n : ℕ} (L : Layout p) (eps K c : ℚ) (q : Fin 15) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (bits : Fin n → Bool) :
    DispatchMergeObservation.observed L eps K c (23/100) q heps (DispatchMergeReadEntry.terminal L eps K c q heps seed bits) =
      EosProtocol.observationVector (nl L).base.reader
        (inputs L eps K c (23/100) q heps seed (BootSampleInput.prompt bits))
        (n+2+DispatchMergeReadEntry.steps p) (eosIndex (Fin.last (n+1)) (DispatchMergeReadEntry.steps p)) :=
  DispatchMergeReadout.word_formula L eps K c (23/100) q heps hK seed bits (DispatchMergeReadEntry.steps p)

end Coconut.DispatchMergeQuery
