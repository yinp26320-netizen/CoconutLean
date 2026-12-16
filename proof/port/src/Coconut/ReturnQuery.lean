import Coconut.ReturnReadout
import Coconut.ReturnReadEntry

/-! Query, control and EOS boost of the new complete network's actual raw run.
The zero query is derived from the executed seed caller, not supplied to attention. -/
namespace Coconut.ReturnQuery

open ReturnSlots ReturnBudget ReturnTrajectory ReturnHistory ReturnMarkers

set_option maxHeartbeats 1000000

theorem raw_profile {p n : ℕ} (L : Layout p) (eps c : ℚ) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    ∃ r : ℝ, 1/2 ≤ r ∧ r ≤ (p : ℝ) ∧
      readInput L eps (gain L (23/100) eps) c (23/100) heps
        (ReturnReadEntry.terminal L eps (gain L (23/100) eps) c heps seed bits) =
          r • pair (ReturnReadEntry.logical L c n) ∧
      WaitState.CaptureReady (sl L) (ReturnReadEntry.logical L c n) := by
  obtain ⟨r,_,hlo,hhi,he,hw,_,_⟩ := ReturnReadEntry.raw_read L eps c heps hc hn seed bits
  exact ⟨r,hlo,hhi,he,hw⟩

theorem logical_query {p : ℕ} (L : Layout p) (c : ℚ) (n : ℕ) :
    ReturnReadEntry.logical L c n (reg L 8) = 0 := by
  have h (k : ℕ) : WaitFeedback.run (sl L) (ReadyReset.reset (rl L) (SeedEntry.endpoint L.base c n)) k (reg L 8) = 0 := by
    induction k with
    | zero => simp [WaitFeedback.run,ReadyReset.reset_reg,CaptureQuery.endpoint_query,reg,SeedSlots.reg]
    | succ k ih => simpa only [WaitFeedback.run,WaitClock.step_reg,Fin.reduceEq,ite_false,false_or] using ih
  exact h _

theorem raw_query_zero {p n : ℕ} (L : Layout p) (eps c : ℚ) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    readInput L eps (gain L (23/100) eps) c (23/100) heps
      (ReturnReadEntry.terminal L eps (gain L (23/100) eps) c heps seed bits)
      (EosRead.pos (nl L).base.reader 8) = 0 := by
  obtain ⟨r,_,_,he,_⟩ := raw_profile L eps c heps hc hn seed bits
  rw [he]
  change r * ReturnReadEntry.logical L c n (reg L 8) = 0
  rw [logical_query,mul_zero]

theorem control_lower {p n : ℕ} (L : Layout p) (eps c : ℚ) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    1/2 ≤ readInput L eps (gain L (23/100) eps) c (23/100) heps
      (ReturnReadEntry.terminal L eps (gain L (23/100) eps) c heps seed bits)
      (EosRead.pos (nl L).base.reader 9) := by
  obtain ⟨r,hr,_,he,hw⟩ := raw_profile L eps c heps hc hn seed bits
  rw [he]
  change 1/2 ≤ r * ReturnReadEntry.logical L c n (reg L 9)
  rw [hw.capture,mul_one]
  exact hr

theorem stream_query_zero {p n : ℕ} (L : Layout p) (eps c : ℚ) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    inputs L eps (gain L (23/100) eps) c (23/100) heps seed (BootSampleInput.prompt bits)
      (n+2+ReturnReadEntry.steps p) (EosRead.pos (nl L).base.reader 8) = 0 := by
  rw [← current]
  exact raw_query_zero L eps c heps hc hn seed bits

theorem scores_zero {p n : ℕ} (L : Layout p) (eps c : ℚ) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    EosProtocol.baseScores (nl L).base.reader
      (inputs L eps (gain L (23/100) eps) c (23/100) heps seed (BootSampleInput.prompt bits))
      (n+2+ReturnReadEntry.steps p) = fun _ => 0 := by
  funext j
  simp [EosProtocol.baseScores,stream_query_zero L eps c heps hc hn seed bits]

theorem eos_value {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (bits : Fin n → Bool) (k : ℕ) :
    inputs L eps K c theta heps seed (BootSampleInput.prompt bits)
      (eosIndex (Fin.last (n+1)) k).val (EosRead.pos (nl L).base.reader 4) = BosBounds.kappa p eps K (n+1) := by
  rw [eos_coordinate L eps K c theta heps hK seed _ (BootSampleInput.prompt_bos bits) (Fin.last (n+1))
    (by intro j; simp [BootSampleInput.prompt_eos,Fin.ext_iff])]
  simp [eosIndex]

theorem boost_lower {p n : ℕ} (L : Layout p) (eps c : ℚ) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    1/(2*(p : ℝ)) ≤ EosProtocol.boost (nl L).base.reader
      (inputs L eps (gain L (23/100) eps) c (23/100) heps seed (BootSampleInput.prompt bits))
      (n+2+ReturnReadEntry.steps p) (eosIndex (Fin.last (n+1)) (ReturnReadEntry.steps p)) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by have := (nl L).base.room; omega)
  have hk := ScaleBudget.reader_budget (bound_one L (23/100)) heps
  have hv := (BosBounds.kappa_interval (nl L).base.reader.base heps hk (n+1)).1.le
  have hc' := control_lower L eps c heps hc hn seed bits
  change 1/2 ≤ readInput L eps (gain L (23/100) eps) c (23/100) heps
    (state L eps (gain L (23/100) eps) c (23/100) heps seed (BootSampleInput.prompt bits) (ReturnReadEntry.steps p)) _ at hc'
  rw [current] at hc'
  unfold EosProtocol.boost
  rw [eos_value L eps (gain L (23/100) eps) c (23/100) heps (gain_pos L (23/100) eps heps) seed bits]
  have hc0 := le_trans (by norm_num : (0 : ℝ) ≤ 1/2) hc'
  have hm := mul_le_mul hc' (div_le_div_of_nonneg_right hv hp.le) (by positivity : 0 ≤ 1/(p : ℝ)) hc0
  convert! hm using 1; ring

theorem observed_formula {p n : ℕ} (L : Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (bits : Fin n → Bool) :
    ReturnObservation.observed L eps K c (23/100) heps (ReturnReadEntry.terminal L eps K c heps seed bits) =
      EosProtocol.observationVector (nl L).base.reader
        (inputs L eps K c (23/100) heps seed (BootSampleInput.prompt bits))
        (n+2+ReturnReadEntry.steps p) (eosIndex (Fin.last (n+1)) (ReturnReadEntry.steps p)) :=
  ReturnReadout.word_formula L eps K c (23/100) heps hK seed bits (ReturnReadEntry.steps p)

end Coconut.ReturnQuery
