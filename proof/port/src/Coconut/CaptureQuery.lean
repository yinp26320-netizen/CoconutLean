import Coconut.WaitBudget
import Coconut.SeedReadout

/-! The quantitative CAPTURE interface for the actual raw zero-target caller.
The query and control are consequences of the same fixed-network trajectory. -/
namespace Coconut.CaptureQuery

open SeedSlots SeedBudget CaptureScale SeedHistory SeedMarkers

set_option maxHeartbeats 800000

theorem endpoint_query {p : ℕ} (L : Layout p) (c : ℚ) (n : ℕ) :
    SeedEntry.endpoint L c n (ReadySlots.qprep (rl L)) = 0 := by
  rw [SeedEntry.endpoint,SeedSource.finish,SeedLoop.assign_query,SeedLoop.run_query,SeedEntry.initialized_query]

theorem raw_profile {p n : ℕ} (L : Layout p) (eps c : ℚ) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    let w := WaitFeedback.run (sl L) (ReadyReset.reset (rl L) (SeedEntry.endpoint L c n)) (SeedCounter.rounds p 0+1)
    ∃ r : ℝ, 1/2 ≤ r ∧ r ≤ (p : ℝ) ∧
      readInput L eps (gain L (23/100) eps) c (23/100) heps
        (CaptureHistory.terminal L eps (gain L (23/100) eps) c heps seed bits) = r • pair w ∧
      WaitState.CaptureReady (sl L) w := by
  dsimp only
  obtain ⟨a,ha,ha2,_,he⟩ := CaptureBudget.raw_commit L eps c heps hc hn seed bits
  obtain ⟨a0,ha0,_,he0,hv,hbox⟩ := SeedPreparation.prepared_bound L eps c heps hc hn seed bits
  obtain ⟨_,_,_,hh⟩ := SeedWait.simulation L eps (gain L (23/100) eps) c (23/100) heps (gain_pos L (23/100) eps heps) _
    (SeedNetwork.continue_heads L eps (gain L (23/100) eps) c (23/100) heps seed
      (fun j => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits j)) (SeedCounter.rounds p 0+9))
    _ _ hv hbox ha0.1 he0 0 (by omega)
  have hout := readInput_pair L eps (gain L (23/100) eps) c (23/100) heps (gain_pos L (23/100) eps heps)
    _ hh _ hv ha.1 he
  have hr := WaitBudget.read_interval L (23/100) eps heps _ hv ha ha2
  exact ⟨_,hr.1,hr.2,hout,WaitFeedback.run_terminal (sl L) _ _ (ReadyNetwork.prepared_waiting (rl L) _ _ hv)⟩

theorem raw_query_zero {p n : ℕ} (L : Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    readInput L eps K c (23/100) heps (CaptureHistory.terminal L eps K c heps seed bits)
      (EosRead.pos (nl L).base.reader 8) = 0 := by
  obtain ⟨a,r,_,_,_,_,_,_,_,hq,_⟩ := CaptureEntry.raw_entry L eps K c heps hK hc hn seed bits
  simpa only [endpoint_query,neg_zero,zero_div] using! hq

theorem stream_query_zero {p n : ℕ} (L : Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    inputs L eps K c (23/100) heps seed (BootSampleInput.prompt bits) (n+2+CaptureHistory.steps p)
      (EosRead.pos (nl L).base.reader 8) = 0 := by
  rw [← current,← CaptureHistory.read_as_state]
  exact raw_query_zero L eps K c heps hK hc hn seed bits

theorem scores_zero {p n : ℕ} (L : Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    EosProtocol.baseScores (nl L).base.reader (inputs L eps K c (23/100) heps seed (BootSampleInput.prompt bits))
      (n+2+CaptureHistory.steps p) = fun _ => 0 := by
  funext j
  simp [EosProtocol.baseScores,stream_query_zero L eps K c heps hK hc hn seed bits]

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
      (n+2+CaptureHistory.steps p) (eosIndex (Fin.last (n+1)) (CaptureHistory.steps p)) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by have := (nl L).base.room; omega)
  have hk := ScaleBudget.reader_budget (bound_one L (23/100)) heps
  have hv := (BosBounds.kappa_interval (nl L).base.reader.base heps hk (n+1)).1.le
  have hc' := WaitBudget.raw_control_lower L eps c heps hc hn seed bits
  rw [CaptureHistory.read_as_state,current] at hc'
  unfold EosProtocol.boost
  rw [eos_value L eps (gain L (23/100) eps) c (23/100) heps (gain_pos L (23/100) eps heps) seed bits]
  have hc0 := le_trans (by norm_num : (0 : ℝ) ≤ 1/2) hc'
  have hm := mul_le_mul hc' (div_le_div_of_nonneg_right hv hp.le) (by positivity : 0 ≤ 1/(p : ℝ)) hc0
  convert! hm using 1; ring

end Coconut.CaptureQuery
