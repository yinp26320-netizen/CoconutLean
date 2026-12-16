import Coconut.ReturnResult

/-! Genuine DISPATCH input domain of the unchanged R26 full network.
The return digit is 4 (symbol value 3), and the stack base is 10.
These facts are consequences of the raw caller, not extra runtime inputs. -/
namespace Coconut.DispatchEntry

open ReturnSlots ReturnMarkers

theorem returned_box {p : ℕ} (L : Layout p) (z : Vec p) (hz : WaitClock.Box z) :
    WaitClock.Box (ReturnResult.returned L z) :=
  ReturnSource.target_box (pl L) 1 _ (ReturnSource.target_box (pl L) 0 z hz)

theorem returned_carrier {p : ℕ} (L : Layout p) (z : Vec p) (hz : z (reg L 0) = 1) :
    ReturnResult.returned L z (reg L 0) = 1 := by
  exact (ReturnRows.target_carrier (pl L) 1 _).trans ((ReturnRows.target_carrier (pl L) 0 z).trans hz)

theorem returned_idle {p : ℕ} (L : Layout p) (z : Vec p) :
    SampleCommit.Idle (sl L) (ReturnResult.returned L z) := by
  intro j hj
  change ReturnSource.target (pl L) 1 _ (ReturnSource.reg (pl L) ⟨j.val,by omega⟩) = 0
  rw [ReturnRows.restore_reg]
  have hj' : 9 ≤ j.val ∧ j.val ≤ 14 := hj
  simp [Fin.ext_iff,Fin.coe_ofNat_eq_mod,show j.val ≠ 0 by omega,show j.val ≠ 6 by omega,
    show j.val ≠ 7 by omega,show j.val ≠ 19 by omega,show j.val ≠ 20 by omega]

theorem returned_clean {p : ℕ} (L : Layout p) (z : Vec p) :
    WaitClock.Clean (sl L) (ReturnResult.returned L z) := (ReturnResult.cleanup L z).2.1

theorem returned_pc {p : ℕ} (L : Layout p) (z : Vec p) (hz : z (reg L 0) = 1) (j : Fin 15) :
    ReturnResult.returned L z (PrepareSlots.pc (pl L) j) = if j = 4 then 1 else 0 :=
  ReturnFlow.dispatched L z hz j

theorem prepared_codes {p : ℕ} (L : Layout p) (c : ℚ) (n : ℕ)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) :
    let v := PrepareSource.target (pl L) 0 (PrepareSample.second (pl L) c (n+1))
    v (NoPELayout.dret (nl L)) = Stack.encode PrepareSlots.returnWord ∧
    v (NoPELayout.dreq (nl L)) = Stack.encode PrepareSlots.requestWord ∧
    (0 ≤ v (SampleSlots.bit (sl L)) ∧ v (SampleSlots.bit (sl L)) ≤ 1) := by
  dsimp only
  have hv := PrepareSample.second_state (n := n+1) (pl L) c hc (by omega)
  constructor
  · change PrepareSource.target (pl L) 0 _ (NoPELayout.digital (nl L) ⟨1,by have := (nl L).digital_ge; omega⟩) = _
    rw [PrepareData.target_digital]
    simpa [hv.carrier] using PrepareSlots.returnCode_cast
  · constructor
    · change PrepareSource.target (pl L) 0 _ (NoPELayout.digital (nl L) ⟨2,by have := (nl L).digital_ge; omega⟩) = _
      rw [PrepareData.target_digital]
      simpa [hv.carrier] using PrepareSlots.requestCode_cast
    · rw [PrepareData.target_bit]
      exact hv.bit

theorem return_code_value : Stack.encode PrepareSlots.returnWord = 2/5 := by
  norm_num [PrepareSlots.returnWord,Stack.encode,Stack.digit,Stack.base,Fin.coe_ofNat_eq_mod]

theorem return_detector (k : ℕ) :
    Stack.detector 4 k (Stack.encode PrepareSlots.returnWord) = if k = 4 then 1 else 0 := by
  rw [Stack.detector_encode]
  norm_num [PrepareSlots.returnWord,Stack.top,Fin.coe_ofNat_eq_mod]

theorem return_pop : 10 * Stack.encode PrepareSlots.returnWord - 4 = 0 := by
  rw [return_code_value]; norm_num

theorem raw_domain {p n : ℕ} (L : Layout p) (eps c : ℚ) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    ∃ b : ℝ, ∃ v : Vec p, 1/2 ≤ b ∧ b ≤ (p : ℝ) ∧
      (ReturnResult.after L eps (ReturnBudget.gain L (23/100) eps) c heps seed bits 2).hidden = b • pair v ∧
      WaitClock.Box v ∧ Initialization.Ready (nl L).base v ∧ v (reg L 0) = 1 ∧
      SampleCommit.Idle (sl L) v ∧ WaitClock.Clean (sl L) v ∧
      (∀ j : Fin 15, v (PrepareSlots.pc (pl L) j) = if j = 4 then 1 else 0) ∧
      v (NoPELayout.dret (nl L)) = Stack.encode PrepareSlots.returnWord ∧
      v (NoPELayout.dreq (nl L)) = Stack.encode PrepareSlots.requestWord ∧
      (0 ≤ v (SampleSlots.bit (sl L)) ∧ v (SampleSlots.bit (sl L)) ≤ 1) := by
  obtain ⟨r,b,z,hz,hh,_,hbl,hbh,_,he,hcaller,hpc⟩ := ReturnResult.raw_return L eps c heps hc hn seed bits
  have hp := prepared_codes L c n hc hn
  have hret : ReturnResult.returned L z (NoPELayout.dret (nl L)) = Stack.encode PrepareSlots.returnWord := by
    exact (hcaller 1).trans hp.1
  have hreq : ReturnResult.returned L z (NoPELayout.dreq (nl L)) = Stack.encode PrepareSlots.requestWord := by
    exact (hcaller 2).trans hp.2.1
  have hbit : 0 ≤ ReturnResult.returned L z (SampleSlots.bit (sl L)) ∧
      ReturnResult.returned L z (SampleSlots.bit (sl L)) ≤ 1 := by
    rw [show ReturnResult.returned L z (SampleSlots.bit (sl L)) =
      PrepareSource.target (pl L) 0 (PrepareSample.second (pl L) c (n+1)) (SampleSlots.bit (sl L)) from hcaller 5]
    exact hp.2.2
  exact ⟨b,_,hbl,hbh,he,returned_box L z hz,(ReturnResult.cleanup L z).1,returned_carrier L z hh,
    returned_idle L z,returned_clean L z,hpc,hret,hreq,hbit⟩

end Coconut.DispatchEntry
