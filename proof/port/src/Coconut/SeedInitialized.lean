import Coconut.CaptureObservation

/-! The real group table preserves the initialized linear subspace for
arbitrary controls and work values. No legal-program or clock condition is
needed for this restricted invariant. -/
namespace Coconut.SeedInitialized

open SampleSlots ReadySlots

set_option maxHeartbeats 800000

theorem clock_low {p : ℕ} (L : SampleSlots.Layout p) (v : Vec p) (j : Fin 17) (hj : j.val ≤ 6) :
    WaitClock.clocked L v (reg L j) = v (reg L j) := by
  fin_cases j <;> norm_num at hj <;> norm_num <;> simp [WaitClock.clocked_reg]

theorem ready_transfer {p : ℕ} (L : SampleSlots.Layout p) (v w : Vec p)
    (hv : Initialization.Ready L.base.base v)
    (he : ∀ j : Fin 17, j.val ≤ 6 → w (reg L j) = v (reg L j)) :
    Initialization.Ready L.base.base w := by
  refine ⟨?_,?_⟩
  · intro i hi
    let j : Fin 17 := ⟨i.val,by omega⟩
    have h : i = reg L j := Fin.ext rfl
    rw [h,he j (by dsimp [j]; omega),← h]
    exact hv.1 i hi
  · change w (reg L 6) = w (reg L 0)
    rw [he 6 (by decide),he 0 (by decide)]
    exact hv.2

theorem clock_ready {p : ℕ} (L : SampleSlots.Layout p) (v : Vec p)
    (hv : Initialization.Ready L.base.base v) : Initialization.Ready L.base.base (WaitClock.clocked L v) :=
  ready_transfer L v _ hv (clock_low L v)

theorem reset_low {p : ℕ} (L : ReadySlots.Layout p) (v : Vec p)
    (hv : Initialization.Ready L.base.base.base v) (j : Fin 17) (hj : j.val ≤ 6) :
    ReadyReset.reset L v (reg L.base j) = v (reg L.base j) := by
  have hz (k : Fin 17) (hk : 1 ≤ k.val ∧ k.val ≤ 5) : v (reg L.base k) = 0 := hv.1 _ hk
  have ha : v (reg L.base 6) = v (reg L.base 0) := hv.2
  fin_cases j <;> norm_num at hj <;> norm_num <;>
    simp [ReadyReset.reset_reg,ha,hz 1 (by decide),hz 2 (by decide),
      hz 3 (by decide),hz 4 (by decide),hz 5 (by decide)]

theorem ready_gate_low {p : ℕ} (L : ReadySlots.Layout p) (v : Vec p)
    (hv : Initialization.Ready L.base.base.base v) (j : Fin 17) (hj : j.val ≤ 6) :
    ReadyOrdinary.gate L v ⟨(reg L.base j).val,reg_before _ _⟩ = 0 := by
  have hi : persistent L ⟨(reg L.base j).val,reg_before _ _⟩ = reg L.base j := Fin.ext rfl
  simp only [ReadyOrdinary.gate,hi,reset_low L v hv j hj,sub_self,neg_zero,zero_add,zero_div]

theorem base_finish_low {p : ℕ} (L : SampleSlots.Layout p) (v : Vec p) (w : Fin 10 → ℝ)
    (j : Fin 17) (hj : j.val ≤ 6) : BootSampleCommit.finish L v w (reg L j) = v (reg L j) := by
  have hw := Nat.not_le_of_lt (reg_before L j)
  simp only [BootSampleCommit.finish,SampleCommit.finish,if_neg (BootSampleSlots.boot_ne_reg L j).symm,
    if_neg (reg_ne_pc L j 0),if_neg (reg_ne_pc L j 1),if_neg (reg_ne_pc L j 2),
    if_neg (reg_ne_pc L j 3),if_neg (value_ne_reg L j).symm,if_neg (bit_ne_reg L j).symm,if_neg hw,reg_inj]
  fin_cases j <;> norm_num at hj <;> norm_num <;> simp

theorem unified_low {p : ℕ} (L : UnifiedSlots.Layout p) (theta : ℚ) (v : Vec p)
    (hv : Initialization.Ready L.base.base.base.base v) (j : Fin 17) (hj : j.val ≤ 6) :
    Groups.run (UnifiedCommit.groups L theta) v (reg L.base.base j) = v (reg L.base.base j) := by
  rw [UnifiedCommit.compiled_formula]
  change BootSampleCommit.finish L.base.base _ _ _ + UnifiedCommit.extra L _ _ = _
  rw [base_finish_low _ _ _ j hj]
  have hg := ready_gate_low L.base _ (clock_ready _ v hv) j hj
  simp only [UnifiedCommit.extra,dif_pos (reg_before _ j),reg_inj]
  rw [clock_low _ v j hj]
  fin_cases j <;> norm_num at hj <;> norm_num <;> simp_all

theorem prepare_total_low {p : ℕ} (L : PrepareSlots.Layout p) (v : Vec p) (j : Fin 17) :
    PrepareOrdinary.total L v ⟨(reg (PrepareSlots.sl L) j).val,reg_before _ _⟩ = 0 := by
  have hi : PrepareSlots.persistent L ⟨(reg (PrepareSlots.sl L) j).val,reg_before _ _⟩ = reg (PrepareSlots.sl L) j := Fin.ext rfl
  simp [PrepareOrdinary.total,PrepareOrdinary.gate,hi,PrepareSource.target_reg]

theorem prepare_low {p : ℕ} (L : PrepareSlots.Layout p) (theta : ℚ) (v : Vec p)
    (hv : Initialization.Ready (PrepareSlots.nl L).base v) (j : Fin 17) (hj : j.val ≤ 6) :
    Groups.run (PrepareCommit.groups L theta) v (reg (PrepareSlots.sl L) j) = v (reg (PrepareSlots.sl L) j) := by
  rw [PrepareCommit.compiled_formula]
  change Groups.run _ v _ + PrepareCommit.extra L _ _ = _
  rw [unified_low L.base theta v hv j hj]
  simp only [PrepareCommit.extra,dif_pos (reg_before _ j)]
  split_ifs <;> simp [prepare_total_low]

theorem seed_extra_low {p : ℕ} (L : SeedSlots.Layout p) (w : Fin 7 → ℝ) (j : Fin 17) :
    SeedCommit.extra L w (SeedSlots.reg L j) = 0 := by
  have hc : SeedSlots.reg L j ≠ SeedSlots.counter L := PrepareSource.reg_ne_digital _ j _
  have hs : SeedSlots.reg L j ≠ SeedSlots.seedprep L := PrepareSource.reg_ne_analog _ j _
  have hp (k : Fin 15) : SeedSlots.reg L j ≠ SeedSlots.pc L k := ReadySlots.reg_ne_control _ j _
  have hr : SeedSlots.reg L j ≠ SeedSlots.ready L := ReadySlots.reg_ne_control _ j _
  simp [SeedCommit.extra,hc,hs,hp,hr]

theorem groups_low {p : ℕ} (L : SeedSlots.Layout p) (theta : ℚ) (v : Vec p)
    (hv : Initialization.Ready (SeedSlots.nl L).base v) (j : Fin 17) (hj : j.val ≤ 6) :
    Groups.run (SeedCommit.groups L theta) v (SeedSlots.reg L j) = v (SeedSlots.reg L j) := by
  rw [SeedCommit.compiled_formula]
  change Groups.run _ v _ + SeedCommit.extra L _ _ = _
  rw [prepare_low (SeedSlots.pl L) theta v hv j hj,seed_extra_low,add_zero]

theorem groups_ready {p : ℕ} (L : SeedSlots.Layout p) (theta : ℚ) (v : Vec p)
    (hv : Initialization.Ready (SeedSlots.nl L).base v) :
    Initialization.Ready (SeedSlots.nl L).base (Groups.run (SeedCommit.groups L theta) v) :=
  ready_transfer (SeedSlots.sl L) v _ hv (groups_low L theta v hv)

end Coconut.SeedInitialized
