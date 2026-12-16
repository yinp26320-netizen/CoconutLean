import Coconut.SeedModes

/-! Correctness of the finite counter instructions inside the existing single
ordinary table and shared commit. All branch conditions are actual PC and
encoded-stack coordinates. -/
namespace Coconut.SeedCompile

open SeedSlots SeedSource SeedCircuit SeedCommit

theorem pc_inj {p : ℕ} (L : Layout p) (i j : Fin 15) : pc L i = pc L j ↔ i = j := PrepareSlots.pc_inj _ _ _
theorem ready_pc {p : ℕ} (L : Layout p) : ready L = pc L 7 := (PrepareCompile.pc_ready (pl L)).symm

theorem state_pc {p : ℕ} (L : Layout p) (v : Vec p) (q : Fin 15) (hv : PrepareData.State (pl L) q v) (j : Fin 15) :
    v (pc L j) = if j = q then 1 else 0 := PrepareData.control_pc (pl L) v q hv.control j

theorem inactive_extra {p : ℕ} (L : Layout p) (b : ℝ) : extra L ![b, 0, 0, 0, 0, 0, 0] = 0 := by
  funext i; simp [extra]

theorem compatible {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) (hv : SampleCommit.Idle (sl L) v)
    (hb : WaitClock.Box v) (hh : v (reg L 0) = 1) (hr : v (ready L) = 0)
    (h13 : v (pc L 13) = 0) (h14 : v (pc L 14) = 0) :
    Groups.run (groups L theta) v = Groups.run (PrepareCommit.groups (pl L) theta) v := by
  rw [compiled_formula, UnifiedCompile.clocked_idle _ v hv, calculated_values L v hh hr (hv 10 (by decide)),
    SeedModes.inactive L v hb h13 h14, inactive_extra, add_zero]

theorem state_ready_zero {p : ℕ} (L : Layout p) (v : Vec p) (q : Fin 15) (hv : PrepareData.State (pl L) q v)
    (hq : q ≠ 7) : v (ready L) = 0 := by
  rw [ready_pc, state_pc L v q hv]; exact if_neg (Ne.symm hq)

theorem old_stationary {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) (q : Fin 15)
    (hv : PrepareData.State (pl L) q v) (hq : q = 13 ∨ q = 14) :
    Groups.run (PrepareCommit.groups (pl L) theta) v = v := by
  have hr := state_ready_zero L v q hv (by rcases hq with rfl | rfl <;> decide)
  have quiet : PrepareCompile.Quiet (pl L) v := by
    intro k
    rw [state_pc L v q hv]
    exact if_neg (by rcases hq with rfl | rfl <;> fin_cases k <;> decide)
  have hb : v (BootSampleSlots.boot (sl L)) = 0 := by
    rw [← PrepareCompile.pc_boot (pl L), state_pc L v q hv]
    exact if_neg (by rcases hq with rfl | rfl <;> decide)
  have hl : v (SampleSlots.pc (sl L) 0) = 0 := by
    rw [← PrepareCompile.pc_length (pl L), state_pc L v q hv]
    exact if_neg (by rcases hq with rfl | rfl <;> decide)
  have hs : v (SampleSlots.pc (sl L) 1) = 0 := by
    rw [← PrepareCompile.pc_sample (pl L), state_pc L v q hv]
    exact if_neg (by rcases hq with rfl | rfl <;> decide)
  rw [PrepareCompile.compiled_old (pl L) theta v hv.idle hv.box hv.carrier hr quiet,
    BootSampleCommit.step_sample _ theta v hb]
  exact BootSampleFlow.sample_stationary (sl L) theta v hv.idle hl hs (hv.box _) hv.bit hv.clean

/-- Sparse commit corrections implement an independent simultaneous source
assignment; all other persistent coordinates and all shadows are retained. -/
theorem assignment {p : ℕ} (L : Layout p) (v : Vec p) (q r : Fin 15)
    (hv : PrepareData.State (pl L) q v) (s z : ℝ) (w : Fin 7 → ℝ)
    (hs : v (counter L) + 2 * (w 4 + w 5) = s)
    (hz : v (seedprep L) + 2 * w 6 = z)
    (hpc : ∀ i : Fin p, PrepareSource.InControl (pl L) i →
      (if i = pc L q then (1 : ℝ) else 0) +
        (if i = pc L 13 then -w 3 else if i = pc L 14 then w 3 - w 2 else if i = ready L then w 2 else 0) =
          if i = pc L r then 1 else 0) :
    v + extra L w = assign L r s z v := by
  funext i
  change v i + extra L w i = _
  by_cases hi : width L ≤ i.val
  · have ne (j : Fin p) (hj : j.val < width L) : i ≠ j := by intro he; subst i; omega
    simp [assign, hi, extra, hv.clean i hi, ne _ (counter_before L), ne _ (seed_before L),
      ne _ (pc_before L 13), ne _ (pc_before L 14), ne _ (ready_before L)]
  · by_cases hc : i = counter L
    · subst i; simpa [assign, hi, extra] using hs
    · by_cases hz' : i = seedprep L
      · subst i; simpa [assign, hi, hc, extra] using hz
      · by_cases hp : PrepareSource.InControl (pl L) i
        · simp only [assign, if_neg hi, if_neg hc, if_neg hz', if_pos hp, hv.carrier,
            extra, hv.control i hp]
          exact hpc i hp
        · have hn (j : Fin 15) : i ≠ pc L j := by
            intro he; subst i; exact hp (PrepareSource.pc_control (pl L) j)
          simp [assign, hi, hc, hz', hp, extra, hn, ready_pc]

theorem compiled_setup {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p)
    (hv : PrepareData.State (pl L) 13 v) : Groups.run (groups L theta) v = setup L v := by
  rw [compiled_formula, UnifiedCompile.clocked_idle _ v hv.idle, old_stationary L theta v 13 hv (Or.inl rfl),
    calculated_values L v hv.carrier (state_ready_zero L v 13 hv (by decide)) (hv.idle 10 (by decide)),
    SeedModes.setup L v hv.box (by simpa using state_pc L v 13 hv 13) (by simpa using state_pc L v 13 hv 14)]
  apply assignment L v 13 14 hv
  · simp; ring
  · simp
  · intro i _; simp only [ready_pc]
    split_ifs <;> simp_all

theorem compiled_advance {p n : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p)
    (hv : PrepareData.State (pl L) 14 v) (hn : v (counter L) = SeedCounter.code (n + 1)) :
    Groups.run (groups L theta) v = advance L v := by
  rw [compiled_formula, UnifiedCompile.clocked_idle _ v hv.idle, old_stationary L theta v 14 hv (Or.inr rfl),
    calculated_values L v hv.carrier (state_ready_zero L v 14 hv (by decide)) (hv.idle 10 (by decide)),
    SeedModes.advance L v hv.box (by simpa using state_pc L v 14 hv 13) (by simpa using state_pc L v 14 hv 14) hn]
  apply assignment L v 14 14 hv
  · simp; ring
  · simp; ring
  · intro i _; simp

theorem compiled_finish {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p)
    (hv : PrepareData.State (pl L) 14 v) (hn : v (counter L) = 0) :
    Groups.run (groups L theta) v = finish L v := by
  rw [compiled_formula, UnifiedCompile.clocked_idle _ v hv.idle, old_stationary L theta v 14 hv (Or.inr rfl),
    calculated_values L v hv.carrier (state_ready_zero L v 14 hv (by decide)) (hv.idle 10 (by decide)),
    SeedModes.finish L v hv.box (by simpa using state_pc L v 14 hv 13) (by simpa using state_pc L v 14 hv 14) hn]
  apply assignment L v 14 7 hv
  · simp
  · simp
  · intro i _; simp only [ready_pc]
    split_ifs <;> simp_all

theorem compiled_phase {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) (k : Fin 5)
    (hv : PrepareData.State (pl L) (PrepareSlots.phase k) v) :
    Groups.run (groups L theta) v = PrepareSource.target (pl L) k v := by
  rw [compatible L theta v hv.idle hv.box hv.carrier
    (by exact PrepareCompile.state_ready_zero (pl L) k v hv)
    (by rw [state_pc L v _ hv]; exact if_neg (by fin_cases k <;> decide))
    (by rw [state_pc L v _ hv]; exact if_neg (by fin_cases k <;> decide))]
  exact PrepareCompile.compiled_phase (pl L) theta k v hv

end Coconut.SeedCompile
