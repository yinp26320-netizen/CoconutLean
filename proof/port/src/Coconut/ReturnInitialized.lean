import Coconut.ReturnNetwork

/-! Initialized low coordinates are preserved even outside legal controls.
This is a linear-subspace invariant of the actual table, independent of
phase correctness and of any bound on the working registers. -/
namespace Coconut.ReturnInitialized

open ReturnSlots

theorem target_low {p : ℕ} (L : Layout p) (k : Fin 2) (v : Vec p)
    (hv : Initialization.Ready (nl L).base v) (j : Fin 17) (hj : j.val ≤ 6) :
    ReturnSource.target (pl L) k v (SeedSlots.reg L.base j) = v (SeedSlots.reg L.base j) := by
  have ht := ReturnRows.target_ready (pl L) k v
  by_cases h0 : j = 0
  · subst j; exact ReturnRows.target_carrier (pl L) k v
  by_cases h6 : j = 6
  · subst j
    exact ht.2.trans ((ReturnRows.target_carrier (pl L) k v).trans hv.2.symm)
  have hr : 1 ≤ j.val ∧ j.val ≤ 5 := by
    have hj0 : j.val ≠ 0 := by simpa only [Fin.ext_iff,Fin.val_zero] using h0
    have hj6 : j.val ≠ 6 := by intro he; apply h6; exact Fin.ext he
    omega
  rw [ht.1 _ hr,hv.1 _ hr]

theorem before_ready {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p)
    (hv : Initialization.Ready (nl L).base v) :
    Initialization.Ready (nl L).base (Groups.run (ReturnOrdinary.before L theta) v) := by
  apply SeedInitialized.ready_transfer (sl L) v _ hv
  intro j hj
  exact ReturnCommit.before_low L theta v j (by fin_cases j <;> norm_num at hj <;> norm_num <;> decide)

theorem old_commit_before {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) :
    Groups.eval (SeedCommit.commit L.base) (Groups.run (ReturnOrdinary.before L theta) v) =
      Groups.run (SeedCommit.groups L.base theta) v := by
  rw [SeedBudget.decomposition,Groups.run_append,PrepareCommit.run_one]
  rfl

theorem difference_low {p : ℕ} (L : Layout p) (theta : ℚ) (k : Fin 2) (v : Vec p)
    (hv : Initialization.Ready (nl L).base v) (j : Fin 17) (hj : j.val ≤ 6) :
    ReturnOrdinary.difference L k (Groups.run (ReturnOrdinary.before L theta) v)
      ⟨(SeedSlots.reg L.base j).val,SeedSlots.reg_before L.base j⟩ = 0 := by
  have he : persistent L ⟨(SeedSlots.reg L.base j).val,SeedSlots.reg_before L.base j⟩ = SeedSlots.reg L.base j := Fin.ext rfl
  rw [ReturnOrdinary.difference,he,target_low L k _ (before_ready L theta v hv) j hj,
    ReturnCommit.before_low L theta v j (by fin_cases j <;> norm_num at hj <;> norm_num <;> decide),
    old_commit_before,SeedInitialized.groups_low L.base theta v hv j hj,sub_self]

theorem total_low {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p)
    (hv : Initialization.Ready (nl L).base v) (j : Fin 17) (hj : j.val ≤ 6) :
    ReturnOrdinary.total L theta (Groups.run (ReturnOrdinary.before L theta) v)
      ⟨(SeedSlots.reg L.base j).val,SeedSlots.reg_before L.base j⟩ = 0 := by
  simp [ReturnOrdinary.total,ReturnOrdinary.gate,difference_low L theta _ v hv j hj]

theorem groups_low {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p)
    (hv : Initialization.Ready (nl L).base v) (j : Fin 17) (hj : j.val ≤ 6) :
    Groups.run (ReturnCommit.groups L theta) v (SeedSlots.reg L.base j) = v (SeedSlots.reg L.base j) := by
  rw [ReturnCommit.compiled_formula]
  change Groups.run (SeedCommit.groups L.base theta) v _ + ReturnCommit.extra L _ _ = _
  rw [SeedInitialized.groups_low L.base theta v hv j hj]
  simp [ReturnCommit.extra,SeedSlots.reg_before,total_low L theta v hv j hj]

theorem groups_ready {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p)
    (hv : Initialization.Ready (nl L).base v) :
    Initialization.Ready (nl L).base (Groups.run (ReturnCommit.groups L theta) v) :=
  SeedInitialized.ready_transfer (sl L) v _ hv (groups_low L theta v hv)

end Coconut.ReturnInitialized
