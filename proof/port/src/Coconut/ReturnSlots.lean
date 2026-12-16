import Coconut.ReturnSource

/-! One additional correction bank follows all old banks and the seven seed
slots. Two controlled phases share this bank; the first overwrites it.
No persistent digital stack or shadow is borrowed for compiler storage. -/
namespace Coconut.ReturnSlots

structure Layout (p : ℕ) where
  base : SeedSlots.Layout p
  room : 4 * SeedSlots.width base + 17 ≤ p
abbrev pl {p : ℕ} (L : Layout p) := SeedSlots.pl L.base
abbrev sl {p : ℕ} (L : Layout p) := SeedSlots.sl L.base
abbrev rl {p : ℕ} (L : Layout p) := SeedSlots.rl L.base
abbrev nl {p : ℕ} (L : Layout p) := SeedSlots.nl L.base
abbrev width {p : ℕ} (L : Layout p) := SeedSlots.width L.base
abbrev Index {p : ℕ} (L : Layout p) := Fin (width L)
abbrev persistent {p : ℕ} (L : Layout p) := PrepareSlots.persistent (pl L)
def start {p : ℕ} (L : Layout p) : ℕ := 3 * width L + 17
def work {p : ℕ} (L : Layout p) (i : Index L) : Fin p :=
  ⟨start L + i.val, by have := L.room; have := i.isLt; unfold start; simp only [width] at *; omega⟩
@[simp] theorem work_index {p : ℕ} (L : Layout p) (i : Index L) : (work L i).val = start L + i.val := rfl
@[simp] theorem work_inj {p : ℕ} (L : Layout p) (i j : Index L) : work L i = work L j ↔ i = j := by
  simp only [Fin.ext_iff, work_index]; omega
theorem before_work {p : ℕ} (L : Layout p) (j : Fin p) (hj : j.val < start L) (i : Index L) : j ≠ work L i := by
  intro he; have := congrArg Fin.val he; rw [work_index] at this; omega
theorem persistent_before {p : ℕ} (L : Layout p) (i : Fin p) (hi : i.val < width L) : i.val < start L := by
  unfold start; omega
theorem seed_before {p : ℕ} (L : Layout p) (j : Fin 7) : (SeedSlots.work L.base j).val < start L := by
  rw [SeedSlots.work_index]; unfold SeedSlots.start start; have := j.isLt; simp only [width]; omega

theorem old_commit_congr {p : ℕ} (L : Layout p) (v w : Vec p)
    (he : ∀ i : Fin p, i.val < start L → v i = w i) :
    Groups.eval (SeedCommit.commit L.base) v = Groups.eval (SeedCommit.commit L.base) w := by
  rw [SeedCommit.commit_eval, SeedCommit.commit_eval,
    SeedCommit.old_commit_congr L.base v w (fun i hi => he i (by unfold start SeedSlots.start at *; simp only [width] at *; omega))]
  simp only [he _ (seed_before L _)]

theorem old_commit_clean {p : ℕ} (L : Layout p) (v : Vec p) :
    WaitClock.Clean (sl L) (Groups.eval (SeedCommit.commit L.base) v) := by
  intro i hi
  have hn (j : Fin p) (hj : j.val < width L) : i ≠ j := by
    intro he; subst j; change width L ≤ i.val at hi; omega
  have hw : ¬ i.val < width L := Nat.not_lt_of_ge hi
  rw [SeedCommit.commit_eval, PrepareCommit.commit_eval, UnifiedCommit.commit_eval]
  simp [Pi.add_apply, SeedCommit.extra, PrepareCommit.extra, UnifiedCommit.finish, UnifiedCommit.extra,
    BootSampleCommit.finish, SampleCommit.finish_work _ _ _ i hi, hw,
    hn _ (SeedSlots.counter_before L.base), hn _ (SeedSlots.seed_before L.base),
    hn _ (SeedSlots.pc_before L.base 13), hn _ (SeedSlots.pc_before L.base 14), hn _ (SeedSlots.ready_before L.base),
    hn _ (BootSampleSlots.boot_before (sl L)), hn _ (SampleSlots.pc_before (sl L) 0)]

end Coconut.ReturnSlots
