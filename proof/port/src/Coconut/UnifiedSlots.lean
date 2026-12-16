import Coconut.ReadyFeedback

/-! A single fixed layout reserves the first ten compiler slots for the
BOOT/SAMPLE circuit and a disjoint following bank for READY corrections. -/
namespace Coconut.UnifiedSlots

structure Layout (p : ℕ) where
  base : ReadySlots.Layout p
  room : 10 + ReadySlots.width base ≤ NoPELayout.workCount base.base.base

def work {p : ℕ} (L : Layout p) (i : ReadySlots.Index L.base) : Fin p :=
  NoPELayout.compiled L.base.base.base ⟨10 + i.val, by have := i.isLt; have := L.room; omega⟩

@[simp] theorem work_index {p : ℕ} (L : Layout p) (i : ReadySlots.Index L.base) :
    (work L i).val = ReadySlots.width L.base + 10 + i.val := by simp [work, NoPELayout.compiled, Nat.add_assoc]
@[simp] theorem work_inj {p : ℕ} (L : Layout p) (i j : ReadySlots.Index L.base) : work L i = work L j ↔ i = j := by
  simp only [Fin.ext_iff, work_index]; omega
theorem before_work {p : ℕ} (L : Layout p) (j : Fin p) (hj : j.val < ReadySlots.width L.base + 10)
    (i : ReadySlots.Index L.base) : j ≠ work L i := by
  intro he; have := congrArg Fin.val he; rw [work_index] at this; omega
theorem old_work_ne {p : ℕ} (L : Layout p) (j : Fin 10) (i : ReadySlots.Index L.base) :
    SampleSlots.work L.base.base j ≠ work L i := by
  apply before_work
  rw [SampleSlots.work_index]
  change ReadySlots.width L.base + j.val < ReadySlots.width L.base + 10
  omega

end Coconut.UnifiedSlots
