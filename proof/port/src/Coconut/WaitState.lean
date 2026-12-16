import Coconut.WaitCompile

/-! A precise dyadic waiting domain and its terminating capture-ready boundary.
Reachability from a compiled READY caller is a separate obligation. -/
namespace Coconut.WaitState

open SampleSlots WaitClock

structure Boundary {p : ℕ} (L : Layout p) (v : Vec p) : Prop where
  box : Box v
  ready : Initialization.Ready L.base.base v
  carrier : v (reg L 0) = 1
  clean : Clean L v
  z1_zero : v (reg L 12) = 0
  z2_zero : v (reg L 13) = 0
  v_zero : v (reg L 14) = 0

structure Waiting {p : ℕ} (L : Layout p) (m : ℕ) (v : Vec p) : Prop extends Boundary L v where
  waiting : v (reg L 10) = 1
  capture : v (reg L 9) = 0
  clock : v (reg L 11) = seed m

/-- The capture latch is enabled. Caller/PC placement and a canonical READY
reset are separate obligations; this predicate does not assert those protocols. -/
structure CaptureReady {p : ℕ} (L : Layout p) (v : Vec p) : Prop extends Boundary L v where
  waiting : v (reg L 10) = 0
  capture : v (reg L 9) = 1
  clock : v (reg L 11) = 0

theorem waiting_clock_bounds {p : ℕ} (L : Layout p) (m : ℕ) (v : Vec p) (hv : Waiting L m v) :
    0 ≤ v (reg L 11) ∧ v (reg L 11) ≤ 1 / 4 := by
  rw [hv.clock]
  exact ⟨le_of_lt (seed_bounds m).1, (seed_bounds m).2⟩

theorem step_box {p : ℕ} (L : Layout p) (v : Vec p) (hb : Box v)
    (hi : -1 ≤ v (reg L 10) - z1 L v + z2 L v ∧ v (reg L 10) - z1 L v + z2 L v ≤ 1)
    (hc : -1 ≤ v (reg L 9) + z1 L v - z2 L v ∧ v (reg L 9) + z1 L v - z2 L v ≤ 1)
    (ht : -1 ≤ next L v ∧ next L v ≤ 1) : Box (step L v) := by
  intro i
  simp only [step]
  split_ifs with hw hI hC hT hz
  · norm_num
  · simpa only [hI] using hi
  · simpa only [hC] using hc
  · exact ht
  · norm_num
  · exact hb i

theorem step_boundary {p : ℕ} (L : Layout p) (v : Vec p) (hv : Boundary L v)
    (hi : -1 ≤ v (reg L 10) - z1 L v + z2 L v ∧ v (reg L 10) - z1 L v + z2 L v ≤ 1)
    (hc : -1 ≤ v (reg L 9) + z1 L v - z2 L v ∧ v (reg L 9) + z1 L v - z2 L v ≤ 1)
    (ht : -1 ≤ next L v ∧ next L v ≤ 1) : Boundary L (step L v) where
  box := step_box L v hv.box hi hc ht
  ready := step_ready L v hv.ready
  carrier := by simpa [step_reg] using hv.carrier
  clean := step_clean L v
  z1_zero := by simp [step_reg]
  z2_zero := by simp [step_reg]
  v_zero := by simp [step_reg]

theorem advance {p : ℕ} (L : Layout p) (m : ℕ) (v : Vec p) (hv : Waiting L (m + 1) v) :
    Waiting L m (step L v) := by
  obtain ⟨h1, h2, hn⟩ := advancing L v m hv.waiting hv.clock
  refine ⟨step_boundary L v hv.toBoundary ?_ ?_ ?_, ?_, ?_, ?_⟩
  · simp [hv.waiting, h1, h2]
  · simp [hv.capture, h1, h2]
  · rw [hn]; have := seed_bounds m; constructor <;> linarith
  · simp [step_reg, hv.waiting, h1, h2]
  · simp [step_reg, hv.capture, h1, h2]
  · simpa [step_reg] using hn

theorem terminate {p : ℕ} (L : Layout p) (v : Vec p) (hv : Waiting L 0 v) :
    CaptureReady L (step L v) := by
  obtain ⟨h1, h2, hn⟩ := terminating L v hv.waiting hv.clock
  refine ⟨step_boundary L v hv.toBoundary ?_ ?_ ?_, ?_, ?_, ?_⟩
  · simp [hv.waiting, h1, h2]
  · simp [hv.capture, h1, h2]
  · simp [hn]
  · simp [step_reg, hv.waiting, h1, h2]
  · simp [step_reg, hv.capture, h1, h2]
  · simpa [step_reg] using hn

/-- All allocated controls, digital stacks, shadows and high persistent
analogue slots survive the WAIT commit, with arbitrary bounded contents. -/
theorem step_high {p : ℕ} (L : Layout p) (v : Vec p) (i : Fin p)
    (hlo : 17 ≤ i.val) (hhi : i.val < NoPELayout.workStart L.base) : step L v i = v i := by
  have hn (j : Fin 17) : i ≠ reg L j := BootTransition.high_ne_reg L.base i hlo j
  simp [step, Nat.not_le_of_lt hhi, hn]

/-- The previous Idle source formula cannot be used for this case: its
incoming v slot is zero, while the real two clock groups produce 1/4. -/
theorem eighth_clock {p : ℕ} (L : Layout p) (v : Vec p)
    (hi : v (reg L 10) = 1) (ht : v (reg L 11) = 1 / 8) :
    step L v (reg L 11) = 1 / 4 := by
  have hseed : v (reg L 11) = seed (0 + 1) := by rw [ht]; norm_num [seed]
  have h := (advancing L v 0 hi hseed).2.2
  simpa [step_reg] using h

end Coconut.WaitState
