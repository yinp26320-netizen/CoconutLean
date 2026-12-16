import Coconut.WaitNetwork

/-! A bounded waiting phase of the real complete-hidden feedback runtime.
The logical clock is only a proof witness, never an added runtime field. -/
namespace Coconut.WaitFeedback

open SampleSlots BootSampleNetwork WaitClock WaitState

noncomputable def run {p : ℕ} (L : Layout p) (v : Vec p) : ℕ → Vec p
  | 0 => v
  | k + 1 => step L (run L v k)

theorem run_wait {p : ℕ} (L : Layout p) (m k : ℕ) (v : Vec p) (hv : Waiting L (m + k) v) :
    Waiting L m (run L v k) := by
  induction k generalizing m with
  | zero => simpa [run] using hv
  | succ k ih =>
    have hv' : Waiting L ((m + 1) + k) v := by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hv
    exact advance L m _ (ih (m + 1) hv')

theorem run_terminal {p : ℕ} (L : Layout p) (m : ℕ) (v : Vec p) (hv : Waiting L m v) :
    CaptureReady L (run L v (m + 1)) :=
  terminate L _ (run_wait L 0 m v (by simpa using hv))

theorem run_high {p : ℕ} (L : Layout p) (v : Vec p) (k : ℕ) (i : Fin p)
    (hlo : 17 ≤ i.val) (hhi : i.val < NoPELayout.workStart L.base) : run L v k i = v i := by
  induction k with
  | zero => rfl
  | succ k ih => exact (step_high L _ i hlo hhi).trans ih

theorem simulation {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (hth : -1 ≤ (theta : ℝ) ∧ (theta : ℝ) ≤ 1)
    (initial : FeedbackPrefix.State (network L eps K c theta heps) t)
    (hh : EqualHeads L eps K c theta heps initial.caches) (m : ℕ) (v : Vec p) (hv : Waiting L m v)
    {a : ℝ} (ha : 0 < a) (he : initial.hidden = a • pair v) (k : ℕ) :
    k ≤ m + 1 → ∃ b : ℝ, 0 < b ∧
      (Prefill.continueRun (network L eps K c theta heps) initial k).hidden = b • pair (run L v k) ∧
      EqualHeads L eps K c theta heps (Prefill.continueRun (network L eps K c theta heps) initial k).caches := by
  induction k with
  | zero => intro _; exact ⟨a, ha, he, hh⟩
  | succ k ih =>
    intro hk
    obtain ⟨b, hp, heq, hc⟩ := ih (by omega)
    have hd : Waiting L (m - k) (run L v k) := run_wait L (m - k) k v (by convert hv using 1; omega)
    obtain ⟨d, hdpos, hout⟩ := WaitNetwork.pass_step L eps K c theta heps hK hth _ hc (m - k) _ hd hp
    refine ⟨d, hdpos, ?_, ?_⟩
    · rw [SampleFeedback.continue_hidden, heq]
      exact hout
    · rw [SampleFeedback.continue_cache]
      exact pass_heads L eps K c theta heps _ _ hc

/-- Exactly m doubling passes precede the terminating pass. The final C=1
is committed after that pass's readers; capture itself belongs to the next pass. -/
theorem terminal_physical {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (hth : -1 ≤ (theta : ℝ) ∧ (theta : ℝ) ≤ 1)
    (initial : FeedbackPrefix.State (network L eps K c theta heps) t)
    (hh : EqualHeads L eps K c theta heps initial.caches) (m : ℕ) (v : Vec p) (hv : Waiting L m v)
    {a : ℝ} (ha : 0 < a) (he : initial.hidden = a • pair v) :
    ∃ b : ℝ, 0 < b ∧
      (Prefill.continueRun (network L eps K c theta heps) initial (m + 1)).hidden = b • pair (run L v (m + 1)) ∧
      CaptureReady L (run L v (m + 1)) ∧
      (∀ i : Fin p, 17 ≤ i.val → i.val < NoPELayout.workStart L.base → run L v (m + 1) i = v i) := by
  obtain ⟨b, hb, heq, _⟩ := simulation L eps K c theta heps hK hth initial hh m v hv ha he (m + 1) (le_refl _)
  exact ⟨b, hb, heq, run_terminal L m v hv, run_high L v (m + 1)⟩

/-- Physical terminal flags are zero or the actual positive carrier. There is
no claim here of a carrier lower bound uniform over all histories. -/
theorem terminal_flags {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (hth : -1 ≤ (theta : ℝ) ∧ (theta : ℝ) ≤ 1)
    (initial : FeedbackPrefix.State (network L eps K c theta heps) t)
    (hh : EqualHeads L eps K c theta heps initial.caches) (m : ℕ) (v : Vec p) (hv : Waiting L m v)
    {a : ℝ} (ha : 0 < a) (he : initial.hidden = a • pair v) :
    ∃ b : ℝ, 0 < b ∧
      (Prefill.continueRun (network L eps K c theta heps) initial (m + 1)).hidden (.inl (reg L 9)) = b ∧
      (Prefill.continueRun (network L eps K c theta heps) initial (m + 1)).hidden (.inl (reg L 10)) = 0 ∧
      (Prefill.continueRun (network L eps K c theta heps) initial (m + 1)).hidden (.inl (reg L 11)) = 0 ∧
      (∀ i : Fin p, NoPELayout.workStart L.base ≤ i.val →
        (Prefill.continueRun (network L eps K c theta heps) initial (m + 1)).hidden (.inl i) = 0) := by
  obtain ⟨b, hb, heq, hr, _⟩ := terminal_physical L eps K c theta heps hK hth initial hh m v hv ha he
  refine ⟨b, hb, ?_, ?_, ?_, ?_⟩
  · rw [heq]
    change b * run L v (m + 1) (reg L 9) = b
    rw [hr.capture, mul_one]
  · rw [heq]
    change b * run L v (m + 1) (reg L 10) = 0
    rw [hr.waiting, mul_zero]
  · rw [heq]
    change b * run L v (m + 1) (reg L 11) = 0
    rw [hr.clock, mul_zero]
  · intro i hi
    rw [heq]
    change b * run L v (m + 1) i = 0
    rw [hr.clean i hi, mul_zero]

theorem generated_birth_zero {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (hth : -1 ≤ (theta : ℝ) ∧ (theta : ℝ) ≤ 1)
    (initial : FeedbackPrefix.State (network L eps K c theta heps) t)
    (hh : EqualHeads L eps K c theta heps initial.caches) (m : ℕ) (v : Vec p) (hv : Waiting L m v)
    {a : ℝ} (ha : 0 < a) (he : initial.hidden = a • pair v) (k : ℕ) (hk : k ≤ m) (head : Fin 2) :
    let s := Prefill.continueRun (network L eps K c theta heps) initial k
    let kv := (CausalNetwork.pass (network L eps K c theta heps) s.caches s.hidden).2.2.1 head (Fin.last (t + k))
    kv.key = 0 ∧ kv.value = 0 := by
  obtain ⟨b, hb, heq, hc⟩ := simulation L eps K c theta heps hK hth initial hh m v hv ha he k (by omega)
  have hd : Waiting L (m - k) (run L v k) := run_wait L (m - k) k v (by convert hv using 1; omega)
  dsimp only
  rw [heq]
  exact WaitNetwork.pass_birth_zero L eps K c theta heps hK _ hc _ hd.ready hb head

theorem old_frozen {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps)
    (initial : FeedbackPrefix.State (network L eps K c theta heps) t) (k : ℕ)
    (i : Fin (network L eps K c theta heps).length) (head : Fin 2) (j : Fin t) :
    CausalNetwork.cacheAt (network L eps K c theta heps)
      (Prefill.continueRun (network L eps K c theta heps) initial k).caches i head (j.castAdd k) =
        CausalNetwork.cacheAt (network L eps K c theta heps) initial.caches i head j :=
  SampleFeedback.old_frozen _ initial k i head j

end Coconut.WaitFeedback
