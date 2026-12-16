import Coconut.ReturnBudget

/-! Standard cached execution of the extended ordinary tail, with a single
Fend and two full POST-LNs per block. This is a tail component, not the old
two-reader network and not a raw-to-RETURN reachability theorem. -/
namespace Coconut.ReturnTail

open ReturnSlots ReturnCommit

def network {p : ℕ} (L : Layout p) (eps K theta : ℚ) (heps : 0 < eps) : CausalNetwork.Network p 2 p 2 :=
  BootNetwork.tail (nl L) eps K heps (groups L theta)

theorem fixed_depth {p : ℕ} (L : Layout p) (eps K theta : ℚ) (heps : 0 < eps) :
    (network L eps K theta heps).length = 8*width L+49 := by
  simp [network,BootNetwork.tail,fixed_groups]

theorem pass_active {p t : ℕ} (L : Layout p) (eps K theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (past : CausalNetwork.Caches (network L eps K theta heps) t) (k : Fin 2) (v : Vec p)
    (hv : WaitClock.Box v) (hh : v (SeedSlots.reg L.base 0) = 1) (hc : Stopped L v)
    (hf : ∀ j : Fin 2, v (ReturnOrdinary.flag L j) = if j = k then 1 else 0) {a : ℝ} (ha : 0 < a) :
    (CausalNetwork.pass (network L eps K theta heps) past (a • pair v)).1 =
      Groups.runScale eps K (groups L theta) a v • pair (ReturnSource.target (pl L) k v) := by
  change (CausalNetwork.pass (BootNetwork.tail (nl L) eps K heps (groups L theta)) past (a • pair v)).1 = _
  refine (BootNetwork.tail_pass (nl L) eps K heps (groups L theta) past (a • pair v)).trans ?_
  rw [Groups.runBlocks_pair (by have := (nl L).base.room; omega) eps K heps hK _ ha,
    compiled_active L theta k v hv hh hc hf]

theorem pass_budgeted {p t : ℕ} (L : Layout p) (eps theta : ℚ) (heps : 0 < eps)
    (past : CausalNetwork.Caches (network L eps (ReturnBudget.gain L theta eps) theta heps) t)
    (k : Fin 2) (v : Vec p) (hv : WaitClock.Box v) (hh : v (SeedSlots.reg L.base 0) = 1) (hc : Stopped L v)
    (hf : ∀ j : Fin 2, v (ReturnOrdinary.flag L j) = if j = k then 1 else 0)
    {a : ℝ} (ha : ScaleBounds.Invariant p (ReturnBudget.bound L theta : ℝ) a) :
    ∃ b : ℝ, 1/2 ≤ b ∧ b ≤ (p : ℝ) ∧
      (CausalNetwork.pass (network L eps (ReturnBudget.gain L theta eps) theta heps) past (a • pair v)).1 =
        b • pair (ReturnSource.target (pl L) k v) ∧
      WaitClock.Box (ReturnSource.target (pl L) k v) ∧
      Initialization.Ready (nl L).base (ReturnSource.target (pl L) k v) ∧
      WaitClock.Clean (sl L) (ReturnSource.target (pl L) k v) := by
  have hi := ReturnBudget.prefix_invariant L theta eps heps k v hv hh hc hf ha (groups L theta).length
  rw [List.take_length] at hi
  have hb := ReturnBudget.commit_bound L theta eps heps k v hv hh hc hf ha
  have hi1 : ScaleBounds.Invariant p 1 (Groups.runScale eps (ReturnBudget.gain L theta eps) (groups L theta) a v) := by
    refine ⟨hi.1,hi.2.1,?_⟩
    norm_num only [one_pow,mul_one]
    linarith
  have hp : 0 < p := by have := (nl L).base.room; omega
  have hs := (ScaleBounds.invariant_interval hp (by norm_num : (1 : ℝ) ≤ 1) hi1).2
  refine ⟨_,by simpa using hs.1,hs.2,pass_active L eps _ theta heps (ReturnBudget.gain_pos L theta eps heps) past k v hv hh hc hf ha.1,
    ReturnSource.target_box (pl L) k v hv,ReturnRows.target_ready (pl L) k v,ReturnSource.target_clean (pl L) k v⟩

theorem old_frozen {p t : ℕ} (L : Layout p) (eps K theta : ℚ) (heps : 0 < eps)
    (initial : FeedbackPrefix.State (network L eps K theta heps) t) (k : ℕ)
    (i : Fin (network L eps K theta heps).length) (head : Fin 2) (j : Fin t) :
    CausalNetwork.cacheAt (network L eps K theta heps)
      (Prefill.continueRun (network L eps K theta heps) initial k).caches i head (j.castAdd k) =
        CausalNetwork.cacheAt (network L eps K theta heps) initial.caches i head j :=
  SampleFeedback.old_frozen _ initial k i head j

def examplePrepare : PrepareSlots.Layout 400 where
  base := {
    base := {
      base := {
        base := {
          base := {
            reader := { base := ⟨by decide, 20, by decide⟩, room := by decide }
            states := 1
            controls := 15
            controls_ge := by decide
            room := by decide }
          digitalCount := 3
          digital_ge := by decide
          shadowCount := 6
          analogCount := 40
          analog_ge := by decide
          room := by decide }
        controls_ge := by decide
        work_ge := by decide }
      room := by decide }
    room := by decide }
  controls := by decide
  shadows := rfl
  room := by decide
def exampleLayout : Layout 400 := ⟨⟨examplePrepare,by decide⟩,by decide⟩

theorem example_sizes (eps K theta : ℚ) (heps : 0 < eps) :
    (network exampleLayout eps K theta heps).length = 761 ∧
    Fintype.card (Fin 400 ⊕ Fin 400) = 800 ∧ Fintype.card (Hidden 400 2) = 802 := by
  refine ⟨?_,by simp,by simp [Hidden]⟩
  rw [fixed_depth]
  rfl

end Coconut.ReturnTail
