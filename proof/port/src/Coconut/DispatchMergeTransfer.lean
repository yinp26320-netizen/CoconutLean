import Coconut.DispatchMergePhysical

/-! Scale transfer for an actual pass of the merged network. Logical
profiles are proof witnesses only: the runtime still stores hidden/cache.
Normalized carriers identify the true output scale; neither a compiler
correctness field nor a scale chosen outside the network is assumed. -/
namespace Coconut.DispatchMergeTransfer
open ReturnSlots DispatchMergeBudget ScaleBounds

theorem passScale_pos {p : ℕ} (L : Layout p) (eps K theta : ℚ) (q : Fin 15)
    (heps : 0 < eps) (hK : 0 < K) {a : ℝ} (ha : 0 < a) (v : Vec p) :
    0 < DispatchMergePhysical.passScale L eps K theta q a v :=
  Groups.runScale_pos eps K heps hK _
    (BosProtocol.gainScale_pos heps hK (BosProtocol.gainScale_pos heps hK ha v) v) v

theorem pass_commit {p : ℕ} (L : Layout p) (theta eps : ℚ) (q : Fin 15) (heps : 0 < eps)
    (v : Vec p) (hv : WaitClock.Box v) (hh : v (SeedSlots.reg L.base 0) = 1)
    (hw : WaitClock.Box (Groups.run (DispatchMergeCommit.groups L theta q) v))
    {a : ℝ} (ha : Invariant p (bound L theta q : ℝ) a) :
    (DispatchMergePhysical.passScale L eps (gain L theta eps q) theta q a v)⁻¹^2 ≤ 2 :=
  commit_bound L theta eps q heps v hv hh hw
    (DispatchMergePhysical.tail_entry L theta eps q heps v hv hh ha)

theorem actual_transfer {p t : ℕ} (L : Layout p) (eps c theta : ℚ) (q : Fin 15) (heps : 0 < eps)
    (past : CausalNetwork.Caches (DispatchMergeNetwork.network L eps (gain L theta eps q) c theta q heps) t)
    (hhist : DispatchMergeNetwork.EqualHeads L eps (gain L theta eps q) c theta q heps past)
    (v w : Vec p) (hv : WaitClock.Box v) (hr : Initialization.Ready (nl L).base v)
    (hh : v (SeedSlots.reg L.base 0) = 1) (hC : v (SeedSlots.reg L.base 9) = 0)
    (hw : WaitClock.Box w) (hwh : w (SeedSlots.reg L.base 0) = 1)
    {a b : ℝ} (ha : Invariant p (bound L theta q : ℝ) a)
    (hout : (CausalNetwork.pass (DispatchMergeNetwork.network L eps (gain L theta eps q) c theta q heps)
      past (a • pair v)).1 = b • pair w) :
    Invariant p (bound L theta q : ℝ) b ∧ b⁻¹^2 ≤ 2 ∧ 1/2 ≤ b ∧ b ≤ (p : ℝ) := by
  have he := DispatchMergePhysical.pass_pair L eps (gain L theta eps q) c theta q heps
    (gain_pos L theta eps q heps) past hhist v hr hC ha.1
  have hg : Groups.run (DispatchMergeCommit.groups L theta q) v (SeedSlots.reg L.base 0) = 1 := by
    simpa only [List.take_length] using (prefix_carrier L theta q v
      (DispatchMergeCommit.groups L theta q).length).trans hh
  have hab := SeedPassBudget.same_scale (SeedSlots.reg L.base 0) _ w hg hwh _ b (he.symm.trans hout)
  have hvw := SeedPassBudget.same_vector (Groups.run (DispatchMergeCommit.groups L theta q) v) w
    (passScale_pos L eps (gain L theta eps q) theta q heps (gain_pos L theta eps q heps) ha.1 v)
    (by simpa only [hab] using he.symm.trans hout)
  have hb := pass_commit L theta eps q heps v hv hh (by rwa [hvw]) ha
  have hi := DispatchMergePhysical.pass_invariant L theta eps q heps v hv hh ha
  have hint := DispatchMergePhysical.pass_interval L theta eps q heps v hv hh (by rwa [hvw]) ha
  simpa only [hab] using And.intro hi (And.intro hb hint)

end Coconut.DispatchMergeTransfer
