import Coconut.ReturnBounds
import Coconut.ReturnTrajectory

/-! The new gain is used throughout both readers and the actual new tail.
No gain or scale from an old network trajectory is identified with this one. -/
namespace Coconut.ReturnPhysical

open ReturnSlots ReturnBudget ScaleBounds
set_option maxHeartbeats 1000000

noncomputable def passScale {p : ℕ} (L : Layout p) (eps K theta : ℚ) (a : ℝ) (v : Vec p) : ℝ :=
  Groups.runScale eps K (ReturnCommit.groups L theta)
    (BosProtocol.gainScale eps K (BosProtocol.gainScale eps K a v) v) v

theorem passScale_pos {p : ℕ} (L : Layout p) (eps K theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    {a : ℝ} (ha : 0 < a) (v : Vec p) : 0 < passScale L eps K theta a v :=
  Groups.runScale_pos eps K heps hK _
    (BosProtocol.gainScale_pos heps hK (BosProtocol.gainScale_pos heps hK ha v) v) v

theorem pass_pair {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (past : CausalNetwork.Caches (ReturnNetwork.network L eps K c theta heps) t)
    (hh : ReturnNetwork.EqualHeads L eps K c theta heps past) (v : Vec p)
    (hr : Initialization.Ready (nl L).base v) (hc : v (SampleSlots.reg (sl L) 9) = 0)
    {a : ℝ} (ha : 0 < a) :
    (CausalNetwork.pass (ReturnNetwork.network L eps K c theta heps) past (a • pair v)).1 =
      passScale L eps K theta a v • pair (Groups.run (ReturnCommit.groups L theta) v) := by
  exact ReaderScale.tail_pair (sl L) eps K c heps hK (ReturnCommit.groups L theta) past hh v hr hc ha

theorem reader_invariant {p : ℕ} (L : Layout p) (theta eps : ℚ) (heps : 0 < eps)
    (v : Vec p) (hv : WaitClock.Box v) (hh : v (SeedSlots.reg L.base 0) = 1)
    {a : ℝ} (ha : Invariant p (bound L theta : ℝ) a) :
    Invariant p (bound L theta : ℝ) (BosProtocol.gainScale eps (gain L theta eps) a v) := by
  let g : Groups.Group p 0 := ⟨1,0,0⟩
  have hg : Groups.eval g v = v := BosProtocol.source_identity v
  have hb : Bounded (bound L theta : ℝ) v := by simpa using! ReturnBounds.prefix_bound L theta v hv 0
  have he := ScaleBudget.next_invariant (by have := (nl L).base.room; omega) (bound_one L theta) heps g (SeedSlots.reg L.base 0) v hb
    (by rwa [hg]) (by rwa [hg]) ha
  simpa only [g,nextScale,BosProtocol.source_identity,BosProtocol.gainScale] using! he

theorem tail_entry {p : ℕ} (L : Layout p) (theta eps : ℚ) (heps : 0 < eps)
    (v : Vec p) (hv : WaitClock.Box v) (hh : v (SeedSlots.reg L.base 0) = 1)
    {a : ℝ} (ha : Invariant p (bound L theta : ℝ) a) :
    Invariant p (bound L theta : ℝ)
      (BosProtocol.gainScale eps (gain L theta eps) (BosProtocol.gainScale eps (gain L theta eps) a v) v) :=
  reader_invariant L theta eps heps v hv hh (reader_invariant L theta eps heps v hv hh ha)

theorem pass_invariant {p : ℕ} (L : Layout p) (theta eps : ℚ) (heps : 0 < eps)
    (v : Vec p) (hv : WaitClock.Box v) (hr : Initialization.Ready (nl L).base v) (hh : v (SeedSlots.reg L.base 0) = 1)
    {a : ℝ} (ha : Invariant p (bound L theta : ℝ) a) :
    Invariant p (bound L theta : ℝ) (passScale L eps (gain L theta eps) theta a v) := by
  simpa only [List.take_length,passScale] using
    ReturnBounds.prefix_invariant L theta eps heps v hv hr hh (tail_entry L theta eps heps v hv hh ha) (ReturnCommit.groups L theta).length

theorem pass_commit {p : ℕ} (L : Layout p) (theta eps : ℚ) (heps : 0 < eps)
    (v : Vec p) (hv : WaitClock.Box v) (hr : Initialization.Ready (nl L).base v) (hh : v (SeedSlots.reg L.base 0) = 1)
    (hw : WaitClock.Box (Groups.run (ReturnCommit.groups L theta) v))
    {a : ℝ} (ha : Invariant p (bound L theta : ℝ) a) :
    (passScale L eps (gain L theta eps) theta a v)⁻¹^2 ≤ 2 :=
  ReturnBounds.commit_bound L theta eps heps v hv hr hh hw (tail_entry L theta eps heps v hv hh ha)

theorem pass_interval {p : ℕ} (L : Layout p) (theta eps : ℚ) (heps : 0 < eps)
    (v : Vec p) (hv : WaitClock.Box v) (hr : Initialization.Ready (nl L).base v) (hh : v (SeedSlots.reg L.base 0) = 1)
    (hw : WaitClock.Box (Groups.run (ReturnCommit.groups L theta) v))
    {a : ℝ} (ha : Invariant p (bound L theta : ℝ) a) :
    1/2 ≤ passScale L eps (gain L theta eps) theta a v ∧
    passScale L eps (gain L theta eps) theta a v ≤ (p : ℝ) := by
  have hi := pass_invariant L theta eps heps v hv hr hh ha
  have hc := pass_commit L theta eps heps v hv hr hh hw ha
  have h := invariant_interval (by have := (nl L).base.room; omega) (R := 1) (by norm_num)
    (show Invariant p 1 _ from ⟨hi.1,hi.2.1,by norm_num only [one_pow,mul_one]; linarith⟩)
  simpa using h.2

/-- Already proved normalized output profiles identify the actual group result;
no compiler or next-scale correctness is assumed here. -/
theorem actual_transfer {p t : ℕ} (L : Layout p) (eps c theta : ℚ) (heps : 0 < eps)
    (past : CausalNetwork.Caches (ReturnNetwork.network L eps (gain L theta eps) c theta heps) t)
    (hhist : ReturnNetwork.EqualHeads L eps (gain L theta eps) c theta heps past)
    (v w : Vec p) (hv : WaitClock.Box v) (hr : Initialization.Ready (nl L).base v)
    (hh : v (SeedSlots.reg L.base 0) = 1) (hC : v (SeedSlots.reg L.base 9) = 0) (hw : WaitClock.Box w) (hwh : w (SeedSlots.reg L.base 0) = 1)
    {a b : ℝ} (ha : Invariant p (bound L theta : ℝ) a)
    (hout : (CausalNetwork.pass (ReturnNetwork.network L eps (gain L theta eps) c theta heps) past (a • pair v)).1 = b • pair w) :
    Invariant p (bound L theta : ℝ) b ∧ b⁻¹^2 ≤ 2 ∧ 1/2 ≤ b := by
  have he := pass_pair L eps (gain L theta eps) c theta heps (gain_pos L theta eps heps) past hhist v hr hC ha.1
  have hg : Groups.run (ReturnCommit.groups L theta) v (SeedSlots.reg L.base 0) = 1 := (ReturnInitialized.groups_low L theta v hr 0 (by decide)).trans hh
  have hab := SeedPassBudget.same_scale (SeedSlots.reg L.base 0) _ w hg hwh _ b (he.symm.trans hout)
  have hvw := SeedPassBudget.same_vector (Groups.run (ReturnCommit.groups L theta) v) w
    (passScale_pos L eps (gain L theta eps) theta heps (gain_pos L theta eps heps) ha.1 v)
    (by simpa only [hab] using he.symm.trans hout)
  have hb := pass_commit L theta eps heps v hv hr hh (by rwa [hvw]) ha
  have hi := pass_invariant L theta eps heps v hv hr hh ha
  have hl := (pass_interval L theta eps heps v hv hr hh (by rwa [hvw]) ha).1
  simpa only [hab] using And.intro hi (And.intro hb hl)

end Coconut.ReturnPhysical
