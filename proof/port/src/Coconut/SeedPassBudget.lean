import Coconut.SeedBudget

/-! The fixed budget is connected to the two actual inactive readers and
all ordinary groups of the unchanged seed network, with its full caches. -/
namespace Coconut.SeedPassBudget

open SeedSlots SeedBudget ScaleBounds

set_option maxHeartbeats 800000

theorem one_hidden {p H d r t : ℕ} (bs : CausalNetwork.Network p H d r) (s : FeedbackPrefix.State bs t) :
    (Prefill.continueRun bs s 1).hidden = (CausalNetwork.pass bs s.caches s.hidden).1 := rfl

theorem reader_invariant {p : ℕ} (L : Layout p) (theta eps : ℚ) (heps : 0 < eps)
    (v : Vec p) (hv : WaitClock.Box v) (hh : v (reg L 0) = 1)
    {a : ℝ} (ha : Invariant p (bound L theta : ℝ) a) :
    Invariant p (bound L theta : ℝ) (BosProtocol.gainScale eps (gain L theta eps) a v) := by
  let g : Groups.Group p 0 := ⟨1,0,0⟩
  have hg : Groups.eval g v = v := BosProtocol.source_identity v
  have hb : Bounded (bound L theta : ℝ) v := by simpa using! prefix_bound L theta v hv 0
  have he := ScaleBudget.next_invariant (by have := (nl L).base.room; omega) (bound_one L theta) heps g (reg L 0) v hb
    (by rwa [hg]) (by rwa [hg]) ha
  simpa only [g,nextScale,BosProtocol.source_identity,BosProtocol.gainScale] using! he

theorem tail_entry {p : ℕ} (L : Layout p) (theta eps : ℚ) (heps : 0 < eps)
    (v : Vec p) (hv : WaitClock.Box v) (hh : v (reg L 0) = 1)
    {a : ℝ} (ha : Invariant p (bound L theta : ℝ) a) :
    Invariant p (bound L theta : ℝ)
      (BosProtocol.gainScale eps (gain L theta eps) (BosProtocol.gainScale eps (gain L theta eps) a v) v) :=
  reader_invariant L theta eps heps v hv hh (reader_invariant L theta eps heps v hv hh ha)

theorem pass_invariant {p : ℕ} (L : Layout p) (theta eps : ℚ) (heps : 0 < eps)
    (v : Vec p) (hv : WaitClock.Box v) (hr : Initialization.Ready (nl L).base v) (hh : v (reg L 0) = 1)
    {a : ℝ} (ha : Invariant p (bound L theta : ℝ) a) :
    Invariant p (bound L theta : ℝ) (SeedScale.passScale L eps (gain L theta eps) theta a v) := by
  simpa only [List.take_length,SeedScale.passScale] using
    prefix_invariant L theta eps heps v hv hr hh (tail_entry L theta eps heps v hv hh ha) (SeedCommit.groups L theta).length

theorem pass_commit {p : ℕ} (L : Layout p) (theta eps : ℚ) (heps : 0 < eps)
    (v : Vec p) (hv : WaitClock.Box v) (hr : Initialization.Ready (nl L).base v) (hh : v (reg L 0) = 1)
    (hw : WaitClock.Box (Groups.run (SeedCommit.groups L theta) v))
    {a : ℝ} (ha : Invariant p (bound L theta : ℝ) a) :
    (SeedScale.passScale L eps (gain L theta eps) theta a v)⁻¹^2 ≤ 2 :=
  commit_bound L theta eps heps v hv hr hh hw (tail_entry L theta eps heps v hv hh ha)

theorem pass_interval {p : ℕ} (L : Layout p) (theta eps : ℚ) (heps : 0 < eps)
    (v : Vec p) (hv : WaitClock.Box v) (hr : Initialization.Ready (nl L).base v) (hh : v (reg L 0) = 1)
    (hw : WaitClock.Box (Groups.run (SeedCommit.groups L theta) v))
    {a : ℝ} (ha : Invariant p (bound L theta : ℝ) a) :
    1/2 ≤ SeedScale.passScale L eps (gain L theta eps) theta a v ∧
    SeedScale.passScale L eps (gain L theta eps) theta a v ≤ (p : ℝ) := by
  have hi := pass_invariant L theta eps heps v hv hr hh ha
  have hc := pass_commit L theta eps heps v hv hr hh hw ha
  have h := invariant_interval (by have := (nl L).base.room; omega) (R := 1) (by norm_num)
    (show Invariant p 1 _ from ⟨hi.1,hi.2.1,by norm_num only [one_pow,mul_one]; linarith⟩)
  simpa using h.2

theorem same_scale {p : ℕ} (i : Fin p) (v w : Vec p) (hv : v i = 1) (hw : w i = 1) (a b : ℝ)
    (he : a • pair v = b • pair w) : a = b := by
  have h := congrFun he (Sum.inl i)
  simpa [Pi.smul_apply,smul_eq_mul,hv,hw] using h

theorem same_vector {p : ℕ} (v w : Vec p) {a : ℝ} (ha : 0 < a)
    (he : a • pair v = a • pair w) : v = w := by
  funext i
  have h := congrFun he (Sum.inl i)
  change a*v i = a*w i at h
  exact (mul_left_cancel₀ (ne_of_gt ha)) h

/-- Already proved normalized output profiles identify the actual group result;
no compiler or next-scale correctness is assumed here. -/
theorem actual_transfer {p t : ℕ} (L : Layout p) (eps c theta : ℚ) (heps : 0 < eps)
    (past : CausalNetwork.Caches (SeedNetwork.network L eps (gain L theta eps) c theta heps) t)
    (hhist : SeedNetwork.EqualHeads L eps (gain L theta eps) c theta heps past)
    (v w : Vec p) (hv : WaitClock.Box v) (hr : Initialization.Ready (nl L).base v)
    (hh : v (reg L 0) = 1) (hC : v (reg L 9) = 0) (hw : WaitClock.Box w) (hwh : w (reg L 0) = 1)
    {a b : ℝ} (ha : Invariant p (bound L theta : ℝ) a)
    (hout : (CausalNetwork.pass (SeedNetwork.network L eps (gain L theta eps) c theta heps) past (a • pair v)).1 = b • pair w) :
    Invariant p (bound L theta : ℝ) b ∧ b⁻¹^2 ≤ 2 ∧ 1/2 ≤ b := by
  have he := SeedScale.pass_pair L eps (gain L theta eps) c theta heps (gain_pos L theta eps heps) past hhist v hr hC ha.1
  have hg : Groups.run (SeedCommit.groups L theta) v (reg L 0) = 1 := (SeedInitialized.groups_low L theta v hr 0 (by decide)).trans hh
  have hab := same_scale (reg L 0) _ w hg hwh _ b (he.symm.trans hout)
  have hvw := same_vector (Groups.run (SeedCommit.groups L theta) v) w
    (SeedScale.passScale_pos L eps (gain L theta eps) theta heps (gain_pos L theta eps heps) ha.1 v)
    (by simpa only [hab] using he.symm.trans hout)
  have hb := pass_commit L theta eps heps v hv hr hh (by rwa [hvw]) ha
  have hi := pass_invariant L theta eps heps v hv hr hh ha
  have hl := (pass_interval L theta eps heps v hv hr hh (by rwa [hvw]) ha).1
  simpa only [hab] using And.intro hi (And.intro hb hl)

end Coconut.SeedPassBudget
