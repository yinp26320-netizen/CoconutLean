import Coconut.DispatchMergeBudget
import Coconut.DispatchMergeNetwork

/-! Full-pass scale budgets use this network's new fixed gain. Two inactive
real readers precede the actual merged tail; no old-network scale is reused.
Initial invariant hypotheses here are local; raw reachability remains separate. -/
namespace Coconut.DispatchMergePhysical
open ReturnSlots DispatchMergeBudget ScaleBounds

noncomputable def passScale {p : ℕ} (L : Layout p) (eps K theta : ℚ) (q : Fin 15) (a : ℝ) (v : Vec p) :=
  Groups.runScale eps K (DispatchMergeCommit.groups L theta q)
    (BosProtocol.gainScale eps K (BosProtocol.gainScale eps K a v) v) v

theorem reader_invariant {p : ℕ} (L : Layout p) (theta eps : ℚ) (q : Fin 15) (heps : 0 < eps)
    (v : Vec p) (hv : WaitClock.Box v) (hh : v (SeedSlots.reg L.base 0) = 1)
    {a : ℝ} (ha : Invariant p (bound L theta q : ℝ) a) :
    Invariant p (bound L theta q : ℝ) (BosProtocol.gainScale eps (gain L theta eps q) a v) := by
  let g : Groups.Group p 0 := ⟨1,0,0⟩
  have hg : Groups.eval g v = v := BosProtocol.source_identity v
  have hb : Bounded (bound L theta q : ℝ) v := by simpa using! prefix_bound L theta q v hv 0
  have he := ScaleBudget.next_invariant (by have := (nl L).base.room; omega) (bound_one L theta q) heps g
    (SeedSlots.reg L.base 0) v hb (by rwa [hg]) (by rwa [hg]) ha
  simpa only [g,nextScale,BosProtocol.source_identity,BosProtocol.gainScale] using! he

theorem tail_entry {p : ℕ} (L : Layout p) (theta eps : ℚ) (q : Fin 15) (heps : 0 < eps)
    (v : Vec p) (hv : WaitClock.Box v) (hh : v (SeedSlots.reg L.base 0) = 1)
    {a : ℝ} (ha : Invariant p (bound L theta q : ℝ) a) :
    Invariant p (bound L theta q : ℝ)
      (BosProtocol.gainScale eps (gain L theta eps q) (BosProtocol.gainScale eps (gain L theta eps q) a v) v) :=
  reader_invariant L theta eps q heps v hv hh (reader_invariant L theta eps q heps v hv hh ha)

theorem pass_pair {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15)
    (heps : 0 < eps) (hK : 0 < K)
    (past : CausalNetwork.Caches (DispatchMergeNetwork.network L eps K c theta q heps) t)
    (hhist : DispatchMergeNetwork.EqualHeads L eps K c theta q heps past) (v : Vec p)
    (hr : Initialization.Ready (nl L).base v) (hC : v (SampleSlots.reg (sl L) 9) = 0)
    {a : ℝ} (ha : 0 < a) :
    (CausalNetwork.pass (DispatchMergeNetwork.network L eps K c theta q heps) past (a • pair v)).1 =
      passScale L eps K theta q a v • pair (Groups.run (DispatchMergeCommit.groups L theta q) v) :=
  ReaderScale.tail_pair (sl L) eps K c heps hK (DispatchMergeCommit.groups L theta q) past hhist v hr hC ha

theorem pass_invariant {p : ℕ} (L : Layout p) (theta eps : ℚ) (q : Fin 15) (heps : 0 < eps)
    (v : Vec p) (hv : WaitClock.Box v) (hh : v (SeedSlots.reg L.base 0) = 1)
    {a : ℝ} (ha : Invariant p (bound L theta q : ℝ) a) :
    Invariant p (bound L theta q : ℝ) (passScale L eps (gain L theta eps q) theta q a v) := by
  simpa only [List.take_length,passScale] using prefix_invariant L theta eps q heps v hv hh
    (tail_entry L theta eps q heps v hv hh ha) (DispatchMergeCommit.groups L theta q).length

theorem pass_interval {p : ℕ} (L : Layout p) (theta eps : ℚ) (q : Fin 15) (heps : 0 < eps)
    (v : Vec p) (hv : WaitClock.Box v) (hh : v (SeedSlots.reg L.base 0) = 1)
    (hw : WaitClock.Box (Groups.run (DispatchMergeCommit.groups L theta q) v))
    {a : ℝ} (ha : Invariant p (bound L theta q : ℝ) a) :
    1/2 ≤ passScale L eps (gain L theta eps q) theta q a v ∧
      passScale L eps (gain L theta eps q) theta q a v ≤ (p : ℝ) := by
  exact commit_interval L theta eps q heps v hv hh hw (tail_entry L theta eps q heps v hv hh ha)

theorem dispatch_budgeted {p t : ℕ} (L : Layout p) (eps c theta : ℚ) (q : Fin 15) (heps : 0 < eps)
    (past : CausalNetwork.Caches (DispatchMergeNetwork.network L eps (gain L theta eps q) c theta q heps) t)
    (hhist : DispatchMergeNetwork.EqualHeads L eps (gain L theta eps q) c theta q heps past)
    (v : Vec p) (hv : WaitClock.Box v) (hr : Initialization.Ready (nl L).base v)
    (hh : v (SeedSlots.reg L.base 0) = 1) (hC : v (SampleSlots.reg (sl L) 9) = 0)
    (hs : ReturnCommit.Stopped L v) (hp : v (PrepareSlots.pc (pl L) 4) = 1)
    (hd : v (NoPELayout.dret (nl L)) = Stack.encode PrepareSlots.returnWord)
    {a : ℝ} (ha : Invariant p (bound L theta q : ℝ) a) :
    ∃ b : ℝ, Invariant p (bound L theta q : ℝ) b ∧ 1/2 ≤ b ∧ b ≤ (p : ℝ) ∧
      (CausalNetwork.pass (DispatchMergeNetwork.network L eps (gain L theta eps q) c theta q heps) past (a • pair v)).1 =
        b • pair (DispatchSource.target L 3 q v) ∧ DispatchSource.target L 3 q v (NoPELayout.dret (nl L)) = 0 := by
  have hg := DispatchMergeCommit.compiled_dispatch L theta q v hh hs hp hd
  have hbox : WaitClock.Box (Groups.run (DispatchMergeCommit.groups L theta q) v) := by
    rw [hg]; exact DispatchSource.target_box L 3 q [] v hv hh hd
  have hint := pass_interval L theta eps q heps v hv hh hbox ha
  refine ⟨_,pass_invariant L theta eps q heps v hv hh ha,hint.1,hint.2,?_,?_⟩
  · rw [pass_pair L eps _ c theta q heps (gain_pos L theta eps q heps) past hhist v hr hC ha.1,hg]
  · exact DispatchSource.pop L 3 q [] v hh hd

end Coconut.DispatchMergePhysical
