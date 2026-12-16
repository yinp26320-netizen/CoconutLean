import Coconut.DispatchMergeCompatible
import Coconut.DispatchMergeNetwork

/-! CAPTURE/RETURN keep their generated source semantics in the merged table.
The physical statement starts at this same network's actual second-reader
output. It does not assume that the readers are inactive, and does not assert
raw reachability of that output or identify it with an old network cache. -/
namespace Coconut.DispatchMergeFlow
open ReturnSlots

theorem compiled_active {p : ℕ} (L : Layout p) (theta : ℚ) (q : Fin 15)
    (k : Fin 2) (v : Vec p) (hv : WaitClock.Box v)
    (hr : Initialization.Ready (nl L).base v) (hh : v (SeedSlots.reg L.base 0) = 1)
    (hc : ReturnCommit.Stopped L v) (hd : v (PrepareSlots.pc (pl L) 4) = 0)
    (hf : ∀ j : Fin 2, v (ReturnOrdinary.flag L j) = if j = k then 1 else 0) :
    Groups.run (DispatchMergeCommit.groups L theta q) v = ReturnSource.target (pl L) k v := by
  rw [DispatchMergeCompatible.off L theta q v hv hr hh hd (Or.inl (hc 10 (by decide)))]
  exact ReturnCommit.compiled_active L theta k v hv hh hc hf

theorem active_pass {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (q : Fin 15)
    (heps : 0 < eps) (hK : 0 < K)
    (s : FeedbackPrefix.State (DispatchMergeNetwork.network L eps K c theta q heps) t)
    (k : Fin 2) (v : Vec p) (hv : WaitClock.Box v)
    (hr : Initialization.Ready (nl L).base v) (hh : v (SeedSlots.reg L.base 0) = 1)
    (hc : ReturnCommit.Stopped L v) (hd : v (PrepareSlots.pc (pl L) 4) = 0)
    (hf : ∀ j : Fin 2, v (ReturnOrdinary.flag L j) = if j = k then 1 else 0)
    {a : ℝ} (ha : 0 < a)
    (he : DispatchMergeNetwork.result L eps K c theta q heps s = a • pair v) :
    ∃ b : ℝ, 0 < b ∧
      (CausalNetwork.pass (DispatchMergeNetwork.network L eps K c theta q heps) s.caches s.hidden).1 =
        b • pair (ReturnSource.target (pl L) k v) := by
  rw [DispatchMergeNetwork.pass_tail,he]
  have hbpair := Groups.runBlocks_pair (by have := (nl L).base.room; omega) eps K heps hK
    (DispatchMergeCommit.groups L theta q) ha v
  have hb := Groups.runScale_pos eps K heps hK (DispatchMergeCommit.groups L theta q) ha v
  rw [compiled_active L theta q k v hv hr hh hc hd hf] at hbpair
  exact ⟨_,hb,hbpair⟩

end Coconut.DispatchMergeFlow
