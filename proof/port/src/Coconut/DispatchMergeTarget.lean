import Coconut.DispatchSource

/-! The literal dispatch target reads only persistent source coordinates.
This small frame lemma avoids unfolding any large generated group table. -/
namespace Coconut.DispatchMergeTarget
open ReturnSlots

theorem congr {p : ℕ} (L : Layout p) (q : Fin 15) (v w : Vec p)
    (he : ∀ i : Fin p, i.val < width L → v i = w i) :
    DispatchSource.target L 3 q v = DispatchSource.target L 3 q w := by
  have hh := he (DispatchSource.carrier L) (SeedSlots.reg_before L.base 0)
  have hd := he (DispatchSource.dret L) (DispatchSource.dret_before L)
  funext i
  simp only [DispatchSource.target]
  split_ifs with hi hret hc hq
  · rfl
  · rw [hh,hd]
  · exact hh
  · rfl
  · exact he i (by omega)

end Coconut.DispatchMergeTarget
