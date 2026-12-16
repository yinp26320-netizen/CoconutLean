import Coconut.SeedNorm
import Coconut.ReaderScale

/-! Exact positive scales of the existing fixed seed network, derived
from its real reader blocks, ordinary groups and shared commit. -/
namespace Coconut.SeedScale

open SeedSlots WaitNorm ScaleProfile

set_option maxHeartbeats 1000000

noncomputable def passScale {p : ℕ} (L : Layout p) (eps K theta : ℚ) (a : ℝ) (v : Vec p) : ℝ :=
  Groups.runScale eps K (SeedCommit.groups L theta)
    (BosProtocol.gainScale eps K (BosProtocol.gainScale eps K a v) v) v

theorem passScale_pos {p : ℕ} (L : Layout p) (eps K theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    {a : ℝ} (ha : 0 < a) (v : Vec p) : 0 < passScale L eps K theta a v :=
  Groups.runScale_pos eps K heps hK _
    (BosProtocol.gainScale_pos heps hK (BosProtocol.gainScale_pos heps hK ha v) v) v

theorem pass_pair {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (past : CausalNetwork.Caches (SeedNetwork.network L eps K c theta heps) t)
    (hh : SeedNetwork.EqualHeads L eps K c theta heps past) (v : Vec p)
    (hr : Initialization.Ready (nl L).base v) (hc : v (SampleSlots.reg (sl L) 9) = 0)
    {a : ℝ} (ha : 0 < a) :
    (CausalNetwork.pass (SeedNetwork.network L eps K c theta heps) past (a • pair v)).1 =
      passScale L eps K theta a v • pair (Groups.run (SeedCommit.groups L theta) v) := by
  exact ReaderScale.tail_pair (sl L) eps K c heps hK (SeedCommit.groups L theta) past hh v hr hc ha

theorem pass_inverse {p m : ℕ} (L : Layout p) (eps K theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (v : Vec p) (hv : WaitState.Waiting (sl L) m v) (X : ℝ)
    (hn : squareSum v = X + (WaitProfile.initialOffset m : ℝ)) {a : ℝ} (ha : 0 < a) :
    (passScale L eps K theta a v)⁻¹ ^ 2 =
      evolve p eps K ((SeedNorm.rows (SeedNorm.body L theta).length m).map (row X)) (a⁻¹^2) := by
  rw [← SeedNorm.complete_trace L theta v hv X hn,evolve_append]
  simp only [evolve]
  rw [passScale,inverse_trace eps K heps hK _
    (BosProtocol.gainScale_pos heps hK (BosProtocol.gainScale_pos heps hK ha v) v),
    gain_inverse eps K heps hK (BosProtocol.gainScale_pos heps hK ha v),gain_inverse eps K heps hK ha]

noncomputable def runScale {p : ℕ} (L : Layout p) (eps K theta : ℚ) (a : ℝ) (v : Vec p) : ℕ → ℝ
  | 0 => a
  | k+1 => passScale L eps K theta (runScale L eps K theta a v k) (WaitFeedback.run (sl L) v k)

theorem runScale_pos {p : ℕ} (L : Layout p) (eps K theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    {a : ℝ} (ha : 0 < a) (v : Vec p) (k : ℕ) : 0 < runScale L eps K theta a v k := by
  induction k with
  | zero => exact ha
  | succ k ih => exact passScale_pos L eps K theta heps hK ih _

def runRows (N m : ℕ) : ℕ → List (ℚ × ℚ)
  | 0 => []
  | k+1 => runRows N m k ++ SeedNorm.rows N (m-k)

theorem runRows_length (N m k : ℕ) : (runRows N m k).length = k * (N+5) := by
  induction k with
  | zero => simp [runRows]
  | succ k ih => simp only [runRows,List.length_append,ih,SeedNorm.rows_length]; ring

theorem run_inverse {p m : ℕ} (L : Layout p) (eps K theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (v : Vec p) (hv : ReadyNetwork.Prepared (rl L) m v) {a : ℝ} (ha : 0 < a) (k : ℕ) (hk : k ≤ m+1) :
    (runScale L eps K theta a (ReadyReset.reset (rl L) v) k)⁻¹^2 =
      evolve p eps K ((runRows (SeedNorm.body L theta).length m k).map (row (base (rl L) v))) (a⁻¹^2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hw : WaitState.Waiting (sl L) (m-k) (WaitFeedback.run (sl L) (ReadyReset.reset (rl L) v) k) :=
      WaitFeedback.run_wait (sl L) (m-k) k _ (by rw [Nat.sub_add_cancel (by omega : k ≤ m)]; exact ReadyNetwork.prepared_waiting (rl L) m v hv)
    have hn := WaitProfile.run_norm (rl L) v hv k (by omega : k ≤ m)
    change squareSum (WaitFeedback.run (sl L) (ReadyReset.reset (rl L) v) k) = _ at hn
    rw [runScale,pass_inverse L eps K theta heps hK _ hw (base (rl L) v)
      (by simpa [WaitProfile.initialOffset] using hn) (runScale_pos L eps K theta heps hK ha _ k),
      ih (by omega),runRows,List.map_append,evolve_append]

end Coconut.SeedScale
