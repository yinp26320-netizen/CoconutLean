import Coconut.NoPEInstalledFamily145

namespace Coconut.NoPEInstalledFamily145
open NoPEFamily145 NoPERecognition145
open G2DeployedParameters (gain)
open G2WaitCommit (Before fullRows)
open G2ExitCarrierBound (Legal)
open C7R9Tap (base)
open Groups (Group)
open F4UniformMomentRun

set_option maxRecDepth 20000
set_option maxHeartbeats 2300000
set_option quotPrecheck false

variable (s : Spec) (eps : ℚ) (he : 0 < eps) (S : Source)
  {r : ℕ} (old : List (Group (base (d s.J)) r))
local notation "X" => (s.design eps he).table S (s.next eps he S old)
local notation "K" => (gain eps : ℚ)

/-- Turn the loader induction's actual reached state into the input
accepted by Mounted.to_return, without introducing a second run. -/
theorem live_capture (a : Bool) (tail : List Bool) {i t j : ℕ}
    (pre : G5CompleteLoad.Prefix X (a::tail) t j)
    (live : G5FamilyLoad.live s eps he S old a tail i j) :
    ∃ x, Caller.Location (s.layout eps he S) (X).fit eps K he (X).fs
      (fullRows (X).ts (X).fit (X).pr (X).room) 0 (List.get (a::tail)) j x ∧
      G5FamilyLoad.Pending (P s.J) (Q s.J) (size s.J) (saved s.J)
        (X).p (X).schedule.sigma eps (List.get (a::tail)) i [] x ∧
      Before (X).ts (X).room (X).fit (X).pr eps K he (X).fs 0 (List.get (a::tail)) j ∧
      (∀ u, t+2 ≤ u → u < j →
        Legal (X).sample.base (X).fg (X).cm eps K he (X).fs 0 (List.get (a::tail)) 5 u) := by
  obtain ⟨x, here, pending⟩ := live
  refine ⟨x, here, pending, pre.early, ?_⟩
  intro u lo hi
  have h := pre.prior u lo hi
  dsimp only [G5CompleteLoad.legal] at h
  rw [G5FamilyLoad.bounded s eps he S old] at h
  exact h

#print axioms live_capture
end Coconut.NoPEInstalledFamily145
