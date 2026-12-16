import Coconut.SeedWork
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Exact sums of squares of the complete logical vector during canonical
WAIT. These quantities are not the default norm on a function space. -/
namespace Coconut.WaitNorm

open scoped BigOperators
open SampleSlots ReadySlots WaitClock

noncomputable def squareSum {p : ℕ} (v : Vec p) : ℝ := ∑ i, v i ^ 2
noncomputable def saved {p : ℕ} (L : ReadySlots.Layout p) (v : Vec p) : ℝ :=
  ∑ i, if Shadow L i then v i ^ 2 else 0
noncomputable def base {p : ℕ} (L : ReadySlots.Layout p) (v : Vec p) : ℝ :=
  4 + saved L v + v (qprep L) ^ 2

theorem squareSum_update {p : ℕ} (v : Vec p) (i : Fin p) (a : ℝ) :
    squareSum (Function.update v i a) = squareSum v - v i ^ 2 + a ^ 2 := by
  have he : (fun j => Function.update v i a j ^ 2) = Function.update (fun j => v j ^ 2) i (a ^ 2) := by
    funext j; simp only [Function.update_apply]; split_ifs <;> rfl
  rw [squareSum, he, Finset.sum_update_of_mem (Finset.mem_univ i)]
  have h := Finset.sum_erase_add (Finset.univ : Finset (Fin p)) (fun j => v j ^ 2) (Finset.mem_univ i)
  rw [Finset.sdiff_singleton_eq_erase]
  unfold squareSum
  rw [← h]
  ring

theorem reset_squareSum {p : ℕ} (L : ReadySlots.Layout p) (v : Vec p) (hh : v (reg L.base 0) = 1) :
    squareSum (ReadyReset.reset L v) = base L v + v (seedprep L) ^ 2 := by
  have term (i : Fin p) : ReadyReset.reset L v i ^ 2 =
      (if Shadow L i then v i ^ 2 else 0) + (if i = capture L then 1 else 0) +
      (if i = reg L.base 0 then 1 else 0) + (if i = reg L.base 6 then 1 else 0) +
      (if i = reg L.base 10 then 1 else 0) + (if i = reg L.base 8 then v (qprep L) ^ 2 else 0) +
      (if i = reg L.base 11 then v (seedprep L) ^ 2 else 0) := by
    have hn (j : Fin 17) : capture L ≠ reg L.base j := (reg_ne_control L j _).symm
    by_cases hs : Shadow L i
    · have hr (j : Fin 17) : i ≠ reg L.base j := by intro he; subst i; exact reg_not_shadow L j hs
      have hc : i ≠ capture L := by intro he; subst i; exact control_not_shadow L _ hs
      simp [ReadyReset.reset, hs, hr, hc]
    · by_cases hc : i = capture L
      · subst i; simp [ReadyReset.reset, hs, hn, hh]
      · by_cases h0 : i = reg L.base 0 <;> by_cases h6 : i = reg L.base 6 <;>
          by_cases h10 : i = reg L.base 10 <;> by_cases h8 : i = reg L.base 8 <;>
          by_cases h11 : i = reg L.base 11 <;> simp_all [ReadyReset.reset]
  simp only [squareSum, term, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  unfold base saved
  ring

theorem clock12_update {p : ℕ} (L : SampleSlots.Layout p) (v : Vec p) :
    BootTransition.clock12 L.base v = Function.update (Function.update v (reg L 12) (z1 L v)) (reg L 13) (z2 L v) := by
  funext i
  change (if i = reg L 12 then z1 L v else if i = reg L 13 then z2 L v else v i) = _
  by_cases h12 : i = reg L 12 <;> by_cases h13 : i = reg L 13 <;> simp_all

theorem clocked_update {p : ℕ} (L : SampleSlots.Layout p) (v : Vec p) :
    clocked L v = Function.update (Function.update (Function.update v (reg L 12) (z1 L v)) (reg L 13) (z2 L v)) (reg L 14) (next L v) := by
  funext i
  by_cases h12 : i = reg L 12 <;> by_cases h13 : i = reg L 13 <;> by_cases h14 : i = reg L 14 <;> simp_all [clocked]

theorem clock12_squareSum {p : ℕ} (L : SampleSlots.Layout p) (v : Vec p)
    (h12 : v (reg L 12) = 0) (h13 : v (reg L 13) = 0) :
    squareSum (BootTransition.clock12 L.base v) = squareSum v + z1 L v ^ 2 + z2 L v ^ 2 := by
  rw [clock12_update, squareSum_update, squareSum_update]
  simp [h12,h13]

theorem clocked_squareSum {p : ℕ} (L : SampleSlots.Layout p) (v : Vec p)
    (h12 : v (reg L 12) = 0) (h13 : v (reg L 13) = 0) (h14 : v (reg L 14) = 0) :
    squareSum (clocked L v) = squareSum v + z1 L v ^ 2 + z2 L v ^ 2 + next L v ^ 2 := by
  rw [clocked_update, squareSum_update, squareSum_update, squareSum_update]
  simp [h12,h13,h14]

theorem step_update {p : ℕ} (L : SampleSlots.Layout p) (v : Vec p) (hv : WaitState.Boundary L v) :
    step L v = Function.update (Function.update (Function.update v (reg L 10) (v (reg L 10) - z1 L v + z2 L v))
      (reg L 9) (v (reg L 9) + z1 L v - z2 L v)) (reg L 11) (next L v) := by
  funext i
  by_cases hw : NoPELayout.workStart L.base ≤ i.val
  · have hn (j : Fin 17) : i ≠ reg L j := by intro he; subst i; exact Nat.not_le_of_lt (reg_before L j) hw
    simp [step, hw, hn, hv.clean i hw]
  · by_cases h10 : i = reg L 10 <;> by_cases h9 : i = reg L 9 <;> by_cases h11 : i = reg L 11
    all_goals by_cases h12 : i = reg L 12 <;> by_cases h13 : i = reg L 13 <;> by_cases h14 : i = reg L 14
    all_goals simp_all [step, Nat.not_le_of_lt (reg_before L _), hv.z1_zero, hv.z2_zero, hv.v_zero]

theorem step_squareSum {p m : ℕ} (L : SampleSlots.Layout p) (v : Vec p) (hv : WaitState.Waiting L m v) :
    squareSum (step L v) = squareSum v - v (reg L 11) ^ 2 + next L v ^ 2 := by
  rw [step_update L v hv.toBoundary, squareSum_update, squareSum_update, squareSum_update]
  simp only [Function.update_of_ne (show reg L 11 ≠ reg L 9 by simp),
    Function.update_of_ne (show reg L 11 ≠ reg L 10 by simp),
    Function.update_of_ne (show reg L 9 ≠ reg L 10 by simp), hv.waiting, hv.capture]
  cases m with
  | zero => obtain ⟨h1,h2,_⟩ := terminating L v hv.waiting hv.clock; rw [h1,h2]; ring
  | succ m => obtain ⟨h1,h2,_⟩ := advancing L v m hv.waiting hv.clock; rw [h1,h2]; ring

end Coconut.WaitNorm
