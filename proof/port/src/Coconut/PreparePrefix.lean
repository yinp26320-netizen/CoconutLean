import Coconut.PrepareInput

/-! Five source instructions: write literal request/return data, save the
six live fields, initialize zero-target query and seed, then halve twice.
The endpoint is SEED_CONT (13), not READY; the remaining seed loop is open. -/
namespace Coconut.PreparePrefix

open PrepareSlots PrepareSource PrepareData

def nextPC (n : ℕ) : Fin 15 := if h : n < 5 then phase ⟨n, h⟩ else 13
noncomputable def run {p : ℕ} (L : PrepareSlots.Layout p) (v : Vec p) : ℕ → Vec p
  | 0 => v
  | n + 1 => if h : n < 5 then target L ⟨n, h⟩ (run L v n) else run L v n

theorem nextPC_succ (k : Fin 5) : nextPC (k.val + 1) = successor k := by
  fin_cases k <;> rfl

theorem run_state {p : ℕ} (L : PrepareSlots.Layout p) (v : Vec p) (hv : State L 9 v)
    (n : ℕ) (hn : n ≤ 5) : State L (nextPC n) (run L v n) := by
  induction n with
  | zero => exact hv
  | succ n ih =>
    have hn' : n < 5 := by omega
    have hs := ih (by omega)
    simp only [nextPC, dif_pos hn'] at hs
    rw [run, dif_pos hn', nextPC_succ ⟨n, hn'⟩]
    exact target_state L _ _ hs

theorem run_five {p : ℕ} (L : PrepareSlots.Layout p) (v : Vec p) :
    run L v 5 = target L 4 (target L 3 (target L 2 (target L 1 (target L 0 v)))) := rfl

theorem endpoint_reg {p : ℕ} (L : PrepareSlots.Layout p) (v : Vec p) (j : Fin 17) :
    run L v 5 (SampleSlots.reg (sl L) j) = v (SampleSlots.reg (sl L) j) := by
  rw [run_five]; simp only [target_reg]

theorem endpoint_query {p : ℕ} (L : PrepareSlots.Layout p) (v : Vec p) :
    run L v 5 (ReadySlots.qprep (rl L)) = 0 := by
  rw [run_five]; simp only [target_query, Fin.reduceEq, ite_false, ite_true]

theorem endpoint_seed {p : ℕ} (L : PrepareSlots.Layout p) (v : Vec p) (hh : v (SampleSlots.reg (sl L) 0) = 1) :
    run L v 5 (ReadySlots.seedprep (rl L)) = 1 / 4 := by
  rw [run_five]
  norm_num only [target_seed, target_reg, Fin.reduceEq, or_true, true_or, ite_false, ite_true, hh]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem endpoint_shadow {p : ℕ} (L : PrepareSlots.Layout p) (v : Vec p) (j : Fin 6) :
    run L v 5 (shadow L j) = target L 0 v (caller L j) := by
  rw [run_five]; simp only [target_shadow, Fin.reduceEq, ite_false, ite_true]

theorem endpoint_digital {p : ℕ} (L : PrepareSlots.Layout p) (v : Vec p) (j : Fin (nl L).digitalCount)
    (hh : v (SampleSlots.reg (sl L) 0) = 1) :
    run L v 5 (NoPELayout.digital (nl L) j) =
      if j.val = 2 then (requestCode : ℝ) else if j.val = 1 then (returnCode : ℝ) else v (NoPELayout.digital (nl L) j) := by
  rw [run_five]
  simp only [target_digital, Fin.reduceEq, false_and, ite_false, true_and, hh, mul_one]

theorem endpoint_codes {p : ℕ} (L : PrepareSlots.Layout p) (v : Vec p) (hh : v (SampleSlots.reg (sl L) 0) = 1) :
    run L v 5 (NoPELayout.dreq (nl L)) = Stack.encode requestWord ∧
    run L v 5 (NoPELayout.dret (nl L)) = Stack.encode returnWord ∧
    run L v 5 (NoPELayout.dconst (nl L)) = v (NoPELayout.dconst (nl L)) := by
  simp only [NoPELayout.dreq, NoPELayout.dret, NoPELayout.dconst, endpoint_digital L v _ hh,
    ↓reduceIte, requestCode_cast, returnCode_cast]
  norm_num

theorem endpoint_saved {p : ℕ} (L : PrepareSlots.Layout p) (v : Vec p) (hh : v (SampleSlots.reg (sl L) 0) = 1) :
    run L v 5 (shadow L 0) = v (NoPELayout.dconst (nl L)) ∧
    run L v 5 (shadow L 1) = Stack.encode returnWord ∧
    run L v 5 (shadow L 2) = Stack.encode requestWord ∧
    run L v 5 (shadow L 3) = v (SampleSlots.reg (sl L) 7) ∧
    run L v 5 (shadow L 4) = v (SampleSlots.value (sl L)) ∧
    run L v 5 (shadow L 5) = v (SampleSlots.bit (sl L)) := by
  simp only [endpoint_shadow, caller, Fin.reduceEq, ite_false, ite_true, target_reg, target_value, target_bit,
    NoPELayout.dconst, NoPELayout.dret, NoPELayout.dreq, target_digital, and_self,
    and_true, hh, mul_one, requestCode_cast, returnCode_cast, true_and]
  norm_num

end Coconut.PreparePrefix
