import Coconut.BootLayoutInvariant
import Coconut.SignedAmplify

/-! A fixed finite comparison subroutine: subtract a fixed rational threshold,
perform ten signed clipping steps, then form the Boolean SAMPLE argument.
This is a checked computation segment, not the complete interpreter pass. -/
namespace Coconut.LengthCompare

open FiniteCircuit NoPELayout SignedAmplify

def initial {p : ℕ} (L : Layout p) (theta : ℚ) : Groups.Group p 2 where
  A i := if i = vlen L then basis (Initialization.slot L.base 7) - theta • basis (Initialization.slot L.base 0) else basis i
  C := 0
  D := 0

def doubleClip {p : ℕ} (L : Layout p) : Groups.Group p 2 where
  A i := if i = vlen L then -basis (Initialization.slot L.base 0) else basis i
  C j := if j = 0 then (2 : ℚ) • basis (vlen L) + basis (Initialization.slot L.base 0)
    else (2 : ℚ) • basis (vlen L) - basis (Initialization.slot L.base 0)
  D i := if i = vlen L then basis 0 - basis 1 else 0

/-- This local subroutine uses the public bread port for its exact Boolean result.
Connecting it to the interpreter SAMPLE branch remains a separate obligation. -/
def resultSlot {p : ℕ} (L : Layout p) : Fin p := analog L ⟨24, by have := L.analog_ge; omega⟩

def sampleArgument {p : ℕ} (L : Layout p) : Groups.Group p 2 where
  A i := if i = resultSlot L then (1 / 2 : ℚ) • (basis (vlen L) + basis (Initialization.slot L.base 0)) else basis i
  C := 0
  D := 0

def groups {p : ℕ} (L : Layout p) (theta : ℚ) : List (Groups.Group p 2) :=
  initial L theta :: List.replicate 10 (doubleClip L) ++ [sampleArgument L]

theorem fixed_groups {p : ℕ} (L : Layout p) (theta : ℚ) : (groups L theta).length = 12 := by
  simp [groups]

theorem vlen_high {p : ℕ} (L : Layout p) : 35 ≤ (vlen L).val := by
  have hc := Initialization.constant_large L.base
  have hd := L.digital_ge
  simp only [vlen_index, analogStart, shadowStart, digitalStart]
  omega

theorem vlen_ne_carrier {p : ℕ} (L : Layout p) : vlen L ≠ Initialization.slot L.base 0 := by
  have h := vlen_high L
  intro he
  have hv := congrArg Fin.val he
  norm_num [Initialization.slot, EosRead.slot] at hv
  omega

theorem result_ne_vlen {p : ℕ} (L : Layout p) : resultSlot L ≠ vlen L := by
  intro h
  have hh := analog_injective L h
  have hv := congrArg Fin.val hh
  norm_num at hv

theorem initial_eval {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) (i : Fin p) :
    Groups.eval (initial L theta) v i =
      if i = vlen L then v (Initialization.slot L.base 7) - (theta : ℝ) * v (Initialization.slot L.base 0) else v i := by
  change dot ((initial L theta).A i) v + dot ((initial L theta).D i)
    (fun j => relu (dot ((initial L theta).C j) v)) = _
  have hz (j : Fin p) : (0 : Matrix (Fin p) (Fin 2) ℚ) j = (0 : Fin 2 → ℚ) := rfl
  by_cases hi : i = vlen L <;> simp [initial, hi, hz]

theorem double_eval {p : ℕ} (L : Layout p) (v : Vec p) (hv : v (Initialization.slot L.base 0) = 1) (i : Fin p) :
    Groups.eval (doubleClip L) v i = if i = vlen L then clamp (2 * v (vlen L)) else v i := by
  change dot ((doubleClip L).A i) v + dot ((doubleClip L).D i)
    (fun j => relu (dot ((doubleClip L).C j) v)) = _
  by_cases hi : i = vlen L
  · simp [doubleClip, hi, hv, clamp_relu]
    ring
  · simp [doubleClip, hi]

theorem double_carrier {p : ℕ} (L : Layout p) (v : Vec p) (hv : v (Initialization.slot L.base 0) = 1) :
    Groups.eval (doubleClip L) v (Initialization.slot L.base 0) = 1 := by
  rw [double_eval L v hv]
  simp [(vlen_ne_carrier L).symm, hv]

theorem run_doubles {p : ℕ} (L : Layout p) (v : Vec p) (hv : v (Initialization.slot L.base 0) = 1) (n : ℕ) :
    Groups.run (List.replicate n (doubleClip L)) v (Initialization.slot L.base 0) = 1 ∧
    Groups.run (List.replicate n (doubleClip L)) v (vlen L) = amplify n (v (vlen L)) := by
  induction n generalizing v with
  | zero => exact ⟨hv, rfl⟩
  | succ n ih =>
    rw [List.replicate_succ, Groups.run]
    obtain ⟨hc, ht⟩ := ih (Groups.eval (doubleClip L) v) (double_carrier L v hv)
    refine ⟨hc, ?_⟩
    rw [ht, double_eval L v hv]
    simp only [ite_true]
    -- Iterating the same scalar map commutes with its first step.
    have hcomm (m : ℕ) (x : ℝ) : amplify m (clamp (2 * x)) = amplify (m + 1) x := by
      induction m with
      | zero => rfl
      | succ m hm => simp only [amplify, hm]
    exact hcomm n _

theorem sample_eval {p : ℕ} (L : Layout p) (v : Vec p) :
    Groups.eval (sampleArgument L) v (resultSlot L) = (v (vlen L) + v (Initialization.slot L.base 0)) / 2 := by
  change dot ((sampleArgument L).A (resultSlot L)) v + dot ((sampleArgument L).D (resultSlot L))
    (fun j => relu (dot ((sampleArgument L).C j) v)) = _
  have hz (j : Fin p) : (0 : Matrix (Fin p) (Fin 2) ℚ) j = (0 : Fin 2 → ℚ) := rfl
  simp [sampleArgument, hz]
  ring

theorem result_formula {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p)
    (hv : v (Initialization.slot L.base 0) = 1) :
    Groups.run (groups L theta) v (resultSlot L) =
      (amplify 10 (v (Initialization.slot L.base 7) - theta) + 1) / 2 := by
  have h0 : Groups.eval (initial L theta) v (Initialization.slot L.base 0) = 1 := by
    rw [initial_eval]
    simp [(vlen_ne_carrier L).symm, hv]
  have hd := run_doubles L (Groups.eval (initial L theta) v) h0 10
  simp only [groups, Groups.run, Groups.run_append, sample_eval]
  rw [hd.1, hd.2, initial_eval]
  simp [hv]

/-- Exact physical execution of the finite segment through real standard blocks,
including both full LNs and retained born caches at every group. -/
theorem physical_result {p t : ℕ} (L : Layout p) (eps K theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (past : CausalNetwork.Caches (BootNetwork.tail L eps K heps (groups L theta)) t)
    {a : ℝ} (ha : 0 < a) (v : Vec p) (hv : v (Initialization.slot L.base 0) = 1) :
    ∃ b : ℝ, 0 < b ∧
      (CausalNetwork.pass (BootNetwork.tail L eps K heps (groups L theta)) past (a • pair v)).1 (.inl (resultSlot L)) =
        b * ((amplify 10 (v (Initialization.slot L.base 7) - theta) + 1) / 2) := by
  refine ⟨Groups.runScale eps K (groups L theta) a v, Groups.runScale_pos eps K heps hK _ ha v, ?_⟩
  rw [BootNetwork.tail_pass, Groups.runBlocks_pair (by have := L.base.room; omega) eps K heps hK _ ha]
  change Groups.runScale eps K (groups L theta) a v * Groups.run (groups L theta) v (resultSlot L) = _
  rw [result_formula L theta v hv]

theorem result_ne_carrier {p : ℕ} (L : Layout p) : resultSlot L ≠ Initialization.slot L.base 0 := by
  have hc := Initialization.constant_large L.base
  intro h
  have hv := congrArg Fin.val h
  norm_num [resultSlot, analog, analogStart, shadowStart, digitalStart, Initialization.slot, EosRead.slot] at hv

theorem double_keeps {p : ℕ} (L : Layout p) (v : Vec p) (i : Fin p) (hi : i ≠ vlen L) :
    Groups.eval (doubleClip L) v i = v i := by
  change dot ((doubleClip L).A i) v + dot ((doubleClip L).D i)
    (fun j => relu (dot ((doubleClip L).C j) v)) = _
  simp [doubleClip, hi]

theorem sample_keeps {p : ℕ} (L : Layout p) (v : Vec p) (i : Fin p) (hi : i ≠ resultSlot L) :
    Groups.eval (sampleArgument L) v i = v i := by
  change dot ((sampleArgument L).A i) v + dot ((sampleArgument L).D i)
    (fun j => relu (dot ((sampleArgument L).C j) v)) = _
  have hz (j : Fin p) : (0 : Matrix (Fin p) (Fin 2) ℚ) j = (0 : Fin 2 → ℚ) := rfl
  simp [sampleArgument, hi, hz]

theorem doubles_keep {p : ℕ} (L : Layout p) (v : Vec p) (n : ℕ) (i : Fin p) (hi : i ≠ vlen L) :
    Groups.run (List.replicate n (doubleClip L)) v i = v i := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, Groups.run, ih, double_keeps L v i hi]

theorem run_keeps {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) (i : Fin p)
    (hv : i ≠ vlen L) (hr : i ≠ resultSlot L) :
    Groups.run (groups L theta) v i = v i := by
  simp only [groups, Groups.run, Groups.run_append]
  rw [sample_keeps L _ i hr, doubles_keep L _ 10 i hv, initial_eval, if_neg hv]

theorem run_carrier {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) :
    Groups.run (groups L theta) v (Initialization.slot L.base 0) = v (Initialization.slot L.base 0) :=
  run_keeps L theta v _ (vlen_ne_carrier L).symm (result_ne_carrier L).symm

/-- The exact comparison result shares the output carrier. No division by a
runtime scale or external conversion is used. -/
theorem physical_carrier_result {p t : ℕ} (L : Layout p) (eps K theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (past : CausalNetwork.Caches (BootNetwork.tail L eps K heps (groups L theta)) t)
    {a : ℝ} (ha : 0 < a) (v : Vec p) (hv : v (Initialization.slot L.base 0) = 1) :
    ∃ b : ℝ, 0 < b ∧
      (CausalNetwork.pass (BootNetwork.tail L eps K heps (groups L theta)) past (a • pair v)).1
        (.inl (Initialization.slot L.base 0)) = b ∧
      (CausalNetwork.pass (BootNetwork.tail L eps K heps (groups L theta)) past (a • pair v)).1 (.inl (resultSlot L)) =
        b * ((amplify 10 (v (Initialization.slot L.base 7) - theta) + 1) / 2) := by
  refine ⟨Groups.runScale eps K (groups L theta) a v, Groups.runScale_pos eps K heps hK _ ha v, ?_, ?_⟩
  · rw [BootNetwork.tail_pass, Groups.runBlocks_pair (by have := L.base.room; omega) eps K heps hK _ ha]
    change Groups.runScale eps K (groups L theta) a v * Groups.run (groups L theta) v (Initialization.slot L.base 0) = _
    rw [run_carrier, hv, mul_one]
  · rw [BootNetwork.tail_pass, Groups.runBlocks_pair (by have := L.base.room; omega) eps K heps hK _ ha]
    change Groups.runScale eps K (groups L theta) a v * Groups.run (groups L theta) v (resultSlot L) = _
    rw [result_formula L theta v hv]

end Coconut.LengthCompare
