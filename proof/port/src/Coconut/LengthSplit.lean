import Coconut.LengthCompare
import Coconut.LengthGap

/-! Exact first LENGTH comparisons for legal N=n+1>=2. Each fixed threshold
instantiates an actual twelve-block segment. This does not yet schedule two
comparisons through the complete interpreter or implement SAMPLE control. -/
namespace Coconut.LengthSplit

open NoPELayout LengthCompare SignedAmplify BosRead BosBounds LengthGap

theorem threshold_range (n : ℕ) {theta : ℝ} (h0 : 0 ≤ theta) (h1 : theta ≤ 1) :
    -1 ≤ fingerprint n - theta ∧ fingerprint n - theta ≤ 1 := by
  have hl := fingerprint_nonneg n
  have hu := fingerprint_lt_quarter n
  constructor <;> linarith

theorem first_sign {n : ℕ} (hn : 1 ≤ n) :
    amplify 10 (fingerprint n - (23 / 100 : ℝ)) = if n ≤ 2 then 1 else -1 := by
  have hr := threshold_range n (theta := 23 / 100) (by norm_num) (by norm_num)
  rcases split_margins hn with h | h | h
  · rw [positive_ten h.2.1 hr.2, if_pos (by omega)]
  · rw [positive_ten h.2.1 hr.2, if_pos (by omega)]
  · rw [negative_ten h.2.1 hr.1, if_neg (by omega)]

theorem second_sign {n : ℕ} (hn : 1 ≤ n) :
    amplify 10 (fingerprint n - (47 / 200 : ℝ)) = if n = 2 then 1 else -1 := by
  have hr := threshold_range n (theta := 47 / 200) (by norm_num) (by norm_num)
  rcases split_margins hn with h | h | h
  · rw [negative_ten h.2.2 hr.1, if_neg (by omega)]
  · rw [positive_ten h.2.2 hr.2, if_pos h.1]
  · rw [negative_ten h.2.2 hr.1, if_neg (by omega)]

theorem source_first {p n : ℕ} (L : NoPELayout.Layout p) (hn : 1 ≤ n) (v : Vec p)
    (hv : v (Initialization.slot L.base 0) = 1)
    (hu : v (Initialization.slot L.base 7) = fingerprint n) :
    Groups.run (groups L (23 / 100)) v (resultSlot L) = if n ≤ 2 then 1 else 0 := by
  rw [result_formula L _ v hv, hu]
  norm_num only [Rat.cast_div, Rat.cast_ofNat]
  rw [first_sign hn]
  split_ifs <;> norm_num

theorem source_second {p n : ℕ} (L : NoPELayout.Layout p) (hn : 1 ≤ n) (v : Vec p)
    (hv : v (Initialization.slot L.base 0) = 1)
    (hu : v (Initialization.slot L.base 7) = fingerprint n) :
    Groups.run (groups L (47 / 200)) v (resultSlot L) = if n = 2 then 1 else 0 := by
  rw [result_formula L _ v hv, hu]
  norm_num only [Rat.cast_div, Rat.cast_ofNat]
  rw [second_sign hn]
  split_ifs <;> norm_num

theorem source_from_boot_first {p n : ℕ} (L : NoPELayout.Layout p) (c : ℚ) (hn : 1 ≤ n) :
    Groups.run (groups L (23 / 100)) (BootTransition.profile L c (fingerprint n) true) (resultSlot L) =
      if n ≤ 2 then 1 else 0 := by
  apply source_first L hn
  · simpa [BootTransition.reg] using BootTransition.profile_front L c (fingerprint n) true 0
  · simpa [BootTransition.reg] using BootTransition.profile_front L c (fingerprint n) true 7

theorem source_from_boot_second {p n : ℕ} (L : NoPELayout.Layout p) (c : ℚ) (hn : 1 ≤ n) :
    Groups.run (groups L (47 / 200)) (BootTransition.profile L c (fingerprint n) true) (resultSlot L) =
      if n = 2 then 1 else 0 := by
  apply source_second L hn
  · simpa [BootTransition.reg] using BootTransition.profile_front L c (fingerprint n) true 0
  · simpa [BootTransition.reg] using BootTransition.profile_front L c (fingerprint n) true 7

/-- All digital stacks, including nonempty return/request stacks, survive. -/
theorem run_digital {p : ℕ} (L : NoPELayout.Layout p) (theta : ℚ) (v : Vec p) (j : Fin L.digitalCount) :
    Groups.run (groups L theta) v (digital L j) = v (digital L j) :=
  run_keeps L theta v _ (digital_ne_analog L j _) (digital_ne_analog L j _)

theorem run_shadow {p : ℕ} (L : NoPELayout.Layout p) (theta : ℚ) (v : Vec p) (j : Fin L.shadowCount) :
    Groups.run (groups L theta) v (shadow L j) = v (shadow L j) :=
  run_keeps L theta v _ (shadow_ne_analog L j _) (shadow_ne_analog L j _)

theorem run_before_analog {p : ℕ} (L : NoPELayout.Layout p) (theta : ℚ) (v : Vec p) (i : Fin p)
    (hi : i.val < analogStart L) : Groups.run (groups L theta) v i = v i := by
  apply run_keeps L theta v i
  · intro h
    have hh := congrArg Fin.val h
    rw [vlen_index] at hh
    omega
  · intro h
    have hh := congrArg Fin.val h
    have hr := analog_range L (⟨24, by have := L.analog_ge; omega⟩ : Fin L.analogCount)
    change analogStart L ≤ (resultSlot L).val ∧ _ at hr
    omega

/-- The comparison only preserves already-cleared raw/u; initialization is
performed by the existing actual reading FFN, not by this theorem. -/
theorem run_ready {p : ℕ} (L : NoPELayout.Layout p) (theta : ℚ) (v : Vec p) (hv : Initialization.Ready L.base v) :
    Initialization.Ready L.base (Groups.run (groups L theta) v) := by
  have hb : 35 ≤ analogStart L := by simpa only [vlen_index] using vlen_high L
  refine ⟨?_, ?_⟩
  · intro i hi
    rw [run_before_analog L theta v i (by omega)]
    exact hv.1 i hi
  · rw [run_before_analog L theta v (Initialization.slot L.base 6) (by norm_num [Initialization.slot, EosRead.slot]; omega),
      run_before_analog L theta v (Initialization.slot L.base 0) (by norm_num [Initialization.slot, EosRead.slot]; omega)]
    exact hv.2

/-- At either literal rational threshold the physical output is zero or the
actual output carrier, with no scale-recovery operation. All caches are the
real per-layer born caches of the standard block traversal. -/
theorem physical_first {p t n : ℕ} (L : NoPELayout.Layout p) (eps K : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (past : CausalNetwork.Caches (BootNetwork.tail L eps K heps (groups L (23 / 100))) t)
    (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) (v : Vec p)
    (hv : v (Initialization.slot L.base 0) = 1) (hu : v (Initialization.slot L.base 7) = fingerprint n) :
    ∃ b : ℝ, 0 < b ∧
      (CausalNetwork.pass (BootNetwork.tail L eps K heps (groups L (23 / 100))) past (a • pair v)).1
        (.inl (Initialization.slot L.base 0)) = b ∧
      (CausalNetwork.pass (BootNetwork.tail L eps K heps (groups L (23 / 100))) past (a • pair v)).1
        (.inl (resultSlot L)) = if n ≤ 2 then b else 0 := by
  obtain ⟨b, hb, hc, hr⟩ := physical_carrier_result L eps K (23 / 100) heps hK past ha v hv
  refine ⟨b, hb, hc, ?_⟩
  rw [hr, hu]
  norm_num only [Rat.cast_div, Rat.cast_ofNat]
  rw [first_sign hn]
  split_ifs <;> ring

theorem physical_second {p t n : ℕ} (L : NoPELayout.Layout p) (eps K : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (past : CausalNetwork.Caches (BootNetwork.tail L eps K heps (groups L (47 / 200))) t)
    (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) (v : Vec p)
    (hv : v (Initialization.slot L.base 0) = 1) (hu : v (Initialization.slot L.base 7) = fingerprint n) :
    ∃ b : ℝ, 0 < b ∧
      (CausalNetwork.pass (BootNetwork.tail L eps K heps (groups L (47 / 200))) past (a • pair v)).1
        (.inl (Initialization.slot L.base 0)) = b ∧
      (CausalNetwork.pass (BootNetwork.tail L eps K heps (groups L (47 / 200))) past (a • pair v)).1
        (.inl (resultSlot L)) = if n = 2 then b else 0 := by
  obtain ⟨b, hb, hc, hr⟩ := physical_carrier_result L eps K (47 / 200) heps hK past ha v hv
  refine ⟨b, hb, hc, ?_⟩
  rw [hr, hu]
  norm_num only [Rat.cast_div, Rat.cast_ofNat]
  rw [second_sign hn]
  split_ifs <;> ring

end Coconut.LengthSplit
