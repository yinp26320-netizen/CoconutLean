import Coconut.SeedSlots

/-! Independent simultaneous source assignments for SETUP, POP/HALVE and
EMPTY/READY. Digital legality and one-hot control supply their branch domain. -/
namespace Coconut.SeedSource

open SeedSlots

noncomputable def assign {p : ℕ} (L : Layout p) (q : Fin 15) (s z : ℝ) (v : Vec p) : Vec p := fun i =>
  if width L ≤ i.val then 0
  else if i = counter L then s
  else if i = seedprep L then z
  else if PrepareSource.InControl (pl L) i then (if i = pc L q then v (reg L 0) else 0)
  else v i
noncomputable def setup {p : ℕ} (L : Layout p) (v : Vec p) := assign L 14 (SeedCounter.code (SeedCounter.rounds p 0)) (v (seedprep L)) v
noncomputable def advance {p : ℕ} (L : Layout p) (v : Vec p) := assign L 14 (10 * v (counter L) - 1) (v (seedprep L) / 2) v
noncomputable def finish {p : ℕ} (L : Layout p) (v : Vec p) := assign L 7 (v (counter L)) (v (seedprep L)) v

theorem counter_ne_seed {p : ℕ} (L : Layout p) : counter L ≠ seedprep L := NoPELayout.digital_ne_analog _ _ _
theorem counter_not_control {p : ℕ} (L : Layout p) : ¬ PrepareSource.InControl (pl L) (counter L) := PrepareData.digital_not_control _ _
theorem seed_not_control {p : ℕ} (L : Layout p) : ¬ PrepareSource.InControl (pl L) (seedprep L) := PrepareData.analog_not_control _ _

theorem assign_counter {p : ℕ} (L : Layout p) (q : Fin 15) (s z : ℝ) (v : Vec p) : assign L q s z v (counter L) = s := by
  simp [assign, Nat.not_le_of_lt (counter_before L)]
theorem assign_seed {p : ℕ} (L : Layout p) (q : Fin 15) (s z : ℝ) (v : Vec p) : assign L q s z v (seedprep L) = z := by
  simp [assign, Nat.not_le_of_lt (seed_before L), (counter_ne_seed L).symm]
theorem assign_reg {p : ℕ} (L : Layout p) (q : Fin 15) (s z : ℝ) (v : Vec p) (j : Fin 17) :
    assign L q s z v (reg L j) = v (reg L j) := by
  simp [assign, Nat.not_le_of_lt (reg_before L j), counter, NoPELayout.dreq, seedprep, ReadySlots.seedprep,
    PrepareSource.reg_ne_digital, PrepareSource.reg_ne_analog, PrepareSource.reg_not_control]

theorem control_ne_counter {p : ℕ} (L : Layout p) (i : Fin p) (hi : PrepareSource.InControl (pl L) i) : i ≠ counter L := by
  intro he; subst i; exact counter_not_control L hi
theorem control_ne_seed {p : ℕ} (L : Layout p) (i : Fin p) (hi : PrepareSource.InControl (pl L) i) : i ≠ seedprep L := by
  intro he; subst i; exact seed_not_control L hi

theorem assign_control {p : ℕ} (L : Layout p) (q : Fin 15) (s z : ℝ) (v : Vec p) (hh : v (reg L 0) = 1) :
    PrepareData.Control (pl L) (assign L q s z v) q := by
  intro i hi
  have hb : i.val < width L := by
    have h := hi.2
    change i.val < NoPELayout.digitalStart (nl L) at h
    change i.val < NoPELayout.digitalStart (nl L) + (nl L).digitalCount + (nl L).shadowCount + (nl L).analogCount
    omega
  simp only [assign, if_neg (Nat.not_le_of_lt hb), if_neg (control_ne_counter L i hi), if_neg (control_ne_seed L i hi), if_pos hi, hh]

theorem assign_other {p : ℕ} (L : Layout p) (q : Fin 15) (s z : ℝ) (v : Vec p) (i : Fin p)
    (hb : i.val < width L) (hs : i ≠ counter L) (hz : i ≠ seedprep L) (hc : ¬ PrepareSource.InControl (pl L) i) :
    assign L q s z v i = v i := by simp [assign, Nat.not_le_of_lt hb, hs, hz, hc]

theorem assign_bit {p : ℕ} (L : Layout p) (q : Fin 15) (s z : ℝ) (v : Vec p) :
    assign L q s z v (SampleSlots.bit (sl L)) = v (SampleSlots.bit (sl L)) := by
  apply assign_other L q s z v _ (SampleSlots.bit_before _) (NoPELayout.digital_ne_analog _ _ _).symm _ (PrepareData.analog_not_control _ _)
  intro he
  have h := congrArg Fin.val he
  change NoPELayout.analogStart (nl L) + 24 = NoPELayout.analogStart (nl L) + 27 at h
  omega

theorem assign_state {p : ℕ} (L : Layout p) (q r : Fin 15) (s z : ℝ) (v : Vec p)
    (hv : PrepareData.State (pl L) q v) (hs : -1 ≤ s ∧ s ≤ 1) (hz : -1 ≤ z ∧ z ≤ 1) :
    PrepareData.State (pl L) r (assign L r s z v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, assign_control L r s z v hv.carrier, ?_⟩
  · intro i; simp only [assign]; split_ifs <;> first | exact hs | exact hz | exact hv.box i | simp [hv.carrier]
  · refine ⟨?_, ?_⟩
    · intro i hi
      let j : Fin 17 := ⟨i.val, by omega⟩
      have he : i = reg L j := Fin.ext rfl
      rw [he, assign_reg, ← he]; exact hv.initialized.1 i hi
    · change assign L r s z v (reg L 6) = assign L r s z v (reg L 0)
      rw [assign_reg, assign_reg]; exact hv.initialized.2
  · rw [assign_reg]; exact hv.carrier
  · intro j hj; rw [assign_reg]; exact hv.idle j hj
  · intro i hi; simp [assign, hi]
  · rw [assign_bit]; exact hv.bit

theorem setup_state {p : ℕ} (L : Layout p) (v : Vec p) (hv : PrepareData.State (pl L) 13 v) :
    PrepareData.State (pl L) 14 (setup L v) := by
  apply assign_state L 13 14 _ _ v hv _ (hv.box _)
  have h := SeedCounter.code_bounds (SeedCounter.rounds p 0)
  constructor <;> linarith

theorem advance_state {p n : ℕ} (L : Layout p) (v : Vec p) (hv : PrepareData.State (pl L) 14 v)
    (hn : v (counter L) = SeedCounter.code (n + 1)) : PrepareData.State (pl L) 14 (advance L v) := by
  apply assign_state L 14 14 _ _ v hv
  · rw [hn, SeedCounter.pop]; have h := SeedCounter.code_bounds n; constructor <;> linarith
  · have h := hv.box (seedprep L); constructor <;> linarith

theorem finish_state {p : ℕ} (L : Layout p) (v : Vec p) (hv : PrepareData.State (pl L) 14 v) :
    PrepareData.State (pl L) 7 (finish L v) := assign_state L 14 7 _ _ v hv (hv.box _) (hv.box _)

end Coconut.SeedSource
