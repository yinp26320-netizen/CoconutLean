import Coconut.ReadySlots

/-! The canonical READY matrix is specified independently from its gated
implementation. All live registers except the carrier, flags, query and clock
are zeroed; the saved shadow bank alone survives. -/
namespace Coconut.ReadyReset

open ReadySlots SampleSlots FiniteCircuit

def matrix {p : ℕ} (L : ReadySlots.Layout p) : Matrix (Fin p) (Fin p) ℚ := fun i =>
  if i = reg L.base 0 ∨ i = reg L.base 6 ∨ i = reg L.base 10 ∨ i = capture L then basis (reg L.base 0)
  else if Shadow L i then basis i
  else if i = reg L.base 8 then -basis (qprep L)
  else if i = reg L.base 11 then basis (seedprep L)
  else 0

def reset {p : ℕ} (L : ReadySlots.Layout p) (v : Vec p) : Vec p := fun i =>
  if i = reg L.base 0 ∨ i = reg L.base 6 ∨ i = reg L.base 10 ∨ i = capture L then v (reg L.base 0)
  else if Shadow L i then v i
  else if i = reg L.base 8 then -v (qprep L)
  else if i = reg L.base 11 then v (seedprep L)
  else 0

theorem matrix_eval {p : ℕ} (L : ReadySlots.Layout p) (v : Vec p) : qmul (matrix L) v = reset L v := by
  funext i
  change dot (matrix L i) v = _
  simp only [matrix, reset]
  split_ifs <;> simp

theorem reset_reg {p : ℕ} (L : ReadySlots.Layout p) (v : Vec p) (j : Fin 17) :
    reset L v (reg L.base j) =
      if j = 0 ∨ j = 6 ∨ j = 10 then v (reg L.base 0)
      else if j = 8 then -v (qprep L) else if j = 11 then v (seedprep L) else 0 := by
  simp [reset, capture, reg_ne_control, reg_not_shadow]

theorem reset_control {p : ℕ} (L : ReadySlots.Layout p) (v : Vec p) (j : Fin L.base.base.base.controls) :
    reset L v (control L j) = if j.val = 2 then v (reg L.base 0) else 0 := by
  have hn (k : Fin 17) : control L j ≠ reg L.base k := Ne.symm (reg_ne_control L k j)
  have hc : control L j = capture L ↔ j.val = 2 := by rw [capture, control_inj]; simp [Fin.ext_iff]
  simp [reset, hn, control_not_shadow, hc]

theorem reset_shadow {p : ℕ} (L : ReadySlots.Layout p) (v : Vec p) (i : Fin p) (hi : Shadow L i) :
    reset L v i = v i := by
  have hb := bounds L
  have hn (j : Fin 17) : i ≠ reg L.base j := by
    intro he; subst i; exact reg_not_shadow L j hi
  have hc : i ≠ capture L := by
    intro he; subst i; exact control_not_shadow L _ hi
  simp [reset, hn, hc, hi]

theorem reset_clean {p : ℕ} (L : ReadySlots.Layout p) (v : Vec p) : WaitClock.Clean L.base (reset L v) := by
  intro i hi
  change width L ≤ i.val at hi
  have hn (j : Fin 17) : i ≠ reg L.base j := by
    intro he
    have hv := congrArg Fin.val he
    have hreg : (reg L.base j).val < width L := reg_before L.base j
    omega
  have hc : i ≠ capture L := by
    intro he; have hv := congrArg Fin.val he; have := control_before L ⟨2, by have := L.base.controls_ge; omega⟩
    change (capture L).val < width L at this
    omega
  have hs : ¬ Shadow L i := by intro hs; have := shadow_before L i hs; omega
  simp [reset, hn, hc, hs]

theorem reset_ready {p : ℕ} (L : ReadySlots.Layout p) (v : Vec p) :
    Initialization.Ready L.base.base.base (reset L v) := by
  refine ⟨?_, ?_⟩
  · intro i hi
    let j : Fin 17 := ⟨i.val, by omega⟩
    have he : i = reg L.base j := Fin.ext rfl
    rw [he, reset_reg]
    have hj0 : j ≠ 0 := by intro h; have := congrArg Fin.val h; simp [j] at this; omega
    have hj6 : j ≠ 6 := by intro h; have := congrArg Fin.val h; simp [j] at this; omega
    have hj10 : j ≠ 10 := by intro h; have := congrArg Fin.val h; simp [j] at this; omega
    have hj8 : j ≠ 8 := by intro h; have := congrArg Fin.val h; simp [j] at this; omega
    have hj11 : j ≠ 11 := by intro h; have := congrArg Fin.val h; simp [j] at this; omega
    simp [hj0, hj6, hj10, hj8, hj11]
  · change reset L v (reg L.base 6) = reset L v (reg L.base 0)
    simp [reset_reg]

theorem reset_box {p : ℕ} (L : ReadySlots.Layout p) (v : Vec p)
    (hh : -1 ≤ v (reg L.base 0) ∧ v (reg L.base 0) ≤ 1)
    (hq : -1 ≤ v (qprep L) ∧ v (qprep L) ≤ 1)
    (ht : -1 ≤ v (seedprep L) ∧ v (seedprep L) ≤ 1)
    (hs : ∀ i, Shadow L i → -1 ≤ v i ∧ v i ≤ 1) : WaitClock.Box (reset L v) := by
  intro i
  simp only [reset]
  split_ifs with h hshadow hq' ht'
  · exact hh
  · exact hs i hshadow
  · constructor <;> linarith [hq.1, hq.2]
  · exact ht
  · norm_num

theorem reset_waiting {p : ℕ} (L : ReadySlots.Layout p) (m : ℕ) (v : Vec p)
    (hh : v (reg L.base 0) = 1) (hq : 0 ≤ v (qprep L) ∧ v (qprep L) ≤ 1 / 4)
    (ht : v (seedprep L) = WaitClock.seed m)
    (hs : ∀ i, Shadow L i → -1 ≤ v i ∧ v i ≤ 1) : WaitState.Waiting L.base m (reset L v) := by
  have hb := WaitClock.seed_bounds m
  refine ⟨⟨reset_box L v (by rw [hh]; norm_num) ?_ ?_ hs,
    reset_ready L v, ?_, reset_clean L v, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · constructor <;> linarith [hq.1, hq.2]
  · rw [ht]; constructor <;> linarith [hb.1, hb.2]
  all_goals simp [reset_reg, hh, ht]

theorem reset_digital {p : ℕ} (L : ReadySlots.Layout p) (v : Vec p) (j : Fin L.base.base.digitalCount) :
    reset L v (NoPELayout.digital L.base.base j) = 0 := by
  let i := NoPELayout.digital L.base.base j
  have hd := NoPELayout.digital_range L.base.base j
  have hb := bounds L
  have hlo : 17 ≤ i.val := by dsimp only [i]; omega
  have hn (k : Fin 17) : i ≠ reg L.base k := BootTransition.high_ne_reg _ _ hlo k
  have hc : i ≠ capture L := by
    have hr := control_range L ⟨2, by have := L.base.controls_ge; omega⟩
    intro he; have := congrArg Fin.val he
    have hrc : (capture L).val < NoPELayout.digitalStart L.base.base := hr.2
    dsimp only [i] at *
    omega
  have hs : ¬ Shadow L i := by unfold Shadow; dsimp only [i]; omega
  change reset L v i = 0
  simp [reset, hn, hc, hs]

end Coconut.ReadyReset
