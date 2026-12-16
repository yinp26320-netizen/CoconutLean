import Coconut.ReturnResult

/-! The literal branch-internal DISPATCH matrix of section 7.7.
`q` is a fixed compile-time resume label, not a value decoded by the runtime.
This module does not choose a mapping from the current return tag to `q`,
does not prove a Boolean branch selector, and does not extend the existing
763-block network. The pop uses Fin 4 digit `d.val + 1`, hence base 10. -/
namespace Coconut.DispatchSource

open ReturnSlots FiniteCircuit

abbrev carrier {p : ℕ} (L : Layout p) : Fin p := SeedSlots.reg L.base 0
abbrev dret {p : ℕ} (L : Layout p) : Fin p := NoPELayout.dret (nl L)

def matrix {p : ℕ} (L : Layout p) (d : Fin 4) (q : Fin 15) (i : Fin p) : Fin p → ℚ :=
  if width L ≤ i.val then 0
  else if i = dret L then (10 : ℚ) • basis (dret L) - ((d.val : ℚ)+1) • basis (carrier L)
  else if PrepareSource.InControl (pl L) i then
    if i = PrepareSlots.pc (pl L) q then basis (carrier L) else 0
  else basis i

noncomputable def target {p : ℕ} (L : Layout p) (d : Fin 4) (q : Fin 15) (v : Vec p) : Vec p := fun i =>
  if width L ≤ i.val then 0
  else if i = dret L then 10*v (dret L) - ((d.val : ℝ)+1)*v (carrier L)
  else if PrepareSource.InControl (pl L) i then
    if i = PrepareSlots.pc (pl L) q then v (carrier L) else 0
  else v i

theorem matrix_eval {p : ℕ} (L : Layout p) (d : Fin 4) (q : Fin 15) (v : Vec p) :
    qmul (matrix L d q) v = target L d q v := by
  funext i
  change dot (matrix L d q i) v = _
  unfold matrix target
  split_ifs <;> simp

theorem dret_before {p : ℕ} (L : Layout p) : (dret L).val < width L :=
  PrepareSlots.caller_before (pl L) 1

theorem dret_not_control {p : ℕ} (L : Layout p) : ¬ PrepareSource.InControl (pl L) (dret L) :=
  PrepareData.digital_not_control (pl L) _

theorem target_dret {p : ℕ} (L : Layout p) (d : Fin 4) (q : Fin 15) (v : Vec p) :
    target L d q v (dret L) = 10*v (dret L) - ((d.val : ℝ)+1)*v (carrier L) := by
  simp [target, Nat.not_le_of_lt (dret_before L)]

theorem pop {p : ℕ} (L : Layout p) (d : Fin 4) (q : Fin 15) (ds : List (Fin 4)) (v : Vec p)
    (hh : v (carrier L) = 1) (hd : v (dret L) = Stack.encode (d :: ds)) :
    target L d q v (dret L) = Stack.encode ds := by
  rw [target_dret,hh,hd,mul_one]
  have h := Stack.pop_cons d ds
  norm_num [Stack.base,Stack.digit] at h
  exact h

theorem target_keeps {p : ℕ} (L : Layout p) (d : Fin 4) (q : Fin 15) (v : Vec p) (i : Fin p)
    (hi : i.val < width L) (hd : i ≠ dret L) (hc : ¬ PrepareSource.InControl (pl L) i) :
    target L d q v i = v i := by
  simp [target, Nat.not_le_of_lt hi,hd,hc]

theorem target_pc {p : ℕ} (L : Layout p) (d : Fin 4) (q j : Fin 15) (v : Vec p) :
    target L d q v (PrepareSlots.pc (pl L) j) = if j = q then v (carrier L) else 0 := by
  have hp := PrepareSlots.pc_before (pl L) j
  have hc := PrepareSource.pc_control (pl L) j
  have hd : PrepareSlots.pc (pl L) j ≠ dret L := by
    intro he; rw [he] at hc; exact dret_not_control L hc
  simp [target,Nat.not_le_of_lt hp,hd,hc]

theorem target_control {p : ℕ} (L : Layout p) (d : Fin 4) (q : Fin 15) (v : Vec p)
    (hh : v (carrier L) = 1) : PrepareData.Control (pl L) (target L d q v) q := by
  intro i hi
  have hb : i.val < width L := by
    have h := hi.2
    change i.val < NoPELayout.digitalStart (nl L) at h
    change i.val < NoPELayout.digitalStart (nl L) + (nl L).digitalCount + (nl L).shadowCount + (nl L).analogCount
    omega
  have hd : i ≠ dret L := by intro he; subst i; exact dret_not_control L hi
  simp [target,Nat.not_le_of_lt hb,hd,hi,hh]

theorem reg_ne_dret {p : ℕ} (L : Layout p) (j : Fin 24) : ReturnSource.reg (pl L) j ≠ dret L := by
  have hd : 32 ≤ NoPELayout.digitalStart (nl L) := Initialization.constant_large _
  have hj := j.isLt
  intro he
  have he' := congrArg Fin.val he
  change j.val = NoPELayout.digitalStart (nl L) + 1 at he'
  omega

theorem target_reg {p : ℕ} (L : Layout p) (d : Fin 4) (q : Fin 15) (v : Vec p) (j : Fin 24) :
    target L d q v (ReturnSource.reg (pl L) j) = v (ReturnSource.reg (pl L) j) :=
  target_keeps L d q v _ (ReturnSource.reg_before (pl L) j) (reg_ne_dret L j)
    (ReturnSource.reg_not_control (pl L) j)

theorem public_outputs {p : ℕ} (L : Layout p) (d : Fin 4) (q : Fin 15) (v : Vec p) :
    target L d q v (ReturnSource.reg (pl L) 19) = v (ReturnSource.reg (pl L) 19) ∧
      target L d q v (ReturnSource.reg (pl L) 20) = v (ReturnSource.reg (pl L) 20) :=
  ⟨target_reg L d q v 19,target_reg L d q v 20⟩

theorem target_carrier {p : ℕ} (L : Layout p) (d : Fin 4) (q : Fin 15) (v : Vec p) :
    target L d q v (carrier L) = v (carrier L) := target_reg L d q v 0

theorem target_clean {p : ℕ} (L : Layout p) (d : Fin 4) (q : Fin 15) (v : Vec p) :
    WaitClock.Clean (sl L) (target L d q v) := by
  intro i hi
  simp [target,hi]

theorem target_ready {p : ℕ} (L : Layout p) (d : Fin 4) (q : Fin 15) (v : Vec p)
    (hv : Initialization.Ready (nl L).base v) : Initialization.Ready (nl L).base (target L d q v) := by
  refine ⟨?_,?_⟩
  · intro i hi
    let j : Fin 24 := ⟨i.val,by omega⟩
    have he : i = ReturnSource.reg (pl L) j := Fin.ext rfl
    rw [he,target_reg,← he]
    exact hv.1 i hi
  · change target L d q v (ReturnSource.reg (pl L) 6) = target L d q v (ReturnSource.reg (pl L) 0)
    rw [target_reg,target_reg]
    exact hv.2

theorem target_box {p : ℕ} (L : Layout p) (d : Fin 4) (q : Fin 15) (ds : List (Fin 4)) (v : Vec p)
    (hv : WaitClock.Box v) (hh : v (carrier L) = 1) (hd : v (dret L) = Stack.encode (d :: ds)) :
    WaitClock.Box (target L d q v) := by
  intro i
  by_cases hi : width L ≤ i.val
  · simp [target,hi]
  · by_cases hr : i = dret L
    · subst i
      rw [pop L d q ds v hh hd]
      have hs := Stack.encode_bounds ds
      have hc := Stack.cap_lt_half 4
      constructor <;> linarith
    · by_cases hc : PrepareSource.InControl (pl L) i
      · simp only [target,if_neg hi,if_neg hr,if_pos hc]
        split_ifs <;> simp [hh]
      · simpa [target,hi,hr,hc] using hv i

theorem target_smul {p : ℕ} (L : Layout p) (d : Fin 4) (q : Fin 15) (v : Vec p) (a : ℝ) :
    target L d q (a • v) = a • target L d q v := by
  erw [← matrix_eval,qmul_smul,matrix_eval]

def group {p : ℕ} (L : Layout p) (d : Fin 4) (q : Fin 15) : Groups.Group p 2 :=
  ⟨matrix L d q,0,0⟩

theorem group_eval {p : ℕ} (L : Layout p) (d : Fin 4) (q : Fin 15) (v : Vec p) :
    Groups.eval (group L d q) v = target L d q v := by
  change qmul (matrix L d q) v + qmul (0 : Matrix (Fin p) (Fin 2) ℚ)
    (fun j => relu (qmul (0 : Matrix (Fin 2) (Fin p) ℚ) v j)) = _
  have hz : qmul (0 : Matrix (Fin p) (Fin 2) ℚ) (fun j => relu (qmul (0 : Matrix (Fin 2) (Fin p) ℚ) v j)) = 0 := by
    funext i; simp [qmul]
  rw [hz,add_zero,matrix_eval]

theorem standard_pair {p : ℕ} (L : Layout p) (d : Fin 4) (q : Fin 15) (eps K : ℚ)
    (heps : 0 < eps) (hK : 0 < K) (v : Vec p) {a : ℝ} (ha : 0 < a) :
    computationBlock eps K (matrix L d q) (0 : Matrix (Fin 2) (Fin p) ℚ) 0 (a • pair v) =
      nextScale eps K (matrix L d q) (0 : Matrix (Fin 2) (Fin p) ℚ) 0 a v • pair (target L d q v) := by
  have hp : 0 < p := by have := (nl L).base.room; omega
  erw [computationBlock_pair hp heps hK _ _ _ ha]
  have he := group_eval L d q v
  change source (matrix L d q) (0 : Matrix (Fin 2) (Fin p) ℚ) 0 v = target L d q v at he
  rw [he]

end Coconut.DispatchSource
