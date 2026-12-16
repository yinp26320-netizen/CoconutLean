import Coconut.DispatchEntry

/-! An actual two-ReLU selector for protocol PC4 and Fin 4 top digit 4.
It writes only ReturnSlots.work L 0, preserving the old PC and Dret.
This is a selector fragment, not a merged Fend or a new full-network theorem. -/
namespace Coconut.DispatchSelector

open ReturnSlots FiniteCircuit

abbrev carrier {p : ℕ} (L : Layout p) : Fin p := SeedSlots.reg L.base 0
abbrev waiting {p : ℕ} (L : Layout p) : Fin p := SeedSlots.reg L.base 10
abbrev dispatch {p : ℕ} (L : Layout p) : Fin p := PrepareSlots.pc (pl L) 4
abbrev dret {p : ℕ} (L : Layout p) : Fin p := NoPELayout.dret (nl L)
def zeroIndex {p : ℕ} (L : Layout p) : Index L :=
  ⟨0,by have h := NoPELayout.firstWork_high (nl L); change 75 ≤ width L at h; omega⟩
def slot {p : ℕ} (L : Layout p) : Fin p := work L (zeroIndex L)

def inputRow {p : ℕ} (L : Layout p) : Fin p → ℚ :=
  (18 : ℚ) • basis (dret L) - (31/5 : ℚ) • basis (carrier L)
def offsetRow {p : ℕ} (L : Layout p) : Fin p → ℚ :=
  (32 : ℚ) • (basis (dispatch L) - basis (carrier L) - (3 : ℚ) • basis (waiting L))
noncomputable def input {p : ℕ} (L : Layout p) (v : Vec p) : ℝ :=
  18*v (dret L) - (31/5)*v (carrier L)
noncomputable def offset {p : ℕ} (L : Layout p) (v : Vec p) : ℝ :=
  32*(v (dispatch L)-v (carrier L)-3*v (waiting L))
noncomputable def value {p : ℕ} (L : Layout p) (v : Vec p) : ℝ :=
  relu (input L v+offset L v) - relu (input L v-v (carrier L)+offset L v)

def group {p : ℕ} (L : Layout p) : Groups.Group p 2 where
  A i := if i = slot L then 0 else basis i
  C j := if j = 0 then inputRow L + offsetRow L else inputRow L - basis (carrier L) + offsetRow L
  D i := if i = slot L then basis 0-basis 1 else 0

theorem inputRow_eval {p : ℕ} (L : Layout p) (v : Vec p) : dot (inputRow L) v = input L v := by
  norm_num [inputRow,input]
theorem offsetRow_eval {p : ℕ} (L : Layout p) (v : Vec p) : dot (offsetRow L) v = offset L v := by
  norm_num [offsetRow,offset]

theorem group_eval {p : ℕ} (L : Layout p) (v : Vec p) :
    Groups.eval (group L) v = Function.update v (slot L) (value L v) := by
  funext i
  change dot ((group L).A i) v + dot ((group L).D i) (fun j => relu (dot ((group L).C j) v)) = _
  by_cases hi : i = slot L
  · subst i
    simp [group,value,inputRow_eval,offsetRow_eval]
  · simp [group,hi]

theorem slot_not_persistent {p : ℕ} (L : Layout p) (i : Fin p) (hi : i.val < width L) : i ≠ slot L :=
  before_work L i (persistent_before L i hi) (zeroIndex L)

theorem group_keeps {p : ℕ} (L : Layout p) (v : Vec p) (i : Fin p) (hi : i.val < width L) :
    Groups.eval (group L) v i = v i := by
  rw [group_eval,Function.update_of_ne (slot_not_persistent L i hi)]

theorem group_dispatch {p : ℕ} (L : Layout p) (v : Vec p) :
    Groups.eval (group L) v (dispatch L) = v (dispatch L) :=
  group_keeps L v _ (PrepareSlots.pc_before (pl L) 4)

theorem group_dret {p : ℕ} (L : Layout p) (v : Vec p) :
    Groups.eval (group L) v (dret L) = v (dret L) :=
  group_keeps L v _ (PrepareSlots.caller_before (pl L) 1)

theorem prefix_keeps {p : ℕ} (L : Layout p) (v : Vec p) (k : ℕ) (i : Fin p) (hi : i.val < width L) :
    Groups.run (([group L] : List (Groups.Group p 2)).take k) v i = v i := by
  cases k with
  | zero => rfl
  | succ k => simpa [Groups.run] using group_keeps L v i hi

theorem prefix_dispatch_dret {p : ℕ} (L : Layout p) (v : Vec p) (k : ℕ) :
    Groups.run (([group L] : List (Groups.Group p 2)).take k) v (dispatch L) = v (dispatch L) ∧
      Groups.run (([group L] : List (Groups.Group p 2)).take k) v (dret L) = v (dret L) :=
  ⟨prefix_keeps L v k _ (PrepareSlots.pc_before (pl L) 4),
    prefix_keeps L v k _ (PrepareSlots.caller_before (pl L) 1)⟩

theorem threshold_eq (s : ℝ) : clip (18*s-31/5) = Stack.threshold 4 4 s := by
  unfold Stack.threshold Stack.cap Stack.base
  congr 1
  norm_num
  ring

theorem threshold_encode (ds : List (Fin 4)) :
    clip (18*Stack.encode ds-31/5) = if Stack.top ds = 4 then 1 else 0 := by
  rw [threshold_eq,Stack.threshold_encode (by decide : 1 ≤ 4)]
  have h : 4 ≤ Stack.top ds ↔ Stack.top ds = 4 := by have ht := Stack.top_le ds; omega
  simp only [h]

theorem active {p : ℕ} (L : Layout p) (v : Vec p)
    (hh : v (carrier L) = 1) (hp : v (dispatch L) = 1) (hI : v (waiting L) = 0) :
    value L v = clip (input L v) := by simp [value,offset,hh,hp,hI,clip]

theorem active_encode {p : ℕ} (L : Layout p) (v : Vec p) (ds : List (Fin 4))
    (hh : v (carrier L) = 1) (hp : v (dispatch L) = 1) (hI : v (waiting L) = 0)
    (hd : v (dret L) = Stack.encode ds) :
    value L v = if Stack.top ds = 4 then 1 else 0 := by
  rw [active L v hh hp hI]
  simpa [input,hh,hd] using threshold_encode ds

theorem input_upper {p : ℕ} (L : Layout p) (v : Vec p)
    (hh : v (carrier L) = 1) (hd : v (dret L) ≤ 1) : input L v ≤ 18-31/5 := by
  unfold input
  rw [hh]
  linarith

theorem off_of_offset {p : ℕ} (L : Layout p) (v : Vec p)
    (hh : v (carrier L) = 1) (hd : v (dret L) ≤ 1) (ho : offset L v ≤ -32) : value L v = 0 := by
  have hu := input_upper L v hh hd
  have h0 : input L v+offset L v ≤ 0 := by linarith
  have h1 : input L v-v (carrier L)+offset L v ≤ 0 := by rw [hh]; linarith
  rw [value,relu_of_nonpos h0,relu_of_nonpos h1]
  ring

theorem inactive {p : ℕ} (L : Layout p) (v : Vec p)
    (hh : v (carrier L) = 1) (hp : v (dispatch L) = 0)
    (hd : -1 ≤ v (dret L) ∧ v (dret L) ≤ 1)
    (hI : v (waiting L) = 0 ∨ v (waiting L) = 1) : value L v = 0 := by
  apply off_of_offset L v hh hd.2
  unfold offset
  rw [hh,hp]
  rcases hI with hI | hI <;> rw [hI] <;> norm_num

theorem waiting_off {p : ℕ} (L : Layout p) (v : Vec p)
    (hh : v (carrier L) = 1) (hp : v (dispatch L) ≤ 1)
    (hd : -1 ≤ v (dret L) ∧ v (dret L) ≤ 1) (hI : v (waiting L) = 1) : value L v = 0 := by
  apply off_of_offset L v hh hd.2
  unfold offset
  rw [hh,hI]
  linarith

theorem boolean_conjunction {p : ℕ} (L : Layout p) (v : Vec p) (ds : List (Fin 4))
    (hh : v (carrier L) = 1) (hp : v (dispatch L) = 0 ∨ v (dispatch L) = 1)
    (hI : v (waiting L) = 0) (hd : v (dret L) = Stack.encode ds) :
    value L v = v (dispatch L)*(if Stack.top ds = 4 then 1 else 0) := by
  have hb : -1 ≤ v (dret L) ∧ v (dret L) ≤ 1 := by
    rw [hd]
    have hs := Stack.encode_bounds ds
    have hc := Stack.cap_lt_half 4
    constructor <;> linarith
  rcases hp with hp | hp
  · rw [inactive L v hh hp hb (Or.inl hI),hp,zero_mul]
  · rw [active_encode L v ds hh hp hI hd,hp,one_mul]

theorem boolean_value {p : ℕ} (L : Layout p) (v : Vec p) (ds : List (Fin 4))
    (hh : v (carrier L) = 1) (hp : v (dispatch L) = 0 ∨ v (dispatch L) = 1)
    (hI : v (waiting L) = 0) (hd : v (dret L) = Stack.encode ds) :
    value L v = 0 ∨ value L v = 1 := by
  rw [boolean_conjunction L v ds hh hp hI hd]
  rcases hp with hp | hp <;> rw [hp] <;> split_ifs <;> norm_num

end Coconut.DispatchSelector
