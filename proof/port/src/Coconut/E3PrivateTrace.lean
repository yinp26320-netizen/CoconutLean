import Coconut.E3PrivatePC

-- Feature.lean  SHA-256 bdc1e6fffa2c94694fd4ea04db56175c1be7e9717b83fe889405e2f9b0899d51

namespace Coconut.Relaxation.PrivatePC
open FiniteCircuit F4SquareProductGates
set_option maxRecDepth 10500
set_option maxHeartbeats 900000
noncomputable section

noncomputable def read (x : Vec 512) (i : ℕ) := x (cell i)
noncomputable def feature (p : ℕ) (a : ℚ) (x : Vec 512) := Groups.eval (front p a) x
noncomputable def neurons (p : ℕ) (a : ℚ) (x : Vec 512) : Vec 13146 :=
  fun i => relu (dot (hinges p a i.val) x)

theorem dot_X (x : Vec 512) (i : ℕ) : dot (X i) x = read x i := dot_basis _ _

variable (p : ℕ) (a : ℚ) (x : Vec 512)
local notation "H" => neurons p a x
local notation "Y" => read (feature p a x)
local notation "V" => read x

theorem neuron (j : ℕ) (h : j<13146) :
    dot (W j) H = relu (dot (hinges p a j) x) := by
  rw [W,dot_basis]
  simp only [neurons,node,Nat.mod_eq_of_lt h]

theorem atReg (i : ℕ) (h : i<512) :
    Y i = dot (line i) x + dot (coeff i) H := by
  change dot (line (cell i).val) x + dot (coeff (cell i).val) H = _
  rw [show (cell i).val = i from Nat.mod_eq_of_lt h]

theorem kept (i : ℕ) (h : i<313) : Y i = V i := by
  rw [atReg p a x i (by omega),line,if_pos h,coeff,if_pos h,dot_zero,add_zero,dot_X]

theorem grow (i : ℕ) (h : i<96) : Y (318+i) = |V (2+i)| := by
  have j₁ : 12+2*i<13146 := by omega
  have j₂ : 13+2*i<13146 := by omega
  have one : hinges p a (12+2*i) = X (2+i) := by
    unfold hinges
    simp only [if_neg (show ¬12+2*i<2 by omega),if_neg (show ¬12+2*i<4 by omega),
      if_neg (show ¬12+2*i<6 by omega),if_neg (show ¬12+2*i<12 by omega),
      if_pos (show 12+2*i<204 by omega),show (12+2*i-12)/2=i by omega,
      if_pos (show (12+2*i)%2=0 by omega)]
  have two : hinges p a (13+2*i) = -X (2+i) := by
    unfold hinges
    simp only [if_neg (show ¬13+2*i<2 by omega),if_neg (show ¬13+2*i<4 by omega),
      if_neg (show ¬13+2*i<6 by omega),if_neg (show ¬13+2*i<12 by omega),
      if_pos (show 13+2*i<204 by omega),show (13+2*i-12)/2=i by omega,
      if_neg (show ¬(13+2*i)%2=0 by omega)]
  rw [atReg p a x _ (by omega),line,if_neg (by omega),if_pos (by omega),dot_zero,zero_add,
    coeff,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_pos (by omega),Nat.add_sub_cancel_left,dot_add,neuron p a x _ j₁,neuron p a x _ j₂,
    one,two,dot_neg,dot_X]
  rcases le_total (V (2+i)) 0 with u|u
  · rw [relu_of_nonpos u,relu_of_nonneg (neg_nonneg.mpr u),zero_add,abs_of_nonpos u]
  · rw [relu_of_nonneg u,relu_of_nonpos (neg_nonpos.mpr u),add_zero,abs_of_nonneg u]

theorem spacingHinge (i : ℕ) (h : i≤96) :
    Y (414+i) = fold (V 115) (V (if i<96 then 121+i else 116)) := by
  let j := if i<96 then 121+i else 116
  have one : hinges p a (204+2*i) = X j-(1/2:ℚ) • X 115 := by
    rw [hinges,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
      if_neg (by omega),if_pos (by omega)]
    dsimp only
    rw [if_pos (by omega),show (204+2*i-204)/2=i by omega]
    unfold j
    split_ifs <;> first | rfl | omega
  have two : hinges p a (205+2*i) = X j-X 115 := by
    rw [hinges,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
      if_neg (by omega),if_pos (by omega)]
    dsimp only
    rw [if_neg (show ¬(205+2*i)%2=0 by omega),show (205+2*i-204)/2=i by omega]
    unfold j
    split_ifs <;> first | rfl | omega
  have base : line (414+i) = (1/2:ℚ) • X j := by
    rw [line,if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel_left]
    unfold j
    split_ifs <;> first | rfl | omega
  rw [atReg p a x _ (by omega),base,coeff,if_neg (by omega),if_neg (by omega),
    if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega),
    Nat.add_sub_cancel_left,dot_smul,dot_sub,dot_smul,neuron p a x _ (by omega),
    neuron p a x _ (by omega),one,two,dot_sub,dot_sub,dot_smul,dot_X,dot_X]
  change _ = fold (V 115) (V j)
  push_cast
  rw [fold,show (1:ℝ)/2 * V 115=V 115/2 by ring]
  ring

theorem update_value :
    Y 511 = relu ((V 113 + (a:ℝ)*V 120 - V 117 - V 115/2)/2) := by
  have h : coeff 511 = W 398 := rfl
  have k : hinges p a 398 = (1/2:ℚ) • (X 113+a • X 120-X 117-(1/2:ℚ) • X 115) := rfl
  rw [atReg p a x _ (by decide),show line 511=0 from rfl,dot_zero,zero_add,h,
    neuron p a x _ (by decide),k]
  simp only [dot_smul,dot_sub,dot_add,dot_X,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
  congr 1
  ring

theorem tag (v : Row) (j : ℕ) (hj : j+1<13146) (ho : j%2=0) (unit : V 0=1)
    (h : hinges p a j = check v j) (k : hinges p a (j+1) = check v (j+1)) :
    dot (W j-W (j+1)) H = clip (dot v x) := by
  rw [dot_sub,neuron p a x _ (by omega),neuron p a x _ hj,h,k,check,check,
    if_pos ho,if_neg (by omega),dot_sub,U,dot_X,unit]
  rfl

theorem flags (unit : V 0=1) :
    Y 313=SeedCounter.nonempty (V 107) ∧ Y 314=SeedCounter.nonempty (V 112) ∧
    Y 315=clip (((8*p:ℕ):ℝ)*V 111) ∧ Y 316=F4EncodedPopGate.zeroTag (V 119) ∧
    Y 317=F4EncodedPopGate.oneTag (V 119) := by
  have l := tag p a x ((18:ℚ) • X 107-(4/5:ℚ) • U) 0 (by decide) (by decide) unit rfl rfl
  have m := tag p a x ((18:ℚ) • X 112-(4/5:ℚ) • U) 2 (by decide) (by decide) unit rfl rfl
  have t := tag p a x (((8*p:ℕ):ℚ) • X 111) 4 (by decide) (by decide) unit rfl rfl
  have q (i : ℕ) (hi : i<3) :
      dot (W (6+2*i)-W (6+2*i+1)) H = Stack.threshold 4 (i+1) (V 119) := by
    have s := tag p a x ((18:ℚ) • X 119-((9*(i:ℚ)+4)/5) • U) (6+2*i) (by omega)
      (by omega) unit (by
        rw [hinges,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega),
          show (6+2*i-6)/2=i by omega])
      (by
        rw [hinges,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega),
          show (6+2*i+1-6)/2=i by omega])
    rw [s,Stack.threshold]
    apply congrArg clip
    norm_num [dot_X,U,Stack.base,Stack.cap,unit]
    ring
  rw [dot_sub _ _ x] at l m
  simp only [dot_smul,U,dot_X,unit,mul_one,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast] at l m t
  have b (i : ℕ) (lo : 313 ≤ i) (hi : i<318) : Y i = dot (coeff i) H := by
    rw [atReg p a x _ (by omega),line,if_neg (by omega),if_pos (by omega),dot_zero,zero_add]
  refine ⟨(b 313 le_rfl (by decide)).trans l, (b 314 (by decide) (by decide)).trans m,
    (b 315 (by decide) (by decide)).trans t,?_,?_⟩
  · rw [b 316 (by decide) (by decide),show coeff 316=(W 6-W 7)-(W 8-W 9) from rfl,dot_sub]
    exact congrArg₂ (·-·) (q 0 (by decide)) (q 1 (by decide))
  · rw [b 317 (by decide) (by decide),show coeff 317=(W 8-W 9)-(W 10-W 11) from rfl,dot_sub]
    exact congrArg₂ (·-·) (q 1 (by decide)) (q 2 (by decide))

end
end Coconut.Relaxation.PrivatePC

-- Bounds.lean  SHA-256 39ef1129d5dd51b2a3ecf559ca1e96930931ea086a8f4f3955a54f25c218250f

namespace Coconut.Relaxation.PrivatePC
open FiniteCircuit F4SquareProductGates F4EncodedPopGate StaticScale
set_option maxHeartbeats 850000
set_option maxRecDepth 11000
noncomputable section

def In01 (t : ℝ) := 0 ≤ t ∧ t ≤ 1

theorem In01.abs {t : ℝ} (h : In01 t) : |t| ≤ 1 := by rw [abs_of_nonneg h.1];exact h.2
theorem In01.clip (t : ℝ) : In01 (Coconut.clip t) := by
  by_cases low : t ≤ 0
  · rw [clip_of_nonpos low];exact ⟨le_rfl,zero_le_one⟩
  have lo : 0≤t := by linarith
  rw [Coconut.clip,relu_of_nonneg lo]
  rcases le_total (t-1) 0 with h|h
  · rw [relu_of_nonpos h];exact ⟨by linarith,by linarith⟩
  · rw [relu_of_nonneg h];exact ⟨by linarith,by linarith⟩

theorem tag_bounds (t : ℝ) :
    In01 (zeroTag t) ∧ In01 (oneTag t) ∧ zeroTag t + oneTag t ≤ 1 := by
  have ant (k : ℕ) : Stack.threshold 4 (k+1) t ≤ Stack.threshold 4 k t := by
    have c : ∀ x y : ℝ, x ≤ y → clip x ≤ clip y := by
      intro x y h
      obtain ⟨lo,hi⟩ := In01.clip x
      obtain ⟨a,b⟩ := In01.clip y
      by_cases q : x ≤ 0
      · rw [clip_of_nonpos q];exact a
      by_cases w : y ≤ 1
      · rw [clip,clip,relu_of_nonneg (by linarith),relu_of_nonpos (by linarith),
          relu_of_nonneg (by linarith),relu_of_nonpos (by linarith)]
        linarith
      have one : clip y = 1 := by
        rw [clip,relu_of_nonneg (by linarith),relu_of_nonneg (by linarith)];ring
      rw [one];exact hi
    apply c
    norm_num [Stack.base,Stack.cap]
    linarith
  have z : zeroTag t = Stack.threshold 4 1 t - Stack.threshold 4 2 t := rfl
  have o : oneTag t = Stack.threshold 4 2 t - Stack.threshold 4 3 t := rfl
  have b (k : ℕ) : In01 (Stack.threshold 4 k t) := In01.clip _
  rw [z,o]
  exact ⟨⟨sub_nonneg.mpr (ant 1),by linarith [(b 1).2,(b 2).1]⟩,
    ⟨sub_nonneg.mpr (ant 2),by linarith [(b 2).2,(b 3).1]⟩,by linarith [(b 1).2,(b 3).1]⟩

variable (x : Vec 512)
local notation "V" => read x

/-- No branch-specific output condition appears in the input box. -/
structure Safe : Prop where
  unit : V 0=1
  low : ∀ i, i<313 → |V i| ≤ 1
  spacing : 0≤V 115
  mid : 0≤V 116
  top : 0≤V 117
  lanes : ∀ i, i<96 → 0≤V (121+i)

theorem features (p : ℕ) (a : ℚ) (ha : |(a:ℝ)|≤1/2) (ok : Safe x) :
    Bounded (feature p a x) := by
  intro i
  let j := i.val
  have eq : i = cell j := Fin.ext (Nat.mod_eq_of_lt i.isLt).symm
  have cap : j<512 := i.isLt
  change |feature p a x i| ≤ 1
  rw [eq]
  change |read (feature p a x) j| ≤ 1
  by_cases low : j<313
  · rw [kept _ _ _ _ low];exact ok.low j low
  obtain ⟨l,m,t,z,o⟩ := flags p a x ok.unit
  by_cases tags : j<318
  · have w := tag_bounds (V 119)
    have e : j=313 ∨ j=314 ∨ j=315 ∨ j=316 ∨ j=317 := by omega
    rcases e with e|e|e|e|e
    · rw [e,l];exact (In01.clip _).abs
    · rw [e,m];exact (In01.clip _).abs
    · rw [e,t];exact (In01.clip _).abs
    · rw [e,z];exact w.1.abs
    · rw [e,o];exact w.2.1.abs
  by_cases below : j<414
  · obtain ⟨k,jk⟩ : ∃ k, j=318+k := ⟨j-318,by omega⟩
    rw [jk,grow _ _ _ k (by omega),abs_abs]
    exact ok.low _ (by omega)
  by_cases before : j<511
  · obtain ⟨k,ek⟩ : ∃ k, j=414+k := ⟨j-414,by omega⟩
    rw [ek,spacingHinge _ _ _ k (by omega)]
    have pos : 0 ≤ V (if k<96 then 121+k else 116) := by
      split
      · exact ok.lanes k (by omega)
      · exact ok.mid
    obtain ⟨g,h⟩ := fold_bounds ok.spacing pos
    rw [abs_of_nonneg g]
    linarith [(abs_le.mp (ok.low 115 (by decide))).2]
  rw [show j=511 by omega,update_value]
  have b : (a:ℝ)*V 120 ≤ 1/2 := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (ok.low _ (by decide))).trans ha
  rw [relu]
  apply In01.abs
  refine ⟨le_max_right _ _,max_le ?_ zero_le_one⟩
  linarith [ok.spacing,ok.top,(abs_le.mp (ok.low 113 (by decide))).2]

end
end Coconut.Relaxation.PrivatePC

-- Guard.lean  SHA-256 011e5c193da672024112aef5c6d69b722b985f5ad43bed20c5752c415a8657d0

namespace Coconut.Relaxation.PrivatePC
open FiniteCircuit F4EncodedPopGate StaticScale
set_option maxHeartbeats 1350000
set_option maxRecDepth 11000
noncomputable section

private theorem neighbours : ∀ i j : Fin 21, i<j → source i.val = source j.val →
      (i.val=0 ∧ j.val=1) ∨
      (i.val=2 ∧ j.val=3) ∨
      (i.val=2 ∧ j.val=4) ∨
      (i.val=3 ∧ j.val=4) ∨
      (i.val=5 ∧ j.val=6) ∨
      (i.val=7 ∧ j.val=8) ∨
      (i.val=9 ∧ j.val=10) ∨
      (i.val=11 ∧ j.val=12) ∨
      (i.val=11 ∧ j.val=13) ∨
      (i.val=12 ∧ j.val=13) ∨
      (i.val=14 ∧ j.val=15) ∨
      (i.val=14 ∧ j.val=16) ∨
      (i.val=15 ∧ j.val=16) ∨
      (i.val=17 ∧ j.val=18) ∨
      (i.val=17 ∧ j.val=19) ∨
      (i.val=18 ∧ j.val=19) := by decide

theorem phase_lt : ∀ k : Fin 21, source k.val < 9 := by decide

variable (x : Vec 512)
local notation "V" => read x
structure Labels : Prop where
  unit : V 0=1
  l : In01 (V 313)
  m : In01 (V 314)
  t : In01 (V 315)
  z : In01 (V 316)
  o : In01 (V 317)
  digit : V 316 + V 317 ≤ 1

theorem labelled (p : ℕ) (a : ℚ) (ok : Safe x) : Labels (feature p a x) := by
  obtain ⟨l,m,t,z,o⟩ := flags p a x ok.unit
  have b := tag_bounds (V 119)
  constructor
  · rw [kept _ _ _ _ (by decide),ok.unit]
  · rw [l];exact In01.clip _
  · rw [m];exact In01.clip _
  · rw [t];exact In01.clip _
  · rw [z];exact b.1
  · rw [o];exact b.2.1
  · rw [o,z];exact b.2.2

variable {x} (h : Labels x)
include h

theorem nonneg (j : ℕ) : 0≤dot (missing j) x := by
  unfold missing
  split <;> simp only [U,dot_add,dot_sub,dot_X,dot_zero,h.unit] <;>
    linarith only [h.l.1,h.l.2,h.m.1,h.m.2,h.t.1,h.t.2,h.z.1,h.o.1,h.z.2,h.o.2]

theorem distinct (i j : Fin 21) (ord : i<j) (eq : source i.val=source j.val) :
    1 ≤ dot (missing i.val) x + dot (missing j.val) x := by
  rcases neighbours i j ord eq with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩
  all_goals rw [u,v]
  all_goals simp only [missing,U,dot_add,dot_sub,dot_X,h.unit]
  all_goals linarith only [h.l.1,h.l.2,h.m.1,h.m.2,h.t.1,h.t.2,h.z.1,h.o.1,h.digit]

theorem apart (i j : Fin 21) (ne : i≠j) (eq : source i.val=source j.val) :
    1 ≤ dot (missing i.val) x + dot (missing j.val) x := by
  rcases lt_or_gt_of_ne ne with a|a
  · exact distinct h i j a eq
  · rw [add_comm];exact distinct h j i a eq.symm

theorem select (k : Fin 21)
    (src : ∀ i, i<9 → V (98+i) = if i=source k.val then 1 else 0)
    (ok : dot (missing k.val) x=0) :
    dot (shift k.val) x=0 ∧ ∀ j : Fin 21, j≠k → dot (shift j.val) x ≤ -16 := by
  constructor
  · rw [shift,dot_smul,dot_add,dot_sub,U,dot_X,dot_X,h.unit,src _ (phase_lt k),
      if_pos rfl,ok];ring
  · intro j ne
    rw [shift,dot_smul,dot_add,dot_sub,U,dot_X,dot_X,h.unit,src _ (phase_lt j)]
    push_cast
    split
    next eq => linarith only [ok,apart h j k ne eq]
    next => linarith only [nonneg h j.val]

omit h in
theorem execute (p G : ℕ) (eps K : ℚ) (hp : 4≤p) (he : 0<eps)
    (hk : BosBounds.GainBudget eps K) (k : Fin 21) (hx : Safe x)
    (src : ∀ i, i<9 → V (98+i) = if i=source k.val then 1 else 0)
    (ok : dot (missing k.val) (feature p (fixedA p G eps K) x)=0)
    (i : ℕ) (lo : i<313) :
    read (Groups.run (pc p G eps K) x) i =
      dot (data p (fixedA p G eps K) (fixedD p G eps K) k.val i)
        (feature p (fixedA p G eps K) x) := by
  have s := select (labelled x p (fixedA p G eps K) hx) k (by
    intro j hj;rw [kept _ _ _ _ (by omega),src j hj]) ok
  have z := selected p G eps K hp he hk x k
    (features x p _ (constants (G:=G) hp he hk).1 hx) s.1 s.2 ⟨i,lo⟩
  have e : cell i = (⟨i,lo⟩ : Fin 313).castLE (by decide : 313≤512) :=
    Fin.ext (Nat.mod_eq_of_lt (by omega))
  rw [read,e]
  exact z

end
end Coconut.Relaxation.PrivatePC

-- Frame.lean  SHA-256 ed89b6e48bdf2597626a8b42427c13222cd1511dd48345d1a5495a3697a46168

namespace Coconut.Relaxation.PrivatePC
open FiniteCircuit F4SquareProductGates F4EncodedPopGate StaticScale
set_option maxHeartbeats 1100000
set_option maxRecDepth 10000
noncomputable section

structure Flat where
  word : ℝ
  sh : Fin 96 → ℝ
  phase : ℕ
  todo : ℝ := 0
  timer : ℝ := 0
  outer : ℝ := 0
  seed : ℝ := 0
  times : ℝ := 0
  pending : ℝ := 0
  bias : ℝ := 0
  y : ℝ := 0
  a : ℝ := 0
  h : ℝ := 0
  f : ℝ := 0
  operand : ℝ := 0
  rest : ℝ := 0
  acc : ℝ := 0
  hs : Fin 96 → ℝ := 0
  fs : Fin 96 → ℝ := 0

def laneAt (j : ℕ) : Fin 96 := ⟨j%96,Nat.mod_lt _ (by decide)⟩

namespace Flat
variable (u : Flat)

noncomputable def pixel (i : ℕ) : ℝ :=
  if i=0 then 1 else if i=1 then u.word else if i<98 then u.sh (laneAt (i-2)) else
  if i<107 then (if i=98+u.phase then 1 else 0) else
  if i=107 then u.todo else
  if i=108 then u.timer else
  if i=109 then u.outer else
  if i=110 then u.seed else
  if i=111 then u.times else
  if i=112 then u.pending else
  if i=113 then u.bias else
  if i=114 then u.y else
  if i=115 then u.a else
  if i=116 then u.h else
  if i=117 then u.f else
  if i=118 then u.operand else
  if i=119 then u.rest else
  if i=120 then u.acc else
  if i<217 then u.hs (laneAt (i-121)) else if i<313 then u.fs (laneAt (i-217)) else 0

noncomputable def draw : Vec 512 := fun i => u.pixel i.val

theorem obs (i : ℕ) (hi : i<512) : read u.draw i = u.pixel i := by
  simp only [read,draw,cell,Nat.mod_eq_of_lt hi]

@[simp] theorem unit : read u.draw 0 = 1 := rfl
@[simp] theorem req : read u.draw 1 = u.word := rfl
@[simp] theorem readtodo : read u.draw 107 = u.todo := rfl
@[simp] theorem readtimer : read u.draw 108 = u.timer := rfl
@[simp] theorem readouter : read u.draw 109 = u.outer := rfl
@[simp] theorem readseed : read u.draw 110 = u.seed := rfl
@[simp] theorem readtimes : read u.draw 111 = u.times := rfl
@[simp] theorem readpending : read u.draw 112 = u.pending := rfl
@[simp] theorem readbias : read u.draw 113 = u.bias := rfl
@[simp] theorem ready : read u.draw 114 = u.y := rfl
@[simp] theorem reada : read u.draw 115 = u.a := rfl
@[simp] theorem readh : read u.draw 116 = u.h := rfl
@[simp] theorem readf : read u.draw 117 = u.f := rfl
@[simp] theorem readoperand : read u.draw 118 = u.operand := rfl
@[simp] theorem readrest : read u.draw 119 = u.rest := rfl
@[simp] theorem readacc : read u.draw 120 = u.acc := rfl

theorem laneNum (i : Fin 96) : laneAt i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)

@[simp] theorem readsh (i : Fin 96) : read u.draw (2+i.val) = u.sh i := by
  rw [obs u _ (by omega),pixel,if_neg (by omega),if_neg (by omega),if_pos (by omega),
    Nat.add_sub_cancel_left,laneNum]

@[simp] theorem status (i : ℕ) (hi : i<9) :
    read u.draw (98+i) = if i=u.phase then 1 else 0 := by
  rw [obs u _ (by omega),pixel,if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_pos (by omega)]
  simp only [Nat.add_right_inj]

@[simp] theorem readhs (i : Fin 96) : read u.draw (121+i.val) = u.hs i := by
  rw [obs u _ (by omega),pixel,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_pos (by omega),Nat.add_sub_cancel_left,laneNum]

@[simp] theorem readfs (i : Fin 96) : read u.draw (217+i.val) = u.fs i := by
  rw [obs u _ (by omega),pixel,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_pos (by omega),Nat.add_sub_cancel_left,laneNum]

structure Good : Prop where
  word : In01 u.word
  shadows : ∀ i, |u.sh i| ≤ 1
  todo : In01 u.todo
  timer : In01 u.timer
  outer : In01 u.outer
  seed : In01 u.seed
  times : In01 u.times
  pending : In01 u.pending
  bias : In01 u.bias
  y : In01 u.y
  a : In01 u.a
  h : In01 u.h
  f : In01 u.f
  operand : In01 u.operand
  rest : In01 u.rest
  acc : In01 u.acc
  hs : ∀ i, In01 (u.hs i)
  fs : ∀ i, In01 (u.fs i)

variable {u} (ok : Good u)
include ok
theorem boxed (i : ℕ) : |u.pixel i| ≤ 1 := by
  have h : |(1:ℝ)|≤1 := by norm_num
  have z : |(0:ℝ)|≤1 := by norm_num
  have a (j : Fin 96) := (ok.hs j).abs
  have b (j : Fin 96) := (ok.fs j).abs
  let test (x : ℝ) := |x|≤1
  change test (u.pixel i)
  have f0 : test 0 := z
  have f1 : test 1 := h
  have f2 : test u.word := ok.word.abs
  have f3 : ∀ i, test (u.sh i) := ok.shadows
  have f4 : ∀ i, test (u.hs i) := a
  have f5 : ∀ i, test (u.fs i) := b
  have f6 : test u.todo := ok.todo.abs
  have f7 : test u.timer := ok.timer.abs
  have f8 : test u.outer := ok.outer.abs
  have f9 : test u.seed := ok.seed.abs
  have f10 : test u.times := ok.times.abs
  have f11 : test u.pending := ok.pending.abs
  have f12 : test u.bias := ok.bias.abs
  have f13 : test u.y := ok.y.abs
  have f14 : test u.a := ok.a.abs
  have f15 : test u.h := ok.h.abs
  have f16 : test u.f := ok.f.abs
  have f17 : test u.operand := ok.operand.abs
  have f18 : test u.rest := ok.rest.abs
  have f19 : test u.acc := ok.acc.abs
  simp only [pixel,apply_ite test,f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,f13,f14,f15,f16,f17,f18,f19,ite_self]

theorem safe : Safe u.draw := by
  refine ⟨u.unit,?_,by rw [reada];exact ok.a.1,by rw [readh];exact ok.h.1,
    by rw [readf];exact ok.f.1,?_⟩
  · intro i hi;rw [obs _ _ (by omega)];exact boxed ok i
  · intro i hi;exact (readhs u ⟨i,hi⟩).symm ▸ (ok.hs ⟨i,hi⟩).1

end Flat
end
end Coconut.Relaxation.PrivatePC

-- Rows.lean  SHA-256 a3bc8d7d02b63d4fb69aa29bf6dc9db30cbcf643498c36170861939c9affb811

namespace Coconut.Relaxation.PrivatePC.Flat
open FiniteCircuit F4SquareProductGates
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
noncomputable section

variable (p : ℕ) (a : ℚ) (u : Flat)
local notation "fx" => feature p a u.draw

theorem low (i : ℕ) (hi : i<313) : read fx i = read u.draw i := kept _ _ _ _ hi

theorem inc : read fx 511 = max 0 ((u.bias+(a:ℝ)*u.acc-u.f-u.a/2)/2) := by
  rw [update_value,readbias,readacc,readf,reada,relu,max_comm]

theorem fieldFold : read fx 510 = fold u.a u.h := by
  have z := spacingHinge p a u.draw 96 (by decide)
  simpa using z

noncomputable def nextLeft (u : Flat) : ℕ → ℝ
  | 0 | 2 | 5 | 9 => 10*u.todo-1
  | 1 | 3 => u.outer
  | 4 | 7 => u.timer
  | _ => 0

theorem nextLeft_eq (k : ℕ) : dot (left k) fx = nextLeft u k := by
  unfold left nextLeft
  split <;> simp only [pop,dot_smul,dot_sub,dot_zero,U,dot_X,
    low p a u 0 (by decide), low p a u 107 (by decide), low p a u 109 (by decide), low p a u 108 (by decide),
    unit,readtodo,readouter,readtimer,Rat.cast_ofNat]

noncomputable def nextTime (p : ℕ) (u : Flat) : ℕ → ℝ
  | 1 => 1
  | 2 => u.times
  | 3 => u.times-1/((8*p:ℕ):ℝ)
  | _ => 0

theorem nextTime_eq (k : ℕ) : dot (PrivatePC.times p k) fx = nextTime p u k := by
  unfold PrivatePC.times nextTime
  split <;> simp only [dot_smul,dot_sub,dot_zero,U,dot_X,
    low p a u 0 (by decide), low p a u 111 (by decide),
    unit,readtimes,Rat.cast_div,Rat.cast_natCast,Rat.cast_one,mul_one]

noncomputable def nextPending (u : Flat) : ℕ → ℝ
  | 0 | 1 => 0
  | 2 => StackStart.push u.pending
  | 7 => 10*u.pending-1
  | _ => u.pending

theorem nextPending_eq (k : ℕ) : dot (PrivatePC.pending k) fx = nextPending u k := by
  unfold PrivatePC.pending nextPending
  split <;> simp only [push,pop,StackStart.push,dot_smul,dot_add,dot_sub,dot_zero,U,dot_X,
    low p a u 0 (by decide), low p a u 112 (by decide),
    unit,readpending,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one]
  all_goals ring

noncomputable def nextSpacing (u : Flat) : ℕ → ℝ
  | 4 | 7 => 1
  | 5 | 9 => u.a/4
  | 10 | 11 | 12 | 13 | 14 | 15 => u.a
  | _ => 0

theorem nextSpacing_eq (k : ℕ) : dot (spacing k) fx = nextSpacing u k := by
  unfold spacing nextSpacing
  split <;> simp only [dot_smul,dot_zero,U,dot_X,
    low p a u 0 (by decide), low p a u 115 (by decide),
    unit,reada,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one]
  all_goals ring

noncomputable def nextY (a : ℚ) (u : Flat) : ℕ → ℝ
  | 16 => u.y + max 0 ((u.bias+(a:ℝ)*u.acc-u.f-u.a/2)/2)
  | 19 => 2*u.acc
  | _ => u.y

theorem nextY_eq (k : ℕ) : dot (yy k) fx = nextY a u k := by
  unfold yy nextY
  split <;> simp only [dot_smul,dot_add,dot_X,low p a u 114 (by decide),
    low p a u 120 (by decide),inc,ready,readacc,Rat.cast_ofNat]

noncomputable def nextF (u : Flat) : ℕ → ℝ
  | 7 => u.y
  | 9 => u.f-fold u.a u.h
  | 10 | 11 | 12 | 13 | 14 | 15 => u.f
  | _ => 0

theorem nextF_eq (k : ℕ) : dot (ff k) fx = nextF u k := by
  unfold ff nextF
  split <;> simp only [dot_sub,dot_zero,dot_X,low p a u 114 (by decide),
    low p a u 117 (by decide),fieldFold,ready,readf]

noncomputable def nextOperand (u : Flat) : ℕ → ℝ
  | 8 => u.y
  | 10 => u.f
  | 13 => u.acc
  | 11 | 12 | 14 | 15 | 17 | 18 => u.operand
  | _ => 0

theorem nextOperand_eq (k : ℕ) : dot (PrivatePC.operand k) fx = nextOperand u k := by
  unfold PrivatePC.operand nextOperand
  split <;> simp only [dot_zero,dot_X,low p a u 114 (by decide), low p a u 117 (by decide),
    low p a u 120 (by decide), low p a u 118 (by decide),ready,readf,readacc,readoperand]

noncomputable def nextRest (u : Flat) : ℕ → ℝ
  | 8 | 10 | 13 => u.word
  | 11 | 14 | 17 => 10*u.rest-1
  | 12 | 15 | 18 => 10*u.rest-2
  | _ => 0

theorem nextRest_eq (k : ℕ) : dot (PrivatePC.rest k) fx = nextRest u k := by
  unfold PrivatePC.rest nextRest
  split <;> simp only [pop,dot_smul,dot_sub,dot_zero,U,dot_X,
    low p a u 0 (by decide), low p a u 1 (by decide), low p a u 119 (by decide),
    unit,req,readrest,Rat.cast_ofNat,mul_one]

noncomputable def nextAcc (u : Flat) : ℕ → ℝ
  | 11 | 14 | 17 => u.acc/2
  | 12 | 15 | 18 => (u.acc+u.operand)/2
  | _ => 0

theorem nextAcc_eq (k : ℕ) : dot (accum k) fx = nextAcc u k := by
  unfold accum nextAcc
  split <;> simp only [dot_smul,dot_add,dot_zero,dot_X,low p a u 120 (by decide),
    low p a u 118 (by decide),readacc,readoperand,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one]
  all_goals ring

end
end Coconut.Relaxation.PrivatePC.Flat

-- Jump.lean  SHA-256 8f8e7a9a19f763466090040032b6106d1389a86424fd03fd8f32c04143181d4e

namespace Coconut.Relaxation.PrivatePC.Flat
open FiniteCircuit F4SquareProductGates StaticScale
set_option maxHeartbeats 950000
set_option maxRecDepth 10500
noncomputable section

variable (p : ℕ) (a d : ℚ) (u : Flat)
local notation "fx" => feature p a u.draw

noncomputable def amount : ℝ := ((a:ℝ)*(4+∑ j, u.fs j)+(d:ℝ))/4

noncomputable def jump (k : ℕ) : Flat where
  word := u.word
  sh := u.sh
  phase := target k
  todo := nextLeft u k
  timer := if k=0 then StackStart.push u.timer else u.timer
  outer := if k=0 then StackStart.push u.outer else u.outer
  seed := if k=0 then u.seed/2 else u.seed
  times := nextTime p u k
  pending := nextPending u k
  bias := if k=6 then amount a d u else u.bias
  y := nextY a u k
  a := nextSpacing u k
  h := if k=7 then u.y else if k=9 then fold u.a u.h else 0
  f := nextF u k
  operand := nextOperand u k
  rest := nextRest u k
  acc := nextAcc u k
  hs j := if k=4 then |u.sh j| else if k=5 then fold u.a (u.hs j) else 0
  fs j := if k=4 then |u.sh j| else if k=5 then u.fs j - fold u.a (u.hs j) else 0

theorem bias_eq : dot (PrivatePC.energy a d) fx = amount a d u := by
  have z (j : Fin 96) : dot (X (217+j.val)) fx = u.fs j := by
    rw [dot_X,low p a u _ (by omega),readfs]
  simp only [energy,dot_add,dot_smul,dot_sum,z,U,dot_X,low p a u 0 (by decide),unit,
    amount,Rat.cast_div,Rat.cast_add,Rat.cast_ofNat]
  ring

theorem each (j : Fin 96) : read fx (318+j.val) = |u.sh j| ∧
    read fx (414+j.val) = fold u.a (u.hs j) := by
  rw [grow p a u.draw _ j.isLt,readsh,spacingHinge p a u.draw _ (by omega),
    if_pos j.isLt,readhs,reada]
  exact ⟨rfl,rfl⟩

theorem high (k : ℕ) (j : Fin 96) :
    dot (lane k (121+j.val)) fx = (jump p a d u k).hs j ∧
    dot (lane k (217+j.val)) fx = (jump p a d u k).fs j := by
  have e := each p a u j
  simp only [lane,if_pos (show 121+j.val<217 by omega),if_neg (show ¬217+j.val<217 by omega),
    Nat.add_sub_cancel_left,jump,apply_ite (fun z => dot z fx),dot_sub,dot_zero,dot_X,
    e.1,e.2,low p a u (217+j.val) (by omega),readfs,and_self]

theorem scalar0 (k : ℕ) :
    dot (data p a d k 107) fx = (jump p a d u k).todo :=
  nextLeft_eq p a u k

private theorem push_on_zero (k i : ℕ) (hi : i < 313) :
    dot (if k = 0 then push i else X i) fx =
      if k = 0 then StackStart.push (read u.draw i) else read u.draw i := by
  split_ifs
  · rw [push,dot_smul,dot_add,U,dot_X,dot_X,low p a u i hi,low p a u 0 (by decide),
      unit,StackStart.push]
    push_cast
    ring
  · exact (dot_X _ _).trans (low p a u i hi)

theorem scalar1 (k : ℕ) :
    dot (data p a d k 108) fx = (jump p a d u k).timer :=
  push_on_zero p a u k 108 (by decide)

theorem scalar2 (k : ℕ) :
    dot (data p a d k 109) fx = (jump p a d u k).outer :=
  push_on_zero p a u k 109 (by decide)

theorem scalar3 (k : ℕ) :
    dot (data p a d k 110) fx = (jump p a d u k).seed := by
  change dot (if k=0 then (1/2:ℚ) • X 110 else X 110) fx =
    if k=0 then u.seed/2 else u.seed
  split_ifs
  · rw [dot_smul,dot_X,low p a u 110 (by decide),readseed]
    push_cast
    ring
  · exact (dot_X _ _).trans (low p a u 110 (by decide))

theorem scalar4 (k : ℕ) :
    dot (data p a d k 111) fx = (jump p a d u k).times :=
  nextTime_eq p a u k

theorem scalar5 (k : ℕ) :
    dot (data p a d k 112) fx = (jump p a d u k).pending :=
  nextPending_eq p a u k

theorem scalar6 (k : ℕ) :
    dot (data p a d k 113) fx = (jump p a d u k).bias := by
  change dot (if k=6 then energy a d else X 113) fx = if k=6 then amount a d u else u.bias
  split_ifs
  · exact bias_eq p a d u
  · exact (dot_X _ _).trans (low p a u 113 (by decide))

theorem scalar7 (k : ℕ) :
    dot (data p a d k 114) fx = (jump p a d u k).y :=
  nextY_eq p a u k

theorem scalar8 (k : ℕ) :
    dot (data p a d k 115) fx = (jump p a d u k).a :=
  nextSpacing_eq p a u k

theorem scalar9 (k : ℕ) :
    dot (data p a d k 116) fx = (jump p a d u k).h := by
  change dot (if k=7 then X 114 else if k=9 then X 510 else 0) fx =
    if k=7 then u.y else if k=9 then fold u.a u.h else 0
  split_ifs
  · exact (dot_X _ _).trans (low p a u 114 (by decide))
  · exact (dot_X _ _).trans (fieldFold p a u)
  · exact dot_zero _

theorem scalar10 (k : ℕ) :
    dot (data p a d k 117) fx = (jump p a d u k).f :=
  nextF_eq p a u k

theorem scalar11 (k : ℕ) :
    dot (data p a d k 118) fx = (jump p a d u k).operand :=
  nextOperand_eq p a u k

theorem scalar12 (k : ℕ) :
    dot (data p a d k 119) fx = (jump p a d u k).rest :=
  nextRest_eq p a u k

theorem scalar13 (k : ℕ) :
    dot (data p a d k 120) fx = (jump p a d u k).acc :=
  nextAcc_eq p a u k

end
end Coconut.Relaxation.PrivatePC.Flat

-- Control.lean  SHA-256 9564e6fcbd0c4d54eea8d22d3e49f48d783e711d616440e0db11a8953254dfe3

namespace Coconut.Relaxation.PrivatePC.Flat
open FiniteCircuit F4SquareProductGates StaticScale
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000
noncomputable section

variable (p : ℕ) (a d : ℚ) (u : Flat)
local notation "fx" => feature p a u.draw

theorem firstRows (k i : ℕ) (hi : i<107) :
    dot (data p a d k i) fx = (jump p a d u k).pixel i := by
  by_cases h : i<98
  · rw [data,if_pos h,dot_X,low p a u _ (by omega),obs _ _ (by omega),pixel,pixel]
    simp only [if_pos h,jump]
  rw [data,if_neg h,if_pos hi,pixel,if_neg (show i≠0 by omega),if_neg (show i≠1 by omega),if_neg h,if_pos hi]
  simp only [jump,apply_ite (fun z => dot z fx),U,dot_X,low p a u 0 (by decide),unit,dot_zero]
  rfl

theorem lastRows (k i : ℕ) (lo : 121 ≤ i) (hi : i<313) :
    dot (data p a d k i) fx = (jump p a d u k).pixel i := by
  rw [data,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  rw [pixel,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  by_cases h : i<217
  · rw [if_pos h]
    have j : (laneAt (i-121)).val=i-121 := Nat.mod_eq_of_lt (by omega)
    have v := (high p a d u k (laneAt (i-121))).1
    rw [j,Nat.add_sub_of_le lo] at v
    exact v
  · rw [if_neg h,if_pos hi]
    have j : (laneAt (i-217)).val=i-217 := Nat.mod_eq_of_lt (by omega)
    have v := (high p a d u k (laneAt (i-217))).2
    rw [j,Nat.add_sub_of_le (by omega)] at v
    exact v

theorem written (k i : ℕ) (hi : i<313) :
    dot (data p a d k i) fx = (jump p a d u k).pixel i := by
  by_cases lo : i<107
  · exact firstRows p a d u k i lo
  by_cases up : 121 ≤ i
  · exact lastRows p a d u k i up hi
  have cases : i=107 ∨ i=108 ∨ i=109 ∨ i=110 ∨ i=111 ∨ i=112 ∨ i=113 ∨ i=114 ∨ i=115 ∨ i=116 ∨ i=117 ∨ i=118 ∨ i=119 ∨ i=120 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact scalar0 p a d u k
  · exact scalar1 p a d u k
  · exact scalar2 p a d u k
  · exact scalar3 p a d u k
  · exact scalar4 p a d u k
  · exact scalar5 p a d u k
  · exact scalar6 p a d u k
  · exact scalar7 p a d u k
  · exact scalar8 p a d u k
  · exact scalar9 p a d u k
  · exact scalar10 p a d u k
  · exact scalar11 p a d u k
  · exact scalar12 p a d u k
  · exact scalar13 p a d u k

theorem tick (G : ℕ) (eps K : ℚ) (hp : 4 ≤ p) (he : 0<eps)
    (hk : BosBounds.GainBudget eps K) (k : Fin 21) (ok : u.Good)
    (ph : u.phase=source k.val)
    (hit : dot (missing k.val) (feature p (fixedA p G eps K) u.draw)=0) :
    Groups.run (pc p G eps K) u.draw =
      (jump p (fixedA p G eps K) (fixedD p G eps K) u k.val).draw := by
  funext i
  by_cases hi : i.val<313
  · have obs' : cell i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    have e := execute p G eps K hp he hk k (safe ok)
      (fun j hj => by rw [status u j hj,ph]) hit i.val hi
    rw [read,obs',written p _ _ u k.val i.val hi] at e
    exact e
  · rw [clean _ _ _ _ _ _ (by omega)]
    unfold draw
    rw [pixel,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]

end
end Coconut.Relaxation.PrivatePC.Flat

-- EncodePC.lean  SHA-256 af2cf67b72ef4481e92e9dce01449583ab529e3096344b28c732e5bf8484f7b9

namespace Coconut.Relaxation.PrivatePC
open FiniteCircuit hiding encode
open F4SquareProductGates StaticScale StackLoop StackStart
open F4EncodedPopGate (encode zeroTag oneTag)
open SeedCounter (code nonempty)
set_option maxHeartbeats 1600000
set_option maxRecDepth 11500
noncomputable section


/-- In a read the old square residual has expired. At final read y is the operand.
The retained outer word is a ghost for the unmodified physical slot 109. -/
noncomputable def rootFrame (x : Vec 96) (outer seed : ℝ) (b : Bank) (z : State) : Flat :=
  let base : Flat := {word:=b.word, sh:=x, phase:=3, timer:=b.timer, outer:=outer,
                      seed:=seed, bias:=b.charge/4}
  match z with
  | .next i y => {base with pending:=i, y:=y}
  | .square i y k s => {base with phase:=4,pending:=i,y:=y,todo:=k,a:=s.a,h:=s.h,f:=s.f}
  | .read (.first i y s) v r c =>
    {base with phase:=5,pending:=i,y:=y,a:=s.a,f:=s.f,operand:=v,rest:=r,acc:=c}
  | .read (.second i y s) v r c =>
    {base with phase:=6,pending:=i,y:=y,a:=s.a,f:=s.f,operand:=v,rest:=r,acc:=c}
  | .read .finish v r c => {base with phase:=7,y:=v,operand:=v,rest:=r,acc:=c}
  | .halt q => {base with phase:=8,y:=q}

noncomputable def pack (x : Vec 96) (word outer : ℝ) : PC 96 → Flat
  | .init w =>
    {word,sh:=x,phase:=0,todo:=w.left,timer:=w.inner,outer:=w.outer,seed:=w.seed}
  | .copy w m =>
    {word,sh:=x,phase:=1,todo:=m.left,timer:=w.inner,outer:=w.outer,seed:=w.seed,
     times:=m.times,pending:=m.out}
  | .norm w rem s =>
    {word,sh:=x,phase:=2,todo:=s.left,timer:=w.inner,outer:=w.outer,seed:=w.seed,
     pending:=rem,a:=(s.reg 0).a,hs:=fun i => (s.reg i).h,fs:=fun i => (s.reg i).f}
  | .root seed b z => rootFrame x outer seed b z

def Tags (p : ℕ) (outer : ℝ) : PC 96 → Prop
  | .init w => ∃ n, w.left=code n
  | .copy _ m => ∃ i n, m.times=frac (8*p) i ∧ m.left=code n
  | .norm w _ s => w.outer=outer ∧ (∀ i, (s.reg i).a=(s.reg 0).a) ∧ ∃ n,s.left=code n
  | .root _ _ (.next i _) => ∃ n,i=code n
  | .root _ _ (.square _ _ k _) => ∃ n,k=code n
  | .root _ _ (.read _ _ r _) => ∃ ds,r=encode ds
  | .root _ _ (.halt _) => True

def Legal (p : ℕ) (x : Vec 96) (word outer : ℝ) (z : PC 96) : Prop :=
  (pack x word outer z).Good ∧ Tags p outer z

noncomputable def miss (p : ℕ) (u : Flat) : ℕ → ℝ
  | 0 | 5 | 9 => 1 - nonempty u.todo
  | 1 | 6 | 10 => nonempty u.todo
  | 2 => (1-clip (((8*p:ℕ):ℝ)*u.times))+(1-nonempty u.todo)
  | 3 => (1-clip (((8*p:ℕ):ℝ)*u.times))+nonempty u.todo
  | 4 => clip (((8*p:ℕ):ℝ)*u.times)
  | 7 => 1-nonempty u.pending
  | 8 => nonempty u.pending
  | 11 | 14 | 17 => 1-zeroTag u.rest
  | 12 | 15 | 18 => 1-oneTag u.rest
  | 13 | 16 | 19 => zeroTag u.rest+oneTag u.rest
  | _ => 0

theorem miss_eq (p : ℕ) (a : ℚ) (u : Flat) (k : ℕ) :
    dot (missing k) (feature p a u.draw) = miss p u k := by
  obtain ⟨l,r,t,z,o⟩ := flags p a u.draw u.unit
  unfold missing miss
  split <;> simp only [dot_zero,dot_sub,dot_add,U,dot_X,l,r,t,z,o,Flat.low p a u 0 (by decide),
    Flat.unit,Flat.readtodo,Flat.readpending,Flat.readtimes,Flat.readrest]

theorem halt_bit (x : Vec 96) (word outer : ℝ) (z : PC 96) :
    (pack x word outer z).draw 106 = if (pack x word outer z).phase=8 then 1 else 0 := by
  have eq := (pack x word outer z).status 8 (by decide)
  simp only [eq_comm (a:=8)] at eq
  exact eq

theorem halt_iff (x : Vec 96) (word outer : ℝ) (z : PC 96) :
    (pack x word outer z).phase=8 ↔ Halt z := by
  cases z with
  | root seed b z =>
    cases z with
    | read dest t r u => cases dest <;> simp [pack,rootFrame,Halt]
    | _ => simp [pack,rootFrame,Halt]
  | _ => simp [pack,Halt]

end
end Coconut.Relaxation.PrivatePC

-- Ascend.lean  SHA-256 2b926617aa3df903b67f5a69d5473528afb22b4f417202f2fbed96fb674a2264

namespace Coconut.Relaxation.PrivatePC
open FiniteCircuit hiding encode
open F4SquareProductGates StaticScale StackLoop StackStart
open F4EncodedPopGate (encode zeroTag oneTag)
open SeedCounter (code nonempty)
set_option maxHeartbeats 1600000
set_option maxRecDepth 11500
noncomputable section


def Realizes (p G : ℕ) (eps K : ℚ) (x : Vec 96) (word outer : ℝ) (z : PC 96) : Prop :=
  Groups.run (pc p G eps K) (pack x word outer z).draw =
  (pack x word outer (Compact.next p (fixedA p G eps K) (fixedD p G eps K) x word z)).draw

variable {p G : ℕ} {eps K : ℚ} {x : Vec 96} {word outer : ℝ}
variable (hp : 4≤p) (he : 0<eps) (hk : BosBounds.GainBudget eps K)
local notation "A" => fixedA p G eps K
local notation "D" => fixedD p G eps K
local notation "frm" => pack x word outer

include hp he hk

theorem branch (k : Fin 21) {z : PC 96} (ok : (frm z).Good)
    (ph : (frm z).phase=source k.val) (hit : miss p (frm z) k.val=0)
    (eq : Flat.jump p A D (frm z) k.val=frm (Compact.next p A D x word z)) :
    Realizes p G eps K x word outer z := by
  exact (Flat.tick p _ G eps K hp he hk k ok ph ((miss_eq _ _ _ _).trans hit)).trans
    (congrArg Flat.draw eq)

theorem init_tick (w : Work) (h : Legal p x word outer (.init w)) :
    Realizes p G eps K x word outer (.init w) := by
  obtain ⟨ok,tag⟩ := h
  obtain ⟨n,e⟩ := (show ∃ n,w.left=code n from tag)
  cases n with
  | zero =>
    have m : nonempty w.left=0 := by rw [e,SeedCounter.code_zero,SeedCounter.nonempty_zero]
    refine branch (G:=G) hp he hk ⟨1,by decide⟩ ok rfl ?_ ?_
    · exact m
    · rw [Compact.next,if_neg (m.trans_ne zero_ne_one)]
      rfl
  | succ i =>
    have m : nonempty w.left=1 := by rw [e,SeedCounter.nonempty_succ]
    refine branch (G:=G) hp he hk ⟨0,by decide⟩ ok rfl ?_ ?_
    · exact sub_eq_zero.mpr m.symm
    · rw [Compact.next,if_pos m,StackStart.tick,if_pos m]
      rfl

theorem copy_tick (w : Work) (v : Mult) (h : Legal p x word outer (.copy w v)) :
    Realizes p G eps K x word outer (.copy w v) := by
  obtain ⟨ok,tag⟩ := h
  obtain ⟨i,n,e,r⟩ := (show ∃ i n,v.times=frac (8*p) i ∧ v.left=code n from tag)
  cases i with
  | zero =>
    have m : clip (((8*p:ℕ):ℝ)*v.times)=0 := by rw [e]; norm_num [frac,clip,relu]
    refine branch (G:=G) hp he hk ⟨4,by decide⟩ ok rfl ?_ ?_
    · exact m
    · rw [Compact.next,if_neg (m.trans_ne zero_ne_one)]
      rfl
  | succ i =>
    have m : clip (((8*p:ℕ):ℝ)*v.times)=1 := by rw [e];exact (plus _ i (by omega)).1
    cases n with
    | zero =>
      have l : nonempty v.left=0 := by rw [r,SeedCounter.code_zero,SeedCounter.nonempty_zero]
      refine branch (G:=G) hp he hk ⟨3,by decide⟩ ok rfl ?_ ?_
      · change 1-clip (((8*p:ℕ):ℝ)*v.times)+nonempty v.left=0
        rw [m,l,sub_self,add_zero]
      · rw [Compact.next,if_pos m,mult,if_pos m,if_neg (l.trans_ne zero_ne_one)]
        rfl
    | succ n =>
      have l : nonempty v.left=1 := by rw [r,SeedCounter.nonempty_succ]
      refine branch (G:=G) hp he hk ⟨2,by decide⟩ ok rfl ?_ ?_
      · change (1-clip (((8*p:ℕ):ℝ)*v.times))+(1-nonempty v.left)=0
        rw [m,l,sub_self,add_zero]
      · rw [Compact.next,if_pos m,mult,if_pos m,if_pos l]
        rfl

theorem norm_tick (w : Work) (r : ℝ) (s : Scan 96)
    (h : Legal p x word outer (.norm w r s)) :
    Realizes p G eps K x word outer (.norm w r s) := by
  obtain ⟨ok,tag⟩ := h
  obtain ⟨out,same,n,e⟩ := (show w.outer=outer ∧ (∀ i,(s.reg i).a=(s.reg 0).a) ∧
    ∃ n,s.left=code n from tag)
  cases n with
  | zero =>
    have m : nonempty s.left=0 := by rw [e,SeedCounter.code_zero,SeedCounter.nonempty_zero]
    refine branch (G:=G) hp he hk ⟨6,by decide⟩ ok rfl ?_ ?_
    · exact m
    · rw [Compact.next,if_neg (m.trans_ne zero_ne_one),← out]
      rfl
  | succ i =>
    have m : nonempty s.left=1 := by rw [e,SeedCounter.nonempty_succ]
    refine branch (G:=G) hp he hk ⟨5,by decide⟩ ok rfl ?_ ?_
    · exact sub_eq_zero.mpr m.symm
    · rw [Compact.next,if_pos m,scan,if_pos m]
      have hh : (fun j => fold (s.reg 0).a (s.reg j).h) =
          fun j => (squareStep (s.reg j)).h := by
        funext i
        rw [← same i]
        rfl
      have ff : (fun j => (s.reg j).f-fold (s.reg 0).a (s.reg j).h) =
          fun j => (squareStep (s.reg j)).f := by
        funext i
        rw [← same i]
        rfl
      simp only [pack,Flat.jump,show ¬(5:ℕ)=4 by decide,if_false,if_pos,hh,ff]
      rfl

end
end Coconut.Relaxation.PrivatePC

-- RootTick.lean  SHA-256 7087bcf2a3441e1cd08f91c8f0c74b4f4642349ab8852d96bd712c2ec9cfc76b

namespace Coconut.Relaxation.PrivatePC
open FiniteCircuit hiding encode
open F4SquareProductGates StaticScale StackLoop StackStart
open F4EncodedPopGate (encode zeroTag oneTag)
open SeedCounter (code nonempty)
set_option maxHeartbeats 1600000
set_option maxRecDepth 11500
noncomputable section


theorem pop0 (ds : List Bool) : 10*encode (false::ds)-1=encode ds := by
  have h := Stack.pop_cons (F4EncodedPopGate.glyph false) (ds.map F4EncodedPopGate.glyph)
  norm_num [Stack.base, Stack.digit,F4EncodedPopGate.glyph] at h
  exact h

theorem pop1 (ds : List Bool) : 10*encode (true::ds)-2=encode ds := by
  have h := Stack.pop_cons (F4EncodedPopGate.glyph true) (ds.map F4EncodedPopGate.glyph)
  norm_num [Stack.base, Stack.digit,F4EncodedPopGate.glyph] at h
  exact h

variable {p G : ℕ} {eps K : ℚ} {x : Vec 96} {word outer : ℝ}
variable (hp : 4≤p) (he : 0<eps) (hk : BosBounds.GainBudget eps K)
local notation "A" => fixedA p G eps K
local notation "D" => fixedD p G eps K
local notation "frm" => pack x word outer

include hp he hk

theorem next_tick (s : ℝ) (b : Bank) (i y : ℝ)
    (h : Legal p x word outer (.root s b (.next i y))) :
    Realizes p G eps K x word outer (.root s b (.next i y)) := by
  obtain ⟨ok,tag⟩ := h
  obtain ⟨n,rfl⟩ := (show ∃ n,i=code n from tag)
  cases n with
  | zero =>
    refine branch (G:=G) hp he hk ⟨8,by decide⟩ ok rfl ?_ ?_
    · exact SeedCounter.nonempty_zero
    · rw [Compact.next,step,SeedCounter.code_zero,SeedCounter.nonempty_zero,if_neg zero_ne_one]
      rfl
  | succ n =>
    refine branch (G:=G) hp he hk ⟨7,by decide⟩ ok rfl ?_ ?_
    · exact sub_eq_zero.mpr (SeedCounter.nonempty_succ n).symm
    · rw [Compact.next,step,SeedCounter.nonempty_succ,if_pos rfl]
      rfl

theorem square_tick (s : ℝ) (b : Bank) (i y k : ℝ) (z : SquareState)
    (h : Legal p x word outer (.root s b (.square i y k z))) :
    Realizes p G eps K x word outer (.root s b (.square i y k z)) := by
  obtain ⟨ok,tag⟩ := h
  obtain ⟨n,rfl⟩ := (show ∃ n,k=code n from tag)
  cases n with
  | zero =>
    refine branch (G:=G) hp he hk ⟨10,by decide⟩ ok rfl ?_ ?_
    · exact SeedCounter.nonempty_zero
    · rw [Compact.next,step,SeedCounter.code_zero,SeedCounter.nonempty_zero,if_neg zero_ne_one]
      rfl
  | succ n =>
    refine branch (G:=G) hp he hk ⟨9,by decide⟩ ok rfl ?_ ?_
    · exact sub_eq_zero.mpr (SeedCounter.nonempty_succ n).symm
    · rw [Compact.next,step,SeedCounter.nonempty_succ,if_pos rfl]
      rfl

theorem halt_tick (s : ℝ) (b : Bank) (y : ℝ)
    (h : Legal p x word outer (.root s b (.halt y))) :
    Realizes p G eps K x word outer (.root s b (.halt y)) := by
  have ok := h.1
  refine branch (G:=G) hp he hk ⟨20,by decide⟩ ok rfl ?_ ?_ <;> rfl

end
end Coconut.Relaxation.PrivatePC

-- ReadTick.lean  SHA-256 cfcd46647a88131bfb9092644157894ac4b57b3b01f7991c1be946af93175980

namespace Coconut.Relaxation.PrivatePC
open FiniteCircuit hiding encode
open F4SquareProductGates StaticScale StackLoop StackStart
open F4EncodedPopGate (encode zeroTag oneTag)
open SeedCounter (code nonempty)
set_option maxHeartbeats 1600000
set_option maxRecDepth 11500
noncomputable section


variable {p G : ℕ} {eps K : ℚ} {x : Vec 96} {word outer : ℝ}
variable (hp : 4≤p) (he : 0<eps) (hk : BosBounds.GainBudget eps K)
local notation "A" => fixedA p G eps K
local notation "D" => fixedD p G eps K
local notation "frm" => pack x word outer

include hp he hk

theorem read_tick (s : ℝ) (b : Bank) (dest : Return) (v r c : ℝ)
    (h : Legal p x word outer (.root s b (.read dest v r c))) :
    Realizes p G eps K x word outer (.root s b (.read dest v r c)) := by
  obtain ⟨ok,tag⟩ := h
  obtain ⟨ds,rfl⟩ := (show ∃ ds,r=encode ds from tag)
  have hv : v ∈ Set.Icc (0:ℝ) 1 := by cases dest <;> exact ok.operand
  have hc : c ∈ Set.Icc (0:ℝ) 1 := by cases dest <;> exact ok.acc
  cases ds with
  | nil =>
    have z := F4EncodedPopGate.tags_empty
    have g : zeroTag (encode [])+oneTag (encode [])=0 := by rw [z.1,z.2,add_zero]
    cases dest with
    | first =>
      refine branch (G:=G) hp he hk ⟨13,by decide⟩ ok rfl ?_ ?_
      · exact g
      · rw [Compact.next,step,F4EncodedPopGate.run_empty hv.2 hc.2]
        simp only [if_neg zero_ne_one]
        rfl
    | second =>
      refine branch (G:=G) hp he hk ⟨16,by decide⟩ ok rfl ?_ ?_
      · exact g
      · rw [Compact.next,step,F4EncodedPopGate.run_empty hv.2 hc.2]
        simp only [if_neg zero_ne_one]
        rfl
    | finish =>
      refine branch (G:=G) hp he hk ⟨19,by decide⟩ ok rfl ?_ ?_
      · exact g
      · rw [Compact.next,step,F4EncodedPopGate.run_empty hv.2 hc.2]
        simp only [if_neg zero_ne_one]
        rfl
  | cons d ds =>
    cases d with
    | false =>
      have g : 1-zeroTag (encode (false::ds))=0 :=
        sub_eq_zero.mpr (F4EncodedPopGate.tags_cons false ds).1.symm
      cases dest with
      | first =>
        refine branch (G:=G) hp he hk ⟨11,by decide⟩ ok rfl ?_ ?_
        · exact g
        · rw [Compact.next,step,F4EncodedPopGate.run_cons false ds hv hc.1]
          simp only [Bool.false_eq_true,if_false,add_zero,Flat.jump,Flat.nextRest,
            pack,rootFrame,pop0]
          rfl
      | second =>
        refine branch (G:=G) hp he hk ⟨14,by decide⟩ ok rfl ?_ ?_
        · exact g
        · rw [Compact.next,step,F4EncodedPopGate.run_cons false ds hv hc.1]
          simp only [Bool.false_eq_true,if_false,add_zero,Flat.jump,Flat.nextRest,
            pack,rootFrame,pop0]
          rfl
      | finish =>
        refine branch (G:=G) hp he hk ⟨17,by decide⟩ ok rfl ?_ ?_
        · exact g
        · rw [Compact.next,step,F4EncodedPopGate.run_cons false ds hv hc.1]
          simp only [Bool.false_eq_true,if_false,add_zero,Flat.jump,Flat.nextRest,
            pack,rootFrame,pop0]
          rfl
    | true =>
      have g : 1-oneTag (encode (true::ds))=0 :=
        sub_eq_zero.mpr (F4EncodedPopGate.tags_cons true ds).2.symm
      cases dest with
      | first =>
        refine branch (G:=G) hp he hk ⟨12,by decide⟩ ok rfl ?_ ?_
        · exact g
        · rw [Compact.next,step,F4EncodedPopGate.run_cons true ds hv hc.1]
          simp only [Flat.jump,Flat.nextRest,
            pack,rootFrame,pop1]
          rfl
      | second =>
        refine branch (G:=G) hp he hk ⟨15,by decide⟩ ok rfl ?_ ?_
        · exact g
        · rw [Compact.next,step,F4EncodedPopGate.run_cons true ds hv hc.1]
          simp only [Flat.jump,Flat.nextRest,
            pack,rootFrame,pop1]
          rfl
      | finish =>
        refine branch (G:=G) hp he hk ⟨18,by decide⟩ ok rfl ?_ ?_
        · exact g
        · rw [Compact.next,step,F4EncodedPopGate.run_cons true ds hv hc.1]
          simp only [Flat.jump,Flat.nextRest,
            pack,rootFrame,pop1]
          rfl

theorem encode_step {z : PC 96} (h : Legal p x word outer z) :
    Realizes p G eps K x word outer z := by
  cases z with
  | init => exact init_tick hp he hk _ h
  | copy => exact copy_tick hp he hk _ _ h
  | norm => exact norm_tick hp he hk _ _ _ h
  | root s b z =>
    cases z with
    | next => exact next_tick hp he hk _ _ _ _ h
    | square => exact square_tick hp he hk _ _ _ _ _ _ h
    | read => exact read_tick hp he hk _ _ _ _ _ _ h
    | halt => exact halt_tick hp he hk _ _ _ h

end
end Coconut.Relaxation.PrivatePC

-- Trail.lean  SHA-256 02de38b3e5094335d2da3100a78f49872b03caf59865428d8e0c2b3f1c9f3ed6

namespace Coconut.Relaxation.PrivatePC
open FiniteCircuit hiding encode
open F4SquareProductGates StaticScale StackLoop StackStart
open F4EncodedPopGate (encode zeroTag oneTag)
open SeedCounter (code nonempty)
set_option maxHeartbeats 1600000
set_option maxRecDepth 11500
noncomputable section


structure Trail {X : Type} (f : X → X) (P : X → Prop) (m : ℕ) (x y : X) : Prop where
  last : f^[m] x = y
  before : ∀ j<m, P (f^[j] x)

namespace Trail
variable {X Y : Type} {f : X → X} {P : X → Prop} {m n : ℕ} {x y z : X}

theorem zero : Trail f P 0 x x := ⟨rfl,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩

theorem one (h : P x) (e : f x = y) : Trail f P 1 x y := by
  refine ⟨e,?_⟩
  intro i hi
  rw [show i=0 by omega]
  exact h

theorem join (a : Trail f P m x y) (b : Trail f P n y z) : Trail f P (n+m) x z := by
  refine ⟨by rw [Function.iterate_add_apply,a.last,b.last],?_⟩
  intro i hi
  by_cases h : i<m
  · exact a.before i h
  rw [show i=i-m+m by omega,Function.iterate_add_apply,a.last]
  exact b.before _ (by omega)

theorem lift {g : Y → Y} {Q : Y → Prop} (u : X → Y)
    (commutes : ∀ i,g (u i)=u (f i)) (ok : ∀ i,P i → Q (u i)) (a : Trail f P m x y) :
    Trail g Q m (u x) (u y) := by
  have aux (k : ℕ) : g^[k] (u x) = u (f^[k] x) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',ih,commutes,Function.iterate_succ_apply']
  refine ⟨by rw [aux,a.last],?_⟩
  intro j hj
  rw [aux]
  exact ok _ (a.before j hj)
end Trail

theorem nil_ok : In01 0 := ⟨le_rfl,zero_le_one⟩
theorem unit_ok : In01 1 := ⟨zero_le_one,le_rfl⟩

theorem dec_ok (i : ℕ) : In01 (code i) :=
  ⟨(SeedCounter.code_bounds i).1,by linarith [(SeedCounter.code_bounds i).2]⟩

theorem seed_ok (i : ℕ) : In01 (WaitClock.seed i) :=
  ⟨(WaitClock.seed_bounds i).1.le,by linarith [(WaitClock.seed_bounds i).2]⟩

theorem word_ok (ds : List Bool) : In01 (encode ds) := by
  unfold encode
  obtain ⟨l,r⟩ := Stack.encode_bounds (ds.map F4EncodedPopGate.glyph)
  exact ⟨l,by linarith [Stack.cap_lt_half 4]⟩

theorem ratio_ok {u n : ℕ} (pos : 0 < n) (h : u ≤ n) : In01 (frac n u) := by
  unfold frac
  exact ⟨by positivity,(div_le_one (by positivity : (0:ℝ)<n)).mpr (by exact_mod_cast h)⟩

theorem sq_ok {x : ℝ} (h : In01 x) (j : ℕ) :
    let s := squareTrace x j
    In01 s.a ∧ In01 s.h ∧ In01 s.f := by
  intro s
  obtain ⟨a,b,c,d,e,_⟩ := squareTrace_spec x j h.1 h.2
  have ar : In01 s.a := by
    unfold s
    rw [a]
    exact ⟨by positivity,pow_le_one₀ (by norm_num) (by norm_num)⟩
  exact ⟨ar,⟨b,c.trans ar.2⟩,d,e⟩

end
end Coconut.Relaxation.PrivatePC

-- StartTrail.lean  SHA-256 2df9162936c672506e1db063a2e255b919efbd52f73d6e6e08ec311d3429ec7f

namespace Coconut.Relaxation.PrivatePC
open FiniteCircuit hiding encode
open PositiveQueryCalibration (localBits)
open F4SquareProductGates StaticScale StackLoop StackStart
open F4EncodedPopGate (encode zeroTag oneTag)
open SeedCounter (code nonempty)
set_option maxHeartbeats 1600000
set_option maxRecDepth 11500
noncomputable section


variable {p : ℕ} {a d : ℚ} {x : Vec 96} {word outer : ℝ}
variable (hx : ∀ i, |x i|≤1) (hw : In01 word) (hp : 0<p)
local notation "path" => Trail (Compact.next p a d x word) (Legal p x word outer)
include hx hw

theorem clock_path (i j : ℕ) :
    path i (.init (work p i j)) (.init (work p 0 (j+i))) := by
  induction i generalizing j with
  | zero => exact Trail.zero
  | succ i ih =>
    rw [show j+(i+1)=j+1+i by omega]
    refine Trail.join (Trail.one ?_ ?_) (ih (j+1))
    · exact ⟨⟨hw,hx,dec_ok _,dec_ok _,dec_ok _,seed_ok _,nil_ok,nil_ok,nil_ok,nil_ok,nil_ok,nil_ok,nil_ok,nil_ok,nil_ok,nil_ok,(fun _ => nil_ok),(fun _ => nil_ok)⟩,⟨i+1,rfl⟩⟩
    · have h : nonempty (work p (i+1) j).left=1 := SeedCounter.nonempty_succ i
      rw [Compact.next,if_pos h,tick_work]

include hp
theorem copy_ok (t i u v : ℕ) (hi : i≤8*p) :
    Legal p x word outer (.copy (work p 0 t) ⟨frac (8*p) i,code u,code v⟩) :=
  ⟨⟨hw,hx,dec_ok _,dec_ok _,dec_ok _,seed_ok _,ratio_ok (by omega) hi,dec_ok _,nil_ok,nil_ok,nil_ok,nil_ok,nil_ok,nil_ok,nil_ok,nil_ok,(fun _ => nil_ok),(fun _ => nil_ok)⟩,i,u,rfl,rfl⟩

theorem one_path (t i u v : ℕ) (hi : i+1≤8*p) :
    let w := work p 0 t
    path (u+1) (.copy w ⟨frac (8*p) (i+1),code u,code v⟩)
      (.copy w ⟨frac (8*p) i,w.outer,code (v+u)⟩) := by
  intro w
  have e := plus (8*p) i (by omega)
  induction u generalizing v with
  | zero =>
    apply Trail.one (copy_ok hx hw hp t _ 0 v hi)
    rw [Compact.next]
    simp only [mult,e.1,if_pos,SeedCounter.code_zero,SeedCounter.nonempty_zero,
      if_neg zero_ne_one,e.2,Nat.add_zero]
    rfl
  | succ u ih =>
    rw [show v+(u+1)=v+1+u by omega]
    refine Trail.join (Trail.one (copy_ok hx hw hp t _ (u+1) v hi) ?_) (ih (v+1))
    rw [Compact.next]
    simp only [mult,e.1,if_pos,SeedCounter.nonempty_succ,SeedCounter.pop,push_code]

theorem many_path (t i v : ℕ) (hi : i≤8*p) :
    let w := work p 0 t
    let k := localBits p t+Nat.clog 2 p+5
    path (i*(k+1)) (.copy w ⟨frac (8*p) i,code k,code v⟩)
      (.copy w ⟨frac (8*p) 0,code k,code (v+i*k)⟩) := by
  intro w k
  induction i generalizing v with
  | zero => simp only [Nat.zero_mul,Nat.add_zero];exact Trail.zero
  | succ i ih =>
    rw [Nat.succ_mul,Nat.succ_mul i k,show v+(i*k+k)=v+k+i*k by omega]
    exact Trail.join (one_path hx hw hp t i k v hi) (ih (v+k) (by omega))

omit hp in
theorem norm_ok (t r u j : ℕ) (ho : (work p 0 t).outer=outer) :
    Legal p x word outer (.norm (work p 0 t) (code r) (chart x u j)) := by
  have q (i : Fin 96) := sq_ok (x:=|x i|) ⟨abs_nonneg _,hx i⟩ j
  refine ⟨⟨hw,hx,dec_ok _,dec_ok _,dec_ok _,seed_ok _,nil_ok,dec_ok _,nil_ok,nil_ok,(q 0).1,nil_ok,nil_ok,nil_ok,nil_ok,nil_ok,fun i => (q i).2.1,fun i => (q i).2.2⟩,ho,?_,u,rfl⟩
  intro i
  exact (squareTrace_spec _ j (abs_nonneg _) (hx i)).1.trans
    (squareTrace_spec _ j (abs_nonneg _) (hx 0)).1.symm

omit hp in
theorem norm_path (t r u j : ℕ) (ho : (work p 0 t).outer=outer) :
    let w := work p 0 t
    path u (.norm w (code r) (chart x u j)) (.norm w (code r) (chart x 0 (j+u))) := by
  intro w
  induction u generalizing j with
  | zero => exact Trail.zero
  | succ u ih =>
    rw [show j+(u+1)=j+1+u by omega]
    refine Trail.join (Trail.one (norm_ok hx hw t r (u+1) j ho) ?_) (ih (j+1))
    rw [Compact.next]
    simp only [scan,chart,SeedCounter.nonempty_succ,if_pos,SeedCounter.pop,squareTrace]

end
end Coconut.Relaxation.PrivatePC

-- BeforeRoot.lean  SHA-256 f73df903866bbc566ac9ebaa0cd195905035ac6367d95b370d51e3c2a69bf71c

namespace Coconut.Relaxation.PrivatePC
open FiniteCircuit hiding encode
open PositiveQueryCalibration (localBits)
open F4SquareProductGates StaticScale StackLoop StackStart
open F4EncodedPopGate (encode zeroTag oneTag)
open SeedCounter (code nonempty)
set_option maxHeartbeats 1600000
set_option maxRecDepth 11500
noncomputable section


noncomputable def charge {n : ℕ} (p t : ℕ) (a d : ℚ) (x : Vec n) :=
  (a:ℝ)*(4+Compact.total (chart x 0 (localBits p t)))+(d:ℝ)

theorem start_path {p : ℕ} (a d : ℚ) {x : Vec 96} {word : ℝ}
    (hx : ∀ i, |x i|≤1) (hw : In01 word) (hp : 0<p) (t : ℕ) :
    let out := (work p 0 t).outer
    let b : Bank := ⟨code (localBits p t),word,charge p t a d x⟩
    Trail (Compact.next p a d x word) (Legal p x word out) (startTicks p t)
      (.init (inject p (code t)))
      (.root (WaitClock.seed (SeedCounter.rounds p t)) b (.next (code (count p t)) 0)) := by
  intro out b
  let w := work p 0 t
  let k := localBits p t + Nat.clog 2 p + 5
  let m := count p t
  let z := chart x (localBits p t) 0
  let path := Trail (Compact.next p a d x word) (Legal p x word out)
  have pos : 0<8*p := by omega
  have one : frac (8*p) (8*p) = 1 := div_self (by exact_mod_cast pos.ne')
  have f : path (t+1) (.init (inject p (code t))) (.copy w ⟨1,code k,0⟩) := by
    have c : path t (.init (work p t 0)) (.init (work p 0 t)) := by
      simpa only [Nat.zero_add] using clock_path (a:=a) (d:=d) (outer:=out) hx hw t 0
    rw [Nat.add_comm]
    refine c.join (Trail.one ?_ ?_)
    · exact ⟨⟨hw,hx,dec_ok _,dec_ok _,dec_ok _,seed_ok _,nil_ok,nil_ok,nil_ok,nil_ok,
        nil_ok,nil_ok,nil_ok,nil_ok,nil_ok,nil_ok,fun _ => nil_ok,fun _ => nil_ok⟩,0,rfl⟩
    · rw [Compact.next,if_neg (show nonempty (work p 0 t).left≠1 from
        SeedCounter.nonempty_zero.trans_ne zero_ne_one)]
      rfl
  have g : path (stages p t+1) (.copy w ⟨1,code k,0⟩) (.norm w (code m) z) := by
    have r := many_path (a:=a) (d:=d) (outer:=out) hx hw hp t (8*p) 0 le_rfl
    dsimp only at r
    rw [one,SeedCounter.code_zero,Nat.zero_add] at r
    rw [Nat.add_comm]
    refine r.join (Trail.one (copy_ok hx hw hp t 0 k m (by omega)) ?_)
    have c : clip (↑(8*p:ℕ)*frac (8*p) 0) ≠ 1 := by norm_num [frac,clip,relu]
    rw [Compact.next]
    simp only [if_neg c]
    rfl
  have n := norm_path (a:=a) (d:=d) (outer:=out) hx hw t m (localBits p t) 0 rfl
  dsimp only at n
  rw [Nat.zero_add] at n
  rw [startTicks,Nat.add_comm (localBits p t) 1]
  refine f.join (g.join (n.join (Trail.one (norm_ok hx hw t m 0 _ rfl) ?_)))
  have h : nonempty (chart x 0 (localBits p t)).left≠1 :=
    SeedCounter.nonempty_zero.trans_ne zero_ne_one
  rw [Compact.next,if_neg h]
  rfl

end
end Coconut.Relaxation.PrivatePC

-- Live.lean  SHA-256 5be39d508fab0f4a8d8a9126523bade4e4c4ca68043d3ef8e1395325bc94ccce

namespace Coconut.Relaxation.PrivatePC
open FiniteCircuit hiding encode
open PositiveQueryCalibration (localBits)
open F4SquareProductGates StaticScale StackLoop StackStart
open F4EncodedPopGate (encode zeroTag oneTag)
open SeedCounter (code nonempty)
set_option maxHeartbeats 1600000
set_option maxRecDepth 11500
noncomputable section


def ReturnOK : Return → Prop
  | .first i y z | .second i y z => In01 i ∧ In01 y ∧ In01 z.a ∧ In01 z.f
  | .finish => True

def Live : State → Prop
  | .next i y => (∃ n,i=code n) ∧ In01 y
  | .square i y k z => (∃ n,k=code n) ∧ In01 i ∧ In01 y ∧ In01 z.a ∧ In01 z.h ∧ In01 z.f
  | .read dest v r c => (∃ ds,r=encode ds) ∧ ReturnOK dest ∧ In01 v ∧ In01 c
  | .halt y => In01 y

theorem live_legal {x : Vec 96} {s outer : ℝ} {b : Bank} {p : ℕ} {word : ℝ}
    (hx : ∀ i, |x i|≤1) (ho : In01 outer) (hs : In01 s) (hw : In01 b.word)
    (ht : In01 b.timer) (hb : In01 (b.charge/4)) (z : State) (ok : Live z) :
    Legal p x word outer (.root s b z) := by
  cases z with
  | next i y =>
    obtain ⟨⟨n,rfl⟩,hy⟩ := (show (∃ n,i=code n) ∧ In01 y from ok)
    exact ⟨⟨hw,hx,nil_ok,ht,ho,hs,nil_ok,dec_ok n,hb,hy,nil_ok,nil_ok,nil_ok,nil_ok,nil_ok,nil_ok,(fun _ => nil_ok),(fun _ => nil_ok)⟩,n,rfl⟩
  | square i y k z =>
    simp only [Live] at ok
    obtain ⟨⟨n,rfl⟩,hi,hy,ha,hh,hf⟩ := ok
    exact ⟨⟨hw,hx,dec_ok n,ht,ho,hs,nil_ok,hi,hb,hy,ha,hh,hf,nil_ok,nil_ok,nil_ok,(fun _ => nil_ok),(fun _ => nil_ok)⟩,n,rfl⟩
  | read dest v r c =>
    simp only [Live] at ok
    obtain ⟨⟨ds,rfl⟩,hd,hv,hc⟩ := ok
    cases dest with
    | first i y z | second i y z =>
      simp only [ReturnOK] at hd
      obtain ⟨hi,hy,ha,hf⟩ := hd
      exact ⟨⟨hw,hx,nil_ok,ht,ho,hs,nil_ok,hi,hb,hy,ha,nil_ok,hf,hv,word_ok ds,hc,(fun _ => nil_ok),(fun _ => nil_ok)⟩,ds,rfl⟩
    | finish =>
      exact ⟨⟨hw,hx,nil_ok,ht,ho,hs,nil_ok,nil_ok,hb,hv,nil_ok,nil_ok,nil_ok,hv,word_ok ds,hc,(fun _ => nil_ok),(fun _ => nil_ok)⟩,ds,rfl⟩
  | halt y =>
    exact ⟨⟨hw,hx,nil_ok,ht,ho,hs,nil_ok,nil_ok,hb,ok,nil_ok,nil_ok,nil_ok,nil_ok,nil_ok,nil_ok,(fun _ => nil_ok),(fun _ => nil_ok)⟩,trivial⟩

variable (a : ℚ) (b : Bank)
local notation "passage" => Trail (step a b) Live

theorem read_path (dest : Return) (ds : List Bool) (x y : ℝ)
    (hd : ReturnOK dest) (hx : In01 x) (hy : In01 y) :
    passage (ds.length+1) (.read dest x (encode ds) y)
      (back a b (F4EncodedPopGate.reference x ds y) dest) := by
  induction ds generalizing y with
  | nil =>
    refine Trail.one ⟨⟨[],rfl⟩,hd,hx,hy⟩ ?_
    rw [step,F4EncodedPopGate.run_empty hx.2 hy.2]
    simp [F4EncodedPopGate.reference]
  | cons d ds ih =>
    have hb : In01 (F4EncodedPopGate.bitValue d x) := by
      cases d
      · exact nil_ok
      · exact hx
    have h : In01 ((y+F4EncodedPopGate.bitValue d x)/2) :=
      ⟨by linarith [hy.1,hb.1],by linarith [hy.2,hb.2]⟩
    refine Trail.join (Trail.one ⟨⟨d::ds,rfl⟩,hd,hx,hy⟩ ?_) (ih _ h)
    rw [step,F4EncodedPopGate.run_cons d ds hx hy.1]
    simp only [if_true,F4EncodedPopGate.bitValue]

theorem word_path (dest : Return) (ds : List Bool) (x : ℝ)
    (hd : ReturnOK dest) (hx : In01 x) (h : b.word=encode ds) :
    passage (ds.length+1) (.read dest x b.word 0) (back a b (value ds*x) dest) := by
  rw [h,mul_comm (value ds)]
  have e : F4EncodedPopGate.reference x ds 0=x*value ds := by
    simpa [value] using linear ds x 0
  rw [←e]
  exact read_path a b dest ds x 0 hd hx nil_ok

theorem square_path (i y : ℝ) (k j : ℕ) (hi : In01 i) (hy : In01 y) :
    passage (k+1) (.square i y (code k) (squareTrace y j))
      (.read (.first i y (squareTrace y (j+k))) (squareTrace y (j+k)).f b.word 0) := by
  induction k generalizing j with
  | zero =>
    refine Trail.one ⟨⟨0,rfl⟩,hi,hy,sq_ok hy j⟩ ?_
    simp [step,SeedCounter.nonempty_zero]
  | succ k ih =>
    rw [show j+(k+1)=j+1+k by omega]
    refine Trail.join (Trail.one ⟨⟨k+1,rfl⟩,hi,hy,sq_ok hy j⟩ ?_) (ih (j+1))
    rw [step,SeedCounter.nonempty_succ,if_pos rfl,SeedCounter.pop]
    rfl

end
end Coconut.Relaxation.PrivatePC

-- LoopTrail.lean  SHA-256 c7b376ba1b6e9d8b5d6594bd855401cb3a8dafa828094c2c605a8f9c4cc3eef7

namespace Coconut.Relaxation.PrivatePC
open FiniteCircuit hiding encode
open PositiveQueryCalibration (localBits)
open F4SquareProductGates StaticScale StackLoop StackStart
open F4EncodedPopGate (encode zeroTag oneTag)
open SeedCounter (code nonempty)
set_option maxHeartbeats 1600000
set_option maxRecDepth 11500
noncomputable section


variable (a : ℚ) (b : Bank)
local notation "passage" => Trail (step a b) Live

theorem once (T i : ℕ) (ds : List Bool) (y : ℝ)
    (timer : b.timer = code T) (word : b.word = encode ds)
    (hy : In01 y) (hl : value ds ∈ Set.Icc (0:ℝ) (1/8)) :
    passage (cost T ds.length) (.next (code (i+1)) y)
      (.next (code i) (update T a b.charge (value ds) y)) := by
  obtain ⟨ha,_,hz⟩ := sq_ok hy T
  have hx : In01 (value ds * (squareTrace y T).f) :=
    ⟨mul_nonneg hl.1 hz.1,(mul_le_of_le_one_right hl.1 hz.2).trans (by linarith [hl.2])⟩
  have sq := square_path a b (code i) y T 0 (dec_ok i) hy
  rw [Nat.zero_add,squareTrace] at sq
  have f := word_path a b (.first (code i) y (squareTrace y T)) ds _
    ⟨dec_ok i,hy,ha,hz⟩ hz word
  have g := word_path a b (.second (code i) y (squareTrace y T)) ds _
    ⟨dec_ok i,hy,ha,hz⟩ hx word
  rw [show cost T ds.length = ((ds.length+1)+(ds.length+1)+(T+1))+1 by unfold cost;omega]
  refine Trail.join (Trail.one ⟨⟨i+1,rfl⟩,hy⟩ ?_) (sq.join (f.join g))
  rw [step,SeedCounter.nonempty_succ,if_pos rfl,SeedCounter.pop,timer]

theorem rounds_path (T i j : ℕ) (ds : List Bool)
    (timer : b.timer = code T) (word : b.word = encode ds)
    (hl : value ds ∈ Set.Icc (0:ℝ) (1/8))
    (box : ∀ k, orbit T a b.charge (value ds) k ∈ Set.Icc (0:ℝ) 1) :
    passage (i*cost T ds.length) (.next (code i) (orbit T a b.charge (value ds) j))
      (.next (code 0) (orbit T a b.charge (value ds) (j+i))) := by
  induction i generalizing j with
  | zero => rw [Nat.zero_mul,Nat.add_zero]; exact Trail.zero
  | succ i ih =>
    rw [Nat.succ_mul,show j+(i+1)=j+1+i by omega]
    exact (once a b T i ds _ timer word (box j) hl).join (ih (j+1))

theorem loop_path (T M : ℕ) (ds : List Bool)
    (timer : b.timer = code T) (word : b.word = encode ds)
    (hl : value ds ∈ Set.Icc (0:ℝ) (1/8))
    (box : ∀ k, orbit T a b.charge (value ds) k ∈ Set.Icc (0:ℝ) 1) :
    passage (ticks T ds.length M) (.next (code M) 0)
      (.halt (2*(value ds * orbit T a b.charge (value ds) M))) := by
  have l := rounds_path a b T M 0 ds timer word hl box
  rw [Nat.zero_add,orbit] at l
  rw [ticks,Nat.add_comm]
  refine l.join (Trail.join (m:=1) (n:=ds.length+1) (Trail.one ⟨⟨0,rfl⟩,box M⟩ ?_)
    (word_path a b .finish ds _ trivial (box M) word))
  rw [step,SeedCounter.code_zero,SeedCounter.nonempty_zero,if_neg zero_ne_one]

end
end Coconut.Relaxation.PrivatePC

-- CircuitTrace.lean  SHA-256 88efb0b374b7cbb309c82efaa034c152d63ca0d67be377fa206d5634f3744fc9

namespace Coconut.Relaxation.PrivatePC
open FiniteCircuit hiding encode
open PositiveQueryCalibration (localBits)
open F4SquareProductGates StaticScale StackLoop StackStart
open F4EncodedPopGate (encode zeroTag oneTag)
open SeedCounter (code nonempty)
set_option maxHeartbeats 1600000
set_option maxRecDepth 11500
noncomputable section


open G2CaptureResidual
variable {p G : ℕ} {eps K : ℚ}
local notation "A" => fixedA p G eps K
local notation "D" => fixedD p G eps K

theorem charge_ok {n : ℕ} (h : 4+n≤p) (he : 0<eps) (hk : BosBounds.GainBudget eps K)
    (t : ℕ) {x : Vec n} (hx : ∀ i, |x i|≤1) : In01 (charge p t A D x/4) := by
  have hp : 4≤p := by omega
  have hp0 : 0<p := by omega
  have pos : (0:ℝ)<p := by positivity
  let u := chart x 0 (localBits p t)
  have b (i : Fin n) : In01 (u.reg i).f :=
    (sq_ok (x:=|x i|) ⟨abs_nonneg _,hx i⟩ (localBits p t)).2.2
  have lo : 0≤Compact.total u := Finset.sum_nonneg (fun i _ => (b i).1)
  have hi : Compact.total u≤(n:ℝ) := by
    calc
      _ ≤ ∑ _i : Fin n, (1:ℝ) := Finset.sum_le_sum (fun i _ => (b i).2)
      _ = _ := by simp
  have z : 4+Compact.total u≤(p:ℝ) :=
    by linarith [show (4:ℝ)+n≤p by exact_mod_cast h]
  obtain ⟨hb,hβ⟩ := gains he hk
  have fa := CaptureCoefficients.alpha_envelope p eps K hp0 hb hβ (CaptureScale.readRows G 0)
  have fd := CaptureCoefficients.gamma_nonnegative p eps K hb.1 hβ.1 _
    (CaptureCoefficients.read_rows_nonnegative G 0)
  obtain ⟨top,al,dl⟩ := StaticScale.finite p G eps K hp0 he hk 0
  have a0 : 0≤(A:ℝ) := by exact_mod_cast (by linarith only [fa.1,al.1] : 0≤A)
  have d0 : 0≤(D:ℝ) := by exact_mod_cast (by linarith only [fd,dl.1] : 0≤D)
  have ah : (A:ℝ) ≤ 2/p := by simpa using (Rat.cast_le (K:=ℝ)).mpr top
  have dh : (D:ℝ) ≤ 2 := (abs_le.mp (constants (G:=G) hp he hk).2).2
  change In01 (((A:ℝ)*(4+Compact.total u)+(D:ℝ))/4)
  exact ⟨by positivity,by linarith [(le_div_iff₀ pos).mp ah,mul_le_mul_of_nonneg_left z a0]⟩

noncomputable def initial (p t : ℕ) (x : Vec 96) (word : ℝ) :=
  (pack x word (work p 0 t).outer (.init (inject p (code t)))).draw

theorem real_path (he : 0<eps) (hk : BosBounds.GainBudget eps K) (hp : 4+96≤p)
    (t : ℕ) {x : Vec 96} (hx : ∀ i, |x i|≤1) (ds : List Bool)
    (hl : value ds ∈ Set.Icc (0:ℝ) (1/8))
    (box : ∀ k, orbit (localBits p t) A (charge p t A D x) (value ds) k ∈ Set.Icc (0:ℝ) 1) :
    let w := encode ds
    let f := Compact.next p A D x w
    let start := PC.init (p:=96) (inject p (code t))
    let frame := pack x w (work p 0 t).outer
    let Y := Groups.run (pc p G eps K)
    ∀ i≤chargeTicks p t ds.length, Y^[i] (initial p t x w) = (frame (f^[i] start)).draw ∧
      (frame (f^[i] start)).Good := by
  intro w f start frame Y
  let T := localBits p t
  let M := count p t
  let b : Bank := ⟨code T,w,charge p t A D x⟩
  let s := WaitClock.seed (SeedCounter.rounds p t)
  let out := (work p 0 t).outer
  let ans := 2*(value ds * orbit T A b.charge (value ds) M)
  have firstHalf := start_path A D hx (word_ok ds) (by omega : 0<p) t
  have tail := loop_path A b T M ds rfl rfl hl box
  have legal := live_legal (p:=p) (word:=w) (b:=b) (s:=s) (outer:=out)
    hx (dec_ok _) (seed_ok _) (word_ok ds) (dec_ok _) (charge_ok (G:=G) hp he hk t hx)
  have trace : Trail f (Legal p x w out) (chargeTicks p t ds.length) start (.root s b (.halt ans)) :=
    firstHalf.join (tail.lift (PC.root (p:=96) s b) (fun _ => rfl) legal)
  have all (i : ℕ) (hi : i≤chargeTicks p t ds.length) : Legal p x w out (f^[i] start) := by
    rcases hi.eq_or_lt with eq|lt
    · rw [eq,trace.last]
      have h : In01 ans := by
        unfold ans
        have u : In01 (orbit T A b.charge (value ds) M) := box M
        exact ⟨mul_nonneg (by norm_num) (mul_nonneg hl.1 u.1),
          by linarith [mul_le_of_le_one_right hl.1 u.2,hl.2]⟩
      exact legal _ h
    · exact trace.before _ lt
  intro i hi
  refine ⟨?_,(all i hi).1⟩
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih (by omega),Function.iterate_succ_apply']
    exact encode_step (G:=G) (by omega : 4≤p) he hk (trace.before i (by omega))

end
end Coconut.Relaxation.PrivatePC

-- Cold.lean  SHA-256 26b996acc1afd556fb361a2ae8f9fa3897526350b948a81b7a72e13e080387f1

namespace Coconut.Relaxation.PrivatePC
open FiniteCircuit hiding encode
open PositiveQueryCalibration (localBits)
open F4SquareProductGates StaticScale StackLoop StackStart
open F4EncodedPopGate (encode zeroTag oneTag)
open SeedCounter (code nonempty)
set_option maxHeartbeats 1600000
set_option maxRecDepth 11500
noncomputable section


structure Source (p t : ℕ) (x : Vec 96) (word : ℝ) (z : Vec 512) : Prop where
  unit : read z 0 = 1
  timer : read z 2 = code t
  bits : read z 3 = word
  saved : ∀ i : Fin 96, read z (i.val+4) = x i

theorem cold {p t : ℕ} {x : Vec 96} {word : ℝ} {z : Vec 512}
    (h : Source p t x word z) :
    Groups.eval (entry p) z = initial p t x word := by
  funext i
  have r1 : localBits p 0=2*Nat.clog 2 p+12 := by unfold localBits;omega
  have r2 : 2*Nat.clog 2 p+12+Nat.clog 2 p+5=SeedGrid.width p := by
    unfold SeedGrid.width;omega
  change dot ((entry p).A i) z + dot 0 _ = _
  rw [dot_zero,add_zero]
  simp only [entry,apply_ite (fun v => dot v z),dot_smul,U,dot_X,dot_zero,h.unit,
    h.bits,h.timer,SeedCounter.rational_cast,SeedGrid.seed_cast,mul_one,
    initial,pack,Flat.draw,Flat.pixel,inject,work,r1,r2,Nat.add_zero,Pi.zero_apply,ite_self]
  by_cases a : i.val=0
  · rw [if_pos a,if_pos a]
  rw [if_neg a,if_neg a]
  by_cases b : i.val=1
  · rw [if_pos b,if_pos b]
  rw [if_neg b,if_neg b]
  by_cases c : i.val<98
  · rw [if_pos (show 2 ≤ i.val ∧ i.val<98 from ⟨by omega,c⟩),if_pos c]
    have j := h.saved (laneAt (i.val-2))
    have v : (laneAt (i.val-2)).val = i.val-2 := Nat.mod_eq_of_lt (by omega)
    rw [v,show i.val-2+4=i.val+2 by omega] at j
    exact j
  rw [if_neg (show ¬(2 ≤ i.val ∧ i.val<98) by omega),if_neg c]
  by_cases d : i.val<107
  · rw [if_pos d,if_neg (show i.val≠107 by omega),if_neg (show i.val≠108 by omega),
      if_neg (show i.val≠109 by omega),if_neg (show i.val≠110 by omega)]
  · rw [if_neg d,if_neg (show i.val≠98 by omega)]

end
end Coconut.Relaxation.PrivatePC

-- LocalRun.lean  SHA-256 38905f8a5a53ef492775ea054e9f8863db983cc7fab0fd299a8b28da3ebfcd09

namespace Coconut.Relaxation.PrivatePC
open FiniteCircuit hiding encode
open PositiveQueryCalibration (localBits)
open F4SquareProductGates StaticScale StackLoop StackStart
open F4EncodedPopGate (encode zeroTag oneTag)
open SeedCounter (code nonempty)
set_option maxHeartbeats 1600000
set_option maxRecDepth 11500
noncomputable section


variable {p G : ℕ} {eps K : ℚ}
local notation "A" => fixedA p G eps K
local notation "D" => fixedD p G eps K

def see {n : ℕ} (hn : n=96) (x : Vec n) : Vec 96 :=
  fun i => x (i.cast hn.symm)

structure Output (p G : ℕ) (eps K : ℚ) (y s : ℝ) (k : ℕ) (inlet : Vec 512) : Prop where
  Q : ((Groups.run (pc p G eps K))^[k] inlet) 114 = y
  seed : ((Groups.run (pc p G eps K))^[k] inlet) 110 = s
  done : ((Groups.run (pc p G eps K))^[k] inlet) 106 = 1
  strict : ∀ i<k, ((Groups.run (pc p G eps K))^[i] inlet) 106 = 0
  box : ∀ i≤k, Bounded ((Groups.run (pc p G eps K))^[i] inlet)
  mid : ∀ i≤k, Bounded (feature p (fixedA p G eps K) ((Groups.run (pc p G eps K))^[i] inlet))

theorem local_run {n : ℕ} (hn : n=96) (he : 0<eps) (hk : BosBounds.GainBudget eps K)
    (hp : 4+96≤p) (t : ℕ) {x : Vec n} (hx : ∀ i, |x i|≤1) (ds : List Bool)
    (hl : value ds ∈ Set.Icc (0:ℝ) (1/8))
    (box : ∀ i, orbit (localBits p t) A (charge p t A D x) (value ds) i ∈ Set.Icc (0:ℝ) 1)
    {k : ℕ} (hk' : k≤chargeTicks p t ds.length) {b : Bank} {y s : ℝ}
    (before : ∀ i<k, ¬Halt ((Compact.next p A D x (encode ds))^[i] (.init (inject p (code t)))))
    (after : (Compact.next p A D x (encode ds))^[k] (.init (inject p (code t)))=.root s b (.halt y)) :
    Output p G eps K y s k (initial p t (see hn x) (encode ds)) := by
  subst n
  let w := encode ds
  let f := Compact.next p A D x w
  let start := PC.init (p:=96) (inject p (code t))
  let frame := pack x w (work p 0 t).outer
  let Y := Groups.run (pc p G eps K)
  let inlet := initial p t x w
  have each (i : ℕ) (hi : i≤k) : Y^[i] inlet = (frame (f^[i] start)).draw ∧
      (frame (f^[i] start)).Good := real_path he hk hp t hx ds hl box i (hi.trans hk')
  have last : Y^[k] inlet = (frame (.root s b (.halt y))).draw :=
    (each k le_rfl).1.trans (congrArg (fun z => (frame z).draw) after)
  change Output p G eps K y s k inlet
  refine ⟨congrFun last 114,congrFun last 110,congrFun last 106,?_,?_,?_⟩
  · intro i hi
    rw [(each i hi.le).1,halt_bit,if_neg ((halt_iff _ _ _ _).not.mpr (before i hi))]
  · intro i hi j
    rw [(each i hi).1]
    exact Flat.boxed (each i hi).2 j.val
  · intro i hi
    rw [(each i hi).1]
    exact features _ p _ (constants (G:=G) (by omega : 4≤p) he hk).1 (Flat.safe (each i hi).2)

end
end Coconut.Relaxation.PrivatePC

-- Wiring.lean  SHA-256 cc5cf63e8794aa6475ae3db7b495ad21d4764c3b5296c29ac62a52ed30b30172

namespace Coconut.Relaxation.PrivatePC
open FiniteCircuit hiding encode
open PositiveQueryCalibration (localBits)
open F4SquareProductGates StaticScale StackLoop StackStart
open F4EncodedPopGate (encode zeroTag oneTag)
open SeedCounter (code nonempty)
set_option maxHeartbeats 1600000
set_option maxRecDepth 11500
noncomputable section

open C7DeployedLayout C7R9Tap G2CaptureResidual DecodePrecisionSchedule G5SharpLoadTime
open ReferenceRawMoments (idealQuery)


def shadowRow (d : ℕ) (i : Fin 96) := Seal.atCell d ⟨69+i.val,by omega⟩
def sources {d : ℕ} (tape bits : Fin (base d)) (j : Fin 512) : Fin (base d) :=
  if j.val=2 then tape else if j.val=3 then bits
  else if h : 4≤j.val ∧ j.val<100 then shadowRow d ⟨j.val-4,by omega⟩
  else Seal.atCell d 0

theorem source_lane {d : ℕ} (tape bits : Fin (base d)) (i : Fin 96) :
    sources (d:=d) tape bits (cell (i.val+4)) = shadowRow d i := by
  have e : (cell (i.val+4)).val=i.val+4 := Nat.mod_eq_of_lt (by omega)
  have h : 4≤(cell (i.val+4)).val ∧ (cell (i.val+4)).val<100 := by omega
  rw [sources,if_neg (by omega),if_neg (by omega),dif_pos h]
  exact congrArg (shadowRow d) (Fin.ext (by change (cell (i.val+4)).val-4=i.val;omega))

variable {p d : ℕ} (R : ReadySlots.Layout p) (fit : C7DeployedLayout.Fits d R.base.base)
local notation "feed" => C7DeployedLayout.push (Seal.place R fit)
local notation "L" => R.base.base

theorem location (i : Fin 96) :
    (Seal.place R fit) (shadowRow d i) = NoPELayout.shadow L (i.castLE fit.shadow) := by
  apply Fin.ext
  change address L (69+i.val)=NoPELayout.shadowStart L+i.val
  unfold address
  split_ifs <;> omega

theorem source_live (hn : R.base.base.shadowCount=96) (t : ℕ) (ds : List Bool) (z : Vec (base d))
    (tape bits : Fin (base d))
    (unit : z (Seal.atCell d 0)=1) (timer : z tape=code t) (request : z bits=encode ds) :
    Source p t (see hn (Compact.view R (feed z))) (encode ds) (z ∘ sources (d:=d) tape bits) := by
  refine ⟨unit,timer,request,?_⟩
  intro i
  change z (sources (d:=d) tape bits (cell (i.val+4)))=feed z (NoPELayout.shadow L (i.castLE fit.shadow))
  rw [source_lane,←location R fit,push_image]

theorem high_slot (j : Fin (base d)) (hj : 205≤j.val) :
    ReadySlots.width R ≤ ((Seal.place R fit) j).val := by
  change NoPELayout.workStart L ≤ address L j.val
  unfold address
  split_ifs <;> omega

theorem save_eq (z w : Vec (base d)) (hold : ∀ i : Fin (base d), i.val<205 → w i=z i)
    (j : Fin p) (hj : ReadySlots.Shadow R j) : feed w j=feed z j := by
  by_cases h : ∃ i,Seal.place R fit i=j
  · obtain ⟨i,rfl⟩ := h
    rw [push_image,push_image]
    apply hold i
    exact lt_of_not_ge fun hi => not_le_of_gt (ReadySlots.shadow_before R _ hj) (high_slot R fit i hi)
  · rw [push_off _ _ _ h,push_off _ _ _ h]

theorem final_clear (e : Fin 512 ↪ Fin (base d)) (z : Vec (base d))
    (j : Fin (base d)) (hj : 205≤j.val) :
    Groups.eval (finish R fit e) z j=0 := by
  rw [finish_eval,Seal.inside]
  have high := high_slot R fit j hj
  have off : ¬ReadySlots.Shadow R (Seal.place R fit j) :=
    fun h => not_le_of_gt (ReadySlots.shadow_before R _ h) high
  have front (i : Fin 17) : Seal.place R fit j ≠ SampleSlots.reg R.base i := by
    rw [←Seal.front R fit i]
    intro eq
    have u : j.val=i.val := congrArg Fin.val ((Seal.place R fit).injective eq)
    omega
  have capture : Seal.place R fit j ≠ ReadySlots.capture R := by
    rw [←(Seal.high R fit).1]
    intro eq
    have u : j.val=27 := congrArg Fin.val ((Seal.place R fit).injective eq)
    omega
  simp only [Seal.finish,Seal.one,front,capture,off,or_self,if_false]

end
end Coconut.Relaxation.PrivatePC

-- Prefix.lean  SHA-256 20c2ccec7b83f11042e5fe5410e4574dfbaa801ef6696fc716b9c7c490a3d56d

namespace Coconut.Relaxation.PrivatePC
open FiniteCircuit hiding encode
open PositiveQueryCalibration (localBits)
open F4SquareProductGates StaticScale StackLoop StackStart
open F4EncodedPopGate (encode zeroTag oneTag)
open SeedCounter (code nonempty)
set_option maxHeartbeats 1600000
set_option maxRecDepth 11500
noncomputable section

open C7DeployedLayout C7R9Tap G2CaptureResidual DecodePrecisionSchedule G5SharpLoadTime
open ReferenceRawMoments (idealQuery)


structure Window (n : ℕ) where
  flag : Fin n
  space : Fin 512 ↪ Fin n
  high : 205 ≤ flag.val
  order : ∀ i, flag.val < (space i).val

namespace Window
variable {n : ℕ} (W : Window n)

def atOffset (s : ℕ) (lo : 206≤s) (room : s+512≤n) : Window n where
  flag := ⟨s-1,by omega⟩
  space := ⟨fun i => ⟨s+i.val,by omega⟩,fun i j e =>
    Fin.ext (Nat.add_left_cancel (show s+i.val=s+j.val from congrArg Fin.val e))⟩
  high := by change 205≤s-1;omega
  order := by intro i;change s-1<s+i.val;omega

def Outside (j : Fin n) : Prop := j≠W.flag ∧ (¬∃ i,W.space i=j)

theorem low {j : Fin n} (h : j.val<205) : W.Outside j := by
  have f := W.high
  constructor
  · intro e;rw [e] at h;omega
  · rintro ⟨i,rfl⟩
    have := W.order i
    omega

theorem off : ¬∃ i,W.space i=W.flag := by
  rintro ⟨i,eq⟩
  have u := W.order i
  rw [eq] at u
  exact u.false

variable (p G : ℕ) (eps K : ℚ) (src : Fin 512 → Fin n) (z : Vec n)

noncomputable def boot := Groups.eval (attach W.space W.flag src p) z
noncomputable def blocks := compile W.space (pc p G eps K)
noncomputable def atTick (i : ℕ) :=
  (Groups.run (W.blocks p G eps K))^[i] (W.boot p src z)
noncomputable def during (i r : ℕ) :=
  Groups.run ((W.blocks p G eps K).take r) (W.atTick p G eps K src z i)

local notation "Y" => W.atTick p G eps K src z
local notation "V" => W.during p G eps K src z

theorem readback (i : ℕ) :
    Y i ∘ W.space = (Groups.run (pc p G eps K))^[i] (Groups.eval (entry p) (z ∘ src)) := by
  induction i with
  | zero => exact warm W.space _ _ _ _
  | succ i ih =>
    unfold atTick blocks at *
    rw [Function.iterate_succ_apply',inside_program,ih,Function.iterate_succ_apply']

theorem steady (i : ℕ) (j : Fin n) (away : ¬∃ l,W.space l=j) :
    Y i j = if j=W.flag then z (src 0) else z j := by
  induction i with
  | zero => exact keep W.space _ _ _ _ j away
  | succ i ih =>
    unfold atTick blocks at *
    rw [Function.iterate_succ_apply',outside_program _ _ _ _ away,ih]

theorem freeze (unit : z (src 0)=1) (i r : ℕ) :
    V i r W.flag = 1 ∧ ∀ j, W.Outside j → V i r j=z j := by
  unfold during blocks
  constructor
  · rw [outside_before W.space _ _ _ W.off,steady _ _ _ _ _ _ _ _ _ W.off,if_pos rfl,unit]
  · intro j hj
    rw [outside_before W.space _ _ _ hj.2,steady _ _ _ _ _ _ _ _ _ hj.2,if_neg hj.1]

theorem visible (i r : ℕ) (hr : r<2) :
    V i r (W.space 106)=Y i (W.space 106) := by
  rcases (show r=0 ∨ r=1 by omega) with rfl|rfl
  · rfl
  · change Groups.eval (compileGroup W.space (front p (fixedA p G eps K))) (Y i) (W.space 106)=_
    rw [compile_on]
    exact kept p (fixedA p G eps K) (Y i ∘ W.space) 106 (by decide)

theorem mid (i : ℕ) :
    V i 1 ∘ W.space = feature p (fixedA p G eps K) (Y i ∘ W.space) :=
  funext (compile_on W.space (front p (fixedA p G eps K)) (Y i))

end Window

end
end Coconut.Relaxation.PrivatePC

-- Inlet.lean  SHA-256 486c9fadd7d59922d1a465f99d0f7670ba2c1fe76c2d7538c9f8af75cb6dee8c

namespace Coconut.Relaxation.PrivatePC
open FiniteCircuit hiding encode
open PositiveQueryCalibration (localBits)
open F4SquareProductGates StaticScale StackLoop StackStart
open F4EncodedPopGate (encode zeroTag oneTag)
open SeedCounter (code nonempty)
set_option maxHeartbeats 1600000
set_option maxRecDepth 11500
noncomputable section

open C7DeployedLayout C7R9Tap G2CaptureResidual DecodePrecisionSchedule G5SharpLoadTime
open ReferenceRawMoments (idealQuery)


variable {p d : ℕ} (R : ReadySlots.Layout p) (fit : C7DeployedLayout.Fits d R.base.base)
local notation "feed" => C7DeployedLayout.push (Seal.place R fit)

theorem packed_charge (G t : ℕ) (eps K : ℚ) (x : Vec p) :
    charge p t (fixedA p G eps K) (fixedD p G eps K) (Compact.view R x) =
      (fixedA p G eps K:ℝ)*(4+sumUpper R x (localBits p t))+(fixedD p G eps K:ℝ) := by
  have e : sumUpper R x (localBits p t) =
      Compact.total (chart (Compact.view R x) 0 (localBits p t)) :=
    Compact.sum R (chart x 0 (localBits p t))
  rw [e];rfl

def Returns (G n j : ℕ) (eps K : ℚ) (e : Fin 512 ↪ Fin (base d))
    (x : Vec p) (w : Vec (base d)) : Prop :=
  ∃ v : Vec p, ReadyNetwork.Prepared R (waitCount p n) v ∧
    Magnitude p (queryBits p n) (alpha p G (waitCount p n) eps K)
      (H R v G (waitCount p n) eps K) (-idealQuery n j) (v (ReadySlots.qprep R)) ∧
    feed (Groups.eval (finish R fit e) w) = ReadyReset.reset R v ∧
    ∀ i, ReadySlots.Shadow R i → v i=x i

theorem certified (hn : R.base.base.shadowCount=96) (G n j : ℕ) (eps K : ℚ)
    (e : Fin 512 ↪ Fin (base d)) (z : Vec (base d)) (tape bits : Fin (base d))
    (hj : j<n) (he : 0<eps) (hk : BosBounds.GainBudget eps K)
    (unit : z (Seal.atCell d 0)=1) (timer : z tape=code (queryBits p n))
    (req : z bits=encode (request n j))
    (valid : ∀ i,ReadySlots.Shadow R i → -1≤feed z i ∧ feed z i≤1) :
    ∃ k≤chargeTicks p (queryBits p n) (digits n), ∃ y s,
      Output p G eps K y s k (Groups.eval (entry p) (z ∘ sources (d:=d) tape bits)) ∧
      ∀ w : Vec (base d), w (e 114)=y → w (e 110)=s →
        (∀ i : Fin (base d), i.val<205 → w i=z i) → Returns R fit G n j eps K e (feed z) w := by
  let t := queryBits p n
  let ds := request n j
  let x := feed z
  have hp : 4+96≤p := by
    have := R.base.base.room
    have := R.base.base.analog_ge
    omega
  have hx (i : Fin R.base.base.shadowCount) : |Compact.view R x i|≤1 :=
    abs_le.mpr (valid _ (NoPELayout.shadow_range R.base.base i))
  obtain ⟨len,_,hl⟩ := ideal hj
  have box := (delivers_box R x G t eps K he hk valid hl).2
  rw [←packed_charge] at box
  obtain ⟨k,hk',before,b,y,s,out,ok⟩ := routed R fit e G n j eps K x hj he hk valid
  refine ⟨k,hk',y,s,?_,?_⟩
  · rw [cold (source_live R fit hn t ds z tape bits unit timer req)]
    exact local_run hn he hk hp t hx ds hl box (by rw [show ds.length=digits n from len];exact hk')
      before out
  · intro w q seed hold
    exact ok w ((hold _ (show (Seal.atCell d 0).val<205 by exact Nat.zero_lt_succ _)).trans unit)
      q seed (save_eq R fit z w hold)

end
end Coconut.Relaxation.PrivatePC

-- ReadyTrace.lean  SHA-256 282cf92f53df4239fa1640dcd3504be4e5f192c9a05f2a343c6acaba9553ca3c

namespace Coconut.Relaxation.PrivatePC
open FiniteCircuit hiding encode
open PositiveQueryCalibration (localBits)
open F4SquareProductGates StaticScale StackLoop StackStart
open F4EncodedPopGate (encode zeroTag oneTag)
open SeedCounter (code nonempty)
set_option maxHeartbeats 1600000
set_option maxRecDepth 11500
noncomputable section

open C7DeployedLayout C7R9Tap G2CaptureResidual DecodePrecisionSchedule G5SharpLoadTime
open ReferenceRawMoments (idealQuery)


variable {p d : ℕ} (R : ReadySlots.Layout p) (fit : C7DeployedLayout.Fits d R.base.base)
variable (W : Window (base d)) (tape bits : Fin (base d))
variable (G n j : ℕ) (eps K : ℚ) (z : Vec (base d))
local notation "feed" => C7DeployedLayout.push (Seal.place R fit)
local notation "src" => sources (d:=d) tape bits
local notation "Y" => W.atTick p G eps K src z
local notation "V" => W.during p G eps K src z
local notation "seal" => Groups.eval (finish R fit W.space)

/-- No requested query, post-state, read result or legal-prefix oracle.
All checkpoints are generated by iterating the two fixed compiled groups. -/
structure Segment (k : ℕ) : Prop where
  cap : k≤chargeTicks p (queryBits p n) (digits n)
  hold : ∀ i r, V i r W.flag=1 ∧ ∀ l, W.Outside l → V i r l=z l
  strict : ∀ i<k, ∀ r<2, V i r (W.space 106)=0
  atHalt : Y k (W.space 106)=1
  box : ∀ i≤k, Bounded (Y i ∘ W.space)
  mid : ∀ i≤k, Bounded (V i 1 ∘ W.space)
  clean : ∀ l : Fin (base d), 205≤l.val → seal (Y k) l=0
  result : Returns R fit G n j eps K W.space (feed z) (Y k)

theorem prepare (hn : R.base.base.shadowCount=96)
    (hj : j<n) (he : 0<eps) (hk : BosBounds.GainBudget eps K)
    (unit : z (Seal.atCell d 0)=1) (timer : z tape=code (queryBits p n))
    (req : z bits=encode (request n j))
    (valid : ∀ i,ReadySlots.Shadow R i → -1≤feed z i ∧ feed z i≤1) :
    ∃ k, Segment R fit W tape bits G n j eps K z k := by
  obtain ⟨k,hk',y,s,path,post⟩ :=
    certified R fit hn G n j eps K W.space z tape bits hj he hk unit timer req valid
  have guard := W.freeze p G eps K src z unit
  have proj := W.readback p G eps K src z
  refine ⟨k,hk',guard,?_,?_,?_,?_,final_clear R fit _ _,?_⟩
  · intro i hi r hr
    rw [Window.visible _ _ _ _ _ _ _ i r hr]
    exact (congrFun (proj i) 106).trans (path.strict i hi)
  · exact (congrFun (proj k) 106).trans path.done
  · intro i hi;rw [proj];exact path.box i hi
  · intro i hi;rw [Window.mid,proj];exact path.mid i hi
  · refine post _ ((congrFun (proj k) 114).trans path.Q)
      ((congrFun (proj k) 110).trans path.seed) ?_
    exact fun i hi => (guard k 0).2 i (W.low hi)

variable {R fit W tape bits G n j eps K z} {k : ℕ}

theorem Segment.fee (seg : Segment R fit W tape bits G n j eps K z k) (A : ℕ) :
    A*(k+2)≤rootTerms p n*(rootBits p n+1)*(20*A*(n+2)) := by
  have pos : 0<p := by have := R.base.base.room;omega
  apply (Nat.mul_le_mul_left A ((Nat.add_le_add_right seg.cap 2).trans (receipt p n pos))).trans
  exact le_of_eq (by ring)

/-- Other costs get the whole extra term and their own rate. There is one
shared Program and the private trace consumes only 20*A of its rate. -/
theorem Segment.price (seg : Segment R fit W tape bits G n j eps K z k)
    (P : Program) (A B other : ℕ) (rate : B+20*A≤P.rate)
    (cost : other≤((waitCount p n+1)^2+rootTerms p n*(rootBits p n+1))*(B*(n+2)^4)+extra P n) :
    other+A*(k+2) ≤
      ((waitCount p n+1)^2+rootTerms p n*(rootBits p n+1))*(P.rate*(n+2)^4)+extra P n := by
  let Z := (waitCount p n+1)^2+rootTerms p n*(rootBits p n+1)
  have part : A*(k+2)≤Z*(20*A*(n+2)^4) :=
    (seg.fee A).trans (Nat.mul_le_mul (Nat.le_add_left _ _)
      (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)))
  calc
    _ ≤ Z*(B*(n+2)^4)+extra P n+Z*(20*A*(n+2)^4) := Nat.add_le_add cost part
    _ = Z*((B+20*A)*(n+2)^4)+extra P n := by ring
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ rate)) _

end
end Coconut.Relaxation.PrivatePC

-- Seen.lean  SHA-256 f840a64ee5f75d67a799043bbf2bcc15d7990f7dbb8ef71034757fe040071c6b

namespace Coconut.Relaxation.PrivatePC
open FiniteCircuit hiding encode
open PositiveQueryCalibration (localBits)
open F4SquareProductGates StaticScale StackLoop StackStart
open F4EncodedPopGate (encode zeroTag oneTag)
open SeedCounter (code nonempty)
set_option maxHeartbeats 1600000
set_option maxRecDepth 11500
noncomputable section

open C7DeployedLayout C7R9Tap G2CaptureResidual DecodePrecisionSchedule G5SharpLoadTime
open ReferenceRawMoments (idealQuery)


variable {p d : ℕ} {R : ReadySlots.Layout p} {fit : C7DeployedLayout.Fits d R.base.base}
variable {W : Window (base d)} {tape bits : Fin (base d)}
variable {G n j : ℕ} {eps K : ℚ} {z : Vec (base d)} {k : ℕ}
local notation "src" => sources (d:=d) tape bits
local notation "Y" => W.atTick p G eps K src z
local notation "V" => W.during p G eps K src z
local notation "seal" => Groups.eval (finish R fit W.space)

/-- At an intermediate layer of the private pulse only old external rows,
a live selector and bounded local rows can be visible. -/
theorem window_box {m : ℕ} (U : Window m) {w : Vec m} (in_box : Bounded (w ∘ U.space))
    (flag : w U.flag=1) (out_box : ∀ l,U.Outside l → -1≤w l ∧ w l≤1) : WaitClock.Box w := by
  intro l
  by_cases e : l=U.flag
  · rw [e,flag];norm_num
  by_cases g : ∃ i,U.space i=l
  · obtain ⟨i,rfl⟩ := g
    exact abs_le.mp (in_box i)
  exact out_box _ ⟨e,g⟩

theorem seal_box {e : Fin 512 ↪ Fin (base d)} {w : Vec (base d)} (box : WaitClock.Box w) :
    WaitClock.Box (Groups.eval (finish R fit e) w) := by
  have b (i : Fin p) :
      |C7DeployedLayout.push (Seal.place R fit) (w ∘ portIndex e) i| ≤ 1 := by
    by_cases hi : ∃ l,Seal.place R fit l=i
    · obtain ⟨l,rfl⟩ := hi
      rw [push_image]
      exact abs_le.mpr (box _)
    · rw [push_off _ _ _ hi];norm_num
  intro i
  rw [finish_eval,Seal.inside,←abs_le]
  unfold Seal.finish
  split_ifs <;> first | exact b _ | rw [abs_neg]; exact b _ | norm_num

variable (seg : Segment R fit W tape bits G n j eps K z k)
include seg

theorem Segment.boxed (h : WaitClock.Box z) (i : ℕ) (hi : i≤k) (r : ℕ) (hr : r<2) :
    WaitClock.Box (V i r) := by
  obtain ⟨flag,out⟩ := seg.hold i r
  refine window_box W ?_ flag (fun l hl => by rw [out l hl];exact h l)
  rcases (show r=0 ∨ r=1 by omega) with rfl|rfl
  · exact seg.box i hi
  · exact seg.mid i hi

theorem Segment.sealed (h : WaitClock.Box z) : WaitClock.Box (seal (Y k)) :=
  seal_box (seg.boxed h k le_rfl 0 (by decide))

theorem Segment.cleared : seal (Y k) W.flag=0 ∧ ∀ i,seal (Y k) (W.space i)=0 := by
  refine ⟨seg.clean _ W.high,fun i => seg.clean _ (W.high.trans (W.order i).le)⟩

theorem Segment.early (i : ℕ) (hi : i<k) (r : ℕ) (hr : r<2) :
    V i r W.flag=1 ∧ V i r (W.space 106)=0 ∧ ∀ l,W.Outside l → V i r l=z l :=
  ⟨(seg.hold i r).1,seg.strict i hi r hr,(seg.hold i r).2⟩

theorem Segment.late :
    Y k W.flag=1 ∧ Y k (W.space 106)=1 ∧ ∀ l,W.Outside l → Y k l=z l :=
  ⟨(seg.hold k 0).1,seg.atHalt,(seg.hold k 0).2⟩

end
end Coconut.Relaxation.PrivatePC

-- ShiftBound.lean  SHA-256 363b5d5aed70fa1a29e6aacd18f24788e5860f168d5b84f0f4ebf0b82ad9c8b6

namespace Coconut.Relaxation.PrivatePC
open FiniteCircuit hiding encode
open PositiveQueryCalibration (localBits)
open F4SquareProductGates StaticScale StackLoop StackStart
open F4EncodedPopGate (encode zeroTag oneTag)
open SeedCounter (code nonempty)
set_option maxHeartbeats 1600000
set_option maxRecDepth 11500
noncomputable section

open C7DeployedLayout C7R9Tap G2CaptureResidual DecodePrecisionSchedule G5SharpLoadTime
open ReferenceRawMoments (idealQuery)


variable {x : Vec 512} (hx : Bounded x)
include hx
theorem coord (i : ℕ) : -1 ≤ read x i ∧ read x i ≤ 1 := abs_le.mp (hx _)

theorem miss_bound (k : ℕ) : |dot (missing k) x|≤4 := by
  unfold missing
  split <;> simp only [U,dot_add,dot_sub,dot_zero,dot_X] <;>
    apply abs_le.mpr <;> constructor <;>
    linarith only [coord hx 0,coord hx 313,coord hx 314,coord hx 315,coord hx 316,coord hx 317]

theorem shift_bound (k : ℕ) : |dot (shift k) x|≤96 := by
  simp only [shift,dot_smul,dot_add,dot_sub,U,dot_X,Rat.cast_neg,Rat.cast_ofNat]
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp (miss_bound hx k),coord hx 0,coord hx (98+source k)]

theorem hidden_bound (p G : ℕ) (eps K : ℚ) (hp : 4≤p) (he : 0<eps)
    (hk : BosBounds.GainBudget eps K) (i : Fin 13146) :
    let P := table p (fixedA p G eps K) (fixedD p G eps K)
    |dot ((SelectRows.mask P SelectRows.layout).C i) x|≤112 := by
  intro P
  let j := SelectRows.layout.symm i
  change |dot (SelectRows.heads P j) x|≤112
  rw [SelectRows.heads,dot_add]
  have lhs : |dot (P.shift j.1) x| ≤ 96 := shift_bound hx j.1.val
  have rhs : |dot (P.data j.1 j.2.1) x| ≤ 16 := candidates hx p G eps K hp he hk _ _
  apply (abs_add_le _ _).trans
  split
  · linarith
  · rw [dot_neg,abs_neg];linarith

end
end Coconut.Relaxation.PrivatePC

-- HingeBound.lean  SHA-256 19728155c8748e8aeff00a306e31347570b215c56a7c288c707fec6bf0eea474

namespace Coconut.Relaxation.PrivatePC
open FiniteCircuit hiding encode
open PositiveQueryCalibration (localBits)
open F4SquareProductGates StaticScale StackLoop StackStart
open F4EncodedPopGate (encode zeroTag oneTag)
open SeedCounter (code nonempty)
set_option maxHeartbeats 1600000
set_option maxRecDepth 11500
noncomputable section

open C7DeployedLayout C7R9Tap G2CaptureResidual DecodePrecisionSchedule G5SharpLoadTime
open ReferenceRawMoments (idealQuery)


variable {x : Vec 512} (hx : Bounded x)
include hx
theorem check_abs {v : Row} {r : ℝ} (h : |dot v x|≤r) (j : ℕ) :
    |dot (check v j) x| ≤ r+1 := by
  rw [check]
  split
  · linarith
  · rw [dot_sub,U,dot_X]
    exact (abs_sub _ _).trans (add_le_add h (hx _))

theorem short_abs (i : ℕ) {q : ℚ} (b : |(q:ℝ)|≤5) :
    |dot ((18:ℚ) • X i - q • U) x| ≤ 23 := by
  simp only [dot_sub,dot_smul,U,dot_X,Rat.cast_ofNat]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul]
  have f : |read x i| ≤ 1 := hx _
  have g : |read x 0| ≤ 1 := hx _
  rw [abs_of_pos (by norm_num : (0:ℝ)<18)]
  linarith [mul_le_of_le_one_right (abs_nonneg (q:ℝ)) g]

theorem hinges_abs {p : ℕ} {a : ℚ} (ha : |(a:ℝ)|≤1/2) (j : ℕ) :
    |dot (hinges p a j) x|≤8*p+24 := by
  have large : (24:ℝ)≤8*p+24 := by linarith [Nat.cast_nonneg (α:=ℝ) p]
  have small (i : ℕ) (q : ℚ) (b : |(q:ℝ)|≤5) :
      |dot (check ((18:ℚ) • X i - q • U) j) x| ≤ 8*p+24 :=
    (check_abs hx (short_abs hx i b) j).trans (by linarith)
  rw [hinges]
  split
  · exact small _ (4/5) (by norm_num [abs_div])
  split
  · exact small _ (4/5) (by norm_num [abs_div])
  split
  · have c : |dot (((8*p:ℕ):ℚ) • X 111) x| ≤ 8*p := by
      rw [dot_smul,dot_X,abs_mul,Rat.cast_natCast,Nat.cast_mul,Nat.cast_ofNat,abs_of_nonneg (by positivity : (0:ℝ)≤8*p)]
      exact mul_le_of_le_one_right (by positivity) (hx _)
    exact (check_abs hx c j).trans (by linarith)
  split
  · apply small
    have q : (((j-6)/2:ℕ):ℝ)≤2 := by exact_mod_cast (show (j-6)/2≤2 by omega)
    push_cast
    rw [abs_of_nonneg (by positivity)]
    linarith
  split
  · dsimp only
    split
    · rw [dot_X];exact (hx _).trans (by linarith)
    · rw [dot_neg,dot_X,abs_neg];exact (hx _).trans (by linarith)
  split
  · let t := if j<396 then 121+(j-204)/2 else 116
    have b (i : ℕ) (c : ℚ) (hc : |(c:ℝ)|≤1) :
        |dot (X i-c • X 115) x| ≤ 8*p+24 := by
      rw [dot_sub,dot_X,dot_smul,dot_X]
      apply (abs_sub _ _).trans
      rw [abs_mul]
      have f : |read x i|≤1 := hx _
      have g : |read x 115|≤1 := hx _
      linarith [mul_le_of_le_one_right (abs_nonneg (c:ℝ)) g]
    have v : (if j<396 then X (121+(j-204)/2) else X 116)=X t := by
      unfold t; split <;> rfl
    dsimp only
    rw [v]
    split
    · exact b t (1/2) (by norm_num [abs_div])
    · simpa only [one_smul] using b t 1 (by norm_num)
  split
  · simp only [dot_smul,dot_sub,dot_add,dot_X,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
    have g : |(a:ℝ)*read x 120|≤1/2 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hx _)).trans ha
    apply abs_le.mpr
    constructor <;> linarith only [coord hx 113,coord hx 117,coord hx 115,abs_le.mp g,large]
  · rw [dot_zero,abs_zero];linarith

theorem front_bound (p G : ℕ) (eps K : ℚ) (hp : 4≤p) (he : 0<eps)
    (hk : BosBounds.GainBudget eps K) (i : Fin 13146) :
    |dot ((front p (fixedA p G eps K)).C i) x|≤8*p+24 :=
  hinges_abs hx (constants (G:=G) hp he hk).1 i.val

end
end Coconut.Relaxation.PrivatePC

-- Follow.lean  SHA-256 f6c282761c8b518a8cfdf82bde24383787f1a0408f6cd6a1e8ed968624be3f04

namespace Coconut.Relaxation.PrivatePC
open FiniteCircuit hiding encode
open PositiveQueryCalibration (localBits)
open F4SquareProductGates StaticScale StackLoop StackStart
open F4EncodedPopGate (encode zeroTag oneTag)
open SeedCounter (code nonempty)
set_option maxHeartbeats 1600000
set_option maxRecDepth 11500
noncomputable section

open C7DeployedLayout C7R9Tap G2CaptureResidual DecodePrecisionSchedule G5SharpLoadTime
open ReferenceRawMoments (idealQuery)


variable {p d : ℕ} {R : ReadySlots.Layout p} {fit : C7DeployedLayout.Fits d R.base.base}
variable {W : Window (base d)} {tape bits : Fin (base d)}
variable {G n j : ℕ} {eps K : ℚ} {z : Vec (base d)} {k : ℕ}
local notation "src" => sources (d:=d) tape bits
local notation "Y" => W.atTick p G eps K src z
local notation "V" => W.during p G eps K src z
local notation "seal" => Groups.eval (finish R fit W.space)

/-- A replay lemma for a projection of one fixed actual trace. The selector
and HALT checks for the two ordinary groups are generated internally.
Nothing in the branch implementation premises receives k, a return value,
or the trajectory of abstract compact states. -/
theorem Segment.follow (seg : Segment R fit W tape bits G n j eps K z k)
    (box : WaitClock.Box z) (run : ℕ → Vec (base d)) (start : run 0=z)
    (init : run 1=W.boot p src (run 0))
    (pulse : ∀ i, (∀ r<2,
      let u := Groups.run ((W.blocks p G eps K).take r) (run i)
      WaitClock.Box u ∧ u W.flag=1 ∧ u (W.space 106)=0 ∧ ∀ l,W.Outside l → u l=z l) →
      run (i+1)=Groups.run (W.blocks p G eps K) (run i))
    (done : ∀ i, WaitClock.Box (run i) → run i W.flag=1 → run i (W.space 106)=1 →
      (∀ l,W.Outside l → run i l=z l) → run (i+1)=seal (run i)) :
    (∀ i≤k, run (i+1)=Y i) ∧
    (∀ i<k,run (i+1) (W.space 106)=0) ∧ run (k+1) (W.space 106)=1 ∧
    (∀ l : Fin (base d), 205≤l.val → run (k+2) l=0) ∧
    ∃ v : Vec p, ReadyNetwork.Prepared R (waitCount p n) v ∧
      Magnitude p (queryBits p n) (alpha p G (waitCount p n) eps K)
        (H R v G (waitCount p n) eps K) (-idealQuery n j) (v (ReadySlots.qprep R)) ∧
      C7DeployedLayout.push (Seal.place R fit) (run (k+2)) = ReadyReset.reset R v ∧
      ∀ l, ReadySlots.Shadow R l → v l=C7DeployedLayout.push (Seal.place R fit) z l := by
  have matchRun (i : ℕ) (hi : i≤k) : run (i+1)=Y i := by
    induction i with
    | zero => rw [init,start];rfl
    | succ i ih =>
      have eq := ih (by omega)
      have ok (r : ℕ) (hr : r<2) :
          WaitClock.Box (V i r) ∧ V i r W.flag=1 ∧ V i r (W.space 106)=0 ∧
          ∀ l,W.Outside l → V i r l=z l :=
        ⟨seg.boxed box i (by omega) r hr,seg.early i hi r hr⟩
      rw [pulse (i+1) (by rw [eq];exact ok),eq]
      exact (Function.iterate_succ_apply' _ _ _).symm
  have late := seg.late
  have reach := matchRun k le_rfl
  rw [←reach] at late
  have ready : run (k+2)=seal (Y k) := by
    rw [done (k+1) (by rw [reach];exact seg.boxed box k le_rfl 0 (by decide))
      late.1 late.2.1 late.2.2,reach]
  refine ⟨matchRun,?_,late.2.1,?_,?_⟩
  · intro i hi;rw [matchRun i hi.le];exact seg.strict i hi 0 (by decide)
  · rw [ready];exact seg.clean
  · rw [ready];exact seg.result

end
end Coconut.Relaxation.PrivatePC
