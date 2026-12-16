import Coconut.E3PrivateTrace

/-! Rational entries for the static PREP program.  The scale used below is
independent of the request and does not count the outer dispatch tables.
A probe of a real row is used only for its absolute value.  Grid membership
is proved on the rational expressions before any evaluation. -/
namespace Coconut.Relaxation.PrivatePC.Rational
open FiniteCircuit StaticScale SeedGrid G2CaptureResidual
open C7DeployedLayout C7R9Tap
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
noncomputable section

/-- These choices precede the layout, gain, depth and input. -/
def k : ℕ := 2
def w : ℕ := 4

variable {n m D : ℕ} {x y : ℚ}

theorem den_dvd (h : At D x) : x.den ∣ D := by
  obtain ⟨z,hz⟩ := h
  have eq : x.num * (D : ℤ) = z * (x.den : ℤ) := by
    have nonzero : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_pos.ne'
    have num := (div_eq_iff nonzero).mp x.num_div_den
    have v : (x.num : ℚ) * D = (z : ℚ) * x.den := by rw [num, ← hz]; ring
    exact_mod_cast v
  have t := congrArg Int.natAbs eq
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at t
  apply x.reduced.symm.dvd_of_dvd_mul_left
  rw [t]
  exact dvd_mul_left _ _

theorem at_zero (d : ℕ) : At d 0 := ⟨0,by simp⟩
theorem at_one (d : ℕ) : At d 1 := ⟨d,by simp⟩

theorem int_times (h : At D x) (b : ℕ) : At D (b*x) := by
  obtain ⟨z,hz⟩ := h
  refine ⟨b*z,?_⟩
  rw [Int.cast_mul,Int.cast_natCast,←hz]
  ring

theorem prod {d e : ℕ} (h : At d x) (g : At e y) : At (d*e) (x*y) := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := g
  refine ⟨i*j,?_⟩
  rw [Nat.cast_mul,Int.cast_mul,←hi,←hj]
  ring

theorem sumAt {ι : Type} [Fintype ι] {f : ι → ℚ} (h : ∀ i, At D (f i)) :
    At D (∑ i, f i) := by
  choose u hu using (show ∀ i, ∃ z : ℤ, (D:ℚ)*f i = z from h)
  exact ⟨∑ i, u i, by rw [Finset.mul_sum,Int.cast_sum]; simp only [hu]⟩

def RowAt (d : ℕ) (v : Fin n → ℚ) := ∀ j, At d (v j)

namespace RowAt
variable {u v : Fin n → ℚ}
theorem zero : RowAt D (0 : Fin n → ℚ) := fun _ => at_zero _
theorem basisRow (i : Fin n) : RowAt D (basis i) := by
  intro j
  unfold basis
  split
  · exact at_one _
  · exact at_zero _

theorem plus (a : RowAt D u) (b : RowAt D v) : RowAt D (u+v) :=
  fun i => (a i).add (b i)
theorem minus (a : RowAt D u) : RowAt D (-u) := fun i => (a i).neg
theorem sub (a : RowAt D u) (b : RowAt D v) : RowAt D (u-v) := by
  rw [sub_eq_add_neg]
  exact plus a b.minus

theorem all {ι : Type} [Fintype ι] {f : ι → Fin n → ℚ}
    (h : ∀ i, RowAt D (f i)) : RowAt D (∑ i, f i) := by
  intro j
  rw [Finset.sum_apply]
  exact sumAt (fun i => h i j)

theorem scale (a : At D x) (b : RowAt 1 v) : RowAt D (x • v) := by
  intro j
  simpa only [Nat.mul_one] using! prod a (b j)
theorem of_dvd (a : RowAt D v) (h : D ∣ m) : RowAt m v := fun j => (a j).up h
theorem lift (a : RowAt D v) : RowAt (D^k) v :=
  a.of_dvd (by rw [k,pow_two];exact dvd_mul_right _ _)
theorem twice (a : At D x) (b : RowAt D v) : RowAt (D^k) (x • v) := by
  rw [k,pow_two]
  exact fun i => prod a (b i)
end RowAt

private theorem bx (i : ℕ) : RowAt D (X i) := RowAt.basisRow _
private theorem bu : RowAt D U := bx _

private theorem intNat (d a : ℕ) : At d (a:ℚ) := by
  simpa using At.int d (a:ℤ)

private theorem small (d : ℕ) (hd : At d (1/40)) :
    At d (1/2) ∧ At d (1/4) ∧ At d (1/10) ∧ At d (4/5) := by
  exact ⟨by convert int_times hd 20 using 1;norm_num,
    by convert int_times hd 10 using 1;norm_num,
    by convert int_times hd 4 using 1;norm_num,
    by convert int_times hd 32 using 1;norm_num⟩

private theorem tagPrice (hd : At D (1/40)) (l : ℕ) :
    At D ((9*(l:ℚ)+4)/5) := by
  convert int_times hd (8*(9*l+4)) using 1
  push_cast
  ring

theorem shift_at (D i : ℕ) : RowAt D (shift i) := by
  have miss : RowAt 1 (missing i) := by
    unfold missing
    split <;> repeat' (first | exact bx _ | exact bu | exact RowAt.zero | apply RowAt.plus | apply RowAt.sub)
  have m : At D (-16) := by simpa using At.int D (-16)
  exact RowAt.scale m ((bu.sub (bx _)).plus miss)

section Grid
variable (p G : ℕ) (eps K : ℚ)
local notation "δ" => denominator p G eps K
local notation "a₀" => fixedA p G eps K
local notation "d₀" => fixedD p G eps K

theorem data_at (hp : 0<p) (r i : ℕ) : RowAt δ (data p a₀ d₀ r i) := by
  obtain ⟨_,_,time,forty⟩ := clock p G eps K hp
  obtain ⟨half,quarter,tenth,_⟩ := small δ forty
  have two : At δ 2 := by simpa using intNat δ 2
  have ten : At δ 10 := by simpa using intNat δ 10
  have pp (j) : RowAt δ (PrivatePC.push j) := RowAt.scale tenth ((bx _).plus bu)
  have po (j) : RowAt δ (pop j) := (RowAt.scale ten (bx _)).sub bu
  have le : RowAt δ (left r) := by
    unfold left
    split <;> first | exact po _ | exact bx _ | exact RowAt.zero
  have tm : RowAt δ (times p r) := by
    unfold times
    split <;> first | exact bu | exact bx _ | exact RowAt.zero |
      exact (bx _).sub (RowAt.scale time bu)
  have pe : RowAt δ (pending r) := by
    unfold pending
    split <;> first | exact po _ | exact pp _ | exact bx _ | exact RowAt.zero
  have sp : RowAt δ (spacing r) := by
    unfold spacing
    split <;> first | exact bx _ | exact bu | exact RowAt.zero | exact RowAt.scale quarter (bx _)
  have y0 : RowAt δ (yy r) := by
    unfold yy
    split <;> first | exact bx _ | exact (bx _).plus (bx _) | exact RowAt.scale two (bx _)
  have f0 : RowAt δ (ff r) := by
    unfold ff
    split <;> first | exact bx _ | exact (bx _).sub (bx _) | exact RowAt.zero
  have op : RowAt δ (operand r) := by
    unfold operand
    split <;> first | exact bx _ | exact RowAt.zero
  have rs : RowAt δ (rest r) := by
    unfold rest
    split <;> first | exact bx _ | exact po _ | exact RowAt.zero |
      exact (RowAt.scale ten (bx _)).sub (RowAt.scale two bu)
  have ac : RowAt δ (accum r) := by
    unfold accum
    split <;> first | exact RowAt.zero | exact RowAt.scale half (bx _) |
      exact RowAt.scale half ((bx _).plus (bx _))
  have la : RowAt δ (lane r i) := by
    unfold lane
    split_ifs <;> first | exact bx _ | exact (bx _).sub (bx _) | exact RowAt.zero
  have en : RowAt δ (energy a₀ d₀) := by
    have a : At δ a₀ := by
      simpa using (SeedGrid.scale p G eps K hp 1 (by decide) (by decide)).1
    have b := SeedGrid.scale p G eps K hp 4 (by decide) (by decide)
    have aq : At δ (a₀/4) := by simpa using b.1
    have dq : At δ (d₀/4) := by simpa using b.2
    exact (RowAt.scale (a.add dq) bu).plus (RowAt.scale aq (RowAt.all (fun _ => bx _)))
  have hf (j) : RowAt δ ((1/2:ℚ) • X j) := RowAt.scale half (bx j)
  simp only [data,apply_ite (RowAt δ),bx,bu,RowAt.zero,le,pp,hf,tm,pe,en,y0,sp,
    f0,op,rs,ac,la,ite_self]

theorem hinge_at (hp : 0<p) (j : ℕ) : RowAt (δ^k) (hinges p a₀ j) := by
  obtain ⟨time,_,_,forty⟩ := clock p G eps K hp
  obtain ⟨half,_,_,smallTag⟩ := small δ forty
  have a : At δ a₀ := by
    simpa using (SeedGrid.scale p G eps K hp 1 (by decide) (by decide)).1
  have eighteen : At δ 18 := by simpa using intNat δ 18
  have ch {u : Row} (h : RowAt δ u) : RowAt (δ^k) (check u j) := by
    unfold check
    split
    · exact h.lift
    · exact (h.sub bu).lift
  unfold hinges
  split
  · exact ch ((RowAt.scale eighteen (bx _)).sub (RowAt.scale smallTag bu))
  split
  · exact ch ((RowAt.scale eighteen (bx _)).sub (RowAt.scale smallTag bu))
  split
  · exact ch (RowAt.scale time (bx _))
  split
  · exact ch ((RowAt.scale eighteen (bx _)).sub (RowAt.scale (tagPrice forty _) bu))
  split
  · split
    · exact bx _
    · exact (bx _).minus
  split
  · have v : RowAt δ (if j<396 then X (121+(j-204)/2) else X 116) := by split <;> exact bx _
    dsimp only
    split
    · exact (v.sub (RowAt.scale half (bx _))).lift
    · exact (v.sub (bx _)).lift
  split
  · exact RowAt.twice half ((((bx _).plus (RowAt.scale a (bx _))).sub (bx _)).sub
      (RowAt.scale half (bx _)))
  · exact RowAt.zero

theorem mask_at (hp : 0<p) (i : Fin 13146) :
    RowAt δ ((SelectRows.mask (table p a₀ d₀) SelectRows.layout).C i) := by
  let j := SelectRows.layout.symm i
  change RowAt δ (SelectRows.heads (table p a₀ d₀) j)
  unfold SelectRows.heads
  apply RowAt.plus (shift_at _ _)
  split
  · exact data_at p G eps K hp _ _
  · exact (data_at p G eps K hp _ _).minus

end Grid

/-- Coordinate bound on the same rational grid for every row. -/
def Limited (d : ℕ) (b : ℚ) (v : Fin n → ℚ) : Prop :=
  RowAt d v ∧ ∀ j, |v j| ≤ b

namespace Limited
variable {u v : Fin n → ℚ} {a b : ℚ}

theorem widen (h : Limited D a v) (le : a ≤ b) : Limited D b v :=
  ⟨h.1,fun j => (h.2 j).trans le⟩
theorem up (h : Limited D b v) : Limited (D^k) b v := ⟨h.1.lift,h.2⟩
theorem zero (hb : 0≤b) : Limited D b (0 : Fin n → ℚ) :=
  ⟨RowAt.zero,fun _ => (abs_zero (α:=ℚ)).le.trans hb⟩
theorem basic (i : Fin n) : Limited D 1 (basis i) := by
  refine ⟨RowAt.basisRow i,fun j => ?_⟩
  unfold basis
  split <;> norm_num
theorem neg (h : Limited D b v) : Limited D b (-v) := by
  exact ⟨h.1.minus,fun j => by simpa only [Pi.neg_apply,abs_neg] using h.2 j⟩
theorem plus (h : Limited D a u) (g : Limited D b v) : Limited D (a+b) (u+v) :=
  ⟨h.1.plus g.1,fun j => (abs_add_le _ _).trans (add_le_add (h.2 j) (g.2 j))⟩
theorem sub (h : Limited D a u) (g : Limited D b v) : Limited D (a+b) (u-v) := by
  rw [sub_eq_add_neg]
  exact h.plus g.neg

theorem scalar (hx : At D x) (le : |x|≤1) (i : Fin n) :
    Limited D 1 (x • basis i) := by
  refine ⟨RowAt.scale hx (RowAt.basisRow _),fun j => ?_⟩
  simp only [Pi.smul_apply,smul_eq_mul,basis]
  split <;> simp [le]

theorem sum {f : Fin m → Fin n → ℚ} (h : ∀ i, Limited D b (f i)) :
    Limited D (m*b) (∑ i, f i) := by
  refine ⟨RowAt.all (fun i => (h i).1),fun j => ?_⟩
  rw [Finset.sum_apply]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (fun i _ => (h i).2 j)).trans (by simp))

/-- Evaluate a bound on the coordinate vectors. This supplies no grid
information; the separate hypothesis is essential. -/
theorem probe {row : Row} (hr : RowAt D row) (b : ℚ)
    (test : ∀ v : Vec 512, Bounded v → |dot row v| ≤ (b:ℝ)) : Limited D b row := by
  refine ⟨hr,fun j => ?_⟩
  let v : Vec 512 := fun i => if i=j then 1 else 0
  have box : Bounded v := by intro i; unfold v; split <;> norm_num
  have eq : dot row v = (row j : ℝ) := by simp [dot,v]
  have a := test v box
  rw [eq] at a
  exact_mod_cast a

/-- The deployed compiler uses this very sum. Injectivity prevents
any increase of the bound in an arbitrarily large surrounding layout. -/
theorem embed (h : Limited D b v) (hb : 0 ≤ b) (e : Fin n ↪ Fin m) :
    Limited D b (gather e v) := by
  refine ⟨RowAt.all (fun i => RowAt.scale (h.1 i) (RowAt.basisRow _)),fun j => ?_⟩
  unfold gather
  rw [Finset.sum_apply]
  by_cases visible : ∃ i, e i=j
  · obtain ⟨i,rfl⟩ := visible
    rw [Finset.sum_eq_single i]
    · simpa [basis] using h.2 i
    · intro l _ ne
      simp [basis, show e l ≠ e i from fun eq => ne (e.injective eq)]
    · simp
  · rw [Finset.sum_eq_zero]
    · simpa using hb
    · intro i _
      simp [basis, show e i ≠ j from fun eq => visible ⟨i,eq⟩]
end Limited

/-- Entry and finish can route several different output rows through
the same source port. Each output row has at most one live source. -/
def Single (d : ℕ) (v : Fin n → ℚ) : Prop :=
  v = 0 ∨ ∃ i : Fin n, ∃ q : ℚ, At d q ∧ |q| ≤ 1 ∧ v = q • basis i

namespace Single
variable {v : Fin n → ℚ}
theorem zero : Single D (0 : Fin n → ℚ) := .inl rfl
theorem basic (i : Fin n) : Single D (basis i) :=
  .inr ⟨i,1,at_one _,by norm_num,(one_smul _ _).symm⟩
theorem negBasic (i : Fin n) : Single D (-basis i) :=
  .inr ⟨i,-1,(at_one _).neg,by norm_num,by rw [neg_one_smul]⟩
theorem scalar (i : Fin n) (h : At D x) (le : |x|≤1) : Single D (x • basis i) :=
  .inr ⟨i,x,h,le,rfl⟩
theorem limited (h : Single D v) : Limited D 1 v := by
  rcases h with rfl|⟨i,q,ha,hb,rfl⟩
  · exact Limited.zero (by norm_num)
  · exact Limited.scalar ha hb i

theorem routed (h : Single D v) (f : Fin n → Fin m) : Single D (gather f v) := by
  rcases h with rfl|⟨i,q,ha,hb,rfl⟩
  · exact .inl (by simp [gather])
  refine .inr ⟨f i,q,ha,hb,?_⟩
  unfold gather
  rw [Finset.sum_eq_single i]
  · simp [basis]
  · intro j _ ne
    simp [basis,Ne.symm ne]
  · simp
end Single

def bound (p : ℕ) : ℚ := 8*p+112

/-- The numerical multiplier is independent even of the depth G. -/
theorem bound_le (p G : ℕ) :
    bound p ≤ (2:ℚ)^(w * G2CaptureResidual.bits p G) := by
  have le : 8*p+112 ≤ 2^(w * G2CaptureResidual.bits p G) := by
    have a : p ≤ 2^Nat.clog 2 p := Nat.le_pow_clog (by decide) _
    have h : 0 < 2^Nat.clog 2 p := by positivity
    calc
      _ ≤ 2^7*2^Nat.clog 2 p := by omega
      _ = 2^(7+Nat.clog 2 p) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold w G2CaptureResidual.bits; omega)
  unfold bound
  exact_mod_cast le

theorem bound_base (p : ℕ) : 112 ≤ bound p := by
  unfold bound
  linarith [Nat.cast_nonneg (α:=ℚ) p]

theorem limited_coord {v : Fin n → ℚ} {p : ℕ} (hv : Limited (D^k) (bound p) v)
    (G : ℕ) (i : Fin n) :
    At (D^k) (v i) ∧ (v i).den ∣ D^k ∧
      |v i| ≤ (2:ℚ)^(w * G2CaptureResidual.bits p G) :=
  ⟨hv.1 i,den_dvd (hv.1 i),(hv.2 i).trans (bound_le p G)⟩

def Rows (d p : ℕ) {r : ℕ} (g : Groups.Group n r) :=
  (∀ i, Limited (d^k) (bound p) (g.A i)) ∧
  (∀ i, Limited (d^k) (bound p) (g.C i)) ∧
  (∀ i, Limited (d^k) (bound p) (g.D i))

theorem compiled {p r : ℕ} {g : Groups.Group n r} (h : Rows D p g) (e : Fin n ↪ Fin m) :
    Rows D p (compileGroup e g) := by
  have le := bound_base p
  have pos : 0 ≤ bound p := by linarith
  refine ⟨fun i => ?_,fun i => (h.2.1 i).embed pos e,fun i => ?_⟩
  · simp only [compileGroup]
    split
    · exact (h.1 _).embed pos e
    · exact (Limited.basic i).widen (by linarith)
  · simp only [compileGroup]
    split
    · exact h.2.2 _
    · exact Limited.zero pos

section Groups
variable (p G : ℕ) (eps K : ℚ)
local notation "δ" => denominator p G eps K
local notation "a₀" => fixedA p G eps K
local notation "d₀" => fixedD p G eps K

theorem shift_limit (i : ℕ) : Limited δ 96 (shift i) := by
  apply Limited.probe (shift_at _ _)
  intro v h
  simpa using shift_bound h i

theorem front_rows (hp : 4 ≤ p) (he : 0 < eps) (hk : BosBounds.GainBudget eps K) :
    Rows δ p (front p a₀) := by
  have h : 0 < p := by omega
  have half := (small _ (clock p G eps K h).2.2.2).1
  have xx (i) : Limited δ 1 (X i) := Limited.basic _
  have ww (i) : Limited δ 1 (W i) := Limited.basic _
  have low := bound_base p
  refine ⟨fun i => ?_,fun i => ?_,fun i => ?_⟩
  · change Limited (δ^k) (bound p) (line i.val)
    have hx (j) : Limited δ 1 ((1/2:ℚ) • X j) := Limited.scalar half (by norm_num [abs_div]) _
    unfold line
    split_ifs <;> first
      | exact (xx _).up.widen (by linarith)
      | exact (hx _).up.widen (by linarith)
      | exact Limited.zero (by linarith)
  · apply Limited.probe (hinge_at p G eps K h i.val)
    intro v hv
    have le := front_bound hv p G eps K hp he hk i
    unfold bound
    push_cast
    exact le.trans (by linarith)
  · change Limited (δ^k) (bound p) (coeff i.val)
    have hw (j) : Limited δ 1 ((1/2:ℚ) • W j) := Limited.scalar half (by norm_num [abs_div]) _
    unfold coeff
    split_ifs
    · exact Limited.zero (by linarith)
    · exact ((ww _).sub (ww _)).up.widen (by linarith)
    · exact (((ww _).sub (ww _)).sub ((ww _).sub (ww _))).up.widen (by linarith)
    · exact (((ww _).sub (ww _)).sub ((ww _).sub (ww _))).up.widen (by linarith)
    · exact ((ww _).plus (ww _)).up.widen (by linarith)
    · exact ((hw _).sub (ww _)).up.widen (by linarith)
    · exact (ww _).up.widen (by linarith)

theorem mask_rows (hp : 4 ≤ p) (he : 0 < eps) (hk : BosBounds.GainBudget eps K) :
    Rows δ p (SelectRows.mask (table p a₀ d₀) SelectRows.layout) := by
  have low := bound_base p
  refine ⟨fun _ => Limited.zero (by linarith),fun i => ?_,fun i => ?_⟩
  · apply Limited.probe (mask_at p G eps K (by omega) i).lift
    intro v hv
    have h := hidden_bound hv p G eps K hp he hk i
    have b : (112:ℝ) ≤ (bound p:ℝ) := by exact_mod_cast low
    exact h.trans b
  · simp only [SelectRows.mask]
    split
    · apply Limited.widen (Limited.sum (b:=1+1) (fun _ =>
        (Limited.basic _).sub (Limited.basic _)))
      norm_num
      linarith
    · exact Limited.zero (by linarith)

theorem pc_rows (hp : 4 ≤ p) (he : 0 < eps) (hk : BosBounds.GainBudget eps K)
    (g : Groups.Group 512 13146) (hg : g ∈ pc p G eps K) : Rows δ p g := by
  simp only [pc,SelectRows.pair,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl
  · exact front_rows p G eps K hp he hk
  · exact mask_rows p G eps K hp he hk

theorem blocks_rows (hp : 4 ≤ p) (he : 0 < eps) (hk : BosBounds.GainBudget eps K)
    (u : Window n) (g : Groups.Group n 13146) (hg : g ∈ u.blocks p G eps K) :
    Rows δ p g := by
  obtain ⟨g',h',rfl⟩ := List.mem_map.mp hg
  exact compiled (pc_rows p G eps K hp he hk _ h') u.space

theorem entry_single (i : Fin 512) : Single δ ((entry p).A i) := by
  obtain ⟨short,long,seed⟩ := SeedGrid.initial p G eps K
  have rat (j : ℕ) : |SeedCounter.rational j| ≤ 1 := by
    obtain ⟨h,u⟩ := SeedCounter.rational_bounds j
    rw [abs_of_nonneg h]
    exact u.le.trans (by norm_num)
  have sb : |SeedGrid.seed p| ≤ 1 := by
    unfold SeedGrid.seed
    rw [abs_of_nonneg (by positivity)]
    exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  simp only [entry]
  split_ifs <;> first
    | exact Single.zero
    | exact Single.basic _
    | exact Single.scalar _ short (rat _)
    | exact Single.scalar _ long (rat _)
    | exact Single.scalar _ seed sb

theorem single_rows {g : Groups.Group n 0} (h : ∀ i, Single δ (g.A i)) :
    Rows δ p g := by
  refine ⟨fun i => (h i).limited.up.widen (by linarith [bound_base p]),
    fun i => Fin.elim0 i,fun _ => ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩⟩

theorem entry_rows : Rows δ p (entry p) :=
  single_rows p G eps K (entry_single p G eps K)

theorem attach_rows (e : Fin 512 ↪ Fin n) (flag : Fin n) (src : Fin 512 → Fin n) :
    Rows δ p (attach e flag src p) := by
  apply single_rows p G eps K
  intro i
  simp only [attach]
  split
  · exact (entry_single p G eps K _).routed src
  · split <;> exact Single.basic _

theorem finish_rows {d : ℕ} (R : ReadySlots.Layout p) (fit : C7DeployedLayout.Fits d R.base.base)
    (e : Fin 512 ↪ Fin (base d)) :
    Rows δ p (PrivatePC.finish R fit e) := by
  apply single_rows p G eps K
  intro i
  apply Single.routed (f:=portIndex e)
  simp only [StackStart.Seal.last]
  split_ifs <;> first | exact Single.basic _ | exact Single.negBasic _ | exact Single.zero

end Groups

/-- Entry format for the caller. The grid bound is provided both as an
integer witness and as divisibility of the reduced denominator. -/
def Sized (p G : ℕ) (eps K x : ℚ) : Prop :=
  let d := denominator p G eps K ^ k
  At d x ∧ x.den ∣ d ∧ |x| ≤ (2:ℚ)^(w * G2CaptureResidual.bits p G)

def MatrixBounds (p G : ℕ) (eps K : ℚ) {r : ℕ} (g : Groups.Group n r) : Prop :=
  (∀ i j, Sized p G eps K (g.A i j)) ∧
  (∀ i j, Sized p G eps K (g.C i j)) ∧
  (∀ i j, Sized p G eps K (g.D i j))

theorem Rows.bounds {p G r : ℕ} {eps K : ℚ} {g : Groups.Group n r}
    (h : Rows (denominator p G eps K) p g) : MatrixBounds p G eps K g :=
  ⟨fun i => limited_coord (h.1 i) G,
   fun i => limited_coord (h.2.1 i) G,
   fun i => limited_coord (h.2.2 i) G⟩

theorem initial_constants (p G : ℕ) (eps K : ℚ) :
    Sized p G eps K (SeedCounter.rational (2*Nat.clog 2 p+12)) ∧
    Sized p G eps K (SeedCounter.rational (SeedGrid.width p)) ∧
    Sized p G eps K (SeedGrid.seed p) := by
  have h := (entry_rows p G eps K).bounds.1
  have a := h 108 0
  have b := h 109 0
  have c := h 110 0
  change Sized p G eps K (SeedCounter.rational (2*Nat.clog 2 p+12) * 1) at a
  change Sized p G eps K (SeedCounter.rational (SeedGrid.width p) * 1) at b
  change Sized p G eps K (SeedGrid.seed p * 1) at c
  rw [mul_one] at a b c
  exact ⟨a,b,c⟩

theorem shift_entries (p G : ℕ) (eps K : ℚ) (i : ℕ) (j : Fin 512) :
    Sized p G eps K (shift i j) :=
  limited_coord ((shift_limit p G eps K i).up.widen
    (show (96:ℚ) ≤ bound p by linarith [bound_base p])) G j

theorem pc_entries (p G : ℕ) (eps K : ℚ)
    (hp : 4≤p) (he : 0<eps) (hk : BosBounds.GainBudget eps K) :
    MatrixBounds p G eps K (entry p) ∧
    ∀ g ∈ pc p G eps K, MatrixBounds p G eps K g :=
  ⟨(entry_rows p G eps K).bounds,fun g hg => (pc_rows p G eps K hp he hk g hg).bounds⟩

/-- The boot, both pulse groups and the sealing group used in Segment.follow.
The source map and the finish ports need not be injective. -/
theorem installed_entries {p d : ℕ} (R : ReadySlots.Layout p)
    (fit : C7DeployedLayout.Fits d R.base.base)
    (u : Window (base d)) (tape bits : Fin (base d)) (G : ℕ) (eps K : ℚ)
    (hp : 4≤p) (he : 0<eps) (hk : BosBounds.GainBudget eps K) :
    MatrixBounds p G eps K (attach u.space u.flag (sources (d:=d) tape bits) p) ∧
    (∀ g ∈ u.blocks p G eps K, MatrixBounds p G eps K g) ∧
    MatrixBounds p G eps K (PrivatePC.finish R fit u.space) :=
  ⟨(attach_rows p G eps K _ _ _).bounds,
   fun g hg => (blocks_rows p G eps K hp he hk u g hg).bounds,
   (finish_rows p G eps K R fit u.space).bounds⟩

end
end Coconut.Relaxation.PrivatePC.Rational
