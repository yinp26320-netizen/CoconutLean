import Coconut.E3StaticPrep
import Coconut.F4SquareProductGates

-- Seal.lean  SHA-256 f8bd0a55b96b9e748359a677eb3a13368406c33e21e9dc74751f973b2bfc5825

namespace Coconut.Relaxation.StackStart.Seal
open C7DeployedLayout C7R9Tap C7SameNetworkBoot
open ReadySlots SampleSlots FiniteCircuit
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
noncomputable section

variable {p d : ℕ} (R : ReadySlots.Layout p) (fit : Fits d R.base.base)

def atCell (d : ℕ) (j : Fin 195) : Fin (base d) :=
  ⟨j.val,by have := C7R9ReadyLayout.reader_room d;unfold base;omega⟩

noncomputable def place : Fin (base d) ↪ Fin p where
  toFun := callerAt fit
  inj' := by
    intro i j h
    have u := (move fit).injective h
    have v := congrArg Fin.val u
    exact Fin.ext v

local notation "e" => place R fit
local notation "r" => reg R.base
local notation "l" => atCell d

theorem front (j : Fin 17) : e (l (j.castLE (by decide))) = r j := by
  apply Fin.ext
  exact move_front fit _ (show j.val<25 by omega)

theorem high :
    e (l 27) = capture R ∧ e (l 193) = outQ R ∧ e (l 194) = outS R := by
  refine ⟨Fin.ext ?_,Fin.ext ?_,Fin.ext ?_⟩
  · change address R.base.base 27=24+R.base.base.base.states+2
    simp [address]
  · change address R.base.base 193=NoPELayout.analogStart R.base.base+28
    simp [address]
  · change address R.base.base 194=NoPELayout.analogStart R.base.base+29
    simp [address]

def one (i : Fin p) := i = r 0 ∨ i = r 6 ∨ i = r 10 ∨ i = capture R
instance (i : Fin p) : Decidable (one R i) := by unfold one; infer_instance

/-- A single final row, so the outer router is never asked to consult tags
that were erased by the preparation code. No nonshadow scratch survives. -/
noncomputable def last : Groups.Group (base d) 0 where
  A i :=
    if one R (e i) then basis (l 0)
    else if Shadow R (e i) then basis i
    else if e i = r 8 then -basis (l 193)
    else if e i = r 11 then basis (l 194)
    else 0
  C := 0
  D := 0

def finish (z : Vec p) : Vec p := fun i =>
  if one R i then z (r 0)
  else if Shadow R i then z i
  else if i=r 8 then -z (outQ R)
  else if i=r 11 then z (outS R)
  else 0

theorem inside (z : Vec (base d)) (i : Fin (base d)) :
    Groups.eval (last R fit) z i = finish R (C7DeployedLayout.push e z) (e i) := by
  have hz : (last R fit).D i = 0 := by funext j;exact Fin.elim0 j
  have u : C7DeployedLayout.push e z (r 0) = z (l 0) := by rw [←front R fit 0,push_image]; rfl
  have q : C7DeployedLayout.push e z (outQ R) = z (l 193) := by rw [←(high R fit).2.1,push_image]
  have s : C7DeployedLayout.push e z (outS R) = z (l 194) := by rw [←(high R fit).2.2,push_image]
  change dot ((last R fit).A i) z + dot ((last R fit).D i) _ = _
  rw [hz,dot_zero,add_zero]
  simp only [last,finish,u,q,s,push_image]
  split_ifs <;> simp

theorem outside (z : Vec (base d)) (i : Fin p) (hi : ¬∃ k, e k=i) :
    finish R (C7DeployedLayout.push e z) i=0 := by
  have h (j : Fin 17) : i ≠ r j := fun a => hi ⟨_, (front R fit j).trans a.symm⟩
  have hc : i ≠ capture R := fun a => hi ⟨_, (high R fit).1.trans a.symm⟩
  simp [finish,one,h,hc,push_off e z i hi]

theorem combine (z : Vec p) : finish R z =
    ReadyReset.reset R (saveOut R (outQ R) (outS R) z) := by
  have hc : 24≤(ready R).val ∧ (ready R).val<NoPELayout.digitalStart R.base.base :=
    control_range R _
  have hd := (bounds R).2.2
  have hq : (qprep R).val = NoPELayout.analogStart R.base.base+26 := rfl
  have hs : (seedprep R).val = NoPELayout.analogStart R.base.base+27 := rfl
  let v := saveOut R (outQ R) (outS R) z
  have hu : v (r 0) = z (r 0) := (store_eval _ _ _ _ _).trans (if_pos (.inl rfl))
  have qr : v (qprep R) = z (outQ R) := by
    rw [show v=saveOut R (outQ R) (outS R) z from rfl,store_eval,if_neg (by omega),
      if_neg (by unfold Shadow;omega),if_pos rfl]
  have sr : v (seedprep R) = z (outS R) := by
    rw [show v=saveOut R (outQ R) (outS R) z from rfl,store_eval,if_neg (by omega),
      if_neg (by unfold Shadow;omega),if_neg (by omega),if_pos rfl]
  funext i
  have sh (h : Shadow R i) : v i = z i := by
    have hi := h.1
    rw [show v=saveOut R (outQ R) (outS R) z from rfl,store_eval,if_neg (by omega),if_pos h]
  change finish R z i = ReadyReset.reset R v i
  simp only [finish,one,ReadyReset.reset,hu,qr,sr]
  by_cases h : Shadow R i
  · simp only [if_pos h, sh h]
  · simp only [if_neg h]

theorem pushed (z : Vec (base d)) :
    C7DeployedLayout.push e (Groups.eval (last R fit) z) =
      ReadyReset.reset R (saveOut R (outQ R) (outS R) (C7DeployedLayout.push e z)) := by
  rw [←combine]
  funext i
  by_cases h : ∃ k, e k=i
  · obtain ⟨k,rfl⟩ := h
    rw [push_image,inside]
  · rw [push_off _ _ _ h,outside _ _ _ _ h]

open G2CaptureResidual G5SharpLoadTime DecodePrecisionSchedule StaticScale
open ReferenceRawMoments (idealQuery)

/-- Same saved coordinates, the two genuine return slots, and the unit
are the only transport conditions imposed on the narrow vector. -/
theorem result (G n j : ℕ) (eps K : ℚ) (x : Vec p) (hj : j<n)
    (he : 0<eps) (hk : BosBounds.GainBudget eps K)
    (valid : ∀ i, Shadow R i → -1 ≤ x i ∧ x i ≤ 1) :
    let t := queryBits p n
    let m := waitCount p n
    let ds := request n j
    let machine := Compact.next p (fixedA p G eps K) (fixedD p G eps K)
      (Compact.view R x) (F4EncodedPopGate.encode ds)
    ∃ B y s, machine^[chargeTicks p t (digits n)]
      (.init (inject p (SeedCounter.code t))) = .root s B (.halt y) ∧
      ∀ z : Vec (base d), z (l 0)=1 → z (l 193)=y → z (l 194)=s →
        (∀ i, Shadow R i → C7DeployedLayout.push e z i=x i) →
        let v := saveOut R (outQ R) (outS R) (C7DeployedLayout.push e z)
        ReadyNetwork.Prepared R m v ∧
        Magnitude p t (alpha p G m eps K) (H R v G m eps K) (-idealQuery n j) (v (qprep R)) ∧
        C7DeployedLayout.push e (Groups.eval (last R fit) z) = ReadyReset.reset R v ∧
        ∀ i, Shadow R i → v i=x i := by
  intro t m ds machine
  obtain ⟨len,eq,le⟩ := ideal hj
  obtain ⟨B,y,s,run,ok⟩ := prepared_output R (outQ R) (outS R) G t eps K x ds he hk valid le
  rw [show ds.length=digits n from len] at run
  rw [show StackLoop.value ds = -idealQuery n j from eq] at ok
  have lifted := congrArg (Compact.project R) run
  rw [Compact.simulate] at lifted
  refine ⟨B,y,s,lifted,?_⟩
  intro z hu hq hs save v
  have unit : C7DeployedLayout.push e z (r 0)=1 := by
    rw [←front R fit 0,push_image];exact hu
  have q : C7DeployedLayout.push e z (outQ R)=y := by
    rw [←(high R fit).2.1,push_image,hq]
  have u : C7DeployedLayout.push e z (outS R)=s := by
    rw [←(high R fit).2.2,push_image,hs]
  have good := ok _ unit q u save
  refine ⟨good.1,good.2.1,pushed R fit z,?_⟩
  intro i hi
  have hc : 24≤(ready R).val ∧ (ready R).val<NoPELayout.digitalStart R.base.base :=
    control_range R _
  have hd := (bounds R).2.2
  have h := hi.1
  unfold v
  rw [store_eval,if_neg (by omega),if_pos hi,save i hi]

end
end Coconut.Relaxation.StackStart.Seal

-- SeedGrid.lean  SHA-256 e90048c57094d0e3a427c8fa06145a82a0f8b030dac0be32eca2a0cfe9f53c30

namespace Coconut.Relaxation.SeedGrid
open StaticScale SeedCounter
set_option maxHeartbeats 1000000
set_option maxRecDepth 9000

/-- A common denominator in unnormalized integer form. -/
def At (d : ℕ) (x : ℚ) := ∃ k : ℤ, (d:ℚ) * x = (k:ℚ)

theorem At.up {n m : ℕ} {x : ℚ} (e : At n x) (h : n ∣ m) : At m x := by
  obtain ⟨k,hk⟩ := e
  obtain ⟨u,rfl⟩ := h
  refine ⟨u*k,?_⟩
  push_cast
  rw [mul_comm (n:ℚ),mul_assoc,hk]

theorem At.add {n : ℕ} {x y : ℚ} (a : At n x) (b : At n y) : At n (x+y) := by
  obtain ⟨k,h⟩ := a
  obtain ⟨j,g⟩ := b
  exact ⟨k+j,by rw [mul_add,h,g,Int.cast_add]⟩

theorem At.neg {n : ℕ} {x : ℚ} (a : At n x) : At n (-x) := by
  obtain ⟨k,h⟩ := a
  exact ⟨-k,by rw [mul_neg,h,Int.cast_neg]⟩

theorem At.int (n : ℕ) (k : ℤ) : At n k := ⟨n*k,by push_cast;rfl⟩

theorem decimal (n : ℕ) : At (10^n) (rational n) := by
  induction n with
  | zero => exact ⟨0,by norm_num [rational,word,BootstrapConstant.encode]⟩
  | succ n ih =>
    obtain ⟨k,h⟩ := ih
    have e : rational (n+1) = (1+rational n)/10 := by
      norm_num [rational,word,List.replicate_succ,BootstrapConstant.encode]
    refine ⟨(↑((10:ℕ)^n):ℤ)+k,?_⟩
    rw [e,Int.cast_add,Int.cast_natCast,←h,Nat.pow_succ,Nat.cast_mul]
    norm_num
    ring

def width (p : ℕ) := 3*Nat.clog 2 p+17
def price (G : ℕ) (eps K : ℚ) := (fixedA 1 G eps K).den * (fixedD 1 G eps K).den
def denominator (p G : ℕ) (eps K : ℚ) := 8*p*10^width p*price G eps K

def seed (p : ℕ) : ℚ := 1 / 2^(Nat.clog 2 p+6)
theorem seed_cast (p : ℕ) : (seed p:ℝ) = WaitClock.seed (rounds p 0) := by
  rw [final_seed]
  simp [seed,one_div]

theorem scaled (p : ℕ) (x X : ℚ) (e : (p:ℚ)*x=X) (b : ℕ) (hb : b ∣ 8) (pos : 0<b) :
    At (8*p*X.den) (x/b) := by
  obtain ⟨c,hc⟩ := hb
  have p0 : (0:ℚ)<b := by positivity
  have y : X*(X.den:ℚ) = X.num := by
    have q : (X.den:ℚ) ≠ 0 := by exact_mod_cast X.den_ne_zero
    exact (div_eq_iff q).mp (Rat.num_div_den X) |>.symm
  refine ⟨c*X.num,?_⟩
  rw [hc];push_cast
  rw [←y,←e]
  rw [←mul_div_assoc,div_eq_iff p0.ne']
  ring

variable (p G : ℕ) (eps K : ℚ)
local notation "D" => denominator p G eps K

theorem positive (hp : 0<p) : 0<D := by
  unfold denominator price
  have := (fixedA 1 G eps K).den_pos
  have := (fixedD 1 G eps K).den_pos
  positivity

theorem bound :
    D ≤ 2^(13*Nat.clog 2 p+71+Nat.clog 2 (price G eps K)) := by
  have a : p ≤ 2^Nat.clog 2 p := Nat.le_pow_clog (by decide) p
  have b : 10^width p ≤ 2^(4*width p) := by
    rw [pow_mul];exact Nat.pow_le_pow_left (by decide) _
  have c := Nat.le_pow_clog (by decide : 1<2) (price G eps K)
  apply le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (show 8≤2^3 by decide) a) b) c)
  rw [←pow_add,←pow_add,←pow_add]
  exact le_of_eq (congrArg (fun k : ℕ => 2^k) (by unfold width;omega))

theorem initial :
    At D (rational (2*Nat.clog 2 p+12)) ∧ At D (rational (width p)) ∧ At D (seed p) := by
  have power : 10^width p ∣ D :=
    dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have sub : 2*Nat.clog 2 p+12 ≤ width p := by unfold width;omega
  have u : 2^(Nat.clog 2 p+6) ∣ 10^width p :=
    (pow_dvd_pow 2 (show Nat.clog 2 p+6 ≤ width p by omega)).trans
      (pow_dvd_pow_of_dvd (by decide : 2∣10) _)
  refine ⟨(decimal _).up ((pow_dvd_pow _ sub).trans power),(decimal _).up power,
    At.up (n:=2^(Nat.clog 2 p+6)) ?_ (u.trans power)⟩
  exact ⟨1,by simp [seed]⟩

theorem clock (hp : 0<p) :
    At D ((8*p:ℕ):ℚ) ∧ At D (-((8*p:ℕ):ℚ)) ∧ At D (1/((8*p:ℕ):ℚ)) ∧ At D (1/40) := by
  have u : At D ((8*p:ℕ):ℚ) := by simpa using At.int D (8*p:ℕ)
  have h : 8*p ∣ D := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have w : 40 ∣ D := by
    have z : 10^3 ∣ D := dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (pow_dvd_pow _ (by unfold width;omega)) _) _
    exact dvd_trans (by decide : 40∣10^3) z
  refine ⟨u,u.neg,At.up (n:=8*p) ?_ h,At.up (n:=40) ?_ w⟩
  · exact ⟨1,by have pos : (0:ℚ)<↑(8*p:ℕ) := by positivity
                rw [Int.cast_one,one_div,mul_inv_cancel₀ pos.ne']⟩
  · exact ⟨1,by norm_num⟩

theorem scale (hp : 0<p) (b : ℕ) (hb : b ∣ 8) (pos : 0<b) :
    At D (fixedA p G eps K / b) ∧ At D (fixedD p G eps K / b) := by
  have t (x : ℚ) (h : x.den ∣ price G eps K) : 8*p*x.den ∣ D := by
    unfold denominator
    rw [Nat.mul_right_comm (8*p) (10^width p) (price G eps K)]
    exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul_left (8*p) h) (10^width p)
  obtain ⟨a,d⟩ := fixed_scale p G eps K hp
  exact ⟨(scaled p _ _ a b hb pos).up (t _ (dvd_mul_right _ _)),
    (scaled p _ _ d b hb pos).up (t _ (dvd_mul_left _ _))⟩

/-- A polynomial envelope for each coefficient immediately yields one
for the signed numerator at this same denominator. -/
theorem numerator {x : ℚ} (h : At D x) {B : ℕ} (hx : |x| ≤ B) :
    ∃ k : ℤ, (D:ℚ)*x=k ∧ k.natAbs ≤
      2^(13*Nat.clog 2 p+71+Nat.clog 2 (price G eps K))*B := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k,hk,?_⟩
  have z : |(k:ℚ)| ≤ ((D*B:ℕ):ℚ) := by
    rw [←hk,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)
  have y : (k.natAbs:ℚ) ≤ ((D*B:ℕ):ℚ) := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    exact z
  exact le_trans (by exact_mod_cast y : k.natAbs ≤ D*B) (Nat.mul_le_mul_right _ (bound p G eps K))

end Coconut.Relaxation.SeedGrid

-- SelectRows.lean  SHA-256 107bf3a275755b36b78b64285c3be79b4b37be7f41f45185a4e8b8afb0c7dd25

namespace Coconut.Relaxation.SelectRows
open FiniteCircuit
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

/-- Shift is zero for a selected row and at most minus the gate radius
otherwise. It is a linear combination of the unit and digital tag rows. -/
structure Table (p w j : ℕ) where
  write : Fin w ↪ Fin p
  shift : Fin j → Fin p → ℚ
  data : Fin j → Fin w → Fin p → ℚ

variable {p w j r : ℕ} (P : Table p w j)
variable (e : (Fin j × Fin w × Bool) ≃ Fin r)

noncomputable def heads (k : Fin j × Fin w × Bool) : Fin p → ℚ :=
  P.shift k.1 + if k.2.2 then P.data k.1 k.2.1 else -P.data k.1 k.2.1

/-- All candidates are computed from the same old row. Only the live
registers survive. The feature bank is zero on return. -/
noncomputable def mask : Groups.Group p r where
  A := 0
  C i := heads P (e.symm i)
  D i := if hi : ∃ k, P.write k = i then
      ∑ a : Fin j, (basis (e (a,hi.choose,true)) - basis (e (a,hi.choose,false)))
    else 0

noncomputable def gate (s x : ℝ) := relu (s+x)-relu (s+(-x))

theorem active (x : ℝ) : gate 0 x = x := by
  rcases le_total 0 x with h|h
  · simp only [gate,zero_add,relu_of_nonneg h,relu_of_nonpos (neg_nonpos.mpr h),sub_zero]
  · rw [gate,zero_add,zero_add,relu_of_nonpos h,relu_of_nonneg (neg_nonneg.mpr h)]
    ring

theorem off {s x B : ℝ} (h : s ≤ -B) (hx : |x| ≤ B) : gate s x = 0 := by
  obtain ⟨a,b⟩ := abs_le.mp hx
  rw [gate,relu_of_nonpos (by linarith),relu_of_nonpos (by linarith),sub_zero]

theorem write_eval (x : Vec p) (i : Fin w) :
    Groups.eval (mask P e) x (P.write i) =
      ∑ a, gate (dot (P.shift a) x) (dot (P.data a i) x) := by
  have hi : ∃ k, P.write k = P.write i := ⟨i,rfl⟩
  have eq := P.write.injective hi.choose_spec
  change dot 0 x + dot ((mask P e).D (P.write i))
    (fun l => relu (dot ((mask P e).C l) x)) = _
  simp only [mask,dif_pos hi,eq,dot_zero,zero_add,dot_sum,dot_sub,dot_basis,
    Equiv.symm_apply_apply,heads,if_true,Bool.false_eq_true,if_false,dot_add,dot_neg,gate]

theorem cleared (x : Vec p) (i : Fin p) (h : ¬∃ k, P.write k=i) :
    Groups.eval (mask P e) x i = 0 := by
  change dot 0 x + dot ((mask P e).D i) (fun l => relu (dot ((mask P e).C l) x)) = 0
  simp only [mask,dif_neg h,dot_zero,zero_add]

theorem output (x : Vec p) (a : Fin j) (B : ℝ)
    (on : dot (P.shift a) x=0)
    (skip : ∀ b, b ≠ a → dot (P.shift b) x ≤ -B)
    (bounded : ∀ b, b ≠ a → ∀ i, |dot (P.data b i) x| ≤ B) (i : Fin w) :
    Groups.eval (mask P e) x (P.write i) = dot (P.data a i) x := by
  rw [write_eval,Finset.sum_eq_single a _ (fun hn => False.elim (hn (Finset.mem_univ _)))]
  · rw [on,active]
  · exact fun b _ hb => off (skip b hb) (bounded b hb i)

/-- The first layer can compute arbitrary parallel hinges and linear
registers. Every pulse of this two-group circuit costs one forward. -/
noncomputable def pair (front : Groups.Group p r) := [front,mask P e]

theorem pair_eval (front : Groups.Group p r) (x : Vec p) (a : Fin j) (B : ℝ)
    (on : dot (P.shift a) (Groups.eval front x)=0)
    (skip : ∀ b, b ≠ a → dot (P.shift b) (Groups.eval front x) ≤ -B)
    (bounded : ∀ b, b ≠ a → ∀ i, |dot (P.data b i) (Groups.eval front x)| ≤ B)
    (i : Fin w) :
    Groups.run (pair P e front) x (P.write i) =
      dot (P.data a i) (Groups.eval front x) :=
  output P e _ a B on skip bounded i

theorem exact_width : Fintype.card (Fin 21 × Fin 313 × Bool) = 13146 := by
  simp [Fintype.card_prod]

noncomputable def layout : (Fin 21 × Fin 313 × Bool) ≃ Fin 13146 :=
  Fintype.equivFinOfCardEq exact_width

end Coconut.Relaxation.SelectRows

-- PCMatrix.lean  SHA-256 a110d64578ac1b49ae0c40249d1eee3b9bc7f3c0c51ab105dace91082817bf68

namespace Coconut.Relaxation.PrivatePC
open FiniteCircuit StaticScale
set_option maxHeartbeats 1100000
set_option maxRecDepth 11000
noncomputable section

abbrev Row := Fin 512 → ℚ
abbrev Hidden := Fin 13146 → ℚ
def cell (j : ℕ) : Fin 512 := ⟨j%512,Nat.mod_lt _ (by decide)⟩
def node (j : ℕ) : Fin 13146 := ⟨j%13146,Nat.mod_lt _ (by decide)⟩
noncomputable def X (j : ℕ) : Row := basis (cell j)
noncomputable def U : Row := X 0
noncomputable def W (j : ℕ) : Hidden := basis (node j)

def source : ℕ → ℕ
  | 0 | 1 => 0
  | 2 | 3 | 4 => 1
  | 5 | 6 => 2
  | 7 | 8 => 3
  | 9 | 10 => 4
  | 11 | 12 | 13 => 5
  | 14 | 15 | 16 => 6
  | 17 | 18 | 19 => 7
  | _ => 8

def target : ℕ → ℕ
  | 0 => 0
  | 1 | 2 | 3 => 1
  | 4 | 5 => 2
  | 6 | 16 => 3
  | 7 | 9 => 4
  | 10 | 11 | 12 => 5
  | 13 | 14 | 15 => 6
  | 8 | 17 | 18 => 7
  | _ => 8

/-- Missing literals in the guard, evaluated homogeneously.
313=left, 314=pending, 315=times, 316/317=digit tags. -/
noncomputable def missing : ℕ → Row
  | 0 | 5 | 9 => U-X 313
  | 1 | 6 | 10 => X 313
  | 2 => (U-X 315)+(U-X 313)
  | 3 => (U-X 315)+X 313
  | 4 => X 315
  | 7 => U-X 314
  | 8 => X 314
  | 11 | 14 | 17 => U-X 316
  | 12 | 15 | 18 => U-X 317
  | 13 | 16 | 19 => X 316+X 317
  | _ => 0

noncomputable def shift (k : ℕ) := (-16:ℚ) • ((U-X (98+source k)) + missing k)

noncomputable def push (i : ℕ) := (1/10:ℚ) • (X i+U)
noncomputable def pop (i : ℕ) := (10:ℚ) • X i-U

/-- Three shared square fields for y. For SAVE, the common spacing is
field 115 and each of 96 lanes has only two private values. -/
noncomputable def energy (a d : ℚ) : Row :=
  (a+d/4) • U + (a/4) • ∑ j : Fin 96, X (217+j.val)

noncomputable def left : ℕ → Row
  | 0 | 2 | 5 | 9 => pop 107
  | 1 | 3 => X 109
  | 4 | 7 => X 108
  | _ => 0

noncomputable def times (p : ℕ) : ℕ → Row
  | 1 => U
  | 2 => X 111
  | 3 => X 111 - (1/((8*p:ℕ):ℚ)) • U
  | _ => 0

noncomputable def pending : ℕ → Row
  | 0 | 1 => 0
  | 2 => push 112
  | 7 => pop 112
  | _ => X 112

noncomputable def spacing : ℕ → Row
  | 4 | 7 => U
  | 5 | 9 => (1/4:ℚ) • X 115
  | 10 | 11 | 12 | 13 | 14 | 15 => X 115
  | _ => 0

noncomputable def yy : ℕ → Row
  | 16 => X 114 + X 511
  | 19 => (2:ℚ) • X 120
  | _ => X 114

noncomputable def ff : ℕ → Row
  | 7 => X 114
  | 9 => X 117 - X 510
  | 10 | 11 | 12 | 13 | 14 | 15 => X 117
  | _ => 0

noncomputable def operand : ℕ → Row
  | 8 => X 114
  | 10 => X 117
  | 13 => X 120
  | 11 | 12 | 14 | 15 | 17 | 18 => X 118
  | _ => 0

noncomputable def rest : ℕ → Row
  | 8 | 10 | 13 => X 1
  | 11 | 14 | 17 => pop 119
  | 12 | 15 | 18 => (10:ℚ) • X 119 - (2:ℚ) • U
  | _ => 0

noncomputable def accum : ℕ → Row
  | 11 | 14 | 17 => (1/2:ℚ) • X 120
  | 12 | 15 | 18 => (1/2:ℚ) • (X 120+X 118)
  | _ => 0

noncomputable def lane (k i : ℕ) : Row :=
  if i<217 then
    if k=4 then X (318+(i-121)) else if k=5 then X (414+(i-121)) else 0
  else
    if k=4 then X (318+(i-217)) else if k=5 then X i-X (414+(i-217)) else 0

noncomputable def data (p : ℕ) (a d : ℚ) (k i : ℕ) : Row :=
  if i<98 then X i
  else if i<107 then (if i=98+target k then U else 0)
  else if i=107 then left k
  else if i=108 ∨ i=109 then (if k=0 then push i else X i)
  else if i=110 then (if k=0 then (1/2:ℚ) • X 110 else X 110)
  else if i=111 then times p k
  else if i=112 then pending k
  else if i=113 then (if k=6 then energy a d else X 113)
  else if i=114 then yy k
  else if i=115 then spacing k
  else if i=116 then (if k=7 then X 114 else if k=9 then X 510 else 0)
  else if i=117 then ff k
  else if i=118 then operand k
  else if i=119 then rest k
  else if i=120 then accum k
  else lane k i

noncomputable def table (p : ℕ) (a d : ℚ) : SelectRows.Table 512 313 21 where
  write := ⟨fun i => i.castLE (by decide),fun _ _ h => by have t := congrArg Fin.val h; exact Fin.ext t⟩
  shift k := shift k.val
  data k i := data p a d k.val i.val

/-- In the first group all 313 live coordinates pass unchanged.
The 199 features use 12+192+194+1=399 ReLU neurons. -/
noncomputable def line (i : ℕ) : Row :=
  if i<313 then X i else if i<414 then 0
  else if i<510 then (1/2:ℚ) • X (121+(i-414))
  else if i=510 then (1/2:ℚ) • X 116 else 0

noncomputable def check (v : Row) (j : ℕ) := if j%2=0 then v else v-U

noncomputable def hinges (p : ℕ) (a : ℚ) (j : ℕ) : Row :=
  if j<2 then check ((18:ℚ) • X 107 - (4/5:ℚ) • U) j
  else if j<4 then check ((18:ℚ) • X 112 - (4/5:ℚ) • U) j
  else if j<6 then check (((8*p:ℕ):ℚ) • X 111) j
  else if j<12 then check ((18:ℚ) • X 119 - ((9*(((j-6)/2:ℕ):ℚ)+4)/5) • U) j
  else if j<204 then
    let v := X (2+(j-12)/2)
    if j%2=0 then v else -v
  else if j<398 then
    let v := if j<396 then X (121+(j-204)/2) else X 116
    if j%2=0 then v-(1/2:ℚ) • X 115 else v-X 115
  else if j=398 then (1/2:ℚ) • (X 113+a • X 120-X 117-(1/2:ℚ) • X 115)
  else 0

noncomputable def coeff (i : ℕ) : Hidden :=
  if i<313 then 0
  else if i<316 then W (2*(i-313))-W (2*(i-313)+1)
  else if i=316 then (W 6-W 7)-(W 8-W 9)
  else if i=317 then (W 8-W 9)-(W 10-W 11)
  else if i<414 then W (12+2*(i-318))+W (13+2*(i-318))
  else if i<511 then (1/2:ℚ) • W (205+2*(i-414))-W (204+2*(i-414))
  else W 398

noncomputable def front (p : ℕ) (a : ℚ) : Groups.Group 512 13146 where
  A i := line i.val
  C i := hinges p a i.val
  D i := coeff i.val

noncomputable def pc (p G : ℕ) (eps K : ℚ) :=
  let a := fixedA p G eps K
  SelectRows.pair (table p a (fixedD p G eps K)) SelectRows.layout (front p a)

theorem fixed_depth (p G : ℕ) (eps K : ℚ) : (pc p G eps K).length=2 := rfl

/-- Cold row of the local storage. The private port cell 2 takes code t,
cell 3 takes the binary request. Slots 4..99 are the copied shadow.
Only the two short unary constants and seed are needed. -/
noncomputable def entry (p : ℕ) : Groups.Group 512 0 where
  A i :=
    if i.val=0 then U
    else if i.val=1 then X 3
    else if 2 ≤ i.val ∧ i.val<98 then X (i.val+2)
    else if i.val=98 then U
    else if i.val=107 then X 2
    else if i.val=108 then SeedCounter.rational (2*Nat.clog 2 p+12) • U
    else if i.val=109 then SeedCounter.rational (SeedGrid.width p) • U
    else if i.val=110 then SeedGrid.seed p • U
    else 0
  C := 0
  D := 0

end
end Coconut.Relaxation.PrivatePC

-- Housing.lean  SHA-256 d31ca941363017ec7521cb61e5ba97d93e00db26ee931a27cda13acf9f874490

namespace Coconut.Relaxation.PrivatePC
open FiniteCircuit C7DeployedLayout C7R9Tap C7SameNetworkBoot
open StackStart StackStart.Seal
set_option maxHeartbeats 900000
set_option maxRecDepth 9000
noncomputable section

variable {n r : ℕ} (e : Fin 512 ↪ Fin n)

theorem outside_program (g : List (Groups.Group 512 r))
    (z : Vec n) (j : Fin n) (off : ¬ ∃ i, e i=j) :
    Groups.run (compile e g) z j = z j := by
  induction g generalizing z with
  | nil => rfl
  | cons f g ih =>
    change Groups.run (compile e g) (Groups.eval (compileGroup e f) z) j = _
    rw [ih,compile_off _ _ _ _ off]

theorem inside_program (g : List (Groups.Group 512 r))
    (z : Vec n) :
    Groups.run (compile e g) z ∘ e = Groups.run g (z ∘ e) := by
  induction g generalizing z with
  | nil => rfl
  | cons f g ih =>
    change Groups.run (compile e g) (Groups.eval (compileGroup e f) z) ∘ e = Groups.run g _
    have eq : Groups.eval (compileGroup e f) z ∘ e = Groups.eval f (z ∘ e) :=
      funext (compile_on e f z)
    rw [ih,eq]

theorem outside_before (g : List (Groups.Group 512 r))
    (z : Vec n) (j : Fin n) (off : ¬ ∃ i, e i=j) (t : ℕ) :
    Groups.run ((compile e g).take t) z j = z j := by
  rw [compile,← List.map_take]
  exact outside_program e _ z j off

variable {p d : ℕ}
noncomputable def gather {m n : ℕ} (f : Fin m → Fin n) (u : Fin m → ℚ) :=
  ∑ i, u i • basis (f i)

theorem dot_gather {m n : ℕ} (f : Fin m → Fin n) (u : Fin m → ℚ) (z : Vec n) :
    dot (gather f u) z = dot u (z ∘ f) := by
  simp only [gather,dot_sum,dot_smul,dot_basis];rfl

/-- Read physical source rows directly on the one cold-start pulse. The
caller supplies the register injection, original input ports and selector. -/
noncomputable def attach (e : Fin 512 ↪ Fin n) (selector : Fin n)
    (src : Fin 512 → Fin n) (p : ℕ) : Groups.Group n 0 where
  A i := if h : ∃ j, e j=i then gather src ((entry p).A h.choose) else
    if i=selector then basis (src 0) else basis i
  C := 0
  D := 0

theorem warm (flag : Fin n) (src : Fin 512 → Fin n) (z : Vec n) (p : ℕ) :
    Groups.eval (attach e flag src p) z ∘ e = Groups.eval (entry p) (z ∘ src) := by
  funext i
  have h : ∃ j, e j=e i := ⟨i,rfl⟩
  change dot ((attach e flag src p).A (e i)) z + dot 0 _ =
    dot ((entry p).A i) (z ∘ src) + dot 0 _
  simp only [attach,dif_pos h,e.injective h.choose_spec,dot_gather,dot_zero]

theorem keep (flag : Fin n) (src : Fin 512 → Fin n) (z : Vec n) (p : ℕ) (j : Fin n)
    (off : ¬∃ i, e i=j) :
    Groups.eval (attach e flag src p) z j = if j=flag then z (src 0) else z j := by
  change dot ((attach e flag src p).A j) z + dot 0 _ = _
  simp only [attach,dif_neg off,dot_zero,add_zero];split <;> simp

variable (R : ReadySlots.Layout p) (fit : Fits d R.base.base)
variable (space : Fin 512 ↪ Fin (base d))

/-- This is only a column substitution, not a data movement pass. -/
def portIndex (i : Fin (base d)) : Fin (base d) :=
  if i.val=193 then space 114 else if i.val=194 then space 110 else i

noncomputable def finish : Groups.Group (base d) 0 where
  A i := gather (portIndex space) ((Seal.last R fit).A i)
  C := 0
  D := 0

theorem finish_eval (z : Vec (base d)) :
    Groups.eval (finish R fit space) z = Groups.eval (Seal.last R fit) (z ∘ portIndex space) := by
  funext i
  change dot (gather (portIndex space) ((Seal.last R fit).A i)) z + dot 0 _ =
    dot ((Seal.last R fit).A i) _ + dot 0 _
  rw [dot_gather,dot_zero,dot_zero]

theorem alias_ports (z : Vec (base d)) :
    let w := z ∘ portIndex space
    w (atCell d 0)=z (atCell d 0) ∧ w (atCell d 193)=z (space 114) ∧
    w (atCell d 194)=z (space 110) ∧
    ∀ i, ReadySlots.Shadow R i →
      C7DeployedLayout.push (place R fit) w i = C7DeployedLayout.push (place R fit) z i := by
  intro w
  refine ⟨rfl,rfl,rfl,?_⟩
  intro i h
  by_cases hi : ∃ k, place R fit k=i
  · obtain ⟨k,rfl⟩ := hi
    have a : k.val ≠ 193 := by
      intro he
      have ev : k=atCell d 193 := Fin.ext he
      rw [ev,(high R fit).2.1] at h
      have u : (outQ R).val = NoPELayout.analogStart R.base.base+28 := rfl
      have := h.2;omega
    have b : k.val ≠ 194 := by
      intro he
      have ev : k=atCell d 194 := Fin.ext he
      rw [ev,(high R fit).2.2] at h
      have u : (outS R).val = NoPELayout.analogStart R.base.base+29 := rfl
      have := h.2;omega
    rw [push_image,push_image]
    exact congrArg z (show portIndex space k=k by simp [portIndex,a,b])
  · rw [push_off _ _ _ hi,push_off _ _ _ hi]

end
end Coconut.Relaxation.PrivatePC

-- Candidate.lean  SHA-256 aac3805f1287f17730cc1df7da488ecb484fd0f26c74b1b235a88805bdbca211

namespace Coconut.Relaxation.PrivatePC
open FiniteCircuit StaticScale G2CaptureResidual
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

theorem constants {p G : ℕ} {eps K : ℚ} (hp : 4≤p) (he : 0<eps)
    (hk : BosBounds.GainBudget eps K) :
    |(fixedA p G eps K:ℝ)| ≤ 1/2 ∧ |(fixedD p G eps K:ℝ)| ≤ 2 := by
  have h : 0<p := by omega
  obtain ⟨hb,hβ⟩ := gains he hk
  have f := CaptureCoefficients.alpha_envelope p eps K h hb hβ (CaptureScale.readRows G 0)
  have g := CaptureCoefficients.gamma_nonnegative p eps K hb.1 hβ.1 _
    (CaptureCoefficients.read_rows_nonnegative G 0)
  have v := gamma_le p hb.1 hβ.1 _ (offsets_read G 0)
  obtain ⟨u,y,z⟩ := finite p G eps K h he hk 0
  have h4 : (4:ℚ)≤p := by exact_mod_cast hp
  have a : 2/(p:ℚ)≤1/2 := by rw [div_le_iff₀ (by linarith : 0<(p:ℚ))];linarith
  have c : 3/(p:ℚ)≤1 := by rw [div_le_iff₀ (by linarith : 0<(p:ℚ))];linarith
  have b := pow_le_one₀ hβ.1 (hβ.2.trans (by norm_num : (1:ℚ)/4 ≤ 1)) (n:=len G 0)
  have w := (mul_le_of_le_one_left (show 0≤3/(p:ℚ) by positivity) b).trans c
  have ha : |fixedA p G eps K| ≤ 1/2 := abs_le.mpr
    ⟨by linarith only [f.1,y.1],u.trans a⟩
  have hd : |fixedD p G eps K| ≤ 2 := abs_le.mpr
    ⟨by linarith only [g,z.1],by linarith only [v,z.2,w,y.1,u,a]⟩
  exact ⟨by simpa using (Rat.cast_le (K:=ℝ)).mpr ha,by simpa using (Rat.cast_le (K:=ℝ)).mpr hd⟩

variable (x : Vec 512)
def Fits (u : Row) := |dot u x| ≤ 16
def Bounded := ∀ i, |x i| ≤ 1
variable {x} (h : Bounded x)

theorem small_zero : Fits x 0 := by norm_num [Fits]
include h
theorem small_copy (i : ℕ) : Fits x (X i) := by
  rw [Fits,X,dot_basis];exact (h _).trans (by norm_num)
theorem small_push (i : ℕ) : Fits x (push i) := by
  rw [Fits,push,dot_smul,dot_add,U,X,X,dot_basis,dot_basis]
  push_cast
  exact abs_le.mpr ⟨by linarith [(abs_le.mp (h (cell i))).1,(abs_le.mp (h (cell 0))).1],
    by linarith [(abs_le.mp (h (cell i))).2,(abs_le.mp (h (cell 0))).2]⟩
theorem small_pop (i : ℕ) : Fits x (pop i) := by
  rw [Fits,pop,dot_sub,dot_smul,U,X,X,dot_basis,dot_basis]
  push_cast
  exact abs_le.mpr ⟨by linarith [(abs_le.mp (h (cell i))).1,(abs_le.mp (h (cell 0))).2],
    by linarith [(abs_le.mp (h (cell i))).2,(abs_le.mp (h (cell 0))).1]⟩
theorem below (i j : ℕ) : Fits x (X i-X j) := by
  rw [Fits,dot_sub,X,X,dot_basis,dot_basis]
  exact (abs_sub _ _).trans ((add_le_add (h _) (h _)).trans (by norm_num))
theorem above (i j : ℕ) : Fits x (X i+X j) := by
  rw [Fits,dot_add,X,X,dot_basis,dot_basis]
  exact (abs_add_le _ _).trans ((add_le_add (h _) (h _)).trans (by norm_num))
theorem scale_small (i : ℕ) (q : ℚ) (hq : |q| ≤ 16) : Fits x (q • X i) := by
  rw [Fits,dot_smul,X,dot_basis,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (h _)).trans (by exact_mod_cast hq)
theorem energy_small (a d : ℚ) (ha : |(a:ℝ)|≤1/2) (hd : |(d:ℝ)|≤2) :
    Fits x (energy a d) := by
  rw [Fits,energy,dot_add,dot_smul,dot_smul,U,X,dot_basis,dot_sum]
  simp only [X,dot_basis,Rat.cast_add,Rat.cast_div,Rat.cast_ofNat]
  have u : |∑ j : Fin 96, x (cell (217+j.val))| ≤ 96 :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (fun j _ => h _)).trans (by simp))
  have z : |(a:ℝ)+(d:ℝ)/4| ≤ 1 :=
    (abs_add_le _ _).trans (by rw [abs_div,abs_of_pos (show (0:ℝ)<4 by norm_num)];linarith)
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_div,abs_of_pos (show (0:ℝ)<4 by norm_num)]
  have b := mul_le_mul z (h (cell 0)) (abs_nonneg _) (by norm_num)
  have c := mul_le_mul (div_le_div_of_nonneg_right ha (by norm_num : (0:ℝ)≤4)) u (abs_nonneg _)
    (by norm_num)
  linarith

theorem clocks_small (p k : ℕ) (hp : 0<p) : Fits x (times p k) := by
  unfold times
  split
  · exact small_copy h _
  · exact small_copy h _
  · rw [Fits,dot_sub,dot_smul,U,X,X,dot_basis,dot_basis]
    have w : (1:ℝ) ≤ (↑(8*p:ℕ):ℝ) := by exact_mod_cast (show 1≤8*p by omega)
    apply (abs_sub _ _).trans
    rw [abs_mul,Rat.cast_div,Rat.cast_one,Rat.cast_natCast,abs_of_nonneg (by positivity : 0≤(1:ℝ)/↑(8*p:ℕ))]
    have f := mul_le_mul (one_div_le_one_div_of_le zero_lt_one w) (h (cell 0)) (abs_nonneg _)
      (by norm_num)
    linarith [h (cell 111)]
  · exact small_zero

theorem half (k : ℕ) : Fits x ((1/2:ℚ) • X k) :=
  scale_small h _ _ (by rw [abs_of_pos (by norm_num)];norm_num)
theorem fourth (k : ℕ) : Fits x ((1/4:ℚ) • X k) :=
  scale_small h _ _ (by rw [abs_of_pos (by norm_num)];norm_num)
theorem twice (k : ℕ) : Fits x ((2:ℚ) • X k) :=
  scale_small h _ _ (by rw [abs_of_pos (by norm_num)];norm_num)

theorem read_small (k : ℕ) : Fits x (rest k) := by
  have s : Fits x ((10:ℚ) • X 119 - (2:ℚ) • U) := by
    rw [Fits,dot_sub,dot_smul,dot_smul,U,X,X,dot_basis,dot_basis]
    push_cast
    exact abs_le.mpr ⟨by linarith [(abs_le.mp (h (cell 119))).1,(abs_le.mp (h (cell 0))).2],
       by linarith [(abs_le.mp (h (cell 119))).2,(abs_le.mp (h (cell 0))).1]⟩
  unfold rest
  split <;> simp only [s,small_copy h,small_pop h,small_zero]

theorem acc_small (k : ℕ) : Fits x (accum k) := by
  have s : Fits x ((1/2:ℚ) • (X 120+X 118)) := by
    rw [Fits,dot_smul,abs_mul]
    push_cast
    exact (mul_le_of_le_one_left (abs_nonneg _) (by rw [abs_of_pos (by norm_num)];norm_num)).trans
      (above h _ _)
  unfold accum
  split <;> simp only [s,half h,small_zero]

theorem left_fit (k : ℕ) : Fits x (left k) := by
  unfold left
  split <;> simp only [small_copy h,small_zero,small_pop h]

theorem pending_fit (k : ℕ) : Fits x (pending k) := by
  unfold pending
  split <;> simp only [small_copy h,small_zero,small_push h,small_pop h]

theorem spacing_fit (k : ℕ) : Fits x (spacing k) := by
  unfold spacing
  split <;> simp only [U,small_copy h,small_zero,fourth h]

theorem operand_fit (k : ℕ) : Fits x (operand k) := by
  unfold operand
  split <;> simp only [small_copy h,small_zero]

theorem ff_fit (k : ℕ) : Fits x (ff k) := by
  unfold ff
  split <;> simp only [small_copy h,small_zero,below h]

theorem yy_fit (k : ℕ) : Fits x (yy k) := by
  unfold yy
  split <;> simp only [small_copy h,above h,twice h]

theorem lane_fit (k i : ℕ) : Fits x (lane k i) := by
  simp only [lane,apply_ite (Fits x),small_copy h,below h,small_zero,ite_self]

theorem all_rows (p k i : ℕ) (hp : 0<p) (a d : ℚ)
    (ha : |(a:ℝ)|≤1/2) (hd : |(d:ℝ)|≤2) : Fits x (data p a d k i) := by
  have unit : Fits x U := small_copy h _
  simp only [data,apply_ite (Fits x),small_copy h,unit,small_zero,left_fit h,small_push h,half h,
    clocks_small h p k hp,pending_fit h,energy_small h a d ha hd,yy_fit h,spacing_fit h,ff_fit h,
    operand_fit h,read_small h,acc_small h,lane_fit h,ite_self]

theorem candidates (p G : ℕ) (eps K : ℚ) (hp : 4≤p) (he : 0<eps)
    (hk : BosBounds.GainBudget eps K) (k : Fin 21) (i : Fin 313) :
    |dot ((table p (fixedA p G eps K) (fixedD p G eps K)).data k i) x| ≤ 16 := by
  have t := constants (G:=G) hp he hk
  exact all_rows h p k.val i.val (by omega) _ _ t.1 t.2

end Coconut.Relaxation.PrivatePC

-- Bridge.lean  SHA-256 ee88042047568aac82296bd6863e5bd15e4340c073f67430d668d1eaf6d53606

namespace Coconut.Relaxation.PrivatePC
open FiniteCircuit C7DeployedLayout C7R9Tap
open StackStart StaticScale G2CaptureResidual G5SharpLoadTime DecodePrecisionSchedule
open ReferenceRawMoments (idealQuery)
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000

/-- No bound on a hypothetical run of an unselected candidate appears. -/
theorem selected (p G : ℕ) (eps K : ℚ) (hp : 4≤p) (he : 0<eps)
    (hk : BosBounds.GainBudget eps K) (x : Vec 512) (k : Fin 21)
    (box : Bounded (Groups.eval (front p (fixedA p G eps K)) x))
    (active : dot (shift k.val) (Groups.eval (front p (fixedA p G eps K)) x) = 0)
    (off : ∀ j : Fin 21, j≠k →
      dot (shift j.val) (Groups.eval (front p (fixedA p G eps K)) x) ≤ -16) (i : Fin 313) :
    Groups.run (pc p G eps K) x (i.castLE (by decide)) =
      dot (data p (fixedA p G eps K) (fixedD p G eps K) k.val i.val)
        (Groups.eval (front p (fixedA p G eps K)) x) :=
  SelectRows.pair_eval (table p (fixedA p G eps K) (fixedD p G eps K)) SelectRows.layout
    (front p (fixedA p G eps K)) x k 16 active off
    (fun j _ t => candidates box p G eps K hp he hk j t) i

theorem clean (p G : ℕ) (eps K : ℚ) (x : Vec 512) (j : Fin 512) (hj : 313≤j.val) :
    Groups.run (pc p G eps K) x j = 0 := by
  apply SelectRows.cleared (table p (fixedA p G eps K) (fixedD p G eps K))
    SelectRows.layout (Groups.eval (front p (fixedA p G eps K)) x) j
  rintro ⟨k,hk⟩
  have eq : k.val=j.val := congrArg Fin.val hk
  omega

def Halt {n : ℕ} (z : PC n) := ∃ s B y, z = .root s B (.halt y)

/-- Run only while the real HALT bit is absent. The mathematical least
time is a proof index and is not an input to the controller. -/
theorem first {n p : ℕ} {a d : ℚ} {x : Vec n} {word : ℝ} {z : PC n} {T : ℕ}
    (ok : Halt ((Compact.next p a d x word)^[T] z)) :
    let f := Compact.next p a d x word
    ∃ t≤T, f^[t] z = f^[T] z ∧ ∀ j<t, ¬Halt (f^[j] z) := by
  classical
  intro f
  have e : ∃ k, Halt (f^[k] z) := ⟨T,ok⟩
  let t := Nat.find e
  have le : t≤T := Nat.find_min' e ok
  refine ⟨t,le,?_,fun _ h => Nat.find_min e h⟩
  obtain ⟨s,B,y,h⟩ := Nat.find_spec e
  have fixed : f (f^[t] z)=f^[t] z := by
    change f (f^[Nat.find e] z)=f^[Nat.find e] z
    rw [h];rfl
  have w := Function.iterate_fixed fixed (T-t)
  rw [← Function.iterate_add_apply,Nat.sub_add_cancel le] at w
  exact w.symm

variable {p d : ℕ} (R : ReadySlots.Layout p) (fit : C7DeployedLayout.Fits d R.base.base)
variable (space : Fin 512 ↪ Fin (base d))
local notation "pl" => Seal.place R fit

theorem routed (G n j : ℕ) (eps K : ℚ) (x : Vec p) (hj : j<n)
    (he : 0<eps) (hk : BosBounds.GainBudget eps K)
    (valid : ∀ i, ReadySlots.Shadow R i → -1 ≤ x i ∧ x i ≤ 1) :
    let t := queryBits p n
    let m := waitCount p n
    let machine := Compact.next p (fixedA p G eps K) (fixedD p G eps K)
      (Compact.view R x) (F4EncodedPopGate.encode (request n j))
    let start := PC.init (p:=R.base.base.shadowCount) (inject p (SeedCounter.code t))
    ∃ k≤chargeTicks p t (digits n), (∀ i<k, ¬Halt (machine^[i] start)) ∧
      ∃ B y s, machine^[k] start = .root s B (.halt y) ∧
        ∀ z : Vec (base d), z (Seal.atCell d 0)=1 → z (space 114)=y → z (space 110)=s →
        (∀ i, ReadySlots.Shadow R i → C7DeployedLayout.push pl z i=x i) →
        ∃ v : Vec p, ReadyNetwork.Prepared R m v ∧
        Magnitude p t (alpha p G m eps K) (H R v G m eps K) (-idealQuery n j) (v (ReadySlots.qprep R)) ∧
        C7DeployedLayout.push pl (Groups.eval (finish R fit space) z) = ReadyReset.reset R v ∧
        ∀ i, ReadySlots.Shadow R i → v i=x i := by
  intro t m machine start
  obtain ⟨B,y,s,out,ready⟩ := Seal.result R fit G n j eps K x hj he hk valid
  have halt : Halt (machine^[chargeTicks p t (digits n)] start) := ⟨s,B,y,out⟩
  obtain ⟨k,hk,eq,before⟩ := first halt
  refine ⟨k,hk,before,B,y,s,eq.trans out,?_⟩
  intro z unit q seed hold
  obtain ⟨unit',q',seed',held⟩ := alias_ports R fit space z
  obtain ⟨h1,h2,h3,h4⟩ := ready (z ∘ portIndex space) (unit'.trans unit)
    (q'.trans q) (seed'.trans seed) (fun i hi => (held i hi).trans (hold i hi))
  rw [finish_eval]
  exact ⟨_,h1,h2,h3,h4⟩

end Coconut.Relaxation.PrivatePC
