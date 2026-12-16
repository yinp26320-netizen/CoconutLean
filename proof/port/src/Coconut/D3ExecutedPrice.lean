import Coconut.D3MomentRecordTape
import Coconut.G5FixedPrice

/- Original proofs from the Coconut math-second contributor, relayed by …7bed.
   seventh-checksums.sha256: e0b1534921624042a8a53affa8d80edce9eee8f7f2e806396673acd2773849cf
   Local imports consolidated here. -/
-- LiteralBounds.lean
namespace Coconut.ExecutedPrice
open D3MomentRecordTape D3MomentRecordTape.Configured.Routed
open D3MomentRecordTape.Configured.Routed.Digital
open Endpoint (A D strength)
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000


def small (q : ℚ) (b : ℕ) := q.num.natAbs ≤ b ∧ q.den ≤ b

theorem bounded {q : ℚ} {x y b : ℕ} (hy : 0 < y)
    (v : (x:ℚ)/y = q) (bx : x ≤ b) (by' : y ≤ b) : small q b := by
  obtain ⟨c,h,k⟩ := Rat.num_den_mk (q:=q) (n:=(x:ℤ)) (d:=(y:ℤ)) (by omega)
    (by rw [Rat.divInt_eq_div]; push_cast; exact v.symm)
  have hc : 0 < c.natAbs := Int.natAbs_pos.mpr (by intro e; rw [e,zero_mul] at k; omega)
  have a := congrArg Int.natAbs h
  have d := congrArg Int.natAbs k
  simp only [Int.natAbs_natCast,Int.natAbs_mul] at a d
  exact ⟨(Nat.le_mul_of_pos_left _ hc).trans (a.symm.le.trans bx),
    (Nat.le_mul_of_pos_left _ hc).trans (d.symm.le.trans by')⟩

def radius (u e K : ℚ) :=
  1 + K.num.natAbs + K.den + u.num.natAbs + u.den +
    2*(u.num.natAbs*e.den) + e.num.natAbs*u.den + u.den*e.den

theorem over {q : ℚ} {p b : ℕ} (hp : 0 < p) (hq : 0 ≤ q)
    (h : q.num.natAbs ≤ b) (g : q.den ≤ b) : small (q/p) (b*p) := by
  refine bounded (x:=q.num.natAbs) (y:=q.den*p) (Nat.mul_pos q.pos hp) ?_
    (h.trans (Nat.le_mul_of_pos_right _ hp)) (Nat.mul_le_mul_right p g)
  rw [Nat.cast_mul,← div_div,Endpoint.ratio _ hq]

/-- A common denominator for A and D leaves the numerator and denominator
of A/D linear in p even before cancellation by the rational normalizer. -/
theorem combined {u e : ℚ} {p b : ℕ} (hp : 0 < p) (hu : 0 < u) (he : 0 ≤ e)
    (h : 2*(u.num.natAbs*e.den)+e.num.natAbs*u.den ≤ b) (g : u.den*e.den ≤ b) :
    small (2*(u/p)+e) (b*p) ∧ small ((u/p)/(2*(u/p)+e)) (b*p) := by
  let x := u.num.natAbs*e.den
  let y := 2*x+e.num.natAbs*u.den*p
  let z := u.den*e.den*p
  have hx : 0 < x := by
    have a : u.num ≠ 0 := fun t => hu.ne' ((Rat.zero_iff_num_zero).mpr t)
    exact Nat.mul_pos (Int.natAbs_pos.mpr a) e.pos
  have hy : 0 < y := by unfold y; omega
  have hz : 0 < z := Nat.mul_pos (Nat.mul_pos u.pos e.pos) hp
  have by' : y ≤ b*p := by
    apply le_trans _ (Nat.mul_le_mul_right p h)
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ hp) le_rfl
  have bx : x ≤ b*p := by unfold y at by'; omega
  have base : (x:ℚ)/z = u/p := by
    unfold x z
    push_cast
    rw [← div_div,mul_div_mul_right _ _ (show (e.den:ℚ) ≠ 0 by exact_mod_cast e.pos.ne'),
      Endpoint.ratio _ hu.le]
  have val : (y:ℚ)/z = 2*(u/p)+e := by
    unfold y
    push_cast
    rw [add_div, mul_div_assoc 2,base]
    congr 1
    unfold z
    push_cast
    rw [mul_div_mul_right _ _ (show (p:ℚ) ≠ 0 by positivity),mul_comm (u.den:ℚ),
      mul_div_mul_right _ _ (show (u.den:ℚ) ≠ 0 by exact_mod_cast u.pos.ne'),Endpoint.ratio _ he]
  refine ⟨bounded hz val by' (Nat.mul_le_mul_right p g),bounded hy ?_ bx by'⟩
  rw [← val,← base]
  have zz : (z:ℚ) ≠ 0 := by positivity
  have yy : (y:ℚ) ≠ 0 := by positivity
  field_simp

def pre (eps K : ℚ) := radius (K^2+eps) (eps^2) K

theorem all_four {eps K : ℚ} {p : ℕ} (hp : 0 < p) (he : 0 < eps) (hk : 0 ≤ K) :
    let b := pre eps K*p
    small (A p eps K) b ∧ small (D p eps K) b ∧ small (K/p) b ∧ small (strength p eps K) b := by
  have hu : 0 < K^2+eps := by positivity
  have c := combined (b:=pre eps K) hp hu (sq_nonneg eps)
    (by unfold pre radius; omega) (by unfold pre radius; omega)
  exact ⟨over hp hu.le (by unfold pre radius; omega) (by unfold pre radius; omega),
     c.1,over hp hk (by unfold pre radius; omega) (by unfold pre radius; omega),c.2⟩

theorem digits_le {n r p : ℕ} (h : n ≤ r*p) :
    n.bits.length ≤ Nat.clog 2 r + Nat.clog 2 p + 1 := by
  rw [Nat.size_eq_bits_len,Nat.size_le,pow_succ,pow_add]
  have t := h.trans (Nat.mul_le_mul (Nat.le_pow_clog (by decide : 1<2) r)
    (Nat.le_pow_clog (by decide : 1<2) p))
  have pos : 0 < 2^Nat.clog 2 r * 2^Nat.clog 2 p := by positivity
  omega

end Coconut.ExecutedPrice

-- CircuitPrice.lean
namespace Coconut.ExecutedPrice
open D3MomentRecordTape D3MomentRecordTape.Configured.Routed
open D3MomentRecordTape.Configured.Routed.Digital
open Endpoint (A D strength)
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000


def limb (p : ℕ) (eps K : ℚ) :=
  Nat.clog 2 (pre eps K) + Nat.clog 2 p + offset p eps K + 2

theorem key_linear (a d s : ℚ) (c r : ℕ)
    (a₀ : a.num.natAbs.bits.length+1 ≤ r) (a₁ : a.den.bits.length+1 ≤ r)
    (d₀ : d.num.natAbs.bits.length+1 ≤ r) (d₁ : d.den.bits.length+1 ≤ r)
    (m : (min d.den d.num.natAbs).bits.length+1 ≤ r)
    (s₀ : s.num.natAbs.bits.length+1 ≤ r) (s₁ : s.den.bits.length+1 ≤ r)
    (o : c ≤ r) :
    (Endpoint.key a d s c).size ≤ 28000000*r := by
  simp only [Endpoint.key,Endpoint.sqr,Expr.times,Expr.div,Expr.plus,Expr.high,Expr.low,
    Expr.minus,Expr.size,Endpoint.lit]
  have e16 : (16:ℕ).bits.length ≤ 5 := by rw [Nat.size_eq_bits_len,Nat.size_le]; decide
  have e4 : (4:ℕ).bits.length ≤ 3 := by rw [Nat.size_eq_bits_len,Nat.size_le]; decide
  have e8 : (8:ℕ).bits.length ≤ 4 := by rw [Nat.size_eq_bits_len,Nat.size_le]; decide
  have e32 : (32:ℕ).bits.length ≤ 6 := by rw [Nat.size_eq_bits_len,Nat.size_le]; decide
  omega

theorem weight_linear (s : ℚ) (r : ℕ)
    (s₀ : s.num.natAbs.bits.length+1 ≤ r) (s₁ : s.den.bits.length+1 ≤ r) :
    (Endpoint.weight s).size ≤ 13000*r := by
  simp only [Endpoint.weight,Endpoint.sqr,Expr.times,Expr.plus,Expr.high,Expr.low,Expr.minus,
    Expr.size,Endpoint.lit]
  omega

theorem sizes {eps K : ℚ} {p : ℕ} (hp : 0 < p) (he : 0 < eps) (hk : 0 ≤ K) :
    let r := limb p eps K
    Executed.width p eps K ≤ 144*r ∧ Endpoint.keySize p eps K ≤ 28000000*r ∧
    (Endpoint.weight (strength p eps K)).size ≤ 13000*r := by
  intro r
  obtain ⟨⟨a₀,a₁⟩,⟨d₀,d₁⟩,⟨k₀,k₁⟩,⟨s₀,s₁⟩⟩ := all_four hp he hk
  have bit (n : ℕ) (h : n ≤ pre eps K*p) : n.bits.length+1 ≤ r := by
    have := digits_le h
    unfold r limb; omega
  exact ⟨by unfold Executed.width widthCoeff r limb; omega,
    key_linear _ _ _ _ _ (bit _ a₀) (bit _ a₁) (bit _ d₀) (bit _ d₁)
      (bit _ ((min_le_left _ _).trans d₁)) (bit _ k₀) (bit _ k₁) (by unfold r limb; omega),
    weight_linear _ _ (bit _ s₀) (bit _ s₁)⟩

end Coconut.ExecutedPrice

-- EndpointCost.lean
namespace Coconut.ExecutedPrice
open D3MomentRecordTape D3MomentRecordTape.Configured.Routed
open D3MomentRecordTape.Configured.Routed.Digital
open Endpoint (A D strength)
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000


/-- Exact degree split of one plus the two already executed endpoint costs.
The factor one accounts for ordinary evaluation steps. -/
def charge (i j h u v : ℕ) :=
  24 + (3*i+2*j+9)*h +
  (1020*(i*h)^2+1020*(j*h)^2+2*(u*((i+1)*h))) +
  (1020*(u*((i+1)*h))^2+1020*(v*((j+1)*h))^2)

theorem price_eq (p : ℕ) (eps K : ℚ) (h : ℕ) :
    1 + Executed.extra p eps K h = charge (Pair.coefficient true) (Pair.coefficient false)
      h (Endpoint.keySize p eps K) (Endpoint.weight (strength p eps K)).size := by
  unfold Executed.extra Endpoint.paidKey Endpoint.keyBudget Endpoint.cleaning Endpoint.fuel charge
  generalize Pair.coefficient true = i
  generalize Pair.coefficient false = j
  generalize Endpoint.keySize p eps K = u
  generalize (Endpoint.weight (strength p eps K)).size = v
  ring

theorem enlargement (i j h u v r : ℕ) (hr : 0 < r) :
    charge i j (h*r) (u*r) (v*r) ≤ charge i j h u v * r^4 := by
  let b := (3*i+2*j+9)*h
  let c := 1020*(i*h)^2+1020*(j*h)^2+2*(u*((i+1)*h))
  let d := 1020*(u*((i+1)*h))^2+1020*(v*((j+1)*h))^2
  have one := Nat.le_mul_of_pos_right 24 (Nat.pow_pos (n:=4) hr)
  have lin := Nat.mul_le_mul_left b (Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) r)
  have sqr := Nat.mul_le_mul_left c (Nat.pow_le_pow_right hr (by decide : 2 ≤ 4))
  calc
    _ = 24 + b*r + c*r^2 + d*r^4 := by unfold b c d charge; ring
    _ ≤ 24*r^4 + b*r^4 + c*r^4 + d*r^4 :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add one lin) sqr) le_rfl
    _ = _ := by rw [← Nat.add_mul,← Nat.add_mul,← Nat.add_mul]; rfl

def base := charge (Pair.coefficient true) (Pair.coefficient false) 144 28000000 13000
def overhead (p : ℕ) (eps K : ℚ) := 1+Executed.extra p eps K (Executed.width p eps K)

private theorem charge_mono (i j : ℕ) {h u v h' u' v' : ℕ}
    (hh : h ≤ h') (hu : u ≤ u') (hv : v ≤ v') :
    charge i j h u v ≤ charge i j h' u' v' := by
  unfold charge
  gcongr

theorem quartic {eps K : ℚ} {p : ℕ} (hp : 0 < p) (he : 0 < eps) (hk : 0 ≤ K) :
    overhead p eps K ≤ base * (limb p eps K)^4 := by
  obtain ⟨h,u,v⟩ := sizes hp he hk
  have pos : 0 < limb p eps K := by unfold limb; omega
  exact (price_eq p eps K (Executed.width p eps K)).le.trans
    ((charge_mono (Pair.coefficient true) (Pair.coefficient false) h u v).trans
      (enlargement _ _ 144 28000000 13000 _ pos))

end Coconut.ExecutedPrice

-- EndpointExponent.lean
namespace Coconut.ExecutedPrice
open D3MomentRecordTape D3MomentRecordTape.Configured.Routed
open D3MomentRecordTape.Configured.Routed.Digital
open Endpoint (A D strength)
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000


/-- The argument k is the preselected width-independent upper bound on
targetBits p eps K 0, e.g. G5FixedPrice.Node.keyLimit eps K. -/
def scalar (eps K : ℚ) (k : ℕ) := base * (Nat.clog 2 (pre eps K) + k + 3)^4
def exponent (eps K : ℚ) (k : ℕ) := Nat.clog 2 (scalar eps K k) + 4

theorem log_growth {eps K : ℚ} {p k W : ℕ} (hp : 0 < p) (he : 0 < eps) (hk : 0 ≤ K)
    (limit : offset p eps K ≤ k) (pos : 0 < W) (w : Nat.clog 2 p ≤ W) :
    overhead p eps K ≤ scalar eps K k * W^4 := by
  have upper : limb p eps K ≤ (Nat.clog 2 (pre eps K) + k + 3)*W := by
    have ht := Nat.le_mul_of_pos_right (Nat.clog 2 (pre eps K)+k+2) pos
    unfold limb
    rw [show Nat.clog 2 (pre eps K)+k+3 = Nat.clog 2 (pre eps K)+k+2+1 by omega,
      Nat.add_mul,one_mul]
    omega
  apply (quartic hp he hk).trans
  rw [scalar,Nat.mul_assoc,← Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left upper _)

theorem scaled {eps K : ℚ} {p k W a tick : ℕ} (hp : 0 < p) (he : 0 < eps) (hk : 0 ≤ K)
    (limit : offset p eps K ≤ k) (pos : 0 < W) (w : Nat.clog 2 p ≤ W)
    (step : tick ≤ 2^(a*W)) :
    tick * overhead p eps K ≤ 2^((a+exponent eps K k)*W) := by
  have fixed : scalar eps K k ≤ 2^(Nat.clog 2 (scalar eps K k)*W) :=
    (Nat.le_pow_clog (by decide : 1<2) _).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ pos))
  apply (Nat.mul_le_mul step (log_growth hp he hk limit pos w)).trans
  rw [exponent,Nat.add_mul,Nat.add_mul,pow_add,pow_add,Nat.mul_comm 4 W,pow_mul 2 W 4]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul fixed
    (Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) _))

theorem direct {p n tick rate measured : ℕ} {eps K : ℚ}
    (hn : 0<n) (ts : List ℕ) (len : ts.length = n)
    (each : ∀ t ∈ ts, t ≤ Executed.perRate p eps K * (n+2)^4 * Nat.clog 2 (n+2))
    (price : tick * overhead p eps K * (2+Configured.Routed.perRate p eps K) ≤ rate)
    (physical : measured ≤ tick * (1+ts.sum)) :
    measured ≤ n * (max (ParameterEvaluationPrecision.nodeBits p n)
        (ParameterEvaluationPrecision.weightBits p n)+1) *
      (rate * (n+2)^4 * Nat.clog 2 (n+2)) := by
  let R := Configured.Routed.perRate p eps K
  let E := Executed.extra p eps K (Executed.width p eps K)
  let B := (n+2)^4 * Nat.clog 2 (n+2)
  have b : 0 < B := Nat.mul_pos (by positivity)
    (Nat.clog_pos (by decide : 1 < 2) (by omega))
  have e : ts.sum ≤ n*((R+E)*B) := by
    simpa only [len,smul_eq_mul,Nat.mul_assoc,Executed.perRate,R,E,B]
      using List.sum_le_card_nsmul ts _ each
  have plus : 1+ts.sum ≤ n*(((1+E)*(2+R))*B) := by
    have alloc : 1+R+E ≤ (1+E)*(2+R) := by rw [Nat.add_mul,one_mul,Nat.mul_add]; omega
    apply le_trans _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ alloc))
    rw [Nat.add_assoc 1 R E,Nat.add_mul,one_mul,Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_pos hn b) e
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  apply physical.trans
  apply (Nat.mul_le_mul_left tick plus).trans
  apply le_trans _ (Nat.mul_le_mul_left n (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ price)))
  change tick * (n*(((1+E)*(2+R))*B)) ≤ n*(tick*(1+E)*(2+R)*(n+2)^4*Nat.clog 2 (n+2))
  unfold B
  exact le_of_eq (by ring)

end Coconut.ExecutedPrice

/- Same-run G.5 pricing by Codex …6170. The physical simulation supplies
   one tick bound for the executed path, including its endpoint work. -/
namespace Coconut.ExecutedPrice

open G5FixedPrice G5SharpLoadTime G2DeployedParameters
open G2CaptureResidual (bits)
open ParameterEvaluationPrecision (nodeBits weightBits)
open D3MomentRecordTape D3MomentRecordTape.Configured
open D3MomentRecordTape.Configured.Routed.Digital

set_option maxRecDepth 12000
set_option maxHeartbeats 1250000

/-- Fixed before the profile, input length and actual list of charges. -/
def reserve (eps K : ℚ) (a : ℕ) :=
  a + exponent eps K (Node.keyLimit eps K) + Node.exponent eps K 1 1

variable {eps K : ℚ} {p G F a tick : ℕ} {P : Program} {h : Family}

theorem offset_le (he : 0 < eps) (hk : 0 < K) (hp : 0 < p) :
    Routed.offset p eps K ≤ Node.keyLimit eps K := by
  simpa only [Routed.offset, Nat.zero_add] using Node.uniform_offset he hk hp 0

/-- Extract the first summand of the node allowance. The separate
callback price is zero because the executed clock includes both endpoints. -/
theorem paid_rate (he : 0 < eps) (hk : 0 < K) (hp : 0 < p)
    (bill : Paid P p F (allowance h p G))
    (step : tick ≤ 2^(a * bits p G)) (room : reserve eps K a ≤ h.b) :
    tick * overhead p eps K * (2 + Routed.perRate p eps K) ≤ P.rate := by
  have bound := scaled hp he hk.le (offset_le he hk hp) (W := bits p G)
    (by unfold bits; omega) (by unfold bits; omega) step
  have paid := Node.paid he hk hp (G := G) (h := h) (E := 0) bill bound (Nat.zero_le _) room
  unfold Node.needed at paid
  exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans paid)

/-- Charge the exact list of segments supplied by the stopping proof. -/
theorem paid_evaluations (he : 0 < eps) (hk : 0 < K) (hp : 0 < p)
    (bill : Paid P p F (allowance h p G))
    (step : tick ≤ 2^(a * bits p G)) (room : reserve eps K a ≤ h.b)
    {n measured : ℕ} (hn : 0 < n) (ts : List ℕ) (len : ts.length = n)
    (each : ∀ t ∈ ts, t ≤ Executed.perRate p eps K * (n+2)^4 * Nat.clog 2 (n+2))
    (physical : measured ≤ tick * (1+ts.sum)) :
    measured ≤ n * (max (nodeBits p n) (weightBits p n) + 1) * scan P n :=
  direct hn ts len each (paid_rate he hk hp bill step room) physical

/-- The caller may observe the first stop independently. Recover the sum
from this very run, preserving the complete input bank and the output
tapes. No node, weight, endpoint time or segment list is supplied. -/
theorem paid_stopped (L : BosRead.Layout p) (he : 0 < eps) (hK : BosBounds.GainBudget eps K)
    (bill : Paid P p F (allowance h p G))
    (step : tick ≤ 2^(a * bits p G)) (room : reserve eps K a ≤ h.b)
    {b : Bank} {m t measured : ℕ} (input : Inputs b p (m+1))
    (live : ∀ i < t, Executed.stopped (Executed.advance^[i]
      (Executed.openPins p eps K b.setup b.c0)) = false)
    (stop : Executed.stopped (Executed.advance^[t]
      (Executed.openPins p eps K b.setup b.c0)) = true)
    (physical : measured ≤ tick * (1+t)) :
    let n := m+1
    let start := Executed.openPins p eps K b.setup b.c0
    ∃ ts : List ℕ, ts.sum = t ∧ ts.length = n ∧
      (∀ u ∈ ts, u ≤ Executed.perRate p eps K * (n+2)^4 * Nat.clog 2 (n+2)) ∧
      First Executed.advance Executed.stopped start ts.sum
        (b,.go (.halt (suffixOut p eps K n 0))) ∧
      Executed.view (Executed.advance^[t] start) = terminal p eps K n b.c0 ∧
      measured ≤ n * (max (nodeBits p n) (weightBits p n) + 1) * scan P n := by
  obtain ⟨ts,len,each,first,output,_⟩ := Executed.run_spec L he hK input
  have eq : ts.sum = t := by
    rcases lt_trichotomy ts.sum t with lt | eq | gt
    · have early := live _ lt
      rw [first.1,first.2.1] at early
      contradiction
    · exact eq
    · rw [first.2.2 t gt] at stop
      contradiction
  have hp : 0 < p := by have := L.room; omega
  exact ⟨ts,eq,len,each,first,by rw [← eq]; exact output,
    paid_evaluations he hK.1 hp bill step room (Nat.succ_pos m) ts len each
      (by rw [eq]; exact physical)⟩

end Coconut.ExecutedPrice

/- Original proofs from the Coconut math-second contributor, relayed by …7bed.
   eighth-checksums.sha256: 9f90f0d7b567a9e81be07dee64c56270a917b967d612cebdc4367c6ae26c24c5
   Local imports consolidated here. -/
-- Storage.lean
namespace Coconut.ExecutedPrice
open D3MomentRecordTape D3MomentRecordTape.Configured.Routed
open D3MomentRecordTape.Configured.Routed.Digital
open Endpoint (A D strength)
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000


noncomputable section
open Stack
def radix (m : ℕ) := 2*m+2
/-- Pad the *fraction* only. No zero glyph is appended to the word. -/
def mantissa {m : ℕ} : ℕ → List (Fin m) → ℕ
  | h+1,d::ds => (d.val+1)*radix m^h + mantissa h ds
  | _,_ => 0

theorem exact_storage {m h : ℕ} (ds : List (Fin m)) (len : ds.length ≤ h) :
    (mantissa h ds : ℝ) = (radix m:ℝ)^h * Stack.encode ds := by
  induction h generalizing ds with
  | zero => cases ds <;> simp_all [mantissa,Stack.encode]
  | succ h ih =>
    cases ds with
    | nil => simp [mantissa,Stack.encode]
    | cons d ds =>
      rw [mantissa,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,
        ih ds (by simp at len; omega),pow_succ,mul_assoc]
      have e : (radix m:ℝ) = Stack.base m := by simp [radix,Stack.base]
      rw [e,Stack.encode_cons,Stack.digit]
      ring

theorem small_storage {m h : ℕ} (ds : List (Fin m)) (len : ds.length ≤ h) :
    mantissa h ds < radix m^h := by
  have x := (Stack.encode_bounds ds).2.trans_lt (Stack.cap_lt_half m)
  have bound : Stack.encode ds < 1 := x.trans (by norm_num)
  have e : (mantissa h ds:ℝ) < (radix m:ℝ)^h := by
    rw [exact_storage ds len]
    exact mul_lt_of_lt_one_right (by unfold radix; positivity) bound
  exact_mod_cast e

/-- One effective common integer denominator and numerators strictly
smaller than it, regardless of the number of occurrences. -/
theorem grid {m h : ℕ} (ds : List (Fin m)) (len : ds.length ≤ h) :
    let k := mantissa h ds
    let D := radix m^h
    k < D ∧ Stack.encode ds = (k:ℝ)/D ∧ D ≤ 2^(Nat.clog 2 (radix m)*h) := by
  refine ⟨small_storage ds len,?_,?_⟩
  · rw [eq_div_iff (by unfold radix; positivity),mul_comm,Nat.cast_pow,← exact_storage ds len]
  · rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1<2) _) _

end

end Coconut.ExecutedPrice

-- ProgramLiterals.lean
namespace Coconut.ExecutedPrice
open D3MomentRecordTape D3MomentRecordTape.Configured.Routed
open D3MomentRecordTape.Configured.Routed.Digital
open Endpoint (A D strength)
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000


inductive Fixed {ι : Type} (h : ℕ) : Expr ι → Prop
  | lit {x : Word} : x.length ≤ h → Fixed h (.literal x)
  | read {i} : Fixed h (.read i)
  | skip {i j} : j ≤ h → Fixed h (.unitAt i j)
  | gate {o u v} : Fixed h u → Fixed h v → Fixed h (.gate o u v)

def sizeLimit (p : ℕ) (eps K : ℚ) (k : ℕ) :=
  Nat.clog 2 (pre eps K) + Nat.clog 2 p + k + 11

theorem basic {h : ℕ} (hh : 11 ≤ h) (key : Bool) :
    Fixed h (Pair.scaled key false) ∧ Fixed h (Pair.cap key) := by
  cases key <;> constructor <;>
    repeat' first | apply Fixed.gate | apply Fixed.read | apply Fixed.lit | apply Fixed.skip
  all_goals try simp
  all_goals omega

theorem at_weight {r : ℕ} (s : ℚ) (hh : 11 ≤ r)
    (a : s.num.natAbs.bits.length ≤ r) (b : s.den.bits.length ≤ r) :
    Fixed r (Endpoint.weight s) := by
  unfold Endpoint.weight
  simp only [Endpoint.sqr,Expr.high,Expr.low,Expr.minus,Expr.times,Expr.plus,Endpoint.lit]
  repeat' first | apply Fixed.gate | apply Fixed.read | apply Fixed.lit | apply Fixed.skip
  all_goals omega

theorem at_key {r c : ℕ} (a d s : ℚ) (hh : 11 ≤ r) (hc : c+7 ≤ r)
    (a₀ : a.num.natAbs.bits.length ≤ r) (a₁ : a.den.bits.length ≤ r)
    (d₀ : d.num.natAbs.bits.length ≤ r) (d₁ : d.den.bits.length ≤ r)
    (m : (min d.den d.num.natAbs).bits.length ≤ r)
    (s₀ : s.num.natAbs.bits.length ≤ r) (s₁ : s.den.bits.length ≤ r) :
    Fixed r (Endpoint.key a d s c) := by
  have e16 : (16:ℕ).bits.length ≤ 5 := by rw [Nat.size_eq_bits_len,Nat.size_le]; decide
  have e4 : (4:ℕ).bits.length ≤ 3 := by rw [Nat.size_eq_bits_len,Nat.size_le]; decide
  have e8 : (8:ℕ).bits.length ≤ 4 := by rw [Nat.size_eq_bits_len,Nat.size_le]; decide
  have e32 : (32:ℕ).bits.length ≤ 6 := by rw [Nat.size_eq_bits_len,Nat.size_le]; decide
  unfold Endpoint.key
  simp only [Endpoint.sqr,Expr.high,Expr.low,Expr.minus,Expr.times,Expr.plus,Expr.div,Endpoint.lit]
  repeat' first | apply Fixed.gate | apply Fixed.read | apply Fixed.lit | apply Fixed.skip
  all_goals first | assumption | omega

theorem circuit {eps K : ℚ} {p k : ℕ} (hp : 0 < p) (he : 0 < eps) (hk : 0 ≤ K)
    (limit : offset p eps K ≤ k) :
    let r := sizeLimit p eps K k
    Fixed r (Endpoint.key (A p eps K) (D p eps K) (K/p) (offset p eps K)) ∧
    Fixed r (Endpoint.weight (strength p eps K)) ∧
    (∀ seq, Fixed r (Pair.scaled seq false) ∧ Fixed r (Pair.cap seq)) ∧
    offset p eps K+1 ≤ r ∧ 9 ≤ r := by
  intro r
  obtain ⟨⟨a₀,a₁⟩,⟨d₀,d₁⟩,⟨k₀,k₁⟩,⟨s₀,s₁⟩⟩ := all_four hp he hk
  have len (n : ℕ) (h : n ≤ pre eps K*p) : n.bits.length ≤ r := by
    have := digits_le h
    unfold r sizeLimit; omega
  have hh : 11 ≤ r := by unfold r sizeLimit; omega
  have hc : offset p eps K + 7 ≤ r := by unfold r sizeLimit; omega
  exact ⟨at_key _ _ _ hh hc (len _ a₀) (len _ a₁) (len _ d₀) (len _ d₁)
      (len _ ((min_le_left _ _).trans d₁)) (len _ k₀) (len _ k₁),
    at_weight _ hh (len _ s₀) (len _ s₁),basic hh,by omega,by omega⟩

end Coconut.ExecutedPrice

-- LiteralPool.lean
namespace Coconut.ExecutedPrice
open D3MomentRecordTape D3MomentRecordTape.Configured.Routed
open D3MomentRecordTape.Configured.Routed.Digital
open Endpoint (A D strength)
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000


/-- The materialized constants of the compiled expression. A literal
and the initial countdown of power are the only two constructors
introducing a word without reading a live operand. -/
inductive StaticWord {m : ℕ} {ι : Type} (bit : Bool → Fin m) (unit : Fin m) :
    Expr ι → List (Fin m) → Prop
  | literal (x : Word) : StaticWord bit unit (.literal x) (x.map bit)
  | skip (i : ι) (k : ℕ) : StaticWord bit unit (.unitAt i k) (List.replicate k unit)
  | left {o u v x} : StaticWord bit unit u x → StaticWord bit unit (.gate o u v) x
  | right {o u v x} : StaticWord bit unit v x → StaticWord bit unit (.gate o u v) x

theorem materialized {ι : Type} {m h : ℕ} {bit : Bool → Fin m} {unit : Fin m}
    {e : Expr ι} {x : List (Fin m)} (fixed : Fixed h e) (word : StaticWord bit unit e x) :
    x.length ≤ h := by
  induction word with
  | literal x => cases fixed; rw [List.length_map]; assumption
  | skip i k => cases fixed; rw [List.length_replicate]; assumption
  | left _ ih => cases fixed; apply ih; assumption
  | right _ ih => cases fixed; apply ih; assumption

def common (m p : ℕ) (eps K : ℚ) (k : ℕ) := radix m ^ sizeLimit p eps K k
def degree (m : ℕ) (eps K : ℚ) (k : ℕ) := Nat.clog 2 (radix m) *
  (Nat.clog 2 (pre eps K) + k + 12)

theorem pool {ι : Type} {m p k W : ℕ} {eps K : ℚ} {bit : Bool → Fin m} {unit : Fin m}
    {e : Expr ι} {x : List (Fin m)} (fixed : Fixed (sizeLimit p eps K k) e)
    (word : StaticWord bit unit e x) (hw : 0 < W) (wp : Nat.clog 2 p ≤ W) :
    let z := mantissa (sizeLimit p eps K k) x
    let q := common m p eps K k
    z < q ∧ Stack.encode x = (z:ℝ)/q ∧ q ≤ 2^(degree m eps K k * W) := by
  obtain ⟨hz,repr,bound⟩ := grid x (materialized fixed word)
  refine ⟨hz,repr,bound.trans (Nat.pow_le_pow_right (by decide) ?_)⟩
  unfold degree sizeLimit
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  have ht := Nat.le_mul_of_pos_right (Nat.clog 2 (pre eps K)+k+11) hw
  rw [show Nat.clog 2 (pre eps K)+k+12 = Nat.clog 2 (pre eps K)+k+11+1 by omega,
    Nat.add_mul,one_mul]
  omega

end Coconut.ExecutedPrice

-- LiteralShape.lean
namespace Coconut.ExecutedPrice
open D3MomentRecordTape D3MomentRecordTape.Configured.Routed
open D3MomentRecordTape.Configured.Routed.Digital
open Endpoint (A D strength)
set_option maxHeartbeats 280000
set_option maxRecDepth 12000


def Erased {ι : Type} : Expr ι → Expr ι
  | .read i => .read i
  | .literal _ => .literal []
  | .unitAt i _ => .unitAt i 0
  | .gate op u v => .gate op (Erased u) (Erased v)

theorem key_shape (a d s a' d' s' : ℚ) (c c' : ℕ) :
    Erased (Endpoint.key a d s c) = Erased (Endpoint.key a' d' s' c') := by
  simp only [Endpoint.key,Endpoint.sqr,Expr.high,Expr.low,Expr.minus,Expr.times,Expr.plus,Expr.div,Endpoint.lit,Erased]
theorem weight_shape (s s' : ℚ) :
    Erased (Endpoint.weight s) = Erased (Endpoint.weight s') := by
  simp only [Endpoint.weight,Endpoint.sqr,Expr.high,Expr.low,Expr.minus,Expr.times,Expr.plus,Endpoint.lit,Erased]


theorem erase_st {ι : Type} (e : Expr ι) :
    e.program.St = (Erased e).program.St := by
  induction e with
  | read | literal | unitAt => rfl
  | gate op e f u v =>
    let wrap (P Q : Type) := ((P × (ι → Word)) ⊕ (Q × Word)) ⊕ op.apply.St
    exact congrArg₂ wrap u v

theorem equal_st {ι : Type} {e f : Expr ι} (h : Erased e = Erased f) :
    e.program.St = f.program.St := by
  rw [erase_st e,erase_st f,h]

def returnsType (Y T : Type) :=
  (Pair.dispatch.St ⊕ (T × List Word)) ⊕ (Endpoint.wash.St × Y)

def keyType (T : Type) := returnsType Configured.Series.Argument
  (((T ⊕ Endpoint.canonical.St) × Endpoint.Data) ⊕ (Endpoint.marks.St × Word))

def weightType (T : Type) := returnsType Word ((T × Word) ⊕ Endpoint.resize.St)

theorem key_space (p p' : ℕ) (eps K eps' K' : ℚ) :
    (Endpoint.keyBox p eps K).St = (Endpoint.keyBox p' eps' K').St :=
  congrArg keyType (equal_st (key_shape (A p eps K) (D p eps K) (K/p)
    (A p' eps' K') (D p' eps' K') (K'/p') (offset p eps K) (offset p' eps' K')))

theorem weight_space (p p' : ℕ) (eps K eps' K' : ℚ) :
    (Endpoint.weightBox p eps K).St = (Endpoint.weightBox p' eps' K').St :=
  congrArg weightType (equal_st (weight_shape (strength p eps K) (strength p' eps' K')))

theorem disposal (x : Pair.Result) : (Endpoint.dispose x).length ≤ 5 := by
  unfold Endpoint.dispose; split <;> simp
theorem bounded_wash (x : Pair.Result) (n : ℕ) :
    (Endpoint.pop^[n] (Endpoint.dispose x)).length ≤ 5 := by
  induction n with
  | zero => exact disposal x
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    suffices h : ∀ w : List Word, (Endpoint.pop w).length ≤ w.length from (h _).trans ih
    intro w
    unfold Endpoint.pop; split <;> simp

end Coconut.ExecutedPrice

namespace Coconut.ExecutedPrice
open G5FixedPrice
open G2CaptureResidual (bits)
open D3MomentRecordTape D3MomentRecordTape.Configured
open D3MomentRecordTape.Configured.Routed
open D3MomentRecordTape.Configured.Routed.Digital
open Endpoint (A D strength)
set_option maxRecDepth 12000
set_option maxHeartbeats 1250000

/-- All keys, weights, the two paths through the fingerprint, the
countdown initializers, and the one-node basis use this pool. Here m is
the size of the stack alphabet. It does not count the input positions. -/
def InPool {m : ℕ} (bit : Bool → Fin m) (unit : Fin m) (p : ℕ) (eps K : ℚ)
    (x : List (Fin m)) : Prop :=
  StaticWord bit unit (Endpoint.key (A p eps K) (D p eps K) (K/p) (offset p eps K)) x ∨
  StaticWord bit unit (Endpoint.weight (strength p eps K)) x ∨
  (∃ key, StaticWord bit unit (Pair.scaled key false) x ∨ StaticWord bit unit (Pair.cap key) x) ∨
  x = List.replicate (offset p eps K+1) unit ∨ x = List.replicate 9 unit ∨
  x = [bit true] ∨ x = []

/-- One denominator across all occurrences and all lengths. The
rational representation also supplies a bounded numerator for each
static matrix entry, including resets. -/
theorem common_pool {m p : ℕ} {eps K : ℚ} (G : ℕ)
    (hp : 0 < p) (he : 0 < eps) (hk : 0 < K)
    {bit : Bool → Fin m} {unit : Fin m} {x : List (Fin m)}
    (entry : InPool bit unit p eps K x) :
    let k := Node.keyLimit eps K
    let H := sizeLimit p eps K k
    let z := mantissa H x
    let q := common m p eps K k
    x.length ≤ H ∧ z < q ∧ Stack.encode x = (z:ℝ)/q ∧
      (z:ℚ)/q < 1 ∧ q ≤ 2^(degree m eps K k * bits p G) := by
  let k := Node.keyLimit eps K
  let H := sizeLimit p eps K k
  obtain ⟨key,weight,fp,off,nine⟩ := circuit hp he hk.le (offset_le he hk hp)
  have len : x.length ≤ H := by
    rcases entry with a|a|⟨b,a|a⟩|rfl|rfl|rfl|rfl
    · exact materialized key a
    · exact materialized weight a
    · exact materialized (fp b).1 a
    · exact materialized (fp b).2 a
    · rw [List.length_replicate]; exact off
    · rw [List.length_replicate]; exact nine
    · exact le_trans (by decide : [true].length ≤ 9) nine
    · exact Nat.zero_le _
  -- The denominator bound for the reset is independent of its numerator.
  have lit : Fixed (ι := Unit) H (.literal []) := .lit (Nat.zero_le _)
  have resetBound := (pool (W := bits p G) (p := p) (eps := eps) (K := K) (k := k)
    lit (StaticWord.literal (bit := bit) (unit := unit) [])
    (by unfold bits; omega) (by unfold bits; omega)).2.2
  obtain ⟨hz,rep,_⟩ := grid x len
  refine ⟨len,hz,rep,?_,resetBound⟩
  have lt : mantissa H x < common m p eps K k := hz
  have pos : 0 < common m p eps K k := lt_of_le_of_lt (Nat.zero_le _) lt
  exact (div_lt_one (by exact_mod_cast pos)).mpr (by exact_mod_cast lt)

/-- On a singleton the first endpoint is the weight. The actual
initializer has already published the unit basis in the node stack. -/
theorem singleton_basis {p : ℕ} (eps K : ℚ) {b : Bank} (input : Inputs b p 1) :
    let start := Executed.openPins p eps K b.setup b.c0
    scaleBits p 1 = 0 ∧ nodeWord p eps K 1 0 = 1 ∧ keyCalls 1 = 0 ∧
      ∃ (t : ℕ) (j w x y : Word), t ≤ initialBound p eps K 1 ∧
        Executed.advance^[t] start =
          (b,.go (.weight (words p 1) (appendTo true (suffixOut p eps K 1 1) (pack [true]))
            j w x y)) := by
  obtain ⟨t,j,w,x,y,ht,_,_,_,atWeight,_⟩ :=
    Executed.shared_request eps K (m := 0) input
  exact ⟨rfl,rfl,rfl,t,j,w,x,y,ht,atWeight⟩

end Coconut.ExecutedPrice
