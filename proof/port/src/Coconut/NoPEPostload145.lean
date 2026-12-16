import Coconut.NoPEPostloadRoundedRun
import Coconut.NoPEExactPathBridge
import Coconut.TapeMachine
import Coconut.F6PhysicalDecodeEntry
import Coconut.G2TargetPrefix
import Coconut.G2CarrierRecovery
import Coconut.G2WaitCommit
import Coconut.G2ExitGainBits
import Coconut.NoPEGeneralRecord
import Coconut.NoPEStandardWindowRun

/-! 145-page edition e882d36c. Appendix K, NoPE.
The precision clock counts absolute rows from BOS. The reference handoff
is a result of the loader, and is not fed to the numerical evaluator. -/

namespace Coconut.NoPEPostload145

open NoPEPostloadRoundedRun NoPETargetWeightedCertificate
open NoPEPostloadRoundedRun.Budget (dyadic dyadic_nonneg dyadic_le_one dyadic_antitone firstRowNoise)
noncomputable section

/-- Equation (2.6). Index 0 is used only to majorize errors from BOS on. -/
def rowBits (a n i : ℕ) : ℕ := a * ((n + 2)^8 + i)

def rowNoise (a n i : ℕ) : ℝ := dyadic (rowBits a n i)

theorem noise_le {a n i j : ℕ} (h : i ≤ j) : rowNoise a n j ≤ rowNoise a n i :=
  dyadic_antitone (Nat.mul_le_mul_left _ (Nat.add_le_add_left h _))

private theorem dyadic_div (a : ℕ) : dyadic a = 1 / (2 : ℝ)^a := by
  simp [dyadic]

theorem row_noise_zpow (a n i : ℕ) :
    rowNoise a n i = (2 : ℝ)^(-(rowBits a n i : ℤ)) := by
  rw [rowNoise, dyadic_div, zpow_neg, zpow_natCast, one_div]

theorem row_pair_noise (a n I t : ℕ) (hI : n+2 ≤ I) :
    rowNoise a n (I+t) + rowNoise a n (I+t+1) ≤
      2 * dyadic a^(n+4) * dyadic a^t := by
  have hN : n+2 ≤ (n+2)^8 := Nat.le_pow (by decide)
  have h : rowNoise a n (I+t) ≤ dyadic a^(n+4) * dyadic a^t := by
    rw [← pow_add, show dyadic a^(n+4+t) = dyadic (a*(n+4+t)) by
      unfold dyadic; rw [pow_mul]]
    exact dyadic_antitone (Nat.mul_le_mul_left a (by omega))
  have h' := (noise_le (Nat.le_succ (I+t))).trans h
  linarith only [h, h']

/- The geometric majorant uses the same weighted stack lemma as the
earlier proof. Neither its row errors nor its loading horizon are imported. -/
def targetNoise (B C C₀ e₀ : ℝ) (a n I t : ℕ) : ℝ :=
  C * (rowNoise a n (I+t) + rowNoise a n (I+t+1)) +
    firstRowNoise B C₀ e₀ n t

/-- Every row, including the exceptional first transition, fits the same
half-ratio geometric budget used by the two-stack bootstrap. -/
theorem target_noise_budget {m a n I t L : ℕ} {C C₀ e₀ g : ℝ}
    (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) (he₀ : 0 ≤ e₀) (hg : 0 ≤ g)
    (hI : n+2 ≤ I) (hL : L ≤ n+4+2*t)
    (hcontract : Stack.base m ^ 2 * dyadic a ≤ 1/2)
    (hr : 2*C*(Stack.base m ^ 4 * dyadic a ^ 4) ≤ g/4)
    (hfirst : C₀*e₀ ≤ g/4) :
    Stack.base m ^ L * targetNoise (Stack.base m) C C₀ e₀ a n I t ≤
      g*(1-1/2)*(1/2)^t := by
  let B := Stack.base m
  let d := dyadic a
  have hd : 0 ≤ d := dyadic_nonneg a
  have hB : 1 ≤ B := (Stack.base_gt_one m).le
  have hBp : 0 < B := Stack.base_pos m
  have hprod : B*d ≤ 1 := by
    have hm : B*d ≤ B^2*d := mul_le_mul_of_nonneg_right
      (by simpa only [pow_one] using (pow_le_pow_right₀ hB (show 1 ≤ 2 by decide))) hd
    exact hm.trans (hcontract.trans (by norm_num))
  have hpair : C * (rowNoise a n (I+t) + rowNoise a n (I+t+1)) ≤
      (2*C*d^(n+4))*d^t := by
    calc
      _ ≤ C*(2*d^(n+4)*d^t) := mul_le_mul_of_nonneg_left (row_pair_noise a n I t hI) hC
      _ = _ := by ring
  have hdecay := NoPETargetWeightedCertificate.weighted_decay
    (m:=m) (c:=4) (mul_nonneg (mul_nonneg (by norm_num) hC) (pow_nonneg hd _)) hd hL hpair
  have hcoef : B^(n+4)*(2*C*d^(n+4)) ≤ g/4 := by
    calc
      _ = (2*C*(B^4*d^4)) * (B*d)^n := by rw [pow_add B, pow_add d, mul_pow]; ring
      _ ≤ (2*C*(B^4*d^4))*1 := mul_le_mul_of_nonneg_left
        (pow_le_one₀ (mul_nonneg hBp.le hd) hprod) (by positivity)
      _ ≤ g/4 := by simpa only [mul_one] using hr
  have hround : B^L * (C * (rowNoise a n (I+t) + rowNoise a n (I+t+1))) ≤ g/4*(1/2)^t := by
    refine hdecay.trans (mul_le_mul hcoef (pow_le_pow_left₀ (by positivity) hcontract t)
      (by positivity) (by positivity))
  have hextra : B^L * firstRowNoise B C₀ e₀ n t ≤ g/4*(1/2)^t := by
    by_cases ht : t = 0
    · subst t
      have hlen : L ≤ n+4 := by simpa using hL
      have hpow := pow_le_pow_right₀ hB hlen
      simp only [firstRowNoise, pow_zero, mul_one]
      calc
        _ ≤ B^(n+4) * (C₀*(e₀ / B^(n+4))) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
        _ = C₀*e₀ := by field_simp
        _ ≤ g/4 := hfirst
    · simp only [firstRowNoise, if_neg ht, mul_zero]
      positivity
  change B^L * (C * (rowNoise a n (I+t) + rowNoise a n (I+t+1)) +
    firstRowNoise B C₀ e₀ n t) ≤ _
  rw [mul_add]
  exact (add_le_add hround hextra).trans_eq (by ring)


/-- G.5 bounds the completed load, including the installation row.
The larger candidate position used during the termination argument
does not enter this estimate. -/
theorem loader_noise_budget {n J D a k b : ℕ} {B K : ℝ}
    (hB : 0 < B) (hK : 0 ≤ K)
    (hJ : J ≤ n+2+D*(n+1)^8)
    (hBup : B ≤ (2:ℝ)^k) (hKup : K ≤ (2:ℝ)^k)
    (ha : (D+1)*(k+1)+2*k+b ≤ a) :
    (J:ℝ)*K^J*rowNoise a n 0 ≤ dyadic b / B^(n+4) := by
  let s := (n+2)^8
  have hn : n+2 ≤ s := Nat.le_pow (by decide)
  have hs : 1 ≤ s := by omega
  have hJ' : J ≤ (D+1)*s := by
    have hm : (n+1)^8 ≤ s := Nat.pow_le_pow_left (by omega) 8
    calc
      J ≤ n+2+D*(n+1)^8 := hJ
      _ ≤ s+D*s := Nat.add_le_add hn (Nat.mul_le_mul_left D hm)
      _ = (D+1)*s := by ring
  have hsum : J*(k+1) + (n+4)*k + b ≤ a*s := by
    have h2 : n+4 ≤ 2*s := by omega
    calc
      _ ≤ ((D+1)*s)*(k+1) + (2*s)*k + b*s :=
        Nat.add_le_add
          (Nat.add_le_add (Nat.mul_le_mul_right _ hJ') (Nat.mul_le_mul_right _ h2))
          (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left b hs)
      _ = ((D+1)*(k+1)+2*k+b)*s := by ring
      _ ≤ a*s := Nat.mul_le_mul_right _ ha
  have hJr : (J:ℝ) ≤ (2:ℝ)^J := by exact_mod_cast Nat.lt_two_pow_self.le
  have hnum : (J:ℝ)*K^J*B^(n+4) ≤ (2:ℝ)^(J*(k+1)+(n+4)*k) := by
    calc
      _ ≤ (2:ℝ)^J * ((2:ℝ)^k)^J * ((2:ℝ)^k)^(n+4) :=
        mul_le_mul (mul_le_mul hJr (pow_le_pow_left₀ hK hKup J)
          (pow_nonneg hK _) (by positivity)) (pow_le_pow_left₀ hB.le hBup _)
          (by positivity) (by positivity)
      _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
  have hdiv := div_le_div_of_nonneg_right
    (hnum.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2)
      (show J*(k+1)+(n+4)*k ≤ a*s-b by omega))) (by positivity : (0:ℝ)≤2^(a*s))
  have hsb : b ≤ a*s := by omega
  rw [show (2:ℝ)^(a*s) = (2:ℝ)^(a*s-b)*(2:ℝ)^b by rw [← pow_add, Nat.sub_add_cancel hsb]]
    at hdiv
  have hscale : (J:ℝ)*K^J*B^(n+4)/(2:ℝ)^(a*s) ≤ 1/(2:ℝ)^b := by
    rw [← (show (2:ℝ)^(a*s-b)*(2:ℝ)^b = (2:ℝ)^(a*s)
      from by rw [← pow_add, Nat.sub_add_cancel hsb])]
    exact hdiv.trans_eq (by field_simp)
  rw [le_div_iff₀ (pow_pos hB _), rowNoise, dyadic_div, dyadic_div]
  change (J:ℝ)*K^J*(1/(2:ℝ)^(a*s))*B^(n+4) ≤ _
  exact (show (J:ℝ)*K^J*(1/(2:ℝ)^(a*s))*B^(n+4) = (J:ℝ)*K^J*B^(n+4)/(2:ℝ)^(a*s)
    by ring).le.trans hscale

private theorem exists_small_dyadic {x : ℝ} (hx : 0 < x) : ∃ a : ℕ, dyadic a ≤ x := by
  obtain ⟨a, ha⟩ := exists_nat_ge (1/x)
  have hp : (a:ℝ) ≤ (2:ℝ)^a := by exact_mod_cast Nat.lt_two_pow_self.le
  refine ⟨a, ?_⟩
  rw [dyadic_div, div_le_iff₀ (by positivity)]
  have hm := (div_le_iff₀ hx).mp (ha.trans hp)
  linarith only [hm]

/-- Choose the numerical schedule once, from fixed model constants, desired
first-row defect and absolute numerical tolerances. No cutoff on target time
appears in the conclusion. D bounds the loader positions, K its per-row
amplification, C ordinary row noise, and C₀ the exceptional first row. -/
theorem uniform_precision (m D : ℕ) (K C C₀ g E ρ : ℝ)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀)
    (hg : 0 < g) (hE : 0 < E) (hρ : 0 < ρ) :
    ∃ a b : ℕ, 0 < a ∧ 0 < dyadic b ∧ dyadic b ≤ E ∧
      (∀ n i, rowNoise a n i ≤ ρ) ∧
      (∀ n J, J ≤ n+2+D*(n+1)^8 →
        (J:ℝ)*K^J*rowNoise a n 0 ≤ dyadic b / Stack.base m^(n+4)) ∧
      (∀ n I t L, n+2 ≤ I → L ≤ n+4+2*t →
        Stack.base m^L * targetNoise (Stack.base m) C C₀ (dyadic b) a n I t ≤
          g*(1-1/2)*(1/2)^t) := by
  let B := Stack.base m
  have hB := Stack.base_pos m
  obtain ⟨b, hb⟩ := exists_small_dyadic
    (lt_min hE (show 0 < g/(4*(C₀+1)) by positivity))
  have hbe : dyadic b ≤ E := hb.trans (min_le_left _ _)
  have hfirst : C₀*dyadic b ≤ g/4 := by
    have hs := (le_div_iff₀ (show 0 < 4*(C₀+1) by positivity)).mp (hb.trans (min_le_right _ _))
    have hp := dyadic_nonneg b
    linarith only [hs,hp]
  let tolerance := min (1/(2*B^2)) (min (g/(8*(C+1)*B^4)) ρ)
  obtain ⟨a₀, ha₀⟩ := exists_small_dyadic (show 0 < tolerance from
    lt_min (by positivity) (lt_min (by positivity) hρ))
  obtain ⟨k, hk⟩ := exists_nat_ge (max B K)
  have hku : (k:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast Nat.lt_two_pow_self.le
  let a := max 1 (max a₀ ((D+1)*(k+1)+2*k+b))
  have hbase : (D+1)*(k+1)+2*k+b ≤ a :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hap : 0 < a := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have had : dyadic a ≤ tolerance :=
    (dyadic_antitone ((le_max_left _ _).trans (le_max_right _ _))).trans ha₀
  have hcontract : B^2 * dyadic a ≤ 1/2 := by
    have hs := (le_div_iff₀ (show 0 < 2*B^2 by positivity)).mp (had.trans (min_le_left _ _))
    linarith only [hs]
  have hregular : 2*C*(B^4*dyadic a^4) ≤ g/4 := by
    have hs := (le_div_iff₀ (show 0 < 8*(C+1)*B^4 by positivity)).mp
      ((had.trans (min_le_right _ _)).trans (min_le_left _ _))
    have h4 : dyadic a^4 ≤ dyadic a := by
      rw [show (4:ℕ) = 1+3 by decide, pow_add, pow_one]
      exact mul_le_of_le_one_right (dyadic_nonneg a)
        (pow_le_one₀ (dyadic_nonneg a) (dyadic_le_one a))
    have hcoeff : 2*C*B^4 ≤ 2*(C+1)*B^4 :=
      mul_le_mul_of_nonneg_right (by linarith only) (by positivity)
    calc
      _ = (2*C*B^4)*dyadic a^4 := by ring
      _ ≤ (2*(C+1)*B^4)*dyadic a :=
        mul_le_mul hcoeff h4 (by positivity) (by positivity)
      _ ≤ g/4 := by linarith only [hs]
  refine ⟨a,b,hap,by unfold dyadic; positivity,hbe,?_,?_,?_⟩
  · intro n i
    exact (dyadic_antitone (Nat.le_mul_of_pos_right _ (by positivity : 0 < (n+2)^8+i))).trans
      ((had.trans (min_le_right _ _)).trans (min_le_right _ _))
  · intro n J hJ
    exact loader_noise_budget hB hK hJ
      ((le_max_left _ _).trans (hk.trans hku)) ((le_max_right _ _).trans (hk.trans hku)) hbase
  · intro n I t L hI hL
    exact target_noise_budget hC hC₀ (dyadic_nonneg _) hg.le hI hL hcontract hregular hfirst

/-- From the empty record, accumulate I.2 and I.4 over the actual
prefix. This also bounds pre-handoff observations. -/
theorem loading_prefix {a n : ℕ} (E : ℕ → ℝ) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (start : E 0 = 0) {I : ℕ}
    (step : ∀ j < I, E (j+1) ≤ Λ*E j + rowNoise a n (j+1)) :
    ∀ j ≤ I, E j ≤ (j:ℝ)*Λ^j*rowNoise a n 0 := by
  intro j hj
  induction j with
  | zero => simp [start]
  | succ j ih =>
    have hp : 0 ≤ Λ := zero_le_one.trans hΛ
    have h := mul_le_mul_of_nonneg_left (ih (by omega)) hp
    have hη : rowNoise a n (j+1) ≤ Λ^(j+1)*rowNoise a n 0 :=
      (noise_le (Nat.zero_le _)).trans
        (le_mul_of_one_le_left (dyadic_nonneg _) (one_le_pow₀ hΛ))
    refine (step j hj).trans ((add_le_add h hη).trans_eq ?_)
    push_cast
    rw [pow_succ]
    ring

open A7 (Layout Slot targetValues fixedBit)
open A7Platform (control)
open Cleanup (floorGrid)

variable {p q s : ℕ}

/-- The handoff PC is a loading field, separate from the retained flag.
Its address is a layout parameter. A local PC number does not determine
its deployed address (in particular, global offset 7 is READY).
The commit moves this pulse into the initial control. At subsequent commits
the pulse is zero. This is a single matrix for both cases. -/
def install (L : Layout p q s) (pc : Fin s) (q₀ : Fin q) : Matrix (Fin p) (Fin p) ℚ :=
  fun i j =>
    (if i = L.slot (.other pc) then 0 else if j = i then 1 else 0) +
    (if i = L.slot (.control q₀) then if j = L.slot (.other pc) then 1 else 0 else 0)

theorem install_eval (L : Layout p q s) (pc : Fin s) (q₀ : Fin q) (x : Vec p) (i : Fin p) :
    qmul (install L pc q₀) x i =
      (if i = L.slot (.other pc) then 0 else x i) +
      (if i = L.slot (.control q₀) then x (L.slot (.other pc)) else 0) := by
  by_cases h : i = L.slot (.other pc) <;> by_cases k : i = L.slot (.control q₀) <;>
    simp [qmul, install, h, k, apply_ite (fun z : ℚ => (z : ℝ)), ite_mul, add_mul, Finset.sum_add_distrib]

/-- Scale, stacks and discrete fields at the input of H.
ACCEPT is computed by H itself, so there is no acceptance hypothesis. -/
structure Proposal (L : Layout p q s) (x : Vec p) (c : ℝ) (u : Fin q) (l r : ℝ) : Prop where
  carrier : x (L.slot .carrier) = c
  left : x (L.slot .left) = c * l
  right : x (L.slot .right) = c * r
  state : ∀ j, x (L.slot (.control j)) = control c u j
  work : ∀ j, x (L.slot (.other j)) = (fixedBit L j : ℝ) * c

/-- F.9 starts with an active loading PC and zero target control.
The two stacks here are the physical, pre-commit coordinates. -/
theorem handoff_commit (L : Layout p q s) (pc : Fin s) (q₀ : Fin q)
    (distinct : pc ≠ L.initFlag) (x : Vec p) (c r : ℝ)
    (car : x (L.slot .carrier) = c) (left : x (L.slot .left) = 0)
    (right : x (L.slot .right) = c*r)
    (inactive : ∀ j, x (L.slot (.control j)) = 0)
    (loading : ∀ j, x (L.slot (.other j)) = if j = pc then c else (fixedBit L j : ℝ)*c) :
    Proposal L (qmul (install L pc q₀) x) c q₀ 0 r := by
  constructor
  · simp [install_eval, car]
  · simp [install_eval, left]
  · simp [install_eval, right]
  · intro j
    simp [install_eval, inactive, loading, A7Platform.control]
  · intro j
    by_cases hj : j = pc
    · subst j
      simp [install_eval, fixedBit, distinct]
    · simp [install_eval, hj, loading]

theorem running_commit (L : Layout p q s) (pc : Fin s) (q₀ : Fin q)
    (distinct : pc ≠ L.initFlag) {x : Vec p} {c l r : ℝ} {u : Fin q}
    (h : Proposal L x c u l r) :
    Proposal L (qmul (install L pc q₀) x) c u l r := by
  have zero : x (L.slot (.other pc)) = 0 := by simp [h.work, fixedBit, distinct]
  have keep : qmul (install L pc q₀) x = x := by
    funext i
    by_cases hi : i = L.slot (.other pc)
    · subst i
      simp [install_eval, zero]
    · simp [install_eval, hi, zero]
  rwa [keep]

/-- J.1 on a persistent write. -/
theorem floor_error (b : ℕ) (x : ℝ) : |floorGrid b x - x| ≤ dyadic b := by
  have hp : (0:ℝ) < 2^b := by positivity
  rw [floorGrid, dyadic_div, div_sub' hp.ne', abs_div, abs_of_pos hp]
  refine div_le_div_of_nonneg_right ?_ hp.le
  exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one ((2:ℝ)^b*x)],
    by linarith [Int.floor_le ((2:ℝ)^b*x)]⟩

/-- The common positive divisor is allowed to vary. Its size affects
the lower bound on the carrier but cancels out of the stack ratio. -/
theorem rounded_ratio {w x c v d η : ℝ} {b : ℕ}
    (hc : 0 < c) (hη : 0 ≤ η) (hs : η ≤ c/32)
    (hw : |w-c| ≤ η) (hx : |x-c*v| ≤ η) (hv : |v| ≤ 1)
    (hbase : 1/4 ≤ floorGrid b (d*w)) :
    |floorGrid b (d*x) / floorGrid b (d*w) - v| ≤ 12*dyadic b + 4*η/c := by
  have wlarge : c/2 ≤ w := by linarith [(abs_le.mp hw).1]
  have wp : 0 < w := by linarith
  have prod : |(w-c)*v| ≤ η := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hv).trans hw
  have diff : |x / w - v| ≤ 4*η/c := by
    have h : |x-w*v| ≤ 2*η := by
      rw [show x-w*v = (x-c*v)-(w-c)*v by ring]
      exact (abs_sub _ _).trans ((add_le_add hx prod).trans_eq (by ring))
    rw [div_sub' wp.ne', abs_div, abs_of_pos wp, div_le_div_iff₀ wp hc]
    nlinarith only [mul_le_mul_of_nonneg_right h hc.le,
      mul_le_mul_of_nonneg_left wlarge hη]
  have ratio : |x/w| ≤ 2 := by
    have h : 4*η/c ≤ 1 := (div_le_iff₀ hc).mpr (by linarith)
    have d₁ := abs_add_le (x/w-v) v
    rw [sub_add_cancel] at d₁
    linarith
  have h := read_error hbase (dyadic_nonneg b) (by norm_num : (0:ℝ) ≤ 2)
    (floor_error b (d*x)) (floor_error b (d*w))
    (show d*x = d*w*(x/w) by field_simp) ratio
  have tri := abs_sub_le (floorGrid b (d*x) / floorGrid b (d*w)) (x/w) v
  linarith only [tri,h,diff]

/-- J.4 uses an upper endpoint, and all coordinates share it. The
precision premise bounds the width of the final bisection interval. -/
structure Upper (eps : ℚ) (z : Phys p) (div width : ℝ) : Prop where
  pos : 0 < div
  lower : Real.sqrt (variance z + (eps:ℝ)) ≤ div
  upper : div ≤ Real.sqrt (variance z + (eps:ℝ)) + width

theorem carrier_floor {v : Vec p} {i : Fin p} {c d g width : ℝ} {eps : ℚ} {b : ℕ}
    (hp : 0 < p) (hc : 0 < c) (hg : 0 < g)
    (large : (eps : ℝ) ≤ (g*c)^2) (close : c-c/32 ≤ v i)
    (box : ScaleBounds.Bounded (3*c/2) v)
    (norm : Upper eps (g • pair v) d width) (tol : width ≤ g*c)
    (fine : dyadic b ≤ 1/32) :
    1/4 ≤ floorGrid b (g/d*v i) := by
  have en := ScaleBounds.energy_bound hp (by positivity) v box
  have sq : variance (g • pair v) + (eps:ℝ) ≤ (2*(g*c))^2 := by
    rw [variance_pair_smul hp]
    nlinarith only [mul_le_mul_of_nonneg_left en (sq_nonneg g), large, sq_nonneg (g*c)]
  have rt := Real.sqrt_le_iff.mpr ⟨by positivity, sq⟩
  have ub : d ≤ 3*(g*c) := by linarith only [norm.upper, rt, tol]
  have lb : 9/32 ≤ g/d*v i := by
    rw [div_mul_eq_mul_div, le_div_iff₀ norm.pos]
    linarith only [ub, mul_le_mul_of_nonneg_left close hg.le,
      show 0 < g*c from mul_pos hg hc]
  linarith only [lb, fine, (abs_le.mp (floor_error b (g/d*v i))).1]

/-- Actual last FFN residual followed by J.4 centering and J.1 storage.
The input z is the numerical first normalization of the writeback block. -/
def residual {H d r : ℕ} (L : Layout p q s) (pc : Fin s) (q₀ : Fin q)
    (A : Finset (Fin q)) (B : AttentionBlock.Parameters p H d r)
    (K : ℚ) (z : Phys p) : Phys p :=
  z + AttentionBlock.feedForward
    (A7.terminal B K (A7.withCommit (A7.cleanup L A) (install L pc q₀))) z

/-- Compose the real deployment's linear merge with the installation
matrix before building the last FFN. There is no extra layer. -/
theorem merge_eval (J Q : Matrix (Fin p) (Fin p) ℚ) (v : Vec p) :
    qmul (J * Q) v = qmul J (qmul Q v) := by
  funext i
  simp only [qmul, Matrix.mul_apply, Rat.cast_sum, Rat.cast_mul, Finset.sum_mul,
    Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm


/-- A native linear merge and the installation matrix enter the same
terminal. This expression accounts for every component of the residual. -/
def mergedResidual {H d r : ℕ} (L : Layout p q s) (pc : Fin s) (q₀ : Fin q)
    (Q : Matrix (Fin p) (Fin p) ℚ)
    (A : Finset (Fin q)) (B : AttentionBlock.Parameters p H d r)
    (K : ℚ) (z : Phys p) : Phys p :=
  z + AttentionBlock.feedForward
    (A7.terminal B K (A7.withCommit (A7.cleanup L A) (install L pc q₀ * Q))) z

theorem half_near {z y : Phys p} {δ : ℝ} (h : ∀ j, |z j - y j| ≤ δ) (i : Fin p) :
    |A7Half.half z i - A7Half.half y i| ≤ δ := by
  have hf := abs_le.mp (h (.inl i))
  have hb := abs_le.mp (h (.inr i))
  unfold A7Half.half
  apply abs_le.mpr
  constructor <;> linarith only [hf,hb]

def store (b : ℕ) (div : ℝ) (z : Phys p) : Phys p :=
  fun j => floorGrid b ((z j - mean z) / div)

def read (y : Phys p) (i : Fin p) := y (.inl i)

def ratio (L : Layout p q s) (y : Phys p) (i : Fin p) :=
  read y i / read y (L.slot .carrier)

/-- This predicate is proved *after* the persistent floor operation. -/
structure Stored (L : Layout p q s) (A : Finset (Fin q)) (u : Fin q)
    (y : Phys p) (l r noise grid : ℝ) : Prop where
  base : 1/4 ≤ read y (L.slot .carrier)
  left : |ratio L y (L.slot .left) - l| ≤ noise
  right : |ratio L y (L.slot .right) - r| ≤ noise
  positive : ∀ j, read y j = targetValues L A u
    (read y (L.slot .carrier)) (read y (L.slot .left)) (read y (L.slot .right)) j
  paired : ∀ j, |y j - pair (targetValues L A u
    (read y (L.slot .carrier)) (read y (L.slot .left)) (read y (L.slot .right))) j| ≤ grid

theorem Stored.observation {L : Layout p q s} {A : Finset (Fin q)} {u : Fin q}
    {y : Phys p} {l r noise grid : ℝ} (h : Stored L A u y l r noise grid) :
    (u ∈ A → 1/4 ≤ read y (L.slot .accept)) ∧
    (u ∉ A → read y (L.slot .accept) = 0) ∧
    (∀ j, read y (L.slot (.control j)) = control (read y (L.slot .carrier)) u j) ∧
    (∀ j, j ≠ L.initFlag → read y (L.slot (.other j)) = 0) ∧
    read y (L.slot (.other L.initFlag)) = read y (L.slot .carrier) := by
  refine ⟨fun yes => ?_, fun no => ?_, fun j => ?_, fun j off => ?_, ?_⟩
  · rw [h.positive (L.slot .accept)]
    simpa [targetValues, yes] using h.base
  · simpa [targetValues, no] using h.positive (L.slot .accept)
  · simpa [targetValues] using h.positive (L.slot (.control j))
  · simpa [targetValues, fixedBit, off] using h.positive (L.slot (.other j))
  · simpa [targetValues, fixedBit] using h.positive (L.slot (.other L.initFlag))

theorem paired_write (L : Layout p q s) (A : Finset (Fin q)) (u : Fin q)
    (h x y g c l r e d width : ℝ) (eps : ℚ) (b : ℕ)
    (hp : 0 < p) (hc : 0 < c) (hg : 0 < g)
    (he : 0 ≤ e) (small : e ≤ c/32)
    (horig : |h-c| ≤ e) (hx : |x-c*l| ≤ e) (hy : |y-c*r| ≤ e)
    (hl : |l| ≤ 1) (hr : |r| ≤ 1)
    (large : (eps:ℝ) ≤ (g*c)^2)
    (norm : Upper eps (g • pair (targetValues L A u h x y)) d width)
    (tol : width ≤ g*c) (fine : dyadic b ≤ 1/32) :
    Stored L A u (store b d (g • pair (targetValues L A u h x y))) l r
      (12*dyadic b + 4*e/c) (dyadic b) := by
  let v := targetValues L A u h x y
  have aux (z a : ℝ) (hz : |z-c*a| ≤ e) (ha : |a| ≤ 1) : |z| ≤ 3*c/2 := by
    have m := mul_le_mul_of_nonneg_left ha hc.le
    have hv := abs_add_le (z-c*a) (c*a)
    rw [sub_add_cancel, abs_mul, abs_of_pos hc] at hv
    linarith only [hz, m, hv, small, hc]
  have hh : |h| ≤ 3*c/2 := aux h 1 (by simpa using horig) (by norm_num)
  have box : ScaleBounds.Bounded (3*c/2) v := by
    intro j
    obtain ⟨k,rfl⟩ := L.slot.surjective j
    cases k with
    | carrier => simpa [v, targetValues] using hh
    | left => simpa [v, targetValues] using aux x l hx hl
    | right => simpa [v, targetValues] using aux y r hy hr
    | control j =>
        by_cases hj : j = u <;> simp [v, targetValues, A7Platform.control, hj, hh]
        positivity
    | accept =>
        by_cases hj : u ∈ A <;> simp [v, targetValues, hj, hh]
        positivity
    | other j =>
        by_cases hj : j = L.initFlag <;> simp [v, targetValues, fixedBit, hj, hh]
        positivity
  have central : v (L.slot .carrier) = h := by simp [v, targetValues]
  have base := carrier_floor (i := L.slot .carrier) hp hc hg large
    (by rw [central]; linarith [(abs_le.mp horig).1]) box norm tol fine
  rw [central] at base
  have atSlot (i : Fin p) :
      read (store b d (g • pair v)) i = floorGrid b (g/d*v i) := by
    simp only [read, store, mean_pair_smul, sub_zero, Pi.smul_apply, smul_eq_mul, pair_inl,
      div_mul_eq_mul_div]
  obtain ⟨pos, paired⟩ := A7.store_target L A u h x y g d b
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rwa [atSlot, central]
  · rw [ratio, atSlot, atSlot, central, show v (L.slot .left) = x by simp [v,targetValues]]
    exact rounded_ratio hc he small horig hx hl base
  · rw [ratio, atSlot, atSlot, central, show v (L.slot .right) = y by simp [v,targetValues]]
    exact rounded_ratio hc he small horig hy hr base
  · simpa only [read, store, mean_pair_smul, sub_zero] using pos
  · simpa only [read, store, mean_pair_smul, sub_zero, dyadic_div] using paired

def amplification (L : Layout p q s) (pc : Fin s) (q₀ : Fin q) : ℝ :=
  GroupBudget.matrixBudget (install L pc q₀)


def mergeGain (L : Layout p q s) (pc : Fin s) (q₀ : Fin q) (Q : Matrix (Fin p) (Fin p) ℚ) : ℝ :=
  GroupBudget.matrixBudget (install L pc q₀ * Q)

/-- Numeric conditions before the last FFN. The only bound on the
evaluator input is at the output of the *first* normalization. -/
structure TerminalAccuracy {H d w : ℕ}
    (L : Layout p q s) (pc : Fin s) (q₀ : Fin q) (Q : Matrix (Fin p) (Fin p) ℚ) (A : Finset (Fin q))
    (B : AttentionBlock.Parameters p H d w) (K : ℚ)
    (z : Phys p) (ref : Vec p) (c δ div width : ℝ) (bits : ℕ) : Prop where
  scale : 0 < c
  gain : 0 < K
  positive : 0 ≤ δ
  close : ∀ j, |A7Half.half z j - ref j| ≤ δ
  small : mergeGain L pc q₀ Q * δ * ((q:ℝ)+1) ≤ c/32
  large : (B.eps : ℝ) ≤ ((K:ℝ)*c)^2
  root : Upper B.eps (mergedResidual L pc q₀ Q A B K z) div width
  tol : width ≤ (K:ℝ)*c
  fine : dyadic bits ≤ 1/32

variable {H d w : ℕ}

/-- At F.9 the retained U and the old loading fields can still be
nonzero. The proposed fields need only be within one reference carrier
of their prescribed final values. H erases the remainder on this row. -/
theorem plateau_write {L : Layout p q s} {pc : Fin s} {q₀ : Fin q} {A : Finset (Fin q)}
    {B : AttentionBlock.Parameters p H d w} {K : ℚ}
    {Q : Matrix (Fin p) (Fin p) ℚ} {z : Phys p} {ref : Vec p} {c δ div width : ℝ} {bits : ℕ}
    (acc : TerminalAccuracy L pc q₀ Q A B K z ref c δ div width bits)
    {u : Fin q} {l r : ℝ} (car : qmul (install L pc q₀) (qmul Q ref) (L.slot .carrier) = c)
    (left : qmul (install L pc q₀) (qmul Q ref) (L.slot .left) = c*l)
    (right : qmul (install L pc q₀) (qmul Q ref) (L.slot .right) = c*r)
    (state : ∀ j, qmul (install L pc q₀) (qmul Q ref) (L.slot (.control j)) = control c u j)
    (work : ∀ j, |qmul (install L pc q₀) (qmul Q ref) (L.slot (.other j)) - (fixedBit L j:ℝ)*c| ≤ c)
    (hl : |l| ≤ 1) (hr : |r| ≤ 1) :
    Stored L A u (store bits div (mergedResidual L pc q₀ Q A B K z)) l r
      (12*dyadic bits + 4*(mergeGain L pc q₀ Q * δ)/c) (dyadic bits) := by
  let J := install L pc q₀ * Q
  let v := A7.proposed J z
  let e := mergeGain L pc q₀ Q * δ
  have he : 0 ≤ e := mul_nonneg (by
    unfold mergeGain
    exact_mod_cast GroupBudget.matrixBudget_nonneg J) acc.positive
  have small : e ≤ c/32 :=
    (le_mul_of_one_le_right he (by simp : (1:ℝ) ≤ (q:ℝ)+1)).trans acc.small
  have pert (j : Fin p) : |v j - qmul (install L pc q₀) (qmul Q ref) j| ≤ e := by
    have bound : ScaleBounds.Bounded δ (A7Half.half z - ref) := acc.close
    have lin : qmul J (A7Half.half z - ref) = qmul J (A7Half.half z) - qmul J ref := by
      funext k
      simp [qmul,mul_sub,Finset.sum_sub_distrib]
    have h := GroupBudget.matrix_bound J acc.positive (A7Half.half z - ref) bound j
    rw [lin,Pi.sub_apply] at h
    rw [← merge_eval]
    exact h
  have car' : |v (L.slot .carrier) - c| ≤ e := by rw [← car]; exact pert _
  have st' (j) : |v (L.slot (.control j)) - control c u j| ≤ e := by
    rw [← state]
    exact pert _
  obtain ⟨hh,hT,hcontrol⟩ := A7Platform.target_control_neighborhood u
    (fun j => v (L.slot (.control j))) acc.scale he acc.small car' st'
  have box (j) : |v (L.slot (.other j)) - (fixedBit L j:ℝ)*v (L.slot .carrier)| <
      2*v (L.slot .carrier) := by
    have h₁ := abs_le.mp (pert (L.slot (.other j)))
    have h₂ := abs_le.mp (work j)
    have h₃ := abs_le.mp car'
    by_cases hj : j = L.initFlag <;>
      simp only [fixedBit,hj,if_true,if_false,Rat.cast_zero,Rat.cast_one,zero_mul,one_mul] at h₁ h₂ ⊢ <;>
      apply abs_lt.mpr <;> constructor <;> linarith only [h₁,h₂,h₃,small,acc.scale]
  have clean := A7.cleanup_target_plateaus L A u v hh hT hcontrol box
  have eq : mergedResidual L pc q₀ Q A B K z = (K:ℝ) • pair (targetValues L A u
      (v (L.slot .carrier)) (v (L.slot .left)) (v (L.slot .right))) := by
    rw [mergedResidual,A7.terminal_residual,A7.withCommit_eval]
    exact congrArg (fun y => (K:ℝ) • pair y) clean
  have hn := acc.root
  rw [eq] at hn ⊢
  have hg : (0:ℝ) < K := by exact_mod_cast acc.gain
  refine paired_write L A u _ _ _ (K:ℝ) c l r e div width B.eps bits B.physical_pos acc.scale hg
    he small ?_ ?_ ?_ hl hr acc.large hn acc.tol acc.fine
  · exact car'
  · rw [← left]; exact pert _
  · rw [← right]; exact pert _

theorem writeback {L : Layout p q s} {pc : Fin s} {q₀ : Fin q} {A : Finset (Fin q)}
    {B : AttentionBlock.Parameters p H d w} {K : ℚ}
    {Q : Matrix (Fin p) (Fin p) ℚ} {z : Phys p} {ref : Vec p} {c δ div width : ℝ} {bits : ℕ}
    (acc : TerminalAccuracy L pc q₀ Q A B K z ref c δ div width bits)
    {u : Fin q} {l r : ℝ} (prop : Proposal L (qmul (install L pc q₀) (qmul Q ref)) c u l r)
    (hl : |l| ≤ 1) (hr : |r| ≤ 1) :
    Stored L A u (store bits div (mergedResidual L pc q₀ Q A B K z)) l r
      (12*dyadic bits + 4*(mergeGain L pc q₀ Q * δ)/c) (dyadic bits) := by
  refine plateau_write acc prop.carrier prop.left prop.right prop.state ?_ hl hr
  intro j
  rw [prop.work,sub_self,abs_zero]
  exact acc.scale.le

/-- Endpoint check for the rational comparisons of J.4, including the
case of an exact square. -/
theorem upper_of_bracket {eps : ℚ} (z : Phys p) (lo hi : ℚ) (width : ℝ)
    (hp : 0 < lo) (ord : lo ≤ hi)
    (lb : (lo:ℝ)^2 ≤ variance z + (eps:ℝ))
    (ub : variance z + (eps:ℝ) ≤ (hi:ℝ)^2)
    (stop : (hi:ℝ) - (lo:ℝ) ≤ width) :
    Upper eps z (hi:ℝ) width := by
  have hh : (0:ℝ) < hi := by exact_mod_cast hp.trans_le ord
  have L := Real.le_sqrt_of_sq_le lb
  exact ⟨hh, Real.sqrt_le_iff.mpr ⟨hh.le, ub⟩, by linarith only [L,stop]⟩

variable {m : ℕ}

/-- F.9 terminal slice, for both exits. r is the encoding of the recovered
word in top-first order. There is no assumption about a stored initial
machine configuration, a stored control bit, or a stored carrier. -/
theorem install_store {L : Layout p q s} {pc : Fin s} {q₀ : Fin q} {A : Finset (Fin q)}
    {B : AttentionBlock.Parameters p H d w} {K : ℚ}
    {Q : Matrix (Fin p) (Fin p) ℚ} {z : Phys p} {ref : Vec p} {c δ div width : ℝ} {bits : ℕ}
    (acc : TerminalAccuracy L pc q₀ Q A B K z ref c δ div width bits)
    (word : List (Fin m)) (distinct : pc ≠ L.initFlag)
    (car : qmul Q ref (L.slot .carrier) = c) (left : qmul Q ref (L.slot .left) = 0)
    (right : qmul Q ref (L.slot .right) = c * Stack.encode word)
    (inactive : ∀ j, qmul Q ref (L.slot (.control j)) = 0)
    (loading : ∀ j, qmul Q ref (L.slot (.other j)) = if j = pc then c else (fixedBit L j : ℝ)*c) :
    Stored L A q₀ (store bits div (mergedResidual L pc q₀ Q A B K z)) 0 (Stack.encode word)
      (12*dyadic bits + 4*(mergeGain L pc q₀ Q * δ)/c) (dyadic bits) := by
  apply writeback acc (handoff_commit L pc q₀ distinct (qmul Q ref) c (Stack.encode word)
    car left right inactive loading) (by norm_num)
  rw [abs_of_nonneg (Stack.encode_bounds word).1]
  linarith [(Stack.encode_bounds word).2, Stack.cap_lt_half m]

open CausalNetwork F4FixedFeedbackSchedule
open MachineCircuit (regIndex pack thresholdSlot cell)

/-- Only equalities and exclusions of fixed register indices. These are
checked once at layout time, independently of the run and its values. -/
def spare (L : Layout p q s) (i : Fin p) : Prop :=
  ∃ j, j ≠ L.initFlag ∧ i = L.slot (.other j)

structure Wiring (L : Layout p q s) (D : SampleSlots.Layout p)
    (P : NativeTarget.Layout q m p) : Prop where
  h : SampleSlots.reg D 0 = L.slot .carrier
  a : SampleSlots.reg D 6 = L.slot (.other L.initFlag)
  raw : ∀ i : Fin p, 1 ≤ i.val ∧ i.val ≤ 5 → spare L i
  quiet : spare L (SampleSlots.reg D 9)
  carrier : NativeTarget.carrier P = L.slot .carrier
  control : ∀ j, NativeTarget.controlSlot P j = L.slot (.control j)
  left : NativeTarget.stackSlot P 0 = L.slot .left
  right : NativeTarget.stackSlot P 1 = L.slot .right
  test : ∀ j, spare L (P (regIndex q m (thresholdSlot j)))
  flag : ∀ j, spare L (P (regIndex q m (cell j)))
  fresh : ∀ j, spare L (P (regIndex q m (MachineCircuit.next j)))

def clean (L : Layout p q s) (A : Finset (Fin q)) (u : Fin q) (l r : ℝ) :=
  targetValues L A u 1 l r

theorem clean_spare {L : Layout p q s} (A : Finset (Fin q)) (u : Fin q)
    (l r : ℝ) {i : Fin p} (hi : spare L i) : clean L A u l r i = 0 := by
  obtain ⟨j,hj,rfl⟩ := hi
  simp [clean, targetValues, fixedBit, hj]

variable {L : Layout p q s} {D : SampleSlots.Layout p} {P : NativeTarget.Layout q m p}

theorem Wiring.ready (W : Wiring L D P) (A : Finset (Fin q)) (u : Fin q) (l r : ℝ) :
    Initialization.Ready D.base.base (clean L A u l r) ∧
    clean L A u l r (SampleSlots.reg D 9) = 0 := by
  refine ⟨⟨fun i hi => clean_spare A u l r (W.raw i hi), ?_⟩, clean_spare A u l r W.quiet⟩
  change clean L A u l r (SampleSlots.reg D 6) = clean L A u l r (SampleSlots.reg D 0)
  rw [W.a, W.h]
  simp [clean, targetValues, fixedBit]

def decoded (u : Fin q) (l r : ℝ) : Machine.Encoded q :=
  ⟨Machine.oneHot u,l,r⟩

theorem Wiring.packed (W : Wiring L D P) (A : Finset (Fin q)) (u : Fin q) (l r : ℝ) :
    (fun j => clean L A u l r (P j)) = pack (m := m) (decoded u l r) := by
  funext j
  obtain ⟨a,rfl⟩ := (regIndex q m).surjective j
  have scratch := MachineCircuit.pack_scratch (m := m) (decoded u l r)
  rcases a with i | ((k | k) | (t | (f | n)))
  · fin_cases i
    change clean L A u l r (NativeTarget.carrier P) =
      pack (decoded u l r) (regIndex q m MachineCircuit.carrier)
    rw [W.carrier]
    exact (show clean L A u l r (L.slot .carrier) = 1 by simp [clean,targetValues]).trans
      (MachineCircuit.pack_carrier _).symm
  · change clean L A u l r (NativeTarget.controlSlot P k) =
      pack _ (regIndex q m (MachineCircuit.old (.inl k)))
    rw [W.control, MachineCircuit.pack_old]
    simp [clean, targetValues, A7Platform.control, MachineCircuit.data, decoded, Machine.oneHot]
  · change clean L A u l r (NativeTarget.stackSlot P k) =
      pack _ (regIndex q m (MachineCircuit.old (.inr k)))
    rw [MachineCircuit.pack_old]
    fin_cases k <;> simp [W.left, W.right, clean, targetValues, MachineCircuit.data, decoded]
  · exact (clean_spare A u l r (W.test t)).trans (scratch.1 t).symm
  · exact (clean_spare A u l r (W.flag f)).trans (scratch.2.1 f).symm
  · exact (clean_spare A u l r (W.fresh n)).trans (scratch.2.2 n).symm

/-- The selected candidate remains close to the *successor* stacks.
Bounding only the old absolute errors would lose a factor B on pops. -/
theorem legal_candidate (M : Machine.Program q m) (C : Machine.Config q m) (l r : ℝ)
    (hl : err C.left l ≤ TargetRow.margin m) (hr : err C.right r ≤ TargetRow.margin m) :
    let x := decoded C.state l r
    let y := TargetRow.selectedValue M x (Machine.active C)
    |y.left| ≤ 1 ∧ |y.right| ≤ 1 := by
  intro x y
  have h := TargetRow.selected_weighted M C x
  have aux (v : List (Fin m)) (z : ℝ) (hz : err v z ≤ TargetRow.margin m) : |z| ≤ 1 := by
    have hd := (absolute_le_weighted v z).trans hz
    have H := abs_add_le (z - Stack.encode v) (Stack.encode v)
    rw [sub_add_cancel, abs_of_nonneg (Stack.encode_bounds v).1] at H
    linarith [(Stack.encode_bounds v).2, Stack.cap_lt_half m, TargetRow.margin_le_quarter m]
  exact ⟨aux _ _ (h.1.trans hl), aux _ _ (h.2.trans hr)⟩

/-- Evaluate the embedded gates on the clean comparison input. The
work-slot case includes the erased scratch of the actual target circuit
and all indices outside the embedding. -/
theorem Wiring.selected (W : Wiring L D P) (M : Machine.Program q m)
    (A : Finset (Fin q)) (C : Machine.Config q m) (l r c : ℝ)
    (hl : err C.left l ≤ TargetRow.margin m) (hr : err C.right r ≤ TargetRow.margin m) :
    let v := clean L A C.state l r
    let y := TargetRow.selectedValue M (decoded C.state l r) (Machine.active C)
    Proposal L (c • Groups.run (NativeTarget.groups P M) v) c (Machine.step M C).state
      y.left y.right := by
  intro v y
  let out := Groups.run (NativeTarget.groups P M) v
  let u := (Machine.step M C).state
  have state : y.control = Machine.oneHot u := TargetRow.selected_control_step M C _
  have dec : y = decoded u y.left y.right := by
    change y = ⟨Machine.oneHot u,y.left,y.right⟩
    rw [← state]
  have lookup : (fun j => out (P j)) = pack (m := m) y := by
    unfold out NativeTarget.groups
    rw [extendGroups_reads, show (fun j => v (P j)) = pack (decoded C.state l r)
        from W.packed A C.state l r, Circuit.compile_eval]
    exact TargetRow.program_selected M C (decoded C.state l r) 0 0 0 rfl
      ((absolute_le_weighted _ _).trans hl) ((absolute_le_weighted _ _).trans hr)
  have ports (j) : out (P j) = clean L A u y.left y.right (P j) := by
    exact (congrFun lookup j).trans
      ((congrArg (fun x => pack (m := m) x j) dec).trans
        (congrFun (W.packed A u y.left y.right) j).symm)
  have hh := ports (regIndex q m MachineCircuit.carrier)
  have hx := ports (regIndex q m (MachineCircuit.old (.inr 0)))
  have hy := ports (regIndex q m (MachineCircuit.old (.inr 1)))
  change out (NativeTarget.carrier P) = clean L A u y.left y.right (NativeTarget.carrier P) at hh
  rw [W.carrier] at hh
  change out (NativeTarget.stackSlot P 0) = clean L A u y.left y.right (NativeTarget.stackSlot P 0) at hx
  rw [W.left] at hx
  change out (NativeTarget.stackSlot P 1) = clean L A u y.left y.right (NativeTarget.stackSlot P 1) at hy
  rw [W.right] at hy
  change Proposal L (c • out) c u y.left y.right
  constructor
  · simp [hh,clean,targetValues]
  · simp [hx,clean,targetValues]
  · simp [hy,clean,targetValues]
  · intro j
    have hj := ports (regIndex q m (MachineCircuit.old (.inl j)))
    change out (NativeTarget.controlSlot P j) = clean L A u y.left y.right (NativeTarget.controlSlot P j) at hj
    rw [W.control] at hj
    simp only [Pi.smul_apply, smul_eq_mul, hj]
    by_cases he : j = u <;> simp [clean, targetValues, A7Platform.control, he]
  · intro j
    by_cases hit : ∃ k, P k = L.slot (.other j)
    · obtain ⟨k,hk⟩ := hit
      have h := ports k
      rw [hk] at h
      simp [h,clean,targetValues,mul_comm]
    · push Not at hit
      have h : out (L.slot (.other j)) = v (L.slot (.other j)) :=
        extendGroups_keeps P _ _ v _ hit
      simp [h,v,clean,targetValues,mul_comm]

/-- Ordinary groups after the two readers and two clock blocks.
The equation is a circuit identity on normalized target inputs only.
It is independent of all physical histories and of the raw word. -/
structure Body (L : Layout p q s) (P : NativeTarget.Layout q m p)
    (M : Machine.Program q m) where
  width : ℕ
  rows : List (Groups.Group p width)
  commit : Matrix (Fin p) (Fin p) ℚ
  onTarget : ∀ A u l r, |l| ≤ (1:ℝ) → |r| ≤ (1:ℝ) →
    qmul commit (Groups.run rows (clean L A u l r)) = Groups.run (NativeTarget.groups P M) (clean L A u l r)

def targetBody (L : Layout p q s) (P : NativeTarget.Layout q m p) (M : Machine.Program q m) :
    Body L P M := ⟨_,NativeTarget.groups P M,1,by
      intro A u l r _ _
      funext i
      simp [qmul,Matrix.one_apply,apply_ite (fun z : ℚ => (z : ℝ)),ite_mul]⟩

/-- In target mode I, the rotating clock coordinate and the three
intermediate clock values are all unused. -/
def ClockPorts (L : Layout p q s) (D : SampleSlots.Layout p) : Prop :=
  ∀ j : Fin 17, 10 ≤ j.val → j.val ≤ 14 → spare L (BootTransition.reg D.base j)

def clockPad (w : ℕ) (g : Groups.Group p 2) : Groups.Group p (2+w) where
  A := g.A
  C := Fin.append g.C 0
  D i := Fin.append (g.D i) 0

def bodyPad (g : Groups.Group p w) : Groups.Group p (2+w) where
  A := g.A
  C := Fin.append 0 g.C
  D i := Fin.append 0 (g.D i)

open FiniteCircuit (dot)

theorem clockPad_eval (w : ℕ) (g : Groups.Group p 2) (v : Vec p) :
    Groups.eval (clockPad w g) v = Groups.eval g v := by
  funext i
  change dot (g.A i) v + dot (Fin.append (g.D i) (0 : Fin w → ℚ))
    (fun j => relu (dot ((clockPad w g).C j) v)) = dot (g.A i) v + dot (g.D i) _
  simp only [clockPad,dot,Fin.sum_univ_add,Fin.append_left,Fin.append_right,Pi.zero_apply,
    Rat.cast_zero,zero_mul,Finset.sum_const_zero,add_zero]
  rfl

theorem bodyPad_eval (g : Groups.Group p w) (v : Vec p) :
    Groups.eval (bodyPad g) v = Groups.eval g v := by
  funext i
  change dot (g.A i) v + dot (Fin.append (0 : Fin 2 → ℚ) (g.D i))
    (fun j => relu (dot ((bodyPad g).C j) v)) = dot (g.A i) v + dot (g.D i) _
  have atRight (j : Fin w) : (bodyPad g).C (Fin.natAdd 2 j) = g.C j :=
    Fin.append_right (0 : Fin 2 → Fin p → ℚ) g.C j
  simp only [dot,Fin.sum_univ_add,Fin.append_left,Fin.append_right,atRight,Pi.zero_apply,
    Rat.cast_zero,zero_mul,Finset.sum_const_zero,zero_add]
  rfl

theorem bodyPad_run (gs : List (Groups.Group p w)) (v : Vec p) :
    Groups.run (gs.map bodyPad) v = Groups.run gs v := by
  induction gs generalizing v with
  | nil => rfl
  | cons g gs ih => simp only [List.map_cons,Groups.run,bodyPad_eval,ih]

def timedGroups {M : Machine.Program q m} (D : SampleSlots.Layout p) (body : Body L P M) :=
  clockPad body.width (BootTransition.clock12Group D.base) ::
  clockPad body.width (BootTransition.clockVGroup D.base) :: body.rows.map bodyPad

def timedNetwork {M : Machine.Program q m} (D : SampleSlots.Layout p) (body : Body L P M)
    (hp : 0 < p) (eps K scalar : ℚ) (heps : 0 < eps) :=
  NativeReaders.calculation D hp eps K scalar heps (fun _ => BootNetwork.zeroHead D.base)
    (timedGroups D body)

/-- Count both clock blocks even on passes in which their logical
values do not change. The final block still has to be appended. -/
theorem timed_depth {M : Machine.Program q m} (D : SampleSlots.Layout p) (body : Body L P M)
    (hp : 0 < p) (eps K scalar : ℚ) (heps : 0 < eps) :
    (timedNetwork D body hp eps K scalar heps).length + 1 = body.rows.length + 5 := by
  simp [timedNetwork,NativeReaders.calculation,NativeReaders.withTail,
    MultiHeadPhysical.network,timedGroups]

/-- Never transport a gain across different networks. This expression
uses the whole clocked list, including the two nextScale operations. -/
def timedGain {M : Machine.Program q m} (D : SampleSlots.Layout p) (body : Body L P M)
    (eps K : ℚ) (a : ℝ) (v : Vec p) :=
  Groups.runScale eps K (timedGroups D body)
    (BosProtocol.gainScale eps K (BosProtocol.gainScale eps K a v) v) v

theorem clock_idle {M : Machine.Program q m} (body : Body L P M) (ports : ClockPorts L D)
    (A : Finset (Fin q)) (u : Fin q) (l r : ℝ) (hl : |l| ≤ 1) (hr : |r| ≤ 1) :
    let v := clean L A u l r
    qmul body.commit (Groups.run (timedGroups D body) v) = Groups.run (NativeTarget.groups P M) v := by
  intro v
  have null (j : Fin 17) (lo : 10 ≤ j.val) (hi : j.val ≤ 14) :
      v (BootTransition.reg D.base j) = 0 := clean_spare A u l r (ports j lo hi)
  have h₀ := null 10 (by decide) (by decide)
  have h₁ := null 11 (by decide) (by decide)
  have h₂ := null 12 (by decide) (by decide)
  have h₃ := null 13 (by decide) (by decide)
  have h₄ := null 14 (by decide) (by decide)
  have first : BootTransition.clock12 D.base v = v := by
    funext i
    by_cases e : i = BootTransition.reg D.base 12 <;>
      by_cases f : i = BootTransition.reg D.base 13 <;>
      simp [BootTransition.clock12,e,f,h₀,h₁,h₂,h₃,relu]
  have second : BootTransition.clockV D.base v = v := by
    funext i
    by_cases e : i = BootTransition.reg D.base 14 <;>
      simp [BootTransition.clockV,e,h₁,h₂,h₃,h₄,relu]
  simp only [timedGroups,Groups.run,clockPad_eval,BootTransition.clock12_eval,first,
    BootTransition.clockV_eval,second,bodyPad_run]
  exact body.onTarget A u l r hl hr

/-- The exact comparison uses the actual histories and the stored
carrier and ratios. No Ready condition, branch label or pack equality is
supplied by the caller. The next normalization is the first LN of a
zero-output writeback block. -/
theorem native_comparison {i : ℕ} (W : Wiring L D P)
    (pc : Fin s) (q₀ : Fin q) (distinct : pc ≠ L.initFlag)
    (M : Machine.Program q m) (body : Body L P M) (ports : ClockPorts L D)
    (A : Finset (Fin q)) (C : Machine.Config q m)
    (hp : 0 < p) (eps K scalar : ℚ) (heps : 0 < eps) (hk : 0 < K)
    (past : Caches (timedNetwork D body hp eps K scalar heps) i)
    (hist : past.1 1 = past.1 0 ∧ past.2.1 1 = past.2.1 0)
    (a l r : ℝ) (ha : 0 < a)
    (hl : err C.left l ≤ TargetRow.margin m) (hr : err C.right r ≤ TargetRow.margin m) :
    let v := clean L A C.state l r
    let input := a • pair v
    let out := (pass (timedNetwork D body hp eps K scalar heps) past input).1
    let g := timedGain D body eps K a v
    let w := Groups.run (timedGroups D body) v
    let c := scale eps g w
    let y := TargetRow.selectedValue M (decoded C.state l r) (Machine.active C)
    0 < c ∧ layerNorm eps out = pair (c • w) ∧
    Proposal L (qmul (install L pc q₀) (qmul body.commit (c • w))) c (Machine.step M C).state y.left y.right := by
  intro v input out g w c y
  have ready := W.ready A C.state l r
  have h : out = g • pair w := NativeReaders.calculation_pass D hp eps K scalar heps hk
    (fun _ => BootNetwork.zeroHead D.base) (timedGroups D body) past hist v ready.1 ready.2 ha
  have hg : 0 < g := Groups.runScale_pos eps K heps hk _
    (BosProtocol.gainScale_pos heps hk (BosProtocol.gainScale_pos heps hk ha v) v) v
  refine ⟨scale_pos heps hg w, ?_, running_commit L pc q₀ distinct ?_⟩
  · rw [h, layerNorm_pair hp, pair_smul]
  · have box (xs : List (Fin m)) (a : ℝ) (h : err xs a ≤ TargetRow.margin m) : |a| ≤ 1 := by
      have close := (absolute_le_weighted xs a).trans h
      have bound := abs_add_le (a - Stack.encode xs) (Stack.encode xs)
      rw [sub_add_cancel,abs_of_nonneg (Stack.encode_bounds xs).1] at bound
      linarith only [bound,close,(Stack.encode_bounds xs).2,Stack.cap_lt_half m,
        TargetRow.margin_le_quarter m]
    have eq : qmul body.commit w = Groups.run (NativeTarget.groups P M) v :=
      clock_idle body ports A C.state l r (box _ _ hl) (box _ _ hr)
    have scale_eq : qmul body.commit (c • w) = c • qmul body.commit w := by
      funext i
      simp only [qmul,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [scale_eq,eq]
    exact W.selected M A C l r c hl hr

/-- Persistent write on every layer, with the row's common grid. The
layer inputs are the numerical ones, including during waiting and loading.
This construction records the write part of J.5 only. -/
def grid (b : ℕ) : Fin p → ℝ → ℝ := fun _ => floorGrid b

def appendRow {i r : ℕ} (b : ℕ) :
    (bs : Network p 2 p r) → Caches bs i → (Fin bs.length → Phys p) → Caches bs (i+1)
  | [], _, _ => PUnit.unit
  | B :: bs, past, x =>
    (roundedWrite B (grid b) (grid b) past.1 (x ⟨0, Nat.zero_lt_succ _⟩),
      appendRow b bs past.2 (fun j => x j.succ))

def history {r : ℕ} (bs : Network p 2 p r) (a n guard : ℕ)
    (x : ℕ → Fin bs.length → Phys p) : (i : ℕ) → Caches bs i
  | 0 => empty bs
  | i+1 => appendRow (rowBits a n (i+1)+guard) bs (history bs a n guard x i) (x (i+1))

theorem append_slots {i r : ℕ} (b : ℕ) (bs : Network p 2 p r) (past : Caches bs i)
    (x : Fin bs.length → Phys p) (k : Fin bs.length) (j : Fin 2) :
    let now := cacheAt bs (appendRow b bs past x) k j
    (∀ t : Fin i, now t.castSucc = cacheAt bs past k j t) ∧
      now (Fin.last i) = roundKV (grid b) (grid b) (bornKV (layerHead bs k j) (x k)) := by
  induction bs with
  | nil => exact Fin.elim0 k
  | cons B bs ih =>
    cases k using Fin.cases with
    | zero =>
      exact ⟨roundedWrite_old B _ _ past.1 (x ⟨0, Nat.zero_lt_succ _⟩) j,
        roundedWrite_current B _ _ past.1 (x ⟨0, Nat.zero_lt_succ _⟩) j⟩
    | succ k => exact ih past.2 (fun l => x l.succ) k

theorem birth_grid {i r : ℕ} (bs : Network p 2 p r) (a n guard : ℕ)
    (x : ℕ → Fin bs.length → Phys p) (k : Fin bs.length) (j : Fin 2) (t : Fin i) :
    let b := rowBits a n (t.val+1)+guard
    cacheAt bs (history bs a n guard x i) k j t =
      roundKV (grid b) (grid b) (bornKV (layerHead bs k j) (x (t.val+1) k)) := by
  induction i with
  | zero => exact Fin.elim0 t
  | succ i ih =>
    have h := append_slots (rowBits a n (i+1)+guard) bs (history bs a n guard x i)
      (x (i+1)) k j
    cases t using Fin.lastCases with
    | last => exact h.2
    | cast t => exact (h.1 t).trans (ih t)

/-- Begin at an empty record. There is no handoff cache hypothesis. -/
theorem paired_history {r : ℕ} (D : SampleSlots.Layout p) (eps K scalar : ℚ)
    (heps : 0 < eps) (tail : Network p 2 p r) (a n guard : ℕ)
    (x : ℕ → Fin (NativeReaders.withTail D eps K scalar heps tail).length → Phys p)
    (i : ℕ) :
    let past := history (NativeReaders.withTail D eps K scalar heps tail) a n guard x i
    past.1 1 = past.1 0 ∧ past.2.1 1 = past.2.1 0 := by
  induction i with
  | zero =>
    constructor <;> funext j <;> exact Fin.elim0 j
  | succ i ih =>
    let bs := NativeReaders.withTail D eps K scalar heps tail
    let old := history bs a n guard x i
    let b := rowBits a n (i+1)+guard
    exact native_rounded_writes (r := r) D eps K scalar heps old.1 old.2.1
      (grid b) (grid b) (grid b) (grid b) (x (i+1) ⟨0, Nat.zero_lt_succ _⟩)
      (x (i+1) ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩) ih.1 ih.2

/-- Normalize the same stored carrier and stack coordinates into
the clean comparison input. Only this comparison uses decoded data. -/
def comparison (L : Layout p q s) (A : Finset (Fin q)) (u : Fin q) (y : Phys p) :=
  read y (L.slot .carrier) • pair
    (clean L A u (ratio L y (L.slot .left)) (ratio L y (L.slot .right)))

theorem Stored.compare {A : Finset (Fin q)} {u : Fin q} {y : Phys p}
    {l r noise unit : ℝ} (h : Stored L A u y l r noise unit) :
    ∀ j, |y j - comparison L A u y j| ≤ unit := by
  have hn : read y (L.slot .carrier) ≠ 0 := by linarith [h.base]
  have eq : comparison L A u y = pair (targetValues L A u
      (read y (L.slot .carrier)) (read y (L.slot .left)) (read y (L.slot .right))) := by
    rw [comparison, ← pair_smul]
    apply congrArg (fun t : Vec p => pair t)
    funext i
    obtain ⟨k,rfl⟩ := L.slot.surjective i
    cases k with
    | control j => by_cases hj : j = u <;>
        simp [clean, targetValues, A7Platform.control, hj]
    | accept => by_cases hj : u ∈ A <;> simp [clean, targetValues, hj]
    | left | right => simp only [clean, targetValues, Equiv.symm_apply_apply, Pi.smul_apply,
        smul_eq_mul, ratio]; field_simp
    | _ => simp [clean, targetValues, mul_comm]
  rw [eq]
  exact h.paired

/-- J.5 and I.2 obligations only up to the input to the terminal FFN.
Both comparisons use the same cache. The exact map is evaluated on the
stored feedback, with no control or branch supplied to it. -/
structure Before (f : Phys p → Phys p) (old z : Phys p) (unit localError gain : ℝ) : Prop where
  eval : ∀ j, |z j - f old j| ≤ localError
  stable : ∀ y : Phys p, (∀ j, |old j - y j| ≤ unit) →
    ∀ j, |f old j - f y j| ≤ gain * unit

theorem Before.compare {f : Phys p → Phys p} {old z : Phys p} {unit η gain : ℝ}
    (h : Before f old z unit η gain) {A : Finset (Fin q)} {u : Fin q} {l r e : ℝ}
    (current : Stored L A u old l r e unit) :
    ∀ j, |z j - f (comparison L A u old) j| ≤ η + gain * unit := by
  intro j
  exact (abs_sub_le _ (f old j) _).trans (add_le_add (h.eval j) (h.stable _ current.compare j))

/-- Two native readers, two clock stages and the ordinary group
list feed a zero-mix writeback block. The comparison ends at its first LN. -/
def beforeFFN {M : Machine.Program q m} (D : SampleSlots.Layout p) (body : Body L P M)
     (hp : 0 < p) (eps K scalar : ℚ) (heps : 0 < eps)
    (a n guard i : ℕ)
    (x : ℕ → Fin (timedNetwork D body hp eps K scalar heps).length → Phys p)
    (v : Phys p) : Phys p :=
  let bs := timedNetwork D body hp eps K scalar heps
  layerNorm eps (pass bs (history bs a n guard x i) v).1

def referenceScale {M : Machine.Program q m} (D : SampleSlots.Layout p) (body : Body L P M)
    (A : Finset (Fin q)) (u : Fin q) (eps K : ℚ)
    (old : Phys p) :=
  let v := clean L A u (ratio L old (L.slot .left)) (ratio L old (L.slot .right))
  let g := timedGain D body eps K (read old (L.slot .carrier)) v
  scale eps g (Groups.run (timedGroups D body) v)

/-- One numerical target writeback, valid also for the first transition.
Its hypotheses stop before the FFN except for the root interval and fixed
range/precision conditions. In particular no outputs, selected gates,
stack noise or acceptance gap are postulated. The prefix error estimates
and the origin of the inputs are discharged in native_suffix. -/
theorem rounded_target_row (W : Wiring L D P)
    (pc : Fin s) (q₀ : Fin q) (distinct : pc ≠ L.initFlag)
    (M : Machine.Program q m) (body : Body L P M) (ports : ClockPorts L D)
    (A : Finset (Fin q)) (C : Machine.Config q m)
    (hp : 0 < p) (eps K scalar : ℚ) (heps : 0 < eps) (hk : 0 < K)
    (B : AttentionBlock.Parameters p 2 p w) (same : B.eps = eps)
    (a n guard i : ℕ)
    (x : ℕ → Fin (timedNetwork D body hp eps K scalar heps).length → Phys p)
    (old z : Phys p) (l r e unit C₂ gain div width : ℝ)
    (current : Stored L A C.state old l r e unit)
    (hl : err C.left (ratio L old (L.slot .left)) ≤ TargetRow.margin m)
    (hr : err C.right (ratio L old (L.slot .right)) ≤ TargetRow.margin m)
    (pre : Before (beforeFFN D body hp eps K scalar heps a n guard i x)
      old z unit (C₂ * rowNoise a n (i+1)) gain)
    (hC₂ : 0 ≤ C₂) (hg : 0 ≤ gain) (hu : 0 ≤ unit) :
    let c := referenceScale D body A C.state eps K old
    let b := rowBits a n (i+1)+guard
    let δ := C₂ * rowNoise a n (i+1) + gain * unit
    let data := mergedResidual L pc q₀ body.commit A B K z
    let y := TargetRow.selectedValue M
      (decoded C.state (ratio L old (L.slot .left)) (ratio L old (L.slot .right))) (Machine.active C)
    mergeGain L pc q₀ body.commit * δ * ((q:ℝ)+1) ≤ c/32 →
    (eps:ℝ) ≤ ((K:ℝ)*c)^2 →
    Upper eps data div width → width ≤ (K:ℝ)*c → dyadic b ≤ 1/32 →
    Stored L A (Machine.step M C).state (store b div data) y.left y.right
      (12*dyadic b + 4*(mergeGain L pc q₀ body.commit * δ)/c) (dyadic b) := by
  intro c b δ data y small large root tol fine
  let past := history (timedNetwork D body hp eps K scalar heps) a n guard x i
  let tail := MultiHeadPhysical.network hp (by decide : 0 < 2) eps K heps
    (fun _ => BootNetwork.zeroHead D.base) (timedGroups D body)
  have hist := paired_history D eps K scalar heps tail a n guard x i
  have ha : 0 < read old (L.slot .carrier) := by linarith [current.base]
  obtain ⟨hc,eq,prop⟩ := native_comparison W pc q₀ distinct M body ports A C hp eps K scalar heps hk
    past hist _ _ _ ha hl hr
  let v := clean L A C.state (ratio L old (L.slot .left)) (ratio L old (L.slot .right))
  let ref := c • Groups.run (timedGroups D body) v
  have hcmp : beforeFFN D body hp eps K scalar heps a n guard i x
      (comparison L A C.state old) = pair ref := eq
  have hclose := pre.compare current
  rw [hcmp] at hclose
  have hδ : 0 ≤ δ := add_nonneg (mul_nonneg hC₂ (dyadic_nonneg _)) (mul_nonneg hg hu)
  have hacc : TerminalAccuracy L pc q₀ body.commit A B K z ref c δ div width b :=
    ⟨hc,hk,hδ,A7Half.half_of_coordinate_error z ref δ hclose,small,by rw [same]; exact large,by rw [same]; exact root,tol,fine⟩
  have box := legal_candidate M C _ _ hl hr
  exact writeback hacc prop box.1 box.2

/-- Weighted error and physical observations at a stored target row.
The two ratios are always read from the very same vector as ACCEPT. -/
structure Frame (L : Layout p q s) (A : Finset (Fin q)) (C : Machine.Config q m)
    (old : Phys p) (u unit : ℝ) : Prop where
  stored : ∃ l r e, Stored L A C.state old l r e unit
  left : err C.left (ratio L old (L.slot .left)) ≤ u
  right : err C.right (ratio L old (L.slot .right)) ≤ u

theorem Frame.readout {A : Finset (Fin q)} {C : Machine.Config q m} {old : Phys p}
    {u unit : ℝ} (f : Frame L A C old u unit) :
    (C.state ∉ A → read old (L.slot .accept) = 0) ∧
    (C.state ∈ A → 1/4 ≤ read old (L.slot .accept)) ∧
    (1/8 ≤ read old (L.slot .accept) ↔ C.state ∈ A) := by
  obtain ⟨_,_,_,h⟩ := f.stored
  obtain ⟨yes,no,_⟩ := h.observation
  exact ⟨no, yes, threshold_iff (by norm_num : (0:ℝ) < 1/8) (by norm_num : (1:ℝ)/8 ≤ 1/4)
    yes (fun n => (no n).le)⟩

def initial (q₀ : Fin q) (word : List (Fin m)) : Machine.Config q m :=
  ⟨q₀, [], word⟩

/-- The frame follows from the still active handoff PC. The caller has
to reach the *input* of the installed FFN, not its desired output. -/
theorem loader_handoff_initial {pc : Fin s} {q₀ : Fin q} {A : Finset (Fin q)}
    {B : AttentionBlock.Parameters p H d w} {K : ℚ}
    {Q : Matrix (Fin p) (Fin p) ℚ} {z : Phys p} {ref : Vec p} {c δ div width : ℝ} {bits : ℕ}
    (acc : TerminalAccuracy L pc q₀ Q A B K z ref c δ div width bits)
    (word : List (Fin m)) (distinct : pc ≠ L.initFlag)
    (car : qmul Q ref (L.slot .carrier) = c) (left : qmul Q ref (L.slot .left) = 0)
    (right : qmul Q ref (L.slot .right) = c * Stack.encode word)
    (inactive : ∀ j, qmul Q ref (L.slot (.control j)) = 0)
    (loading : ∀ j, qmul Q ref (L.slot (.other j)) = if j = pc then c else (fixedBit L j : ℝ)*c) :
    Frame L A (initial q₀ word) (store bits div (mergedResidual L pc q₀ Q A B K z))
      (Stack.base m ^ word.length * (12*dyadic bits + 4*(mergeGain L pc q₀ Q * δ)/c))
      (dyadic bits) := by
  have h := install_store acc word distinct car left right inactive loading
  refine ⟨⟨_,_,_,h⟩, ?_, ?_⟩
  · simp only [err, initial, List.length_nil, pow_zero, one_mul, Stack.encode, sub_zero]
    have hl := h.left
    rw [sub_zero] at hl
    exact hl.trans (le_mul_of_one_le_left ((abs_nonneg _).trans hl)
      (one_le_pow₀ (Stack.base_gt_one m).le))
  · exact mul_le_mul_of_nonneg_left h.right (pow_nonneg (Stack.base_pos m).le _)

/-- The active loader PC is still high. Other coordinates may carry
the residual packet, including U, until the very same F.9 commit. -/
structure ExitFields (L : Layout p q s) (pc : Fin s) (v : Vec p) (c r : ℝ) : Prop where
  carrier : v (L.slot .carrier) = c
  left : v (L.slot .left) = 0
  right : v (L.slot .right) = c*r
  dormant : ∀ j, v (L.slot (.control j)) = 0
  pulse : v (L.slot (.other pc)) = c
  flag : v (L.slot (.other L.initFlag)) = c
  box : ∀ j, |v (L.slot (.other j))| ≤ c

theorem exit_install {pc : Fin s} {q₀ : Fin q} {A : Finset (Fin q)}
    {B : AttentionBlock.Parameters p H d w} {K : ℚ}
    {Q : Matrix (Fin p) (Fin p) ℚ} {z : Phys p} {ref : Vec p} {c δ div width : ℝ} {bits : ℕ}
    (acc : TerminalAccuracy L pc q₀ Q A B K z ref c δ div width bits)
    (word : List (Fin m)) (distinct : pc ≠ L.initFlag)
    (exit : ExitFields L pc (qmul Q ref) c (Stack.encode word)) :
    Frame L A (initial q₀ word) (store bits div (mergedResidual L pc q₀ Q A B K z))
      (Stack.base m ^ word.length * (12*dyadic bits + 4*(mergeGain L pc q₀ Q * δ)/c))
      (dyadic bits) := by
  have h : Stored L A q₀ (store bits div (mergedResidual L pc q₀ Q A B K z)) 0 (Stack.encode word)
      (12*dyadic bits + 4*(mergeGain L pc q₀ Q * δ)/c) (dyadic bits) := by
    refine plateau_write acc ?_ ?_ ?_ ?_ ?_ (by norm_num) ?_
    · simp [install_eval,exit.carrier]
    · simp [install_eval,exit.left]
    · simp [install_eval,exit.right]
    · intro j
      simp [install_eval,exit.dormant,exit.pulse,A7Platform.control]
    · intro j
      by_cases hj : j = pc
      · subst j
        simpa [install_eval,fixedBit,distinct] using acc.scale.le
      by_cases hf : j = L.initFlag
      · subst j
        simpa [install_eval,fixedBit,hj,exit.flag] using acc.scale.le
      · simpa [install_eval,fixedBit,hj,hf] using exit.box j
    · rw [abs_of_nonneg (Stack.encode_bounds word).1]
      linarith [(Stack.encode_bounds word).2,Stack.cap_lt_half m]
  refine ⟨⟨_,_,_,h⟩, ?_, ?_⟩
  · simp only [err, initial, List.length_nil, pow_zero, one_mul, Stack.encode, sub_zero]
    have hl := h.left
    rw [sub_zero] at hl
    exact hl.trans (le_mul_of_one_le_left ((abs_nonneg _).trans hl)
      (one_le_pow₀ (Stack.base_gt_one m).le))
  · exact mul_le_mul_of_nonneg_left h.right (pow_nonneg (Stack.base_pos m).le _)

theorem charge {v : List (Fin m)} {x y e u : ℝ} {length : ℕ}
    (limit : v.length ≤ length) (tracked : err v x ≤ u) (near : |y-x| ≤ e) :
    err v y ≤ u + Stack.base m^length*e := by
  unfold err at tracked ⊢
  calc
    _ ≤ Stack.base m^v.length * (|y-x| + |x-Stack.encode v|) :=
      mul_le_mul_of_nonneg_left (abs_sub_le y x _) (pow_nonneg (Stack.base_pos m).le _)
    _ = Stack.base m^v.length * |x-Stack.encode v| + Stack.base m^v.length*|y-x| := by ring
    _ ≤ _ := add_le_add tracked (mul_le_mul (pow_le_pow_right₀ (Stack.base_gt_one m).le limit)
      near (abs_nonneg _) (pow_nonneg (Stack.base_pos m).le _))

/-- Equation (K.1) with new noise from the physical write. -/
theorem Frame.advance {A : Finset (Fin q)} {C : Machine.Config q m} {old : Phys p}
    {u unit : ℝ} (f : Frame L A C old u unit) (M : Machine.Program q m)
    (out : Phys p) (e grid' : ℝ) (length : ℕ)
    (len : ∀ k, (stackWord (Machine.step M C) k).length ≤ length)
    (h : let x := decoded C.state (ratio L old (L.slot .left)) (ratio L old (L.slot .right))
         let y := TargetRow.selectedValue M x (Machine.active C)
         Stored L A (Machine.step M C).state out y.left y.right e grid') :
    Frame L A (Machine.step M C) out (u + Stack.base m^length * e) grid' := by
  have hw := TargetRow.selected_weighted M C
    (decoded C.state (ratio L old (L.slot .left)) (ratio L old (L.slot .right)))
  exact ⟨⟨_,_,_,h⟩, charge (v := (Machine.step M C).left) (by simpa [stackWord] using len 0)
    (hw.1.trans f.left) h.left,
    charge (v := (Machine.step M C).right) (by simpa [stackWord] using len 1)
      (hw.2.trans f.right) h.right⟩

/-- A zero-attention-output base block. The actual FFN parameters are
installed by A7.terminal and do not depend on the placeholder group. -/
def baseBlock (D : SampleSlots.Layout p) (eps K : ℚ) (heps : 0 < eps) :=
  BootNetwork.computation D.base eps K heps ⟨0,0,0⟩

/-- Join the two consecutive writebacks. I is the absolute handoff
position, including the handoff pass. This is a conditional *slice*:
the common loader must produce ref,z₀,x and the numerical prefix bound
Before. In particular the history is formed from x at birth precision,
not obtained by rerunning an exact loader on decoded data. -/
theorem first_target (W : Wiring L D P) (pc : Fin s) (q₀ : Fin q) (distinct : pc ≠ L.initFlag)
    (M : Machine.Program q m) (body : Body L P M) (ports : ClockPorts L D)
    (A : Finset (Fin q)) (word : List (Fin m))
    (hp : 0 < p) (eps K scalar : ℚ) (heps : 0 < eps)
    (a guard I : ℕ)
    (x : ℕ → Fin (timedNetwork D body hp eps K scalar heps).length → Phys p)
    (ref : Vec p) (z₀ z₁ : Phys p) (c₀ δ₀ div₀ width₀ div₁ width₁ C₂ gain : ℝ)
    (car : qmul body.commit ref (L.slot .carrier) = c₀) (left : qmul body.commit ref (L.slot .left) = 0)
    (right : qmul body.commit ref (L.slot .right) = c₀ * Stack.encode word)
    (inactive : ∀ j, qmul body.commit ref (L.slot (.control j)) = 0)
    (loading : ∀ j, qmul body.commit ref (L.slot (.other j)) = if j = pc then c₀ else (fixedBit L j : ℝ)*c₀)
    (hC₂ : 0 ≤ C₂) (hg : 0 ≤ gain) :
    let n := word.length
    let b₀ := rowBits a n I + guard
    let b₁ := rowBits a n (I+1) + guard
    let B := baseBlock D eps K heps
    let y₀ := store b₀ div₀ (mergedResidual L pc q₀ body.commit A B K z₀)
    let c₁ := referenceScale D body A q₀ eps K y₀
    let δ₁ := C₂ * rowNoise a n (I+1) + gain * dyadic b₀
    let R₁ := mergedResidual L pc q₀ body.commit A B K z₁
    let y₁ := store b₁ div₁ R₁
    let u := Stack.base m^n * (12*dyadic b₀ + 4*(mergeGain L pc q₀ body.commit * δ₀)/c₀)
    let e := 12*dyadic b₁ + 4*(mergeGain L pc q₀ body.commit * δ₁)/c₁
    let C := initial q₀ word
    TerminalAccuracy L pc q₀ body.commit A B K z₀ ref c₀ δ₀ div₀ width₀ b₀ →
    u ≤ TargetRow.margin m →
    Before (beforeFFN D body hp eps K scalar heps a n guard I x) y₀ z₁ (dyadic b₀)
      (C₂ * rowNoise a n (I+1)) gain →
    mergeGain L pc q₀ body.commit * δ₁ * ((q:ℝ)+1) ≤ c₁/32 →
    (eps:ℝ) ≤ ((K:ℝ)*c₁)^2 →
    Upper eps R₁ div₁ width₁ → width₁ ≤ (K:ℝ)*c₁ → dyadic b₁ ≤ 1/32 →
    Frame L A C y₀ u (dyadic b₀) ∧
    Frame L A (Machine.step M C) y₁ (u + Stack.base m^(n+2) * e) (dyadic b₁) ∧
    (1/8 ≤ read y₀ (L.slot .accept) ↔ q₀ ∈ A) ∧
    (1/8 ≤ read y₁ (L.slot .accept) ↔ (Machine.step M C).state ∈ A) := by
  intro n b₀ b₁ B y₀ c₁ δ₁ R₁ y₁ u e C acc margin pre small large root tol fine
  have h₀ : Frame L A C y₀ u (dyadic b₀) :=
    loader_handoff_initial acc word distinct car left right inactive loading
  obtain ⟨l,r,noise,old⟩ := h₀.stored
  have h := rounded_target_row W pc q₀ distinct M body ports A C hp eps K scalar heps acc.gain B rfl
    a n guard I x y₀ z₁ l r noise (dyadic b₀) C₂ gain div₁ width₁ old
    (h₀.left.trans margin) (h₀.right.trans margin) pre hC₂ hg (dyadic_nonneg _)
    small large root tol fine
  have len (k) : (stackWord (Machine.step M C) k).length ≤ n+2 := by
    refine (step_stack_length M C k).trans (Nat.add_le_add_right ?_ _)
    simp [stackWord, C, initial, n]
    split <;> simp
  have h₁ := h₀.advance M y₁ e (dyadic b₁) (n+2) len h
  exact ⟨h₀,h₁,h₀.readout.2.2,h₁.readout.2.2⟩

/-- Coefficient for the two sources of error, the persistent grid
and the pre-FFN perturbation. M bounds the commit matrix, μ is a lower
bound at the terminal FFN, C₂ covers local error at that FFN and G covers the change of feedback. -/
def coeff (M μ C₂ G : ℝ) := 12 + 4*M*(C₂+G)/μ

private theorem write_charge {M μ C₂ G c η δ ξ : ℝ}
    (hm : 0 ≤ M) (hμ : 0 < μ) (hc : μ ≤ c) (hd : 0 ≤ δ)
    (gridBound : η ≤ ξ) (inputBound : δ ≤ (C₂+G)*ξ) :
    12*η + 4*(M*δ)/c ≤ coeff M μ C₂ G * ξ := by
  unfold coeff
  have h := mul_le_mul_of_nonneg_left inputBound (by positivity : 0 ≤ 4*M)
  have D := div_le_div_of_nonneg_right h hμ.le
  have U := div_le_div_of_nonneg_left (by positivity : 0 ≤ 4*M*δ) hμ hc
  rw [add_mul, div_mul_eq_mul_div, ← mul_assoc (4:ℝ) M δ, mul_assoc ((4:ℝ)*M) (C₂+G) ξ]
  exact add_le_add (mul_le_mul_of_nonneg_left gridBound (by norm_num)) (U.trans D)

/-- Specialize the single precision choice to the exact expression
returned by writeback and rounded_target_row. At F.9 the stronger bound
is needed up to the input of its final FFN. Thereafter Stored.compare
resets the comparison defect to one unit, including at the first step. -/
theorem schedule (m D : ℕ) (Λ M μ C₂ G γ ρ : ℝ)
    (hΛ : 1 ≤ Λ) (hm : 0 ≤ M) (hμ : 0 < μ) (hC₂ : 0 ≤ C₂) (hg : 0 ≤ G)
    (hγ : 0 < γ) (hρ : 0 < ρ) :
    ∃ a b : ℕ, 0 < a ∧ 0 < dyadic b ∧
      (∀ n i, rowNoise a n i ≤ ρ) ∧
      (∀ n I, n+2 ≤ I → I ≤ n+2+D*(n+1)^8 →
        (I:ℝ)*Λ^I*rowNoise a n 0 ≤ dyadic b / Stack.base m^(n+4) ∧
        ∀ guard : ℕ, ∀ c δ : ℝ, μ ≤ c → 0 ≤ δ → δ ≤ C₂*((I:ℝ)*Λ^I*rowNoise a n 0) →
        Stack.base m^n * (12*dyadic (rowBits a n I+guard) + 4*(M*δ)/c) ≤ γ/2) ∧
      (∀ n I t len guard : ℕ, n+2 ≤ I → len ≤ n+4+2*t → ∀ c : ℝ, μ ≤ c →
        let δ := C₂ * rowNoise a n (I+t+1) + G * dyadic (rowBits a n (I+t)+guard)
        Stack.base m^len * (12*dyadic (rowBits a n (I+t+1)+guard) + 4*(M*δ)/c) ≤
          γ/2 * (1-1/2) * (1/2)^t) := by
  let C := coeff M μ C₂ G
  have hC : 0 < C := by unfold C coeff; positivity
  obtain ⟨a,b,ha,hb,he,noise,window,charges⟩ :=
    uniform_precision m D Λ C 0 (γ/2) (γ/2/C) ρ (zero_le_one.trans hΛ) hC.le
      le_rfl (by positivity) (by positivity) hρ
  have gridBound (n i g : ℕ) : dyadic (rowBits a n i+g) ≤ rowNoise a n i :=
    dyadic_antitone (Nat.le_add_right _ _)
  have hB := Stack.base_pos m
  refine ⟨a,b,ha,hb,noise,?_,?_⟩
  · intro n I hI finish
    have envelope := window n I finish
    refine ⟨envelope, ?_⟩
    intro guard c δ hc hd hδ
    let ξ := (I:ℝ)*Λ^I*rowNoise a n 0
    have x0 : 0 ≤ ξ := mul_nonneg (mul_nonneg (Nat.cast_nonneg I)
      (pow_nonneg (zero_le_one.trans hΛ) _)) (dyadic_nonneg _)
    have one : 1 ≤ (I:ℝ)*Λ^I :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ I by omega)) (one_le_pow₀ hΛ)
    have gx : dyadic (rowBits a n I+guard) ≤ ξ :=
      ((gridBound n I guard).trans (noise_le (Nat.zero_le I))).trans
        (le_mul_of_one_le_left (dyadic_nonneg _) one)
    have dx : δ ≤ (C₂+G)*ξ := hδ.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hg) x0)
    have cap : C*dyadic b ≤ γ/2 := by
      rw [mul_comm]
      exact (le_div_iff₀ hC).mp he
    have amp : Stack.base m^n * ξ ≤ dyadic b := by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (Stack.base_gt_one m).le (Nat.le_add_right n 4)) x0).trans
        ((le_div_iff₀ (pow_pos hB _)).mp envelope)
    calc
      _ ≤ Stack.base m^n * (C*ξ) :=
        mul_le_mul_of_nonneg_left (write_charge hm hμ hc hd gx dx) (by positivity)
      _ = C * (Stack.base m^n * ξ) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left amp hC.le).trans cap
  · intro n I t len guard hI hlen c hc δ
    let ξ := rowNoise a n (I+t) + rowNoise a n (I+t+1)
    have h₁ : 0 ≤ rowNoise a n (I+t) := dyadic_nonneg _
    have h₂ : 0 ≤ rowNoise a n (I+t+1) := dyadic_nonneg _
    have hδ : 0 ≤ δ := add_nonneg (mul_nonneg hC₂ h₂) (mul_nonneg hg (dyadic_nonneg _))
    have gx : dyadic (rowBits a n (I+t+1)+guard) ≤ ξ :=
      (gridBound _ _ _).trans (le_add_of_nonneg_left h₁)
    have dx : δ ≤ (C₂+G)*ξ := by
      have old := mul_le_mul_of_nonneg_left (gridBound n (I+t) guard) hg
      unfold δ ξ
      linarith only [old,mul_nonneg hC₂ h₁,mul_nonneg hg h₂]
    have h := charges n I t len hI hlen
    have paid : Stack.base m^len * (C*ξ) ≤ γ/2*(1-1/2)*(1/2)^t := by
      simpa [targetNoise, firstRowNoise, ξ] using h
    exact (mul_le_mul_of_nonneg_left (write_charge hm hμ hc hδ gx dx)
      (pow_nonneg hB.le len)).trans paid

open T7FirstLower (Layer Near Bounded rowError)
open T7FirstLower.Reached (Alphabet Block liftVec residual₂)
open T7FirstLower.Reached.Fixed (radiusQ storeBits run output_bound)

/-- The evaluator counts from zero, whereas rowBits counts from BOS = 1. -/
theorem evaluator_error (a n i : ℕ) :
    rowError a (n+2) i = rowNoise a n (i+1) :=
  (dyadic_div _).symm

/-- H.2 propagates the *returned record* with a unit coefficient on η.
The last first-LN output is an intermediate value: the multiplier C₂
is applied once, after propagation up to the previous record. -/
theorem handoff_input_bound {a n i : ℕ} {Λ C₂ : ℝ} (E : ℕ → ℝ)
    (hΛ : 1 ≤ Λ) (hC₂ : 0 ≤ C₂)
    (start : E 0 = 0) (step : ∀ j < i, E (j+1) ≤ Λ*E j + rowError a (n+2) j)
    {z ref : Phys p} (mid : Near z ref (C₂ * (E i + rowError a (n+2) i))) :
    Near z ref (C₂ * (((i+1:ℕ):ℝ)*Λ^(i+1)*rowNoise a n 0)) := by
  simp only [evaluator_error] at step mid
  have hi := loading_prefix (a := a) (n := n) E hΛ start step i le_rfl
  have hη : rowNoise a n (i+1) ≤ Λ^(i+1)*rowNoise a n 0 :=
    (noise_le (Nat.zero_le _)).trans
      (le_mul_of_one_le_left (dyadic_nonneg _) (one_le_pow₀ hΛ))
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΛ (Nat.le_add_right i 1)) (Nat.cast_nonneg (α := ℝ) i))
    (show 0 ≤ rowNoise a n 0 from dyadic_nonneg _)
  intro k
  refine (mid k).trans (mul_le_mul_of_nonneg_left ((add_le_add (hi.trans h) hη).trans_eq ?_) hC₂)
  push_cast
  ring

/-- I.4 chooses G before the word, row and precision. Both comparisons
use the actual old output and the same numerical history. -/
theorem fixed_before [Nonempty (Fin p ⊕ Fin p)]
    (T : Alphabet (Fin p ⊕ Fin p)) (pre : List (Layer (Fin p ⊕ Fin p)))
    (last : Layer (Fin p ⊕ Fin p)) :
    ∃ G : ℝ, 1 ≤ G ∧ ∀ (a : ℕ) (word : List Bool) (i : ℕ), word.length+2 ≤ i →
      let unit := dyadic (rowBits a word.length i + storeBits (radiusQ T) (pre ++ [last]))
      Before (NoPEPrefixToK.f T pre last a word i) (NoPEPrefixToK.old T pre last a word i)
        (NoPEPrefixToK.z T pre last a word i) unit (G * rowNoise a word.length (i+1)) G := by
  obtain ⟨G,hG,all⟩ := NoPEPrefixToK.prefix_to_K T pre last
  refine ⟨G,hG,?_⟩
  intro a word i hi unit
  obtain ⟨ev,stable⟩ := all a word i hi
  rw [evaluator_error] at ev
  exact ⟨ev,stable unit (dyadic_le_one _)⟩

/-- Extract the actual upper-root call and the unique persistent floor
from the rational last block. No second grid is applied to its output. -/
theorem last_store {a n guard : ℕ} {B : Layer (Fin p ⊕ Fin p)}
    {x : ℕ → (Fin p ⊕ Fin p) → ℚ}
    (b : Block a (n+2) guard B true x) (i : ℕ) :
    let z := liftVec (residual₂ B (b.mid i))
    ∃ div width : ℝ, Upper B.eps z div width ∧
      width ≤ rowNoise a n (i+1) * (B.eps:ℝ) / 4 ∧
      liftVec (b.output i) = store (rowBits a n (i+1)+guard) div z := by
  intro z
  obtain ⟨c, out⟩ := b.last_grid i
  have lo := c.root.above
  have hi := c.root.width
  simp only [T7FirstLower.Reached.lift_radicand] at lo hi
  have hv : 0 ≤ variance z := by
    unfold variance mean
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  have he : 0 < (B.eps:ℝ) := by exact_mod_cast B.eps_pos
  refine ⟨c.root.top,c.δ,⟨(Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos hv he)).trans_le lo,
    lo,by linarith only [hi]⟩,?_,?_⟩
  · have hg := c.grid_guard
    have ht : 0 ≤ c.τ := by linarith only [hg, show 0 ≤ 1/(2:ℝ)^c.bits by positivity]
    have budget := c.budget
    simp only [evaluator_error] at budget
    have den : 2 ≤ (2:ℝ)*max 1 c.U := by linarith only [le_max_left (1:ℝ) c.U]
    refine c.root_guard.trans ((div_le_div_of_nonneg_left
      (mul_nonneg ht (sq_nonneg c.L)) (by norm_num) den).trans ?_)
    have mul := mul_le_mul budget c.lower (sq_nonneg _) (ht.trans budget)
    linarith only [mul]
  · funext j
    change (b.output i j : ℝ) = _
    rw [out, T7FirstLower.Reached.grid_eq, Rat.cast_div, T7FirstLower.Reached.lift_center]
    rfl

/-- Transport the rational matrices to the evaluator. The two index
changes are the hidden-neuron enumeration and the dependent head sum. -/
def lowerHead (h : Head p d) : T7FirstLower.AffineHead (Fin p ⊕ Fin p) d :=
  ⟨h.width_pos,h.WQ,h.WK,h.WV,h.bQ,h.bK,h.bV⟩

def lower (B : AttentionBlock.Parameters p H d w) : Layer (Fin p ⊕ Fin p) where
  H := H
  width := fun _ => d
  heads := fun j => lowerHead (B.heads j)
  eps := B.eps
  eps_pos := B.eps_pos
  r := Fintype.card (Hidden p w)
  WO := fun i j => B.WO i (j.1,j.2)
  bO := B.bO
  W1 := fun k => B.W1 ((Fintype.equivFin (Hidden p w)).symm k)
  b1 := fun k => B.b1 ((Fintype.equivFin (Hidden p w)).symm k)
  W2 := fun i k => B.W2 i ((Fintype.equivFin (Hidden p w)).symm k)
  b2 := B.b2

theorem lower_FFN (B : AttentionBlock.Parameters p H d w) (z : Phys p) :
    (lower B).feedForward z = AttentionBlock.feedForward B z := by
  funext i
  exact congrArg (fun t : ℝ => t + (B.b2 i:ℝ))
    ((Fintype.equivFin (Hidden p w)).symm.sum_comp
      (fun k => (B.W2 i k:ℝ) * relu (qmul B.W1 z k + (B.b1 k:ℝ))))

def finalLayer (L : Layout p q s) (pc : Fin s) (q₀ : Fin q) (Q : Matrix (Fin p) (Fin p) ℚ) (A : Finset (Fin q))
    (B : AttentionBlock.Parameters p H d w) (K : ℚ) :=
  lower (A7.terminal B K (A7.withCommit (A7.cleanup L A) (install L pc q₀ * Q)))

theorem terminal_store {a n guard : ℕ} {B : AttentionBlock.Parameters p H d w}
    {pc : Fin s} {q₀ : Fin q} {Q : Matrix (Fin p) (Fin p) ℚ} {A : Finset (Fin q)} {K : ℚ}
    {x : ℕ → (Fin p ⊕ Fin p) → ℚ}
    (b : Block a (n+2) guard (finalLayer L pc q₀ Q A B K) true x) (i : ℕ) :
    let z := mergedResidual L pc q₀ Q A B K (liftVec (b.mid i))
    ∃ div width : ℝ, Upper B.eps z div width ∧
      width ≤ rowNoise a n (i+1) * (B.eps:ℝ) / 4 ∧
      liftVec (b.output i) = store (rowBits a n (i+1)+guard) div z := by
  intro z
  have eq : liftVec (residual₂ (finalLayer L pc q₀ Q A B K) (b.mid i)) = z := by
    rw [T7FirstLower.Reached.lift_residual₂]
    exact congrArg (liftVec (b.mid i) + ·) (lower_FFN
      (A7.terminal B K (A7.withCommit (A7.cleanup L A) (install L pc q₀ * Q))) _)
  have out := last_store b i
  dsimp only at out
  rw [eq] at out
  exact out

/-- A fixed precision choice and its numerical consequences. Both error
multipliers precede all quantification over words, rows and guard bits. -/
structure BudgetPlan (m D a b : ℕ) (Λ M μ C₂ G γ ρ : ℝ) : Prop where
  positive : 0 < a
  reserve : 0 < dyadic b
  fine : ∀ n i, rowNoise a n i ≤ ρ
  loader : ∀ n I, n+2 ≤ I → I ≤ n+2+D*(n+1)^8 →
    (I:ℝ)*Λ^I*rowNoise a n 0 ≤ dyadic b / Stack.base m^(n+4) ∧
    ∀ guard : ℕ, ∀ c δ : ℝ, μ ≤ c → 0 ≤ δ → δ ≤ C₂*((I:ℝ)*Λ^I*rowNoise a n 0) →
    Stack.base m^n * (12*dyadic (rowBits a n I+guard) + 4*(M*δ)/c) ≤ γ/2
  target : ∀ n I t len guard : ℕ, n+2 ≤ I → len ≤ n+4+2*t → ∀ c : ℝ, μ ≤ c →
    let δ := C₂ * rowNoise a n (I+t+1) + G * dyadic (rowBits a n (I+t)+guard)
    Stack.base m^len * (12*dyadic (rowBits a n (I+t+1)+guard) + 4*(M*δ)/c) ≤
      γ/2 * (1-1/2) * (1/2)^t

theorem budget_plan (m D : ℕ) (Λ M μ C₂ G γ ρ : ℝ)
    (hΛ : 1 ≤ Λ) (hm : 0 ≤ M) (hμ : 0 < μ) (hC₂ : 0 ≤ C₂) (hg : 0 ≤ G)
    (hγ : 0 < γ) (hρ : 0 < ρ) :
    ∃ a b, BudgetPlan m D a b Λ M μ C₂ G γ ρ := by
  obtain ⟨a,b,ha,hb,hf,hw,ht⟩ := schedule m D Λ M μ C₂ G γ ρ hΛ hm hμ hC₂ hg hγ hρ
  exact ⟨a,b,ha,hb,hf,hw,ht⟩

/-- Include the F.9 write and all later absolute rows. This is a
numerical sum, independent of any hypothesis about simulated states. -/
theorem BudgetPlan.cumulative {D a b n I : ℕ} {Λ M μ C₂ G γ ρ : ℝ}
    (plan : BudgetPlan m D a b Λ M μ C₂ G γ ρ)
    (hI : n+2 ≤ I) (endI : I ≤ n+2+D*(n+1)^8) (guard : ℕ)
    {δ₀ c₀ : ℝ} (hc₀ : μ ≤ c₀) (hd : 0 ≤ δ₀) (hδ : δ₀ ≤ C₂*((I:ℝ)*Λ^I*rowNoise a n 0))
    (c : ℕ → ℝ) (len : ℕ → ℕ) (t : ℕ)
    (hc : ∀ j < t, μ ≤ c j) (hlen : ∀ j < t, len j ≤ n+4+2*j) (hγ : 0 ≤ γ) :
    let u := Stack.base m^n * (12*dyadic (rowBits a n I+guard) + 4*(M*δ₀)/c₀)
    let δ := fun j => C₂*rowNoise a n (I+j+1) + G*dyadic (rowBits a n (I+j)+guard)
    let chargeAt := fun j => Stack.base m^(len j) *
      (12*dyadic (rowBits a n (I+j+1)+guard) + 4*(M*δ j)/c j)
    u + ∑ j ∈ Finset.range t, chargeAt j ≤ γ - γ/2*(1/2)^t ∧ γ - γ/2*(1/2)^t ≤ γ := by
  intro u δ chargeAt
  refine ⟨?_, sub_le_self _ (by positivity)⟩
  induction t with
  | zero =>
    have h := (plan.loader n I hI endI).2 guard c₀ δ₀ hc₀ hd hδ
    rw [Finset.range_zero,Finset.sum_empty,add_zero,pow_zero]
    unfold u
    linarith only [h]
  | succ t ih =>
    have prev := ih (fun j hj => hc j (by omega)) (fun j hj => hlen j (by omega))
    have step : chargeAt t ≤ γ/2 * (1-1/2) * (1/2)^t :=
      plan.target n I t (len t) guard hI (hlen _ t.lt_succ_self) _ (hc _ t.lt_succ_self)
    rw [Finset.sum_range_succ,pow_succ]
    linarith only [prev,step]

/-- Fixed tolerances also imply the guards needed for each cleanup.
The loader duration coefficient and all gains are chosen before a word. -/
structure Precision (m D a b q : ℕ) (Λ M μ C₂ G γ ρ : ℝ) (eps K : ℚ) : Prop
    extends BudgetPlan m D a b Λ M μ C₂ G γ ρ where
  expanding : 1 ≤ Λ
  lower_scale : 0 < μ
  local_nonneg : 0 ≤ C₂
  gain_nonneg : 0 ≤ G
  positive_cap : 0 < γ
  margin : γ ≤ TargetRow.margin m
  controls : γ * ((q:ℝ)+1) ≤ 1/8
  epsilon : 0 < eps
  gain : 0 < K
  large : (eps:ℝ) ≤ ((K:ℝ)*μ)^2
  root : ρ*(eps:ℝ)/4 ≤ (K:ℝ)*μ
  grid : ρ ≤ 1/32

theorem choose_precision (m D q : ℕ) (Λ M μ C₂ G : ℝ) (eps K : ℚ)
    (hΛ : 1 ≤ Λ) (hm : 0 ≤ M) (hμ : 0 < μ) (hC₂ : 0 ≤ C₂) (hg : 0 ≤ G)
    (heps : 0 < eps) (hk : 0 < K) (large : (eps:ℝ) ≤ ((K:ℝ)*μ)^2) :
    ∃ a b γ ρ, Precision m D a b q Λ M μ C₂ G γ ρ eps K := by
  let γ := min (TargetRow.margin m) ((1/8) / ((q:ℝ)+1))
  let ρ := min (1/32) (4*((K:ℝ)*μ)/(eps:ℝ))
  have he : 0 < (eps:ℝ) := by exact_mod_cast heps
  have k : 0 < (K:ℝ) := by exact_mod_cast hk
  have hγ : 0 < γ := lt_min (TargetRow.margin_pos m) (by positivity)
  have hρ : 0 < ρ := lt_min (by norm_num) (by positivity)
  obtain ⟨a,b,plan⟩ := budget_plan m D Λ M μ C₂ G γ ρ hΛ hm hμ hC₂ hg hγ hρ
  refine ⟨a,b,γ,ρ,plan,hΛ,hμ,hC₂,hg,hγ,min_le_left _ _,
    (le_div_iff₀ (by positivity : 0 < (q:ℝ)+1)).mp (min_le_right _ _),
    heps,hk,large,?_,min_le_left _ _⟩
  have h : ρ*(eps:ℝ) ≤ 4*((K:ℝ)*μ) := (le_div_iff₀ he).mp (min_le_right _ _)
  linarith only [h]

section
variable {D₀ a b : ℕ} {Λ J μ C₂ G γ ρ : ℝ} {eps K : ℚ}

/-- From the weighted payment alone recover the control margin.
The bisection tolerance follows from the very same choice of a. -/
theorem Precision.guards (plan : Precision m D₀ a b q Λ J μ C₂ G γ ρ eps K)
    {n i guard len : ℕ} {c δ width : ℝ} (hc : μ ≤ c)
    (hw : width ≤ rowNoise a n i * (eps:ℝ) / 4)
    (paid : Stack.base m^len * (12*dyadic (rowBits a n i + guard) + 4*(J*δ)/c) ≤ γ) :
    J*δ*((q:ℝ)+1) ≤ c/32 ∧ (eps:ℝ) ≤ ((K:ℝ)*c)^2 ∧
      width ≤ (K:ℝ)*c ∧ dyadic (rowBits a n i + guard) ≤ 1/32 := by
  have hμ := plan.lower_scale
  have hp := hμ.trans_le hc
  have he : 0 < (eps:ℝ) := by exact_mod_cast plan.epsilon
  have hk : 0 < (K:ℝ) := by exact_mod_cast plan.gain
  have product := mul_le_mul_of_nonneg_left hc hk.le
  have hB := one_le_pow₀ (n := len) (Stack.base_gt_one m).le
  have hγ := plan.positive_cap
  have smaller := (le_div_iff₀' (zero_lt_one.trans_le hB)).mpr paid
  have h := smaller.trans (div_le_self hγ.le hB)
  have hd := dyadic_nonneg (rowBits a n i + guard)
  have cost : 4*(J*δ) ≤ γ*c := (div_le_iff₀ hp).mp (by linarith only [h,hd])
  refine ⟨?_, plan.large.trans (pow_le_pow_left₀ (by positivity) product 2),?_,
    (dyadic_antitone (Nat.le_add_right _ _)).trans ((plan.fine n i).trans plan.grid)⟩
  · have x := mul_le_mul_of_nonneg_right cost (by positivity : 0 ≤ (q:ℝ)+1)
    have y := mul_le_mul_of_nonneg_right plan.controls hp.le
    linarith only [x,y]
  · exact hw.trans ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (plan.fine n i) he.le) (by norm_num)).trans
        (plan.root.trans product))

end

open NoPEPrefixToK (exactRead outFormula midFormula birthKV fromHistory exactPrefix path path_output)

theorem lower_mix (B : AttentionBlock.Parameters p H d w) (s : Fin H → Vec d) :
    (lower B).mix s = AttentionBlock.mix B s := by
  funext k
  exact congrArg (fun t : ℝ => t + (B.bO k:ℝ))
    ((Equiv.sigmaEquivProd (Fin H) (Fin d)).sum_comp
      (fun j => (B.WO k j:ℝ) * s j.1 j.2))

theorem lower_read {i : ℕ} (h : Head p d) (kv : Cache i d) (v : Phys p) :
    exactRead (lowerHead h) kv v = attention h kv v := by rfl

theorem lower_step {i : ℕ} (B : AttentionBlock.Parameters p H d w)
    (kv : AttentionBlock.History H i d) (v : Phys p) :
    outFormula (lower B) v (fun j => exactRead (lowerHead (B.heads j)) (kv j) v) =
      (AttentionBlock.step B kv v).1 := by
  simp only [outFormula,midFormula,lower_FFN]
  erw [lower_mix B (fun j => attention (B.heads j) (kv j) v)]
  rfl

/-- Reindex the evaluator's layer array by positions in the source list. -/
def sourceInputs (bs : Network p 2 p w)
    (x : ℕ → Fin (bs.map lower).length → Phys p) (t : ℕ) (j : Fin bs.length) :=
  x t (Fin.cast ((List.length_map lower).symm) j)

private theorem prefix_pass_aux {i : ℕ} (bs : Network p 2 p w)
    (a n g : ℕ) (x : ℕ → Fin (bs.map lower).length → Phys p) (past : Caches bs i)
    (hv : ∀ k j (t : Fin i), cacheAt bs past k j t =
      birthKV a (n+2) g t.val (lowerHead (layerHead bs k j))
        (sourceInputs bs x (t.val+1) k)) (v : Phys p) :
    exactPrefix a (n+2) g i (bs.map lower) x v = (pass bs past v).1 := by
  induction bs generalizing v with
  | nil => rfl
  | cons B bs ih =>
    let x' := fun t (j : Fin (bs.map lower).length) => x t j.succ
    have eq : fromHistory (lower B) a (n+2) g i
        (fun t => x t ⟨0,Nat.zero_lt_succ _⟩) v = (AttentionBlock.step B past.1 v).1 := by
      refine Eq.trans ?_ (lower_step B past.1 v)
      refine congrArg (outFormula (lower B) v) ?_
      funext j
      exact congrArg (fun kv => exactRead (lowerHead (B.heads j)) kv v)
        (funext fun t : Fin i => (hv ⟨0,Nat.zero_lt_succ _⟩ j t).symm)
    change exactPrefix a (n+2) g i (bs.map lower) x'
      (fromHistory (lower B) a (n+2) g i (fun t => x t ⟨0,Nat.zero_lt_succ _⟩) v) =
      (pass bs past.2 (AttentionBlock.step B past.1 v).1).1
    rw [eq]
    exact ih x' past.2 (fun k j t => hv k.succ j t) _

/-- No quantification over a separate cache. All previous keys and
values are read at their birth precision, including every loading row.
Each exact current KV is instead formed from the current prefix input. -/
theorem prefix_pass (bs : Network p 2 p w) (a n g i : ℕ)
    (x : ℕ → Fin (bs.map lower).length → Phys p) (v : Phys p) :
    exactPrefix a (n+2) g i (bs.map lower) x v =
      (pass bs (history bs a n g (sourceInputs bs x) i) v).1 :=
  prefix_pass_aux bs a n g x _ (fun k j t => birth_grid bs a n g (sourceInputs bs x) k j t) v

/-- The old API's before-FFN map computed on the genuine layer inputs
of the fixed rational run. Only the output mixing of the last block
needs to vanish. Its heads and their caches are still evaluated. -/
theorem run_before [Nonempty (Fin p ⊕ Fin p)]
    (T : Alphabet (Fin p ⊕ Fin p)) (bs : Network p 2 p w)
    (last : Layer (Fin p ⊕ Fin p)) (hz : ∀ s, last.mix s = 0) :
    ∃ G : ℝ, 1 ≤ G ∧ ∀ (a : ℕ) (word : List Bool) (i : ℕ), word.length+2 ≤ i →
      let pre := bs.map lower
      let g := storeBits (radiusQ T) (pre ++ [last])
      let r := run T (pre ++ [last]) a word
      let pi := path T pre last a word
      let x := sourceInputs bs pi.layerInputs
      let past := history bs a word.length g x i
      Before (fun v => layerNorm last.eps (pass bs past v).1)
        (liftVec (r.output (i-1))) (liftVec (pi.lastBlock.mid i))
        (dyadic (rowBits a word.length i+g)) (G*rowNoise a word.length (i+1)) G := by
  obtain ⟨G,hG,all⟩ := fixed_before T (bs.map lower) last
  refine ⟨G,hG,?_⟩
  intro a word i hi pre g r pi x past
  have eq : NoPEPrefixToK.f T pre last a word i =
      fun v => layerNorm last.eps (pass bs past v).1 := by
    funext v
    exact (pi.before_zero_mix i v hz).trans
      (congrArg (layerNorm last.eps) (prefix_pass bs a word.length g i pi.layerInputs v))
  rw [← eq]
  exact all a word i hi

theorem final_zero_mix (L : Layout p q s) (pc : Fin s) (q₀ : Fin q) (Q : Matrix (Fin p) (Fin p) ℚ) (A : Finset (Fin q))
    (D : SampleSlots.Layout p) (eps K : ℚ) (heps : 0 < eps) :
    ∀ s, (finalLayer L pc q₀ Q A (baseBlock D eps K heps) K).mix s = 0 := by
  intro s
  funext j
  change (∑ k : (Σ _ : Fin 2, Fin p), ((0:ℚ):ℝ) * s k.1 k.2) + ((0:ℚ):ℝ) = 0
  simp

section
variable {D₀ a b : ℕ} {Λ μ C₂ G γ ρ : ℝ} {K : ℚ}
  {A : Finset (Fin q)} {pc : Fin s} {q₀ : Fin q}
  {B : AttentionBlock.Parameters p H d w}

/-- Actual last-block output at the handoff row. No initial Frame,
division oracle, stored pair or acceptance assumption is an input. -/
theorem block_handoff {Q : Matrix (Fin p) (Fin p) ℚ} (plan : Precision m D₀ a b q Λ (mergeGain L pc q₀ Q) μ C₂ G γ ρ B.eps K)
    (word : List (Fin m)) {n : ℕ} (length : word.length = n) (distinct : pc ≠ L.initFlag) {i guard : ℕ}
    (hI : n+2 ≤ i+1) (endI : i+1 ≤ n+2+D₀*(n+1)^8)
    {x : ℕ → (Fin p ⊕ Fin p) → ℚ}
    (block : Block a (n+2) guard (finalLayer L pc q₀ Q A B K) true x)
    (E : ℕ → ℝ) (start : E 0 = 0)
    (step : ∀ j < i, E (j+1) ≤ Λ*E j + rowError a (n+2) j)
    {ref : Phys p} {c : ℝ} (hc : μ ≤ c)
    (mid : Near (liftVec (block.mid i)) ref (C₂ * (E i + rowError a (n+2) i)))
    (exit : ExitFields L pc (A7.proposed Q ref) c (Stack.encode word)) :
    let y := liftVec (block.output i)
    let unit := dyadic (rowBits a n (i+1)+guard)
    Frame L A (initial q₀ word) y (γ/2) unit ∧
    (1/8 ≤ read y (L.slot .accept) ↔ q₀ ∈ A) := by
  subst n
  intro y unit
  have close := handoff_input_bound E plan.expanding plan.local_nonneg start step mid
  let δ := C₂ * (((i+1:ℕ):ℝ)*Λ^(i+1)*rowNoise a word.length 0)
  have hd : 0 ≤ δ := mul_nonneg plan.local_nonneg (mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans plan.expanding) _))
    (dyadic_nonneg _))
  have pay := (plan.loader word.length (i+1) hI endI).2 guard c δ hc hd le_rfl
  obtain ⟨div,width,root,hw,eq⟩ := terminal_store block i
  obtain ⟨small,large,tol,fine⟩ := plan.guards hc hw
    (pay.trans (half_le_self plan.positive_cap.le))
  have acc : TerminalAccuracy L pc q₀ Q A B K (liftVec (block.mid i)) (A7Half.half ref) c δ div width
      (rowBits a word.length (i+1)+guard) :=
    ⟨plan.lower_scale.trans_le hc,plan.gain,hd,half_near close,small,large,root,tol,fine⟩
  have frame := exit_install acc word distinct exit
  rw [← eq] at frame
  exact ⟨⟨frame.stored,frame.left.trans pay,frame.right.trans pay⟩,frame.readout.2.2⟩

end

def allowance (γ : ℝ) (t : ℕ) := γ - γ/2*(1/2)^t

theorem allowance_le {γ : ℝ} (h : 0 ≤ γ) (t : ℕ) : allowance γ t ≤ γ :=
  sub_le_self _ (by positivity)

theorem frame_weaken {A : Finset (Fin q)} {C : Machine.Config q m}
    {y : Phys p} {u u' grid : ℝ} (f : Frame L A C y u grid) (h : u ≤ u') :
    Frame L A C y u' grid :=
  ⟨f.stored,f.left.trans h,f.right.trans h⟩

theorem stack_length (q₀ : Fin q) (M : Machine.Program q m) (word : List (Fin m))
    (t : ℕ) (k : Fin 2) :
    (stackWord ((Machine.step M)^[t] (initial q₀ word)) k).length ≤ word.length + 2*t := by
  induction t with
  | zero =>
    simp [stackWord,initial]
    split <;> simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact (step_stack_length M _ k).trans (by omega)

/-- The numerical row reads its old state, selects the branch in the
native circuit, and writes to the actual terminal grid. -/
theorem block_step (W : Wiring L D P)
    (pc : Fin s) (q₀ : Fin q) (distinct : pc ≠ L.initFlag)
    (M : Machine.Program q m) (body : Body L P M) (ports : ClockPorts L D)
    (A : Finset (Fin q))
    (hp : 0 < p) (eps K scalar : ℚ) (heps : 0 < eps)
    {D₀ a b n I t guard : ℕ} {Λ μ C₂ G γ ρ : ℝ}
    (plan : Precision m D₀ a b q Λ (mergeGain L pc q₀ body.commit) μ C₂ G γ ρ eps K)
    (hI : n+2 ≤ I) (hG : G ≤ C₂)
    (C : Machine.Config q m) (len : ∀ k, (stackWord (Machine.step M C) k).length ≤ n+2*(t+1))
    {v : ℕ → (Fin p ⊕ Fin p) → ℚ}
    (block : Block a (n+2) guard (finalLayer L pc q₀ body.commit A (baseBlock D eps K heps) K) true v)
    (x : ℕ → Fin (timedNetwork D body hp eps K scalar heps).length → Phys p)
    (old : Phys p)
    (hc : μ ≤ referenceScale D body A C.state eps K old)
    (current : Frame L A C old (allowance γ t) (dyadic (rowBits a n (I+t)+guard)))
    (pre : Before (beforeFFN D body hp eps K scalar heps a n guard (I+t) x)
      old (liftVec (block.mid (I+t))) (dyadic (rowBits a n (I+t)+guard))
      (G * rowNoise a n (I+t+1)) G) :
    Frame L A (Machine.step M C) (liftVec (block.output (I+t))) (allowance γ (t+1))
      (dyadic (rowBits a n (I+t+1)+guard)) := by
  let i := I+t
  let z := liftVec (block.mid i)
  let unit := dyadic (rowBits a n i+guard)
  let c := referenceScale D body A C.state eps K old
  let δ := C₂*rowNoise a n (i+1)+G*unit
  let e := 12*dyadic (rowBits a n (i+1)+guard)+4*(mergeGain L pc q₀ body.commit*δ)/c
  have paid : Stack.base m^(n+2*(t+1))*e ≤ γ/2*(1-1/2)*(1/2)^t :=
    plan.target n I t _ guard hI (by omega) c hc
  have hg := plan.positive_cap.le
  have charge_le : γ/2*(1-1/2)*(1/2)^t ≤ γ := by
    have pow : (1/2:ℝ)^t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith only [hg,mul_le_mul_of_nonneg_left pow hg]
  obtain ⟨div,width,root,hw,eq⟩ := terminal_store block i
  obtain ⟨small,large,tol,fine⟩ := plan.guards hc hw (paid.trans charge_le)
  have close : Before (beforeFFN D body hp eps K scalar heps a n guard i x)
      old z unit (C₂ * rowNoise a n (i+1)) G :=
    ⟨fun j => (pre.eval j).trans (mul_le_mul_of_nonneg_right hG (dyadic_nonneg _)),pre.stable⟩
  have margin := (allowance_le hg t).trans plan.margin
  obtain ⟨l,r,noise,stored⟩ := current.stored
  have h := rounded_target_row W pc q₀ distinct M body ports A C hp eps K scalar heps plan.gain
    (baseBlock D eps K heps) rfl a n guard i x old z l r noise unit C₂ G div width stored
    (current.left.trans margin) (current.right.trans margin) close plan.local_nonneg
    plan.gain_nonneg (dyadic_nonneg _) small large root tol fine
  rw [← eq] at h
  refine frame_weaken (current.advance M _ e _ _ len h) ?_
  unfold allowance
  rw [pow_succ]
  linarith only [paid]

/-- A model-level lower bound, only on the normalized box. It mentions
neither the current token, numerical trajectory nor any machine step. -/
def ScaleFloor {M : Machine.Program q m} (D : SampleSlots.Layout p) (body : Body L P M)
    (A : Finset (Fin q)) (eps K : ℚ) (μ : ℝ) : Prop :=
  ∀ (u : Fin q) (l r h : ℝ), |l| ≤ 1 → |r| ≤ 1 → 1/4 ≤ h →
    let v := clean L A u l r
    μ ≤ scale eps (timedGain D body eps K h v)
      (Groups.run (timedGroups D body) v)

theorem Frame.scale_floor {A : Finset (Fin q)} {C : Machine.Config q m}
    {old : Phys p} {u grid μ : ℝ} {eps K : ℚ}
    (frame : Frame L A C old u grid) (hu : u ≤ TargetRow.margin m)
    {M : Machine.Program q m} (body : Body L P M) (bound : ScaleFloor D body A eps K μ) :
    μ ≤ referenceScale D body A C.state eps K old := by
  have aux (v : List (Fin m)) (z : ℝ) (hz : err v z ≤ u) : |z| ≤ 1 := by
    have hd := (absolute_le_weighted v z).trans (hz.trans hu)
    have h := abs_add_le (z - Stack.encode v) (Stack.encode v)
    rw [sub_add_cancel, abs_of_nonneg (Stack.encode_bounds v).1] at h
    linarith only [h,hd,(Stack.encode_bounds v).2,Stack.cap_lt_half m,TargetRow.margin_le_quarter m]
  obtain ⟨_,_,_,st⟩ := frame.stored
  exact bound C.state _ _ _ (aux _ _ frame.left) (aux _ _ frame.right) st.base

private theorem inverse_step {eps K : ℚ} (heps : 0 < eps) (hk : ScaleBounds.gain eps ≤ K)
    {R c e f : ℝ} (h : c⁻¹^2 ≤ 4*R^2) (he : 0 ≤ e) (he' : e ≤ R^2) (hf : f ≤ R^2) :
    f + (eps:ℝ)/(K:ℝ)^2 * (e + (eps:ℝ)*c⁻¹^2) ≤ 4*R^2 := by
  have eg : 0 < (ScaleBounds.gain eps:ℝ) := by exact_mod_cast ScaleBounds.gain_pos heps
  have k : (ScaleBounds.gain eps:ℝ) ≤ (K:ℝ) := by exact_mod_cast hk
  have kk := pow_le_pow_left₀ eg.le k 2
  have hε : 0 < (eps:ℝ) := by exact_mod_cast heps
  have coeffs := ScaleBounds.gain_coefficients heps
  have c₁ := (div_le_div_of_nonneg_left hε.le (sq_pos_of_pos eg) kk).trans coeffs.2.1
  have c₂ := (div_le_div_of_nonneg_left (sq_nonneg (eps:ℝ)) (sq_pos_of_pos eg) kk).trans coeffs.2.2
  have a := mul_le_mul c₁ he' he (by norm_num)
  have b := mul_le_mul c₂ h (sq_nonneg _) (by norm_num)
  calc
    _ = f + (eps:ℝ)/(K:ℝ)^2 * e + (eps:ℝ)^2/(K:ℝ)^2 * c⁻¹^2 := by ring
    _ ≤ _ := by linarith only [hf,a,b]

private theorem reader_inverse {eps K : ℚ} (heps : 0 < eps)
    (hk : ScaleBounds.gain eps ≤ K) (v : Vec p) {R c : ℝ} (hc : 0 < c)
    (h : c⁻¹^2 ≤ 4*R^2) (hv : energy v ≤ R^2) :
    (BosProtocol.gainScale eps K c v)⁻¹^2 ≤ 4*R^2 := by
  have g : 0 < (K:ℝ) := by exact_mod_cast (ScaleBounds.gain_pos heps).trans_le hk
  have hv' := scale_pos heps hc v
  rw [BosProtocol.gainScale,scale_inverse_square heps (mul_pos hv' g),mul_inv,
    mul_pow,scale_inverse_square heps hc]
  refine le_trans (le_of_eq ?_) (inverse_step heps hk h (energy_nonneg v) hv hv)
  ring

private theorem groups_inverse {eps K : ℚ} (hp : 0 < p) (heps : 0 < eps)
    (hk : ScaleBounds.gain eps ≤ K) (gs : List (Groups.Group p w))
    (v : Vec p) {R c : ℝ} (hR : 0 ≤ R) (hc : 0 < c) (h : c⁻¹^2 ≤ 4*R^2)
    (box : ∀ n, ScaleBounds.Bounded R (Groups.run (gs.take n) v)) :
    (Groups.runScale eps K gs c v)⁻¹^2 ≤ 4*R^2 := by
  have g := (ScaleBounds.gain_pos heps).trans_le hk
  induction gs generalizing v c with
  | nil => exact h
  | cons b gs ih =>
    have hv := ScaleBounds.energy_bound hp hR v (box 0)
    have hb := ScaleBounds.energy_bound hp hR (Groups.eval b v) (box 1)
    apply ih (Groups.eval b v) (nextScale_pos heps g b.A b.C b.D hc v)
    · rw [nextScale_inverse_square heps g b.A b.C b.D hc]
      exact inverse_step heps hk h (energy_nonneg v) hv hb
    · intro n
      exact box (n+1)

/-- Depends only on the fixed group matrices. -/
def targetRadius {M : Machine.Program q m} (D : SampleSlots.Layout p) (body : Body L P M) : ℝ :=
  max 2 (GroupBudget.radius (timedGroups D body) : ℝ)

def targetFloor {M : Machine.Program q m} (D : SampleSlots.Layout p) (body : Body L P M) (eps : ℚ) : ℝ :=
  1 / (1+(1+4*(eps:ℝ))*targetRadius D body^2)

theorem targetFloor_pos {M : Machine.Program q m} (D : SampleSlots.Layout p) (body : Body L P M)
    {eps : ℚ} (heps : 0 < eps) : 0 < targetFloor D body eps := by
  unfold targetFloor
  positivity

/-- Both native readers and every prefix of the target groups are
covered uniformly. The upper bound on the old carrier is unnecessary. -/
theorem native_floor {M : Machine.Program q m} (D : SampleSlots.Layout p) (body : Body L P M)
    (A : Finset (Fin q))
    (hp : 0 < p) {eps K : ℚ} (heps : 0 < eps) (hk : ScaleBounds.gain eps ≤ K) :
    ScaleFloor D body A eps K (targetFloor D body eps) := by
  intro u l r c hl hr hc v
  let gs := timedGroups D body
  let R := targetRadius D body
  have g := (ScaleBounds.gain_pos heps).trans_le hk
  have two : 2 ≤ R := le_max_left _ _
  have hR : 0 ≤ R := by linarith
  have input : WaitClock.Box v := by
    intro j
    apply abs_le.mp
    obtain ⟨k,rfl⟩ := L.slot.surjective j
    cases k with
    | control j => by_cases hu : j = u <;> simp [v,clean,targetValues,A7Platform.control,hu]
    | accept => by_cases hu : u ∈ A <;> simp [v,clean,targetValues,hu]
    | other j => by_cases hu : j = L.initFlag <;> simp [v,clean,targetValues,fixedBit,hu]
    | _ => simp [v,clean,targetValues,hl,hr]
  have box (n) : ScaleBounds.Bounded R (Groups.run (gs.take n) v) :=
    fun j => (GroupBudget.prefix_bound gs v input n j).trans (le_max_right _ _)
  have hv := ScaleBounds.energy_bound hp hR v (by simpa [Groups.run] using box 0)
  have cp : 0 < c := by linarith
  have hc' : c⁻¹^2 ≤ 4*R^2 := by
    have inv : c⁻¹ ≤ 4 := by rw [← one_div,div_le_iff₀ cp]; linarith
    have b := pow_le_pow_left₀ (inv_pos.mpr cp).le inv 2
    nlinarith only [two,b]
  have c₁ := BosProtocol.gainScale_pos heps g cp v
  have c₂ := BosProtocol.gainScale_pos heps g c₁ v
  have first := reader_inverse heps hk v cp hc' hv
  have second := reader_inverse heps hk v c₁ first hv
  have after := groups_inverse hp heps hk gs v hR c₂ second box
  have pos := Groups.runScale_pos eps K heps g gs c₂ v
  have hout := ScaleBounds.energy_bound hp hR (Groups.run gs v)
    (by simpa using box gs.length)
  have he : 0 < (eps:ℝ) := by exact_mod_cast heps
  refine ScaleBounds.lower_from_inverse_bound
    (scale_pos heps pos (Groups.run gs v)) (U := (1+4*(eps:ℝ))*R^2) (by positivity) ?_
  refine (scale_inverse_square heps pos (Groups.run gs v)).le.trans ?_
  linarith only [hout,mul_le_mul_of_nonneg_left after he.le]

set_option maxHeartbeats 1500000 in
/-- The same H.2 error budget covers every pre-handoff hidden vector,
including EOS. The fourth power of the stack base supplies the fixed
gap without choosing another precision or an observation-specific grid. -/
theorem prefix_sixteenth {n D a b I : ℕ} {Λ M μ C₂ G γ ρ : ℝ}
    (plan : BudgetPlan m D a b Λ M μ C₂ G γ ρ) (hΛ : 1 ≤ Λ)
    (hI : n+2 ≤ I) (endI : I ≤ n+2+D*(n+1)^8)
    (E : ℕ → ℝ) (zero : E 0 = 0)
    (step : ∀ j < I, E (j+1) ≤ Λ*E j + rowError a (n+2) j)
    (j : ℕ) (hj : j ≤ I) : E j ≤ 1/16 := by
  have each (k : ℕ) (hk : k < I) : E (k+1) ≤ Λ*E k + rowNoise a n (k+1) := by
    rw [← evaluator_error]
    exact step k hk
  have h := loading_prefix E hΛ zero each j hj
  have mono : (j:ℝ)*Λ^j*rowNoise a n 0 ≤ (I:ℝ)*Λ^I*rowNoise a n 0 :=
    mul_le_mul_of_nonneg_right (mul_le_mul (by exact_mod_cast hj)
      (pow_le_pow_right₀ hΛ hj) (pow_nonneg (zero_le_one.trans hΛ) _) (by positivity))
        (dyadic_nonneg _)
  have hb : (2:ℝ) ≤ Stack.base m := by simp [Stack.base]
  have power : (16:ℝ) ≤ Stack.base m^(n+4) :=
    calc
      (16:ℝ) = 2^4 := by norm_num
      _ ≤ Stack.base m^4 := pow_le_pow_left₀ (by norm_num) hb 4
      _ ≤ Stack.base m^(n+4) := pow_le_pow_right₀ (Stack.base_gt_one m).le (by omega)
  refine h.trans (mono.trans ((plan.loader n I hI endI).1.trans ?_))
  apply (div_le_iff₀ (pow_pos (Stack.base_pos m) _)).mpr
  linarith only [dyadic_le_one b,power]

/-- Arbitrarily long numerical suffix for the two-reader, two-clock
stack with the installed last block. Here i is the zero-based index
of F.9. The premise about its reference input still needs a loader
implementation for this same model. The statement does not assert
reachability of that input from the raw word. -/
theorem native_rows [Nonempty (Fin p ⊕ Fin p)] (W : Wiring L D P)
    (pc : Fin s) (q₀ : Fin q) (distinct : pc ≠ L.initFlag)
    (M : Machine.Program q m) (body : Body L P M) (ports : ClockPorts L D)
    (A : Finset (Fin q))
    (hp : 0 < p) (eps K scalar : ℚ) (heps : 0 < eps)
    (hk : ScaleBounds.gain eps ≤ K) (μ : ℝ) (hμ : 0 < μ)
    (floor : μ ≤ targetFloor D body eps) (large : (eps:ℝ) ≤ ((K:ℝ)*μ)^2)
    (T : Alphabet (Fin p ⊕ Fin p)) (bit : Bool → Fin m) :
    let bs := timedNetwork D body hp eps K scalar heps
    let last := finalLayer L pc q₀ body.commit A (baseBlock D eps K heps) K
    let pre := bs.map lower
    let model := pre ++ [last]
    let guard := storeBits (radiusQ T) model
    ∃ G Λ : ℝ, 1 ≤ G ∧ 1 ≤ Λ ∧ ∀ D₀ : ℕ,
      ∃ a b γ ρ, Precision m D₀ a b q Λ (mergeGain L pc q₀ body.commit) μ (max Λ G) G γ ρ eps K ∧
      ∀ (raw : List Bool) (i : ℕ),
      let r := run T model a raw
      let n := raw.length
      let word := raw.map bit
      n+2 ≤ i+1 → i+1 ≤ n+2+D₀*(n+1)^8 →
      (∀ j < i, Near (liftVec (r.output j))
        (NoPERawRecordError.reference T pre last raw (j+1)).hidden (1/16)) ∧
      ∀ c : ℝ, μ ≤ c →
      ExitFields L pc (A7.proposed body.commit
        (NoPERawRecordError.reference T pre last raw (i+1)).mid) c (Stack.encode word) →
      ∀ t : ℕ, let y := liftVec (r.output (i+t))
               let C := (Machine.step M)^[t] (initial q₀ word)
               Frame L A C y (allowance γ t) (dyadic (rowBits a n (i+t+1)+guard)) ∧
               allowance γ t ≤ TargetRow.margin m ∧
               (1/8 ≤ read y (L.slot .accept) ↔ C.state ∈ A) := by
  intro bs last pre model guard
  obtain ⟨G,hG,all⟩ := run_before T bs last (final_zero_mix L pc q₀ body.commit A D eps K heps)
  obtain ⟨Λ,hΛ,record⟩ := NoPERawRecordError.record_and_mid T pre last
  refine ⟨G,Λ,hG,hΛ,?_⟩
  intro D₀
  have bound : ScaleFloor D body A eps K μ :=
    fun u l r h hl hr hh => floor.trans (native_floor D body A hp heps hk u l r h hl hr hh)
  have amp : 0 ≤ mergeGain L pc q₀ body.commit := by
    unfold mergeGain
    exact_mod_cast GroupBudget.matrixBudget_nonneg _
  have leG : G ≤ max Λ G := le_max_right _ _
  obtain ⟨a,b,γ,ρ,plan⟩ :=
    choose_precision m D₀ q Λ _ μ (max Λ G) G eps K hΛ amp hμ
      ((zero_le_one.trans hG).trans leG) (zero_le_one.trans hG)
      heps ((ScaleBounds.gain_pos heps).trans_le hk) large
  refine ⟨a,b,γ,ρ,plan,?_⟩
  intro raw i r n word hI endI
  let pi := path T pre last a raw
  let E := NoPERawRecordError.error T pre last a raw
  have start : E 0 = 0 := NoPERawRecordError.error_zero T pre last a raw
  have step (j : ℕ) (_ : j < i) : E (j+1) ≤ Λ*E j + rowError a (n+2) j :=
    (record a raw j).1
  constructor
  · intro j hj k
    have cap := prefix_sixteenth plan.toBudgetPlan hΛ hI endI E start
      (fun l _ => (record a raw l).1) (j+1) (by omega)
    exact (NoPERawRecordError.hidden_error T pre last a raw j k).trans cap
  intro c hc exit t
  have mid := (record a raw i).2
  let ref := (NoPERawRecordError.reference T pre last raw (i+1)).mid
  have hmid : Near (liftVec (pi.lastBlock.mid i)) ref
      (max Λ G * (E i + rowError a (n+2) i)) := by
    intro j
    have hn := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (mid j))
      (zero_lt_one.trans_le hΛ)
    exact (mid j).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hn)
  have output : pi.lastBlock.output = r.output := path_output T pre last a raw
  have length : word.length = n := List.length_map _
  have margin (j) := (allowance_le plan.positive_cap.le j).trans plan.margin
  suffices frames : ∀ j : ℕ,
      Frame L A ((Machine.step M)^[j] (initial q₀ word)) (liftVec (r.output (i+j)))
        (allowance γ j) (dyadic (rowBits a n (i+j+1)+guard)) from
    ⟨frames t,margin t,(frames t).readout.2.2⟩
  intro j
  induction j with
  | zero =>
    have frame := (block_handoff (B := baseBlock D eps K heps) (A := A) plan word length distinct
      hI endI pi.lastBlock E start step hc hmid exit).1
    rw [output] at frame
    rw [show allowance γ 0 = γ/2 by unfold allowance; ring]
    exact frame
  | succ j ih =>
    have ev := all a raw (i+1+j) (by change n+2 ≤ _; omega)
    dsimp only at ev
    rw [show i+1+j-1 = i+j by omega] at ev
    have len (k) : (stackWord (Machine.step M ((Machine.step M)^[j] (initial q₀ word))) k).length
        ≤ n+2*(j+1) := by
      have h := stack_length q₀ M word (j+1) k
      rwa [Function.iterate_succ_apply', length] at h
    have current := ih
    rw [show i+j+1 = i+1+j by omega] at current
    have next := block_step W pc q₀ distinct M body ports A hp eps K scalar heps (t := j) (guard := guard) plan hI leG _ len
      pi.lastBlock (sourceInputs bs pi.layerInputs) (liftVec (r.output (i+j)))
      (ih.scale_floor (margin j) body bound) current ev
    rw [output,show i+1+j = i+j.succ by omega] at next
    rw [Function.iterate_succ_apply']
    exact next

/-- Arbitrarily long numerical suffix for the two-reader, two-clock
stack with the installed last block. Here i is the zero-based index
of F.9. The premise about its reference input still needs a loader
implementation for this same model. The statement does not assert
reachability of that input from the raw word. -/
theorem native_suffix [Nonempty (Fin p ⊕ Fin p)] (W : Wiring L D P)
    (pc : Fin s) (q₀ : Fin q) (distinct : pc ≠ L.initFlag)
    (M : Machine.Program q m) (body : Body L P M) (ports : ClockPorts L D)
    (A : Finset (Fin q))
    (hp : 0 < p) (eps K scalar : ℚ) (heps : 0 < eps)
    (hk : ScaleBounds.gain eps ≤ K) (μ : ℝ) (hμ : 0 < μ)
    (floor : μ ≤ targetFloor D body eps) (large : (eps:ℝ) ≤ ((K:ℝ)*μ)^2)
    (T : Alphabet (Fin p ⊕ Fin p)) (bit : Bool → Fin m) :
    let bs := timedNetwork D body hp eps K scalar heps
    let last := finalLayer L pc q₀ body.commit A (baseBlock D eps K heps) K
    let pre := bs.map lower
    let model := pre ++ [last]
    let guard := storeBits (radiusQ T) model
    ∃ G Λ : ℝ, 1 ≤ G ∧ 1 ≤ Λ ∧ ∀ D₀ : ℕ,
      ∃ a b γ ρ, Precision m D₀ a b q Λ (mergeGain L pc q₀ body.commit) μ (max Λ G) G γ ρ eps K ∧
      ∀ (raw : List Bool) (i : ℕ),
      let r := run T model a raw
      let n := raw.length
      let word := raw.map bit
      n+2 ≤ i+1 → i+1 ≤ n+2+D₀*(n+1)^8 →
      ∀ c : ℝ, μ ≤ c →
      ExitFields L pc (A7.proposed body.commit
        (NoPERawRecordError.reference T pre last raw (i+1)).mid) c (Stack.encode word) →
      ∀ t : ℕ, let y := liftVec (r.output (i+t))
               let C := (Machine.step M)^[t] (initial q₀ word)
               Frame L A C y (allowance γ t) (dyadic (rowBits a n (i+t+1)+guard)) ∧
               allowance γ t ≤ TargetRow.margin m ∧
               (1/8 ≤ read y (L.slot .accept) ↔ C.state ∈ A) := by
  intro bs last pre model guard
  obtain ⟨G,Λ,hG,hΛ,select⟩ :=
    native_rows W pc q₀ distinct M body ports A hp eps K scalar heps hk μ hμ floor large T bit
  refine ⟨G,Λ,hG,hΛ,?_⟩
  intro D₀
  obtain ⟨a,b,γ,ρ,plan,all⟩ := select D₀
  refine ⟨a,b,γ,ρ,plan,?_⟩
  intro raw i r n word lo hi
  exact (all raw i lo hi).2

/-- Interface for a deployed simultaneous commit J. The equality is on
the full physical vector, even off the signed-pair subspace. It applies
to the evaluator's enumerated neurons as well as to the source FFN. -/
theorem deployed_residual (L : Layout p q s) (A : Finset (Fin q))
    (B : AttentionBlock.Parameters p H d w) (K : ℚ)
    (J : Matrix (Fin p) (Fin p) ℚ) (z : Phys p) :
    z + (lower (A7.terminal B K (A7.withCommit (A7.cleanup L A) J))).feedForward z =
      (K:ℝ) • pair (Groups.eval (A7.cleanup L A) (A7.proposed J z)) := by
  rw [lower_FFN,A7.terminal_residual,A7.withCommit_eval]
  rfl

theorem ExitFields.scale {pc : Fin s} {v : Vec p} {r : ℝ}
    (exit : ExitFields L pc v 1 r) {c : ℝ} (hc : 0 < c) :
    ExitFields L pc (c • v) c r := by
  refine ⟨by simp [exit.carrier],by simp [exit.left],by simp [exit.right],
    fun j => by simp [exit.dormant],by simp [exit.pulse],by simp [exit.flag],?_⟩
  intro j
  simp only [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hc]
  exact (mul_le_mul_of_nonneg_left (exit.box j) hc.le).trans_eq (mul_one _)

/-- Exact F.9 response of the very same FFN used at the numerical
terminal block. The loader fields are cleared by H, not required zero. -/
theorem ExitFields.commit {pc : Fin s} {v : Vec p} {c r : ℝ}
    (exit : ExitFields L pc v c r) (hc : 0 < c) (distinct : pc ≠ L.initFlag)
    (u : Fin q) (A : Finset (Fin q))
    (B : AttentionBlock.Parameters p H d w) (K : ℚ) :
    residual L pc u A B K (pair v) =
      (K:ℝ) • pair (targetValues L A u c 0 (c*r)) := by
  let x := qmul (install L pc u) v
  have car : x (L.slot .carrier) = c := by simp [x,install_eval,exit.carrier]
  have left : x (L.slot .left) = 0 := by simp [x,install_eval,exit.left]
  have right : x (L.slot .right) = c*r := by simp [x,install_eval,exit.right]
  have state (j) : x (L.slot (.control j)) = control c u j := by
    simp [x,install_eval,exit.dormant,exit.pulse,A7Platform.control]
  have ht : A7.controlSum L x = c := by simp [A7.controlSum,state,A7Platform.control]
  have work (j) : |x (L.slot (.other j)) - (fixedBit L j:ℝ)*c| ≤ c := by
    by_cases hj : j = pc
    · subst j
      simpa [x,install_eval,fixedBit,distinct] using hc.le
    by_cases hf : j = L.initFlag
    · subst j
      simpa [x,install_eval,fixedBit,hj,exit.flag] using hc.le
    · simpa [x,install_eval,fixedBit,hj,hf] using exit.box j
  have h := A7.cleanup_target_plateaus L A u x (car.symm ▸ hc)
    (by rw [car,ht]; linarith)
    (fun j => by rw [car,state,sub_self,abs_zero]; positivity)
    (fun j => by rw [car]; exact (work j).trans_lt (by linarith))
  rw [car,left,right] at h
  rw [residual,A7.terminal_residual,A7.withCommit_eval,A7Half.half_pair]
  exact congrArg (fun y => (K:ℝ) • pair y) h

/-- Consume an actual paired physical hidden row at the entry of a
zero-mix writeback block. This fixes the C₂ reference input and keeps
the extra first-LN factor in its scale. -/
theorem ExitFields.first_ln {pc : Fin s} {v : Vec p} {r : ℝ}
    (exit : ExitFields L pc v 1 r) (hp : 0 < p) {eps : ℚ} (heps : 0 < eps)
    {x : Phys p} {κ : ℝ} (hκ : 0 < κ) (pairing : x = κ • pair v) :
    let c := Coconut.scale eps κ v
    0 < c ∧ layerNorm eps x = pair (c • v) ∧ ExitFields L pc (c • v) c r := by
  intro c
  have hc := scale_pos heps hκ v
  refine ⟨hc,?_,exit.scale hc⟩
  rw [pairing,layerNorm_pair hp,pair_smul]

/-- Choose padding before selecting the run. With this width the
list mapped by lower is literally a single CausalNetwork.Network,
including the installed terminal. -/
theorem common_width {M : Machine.Program q m} (D : SampleSlots.Layout p)
    (body : Body L P M) (pc : Fin s) (q₀ : Fin q) (A : Finset (Fin q))
    (hp : 0 < p) (eps K scalar : ℚ) (heps : 0 < eps)
    (fit : 2+body.width = p+p+A7.Gates q s) :
    let bs := timedNetwork D body hp eps K scalar heps
    let last := finalLayer L pc q₀ body.commit A (baseBlock D eps K heps) K
    ∃ B : AttentionBlock.Parameters p 2 p (2+body.width),
      lower B = last ∧ (bs ++ [B]).map lower = bs.map lower ++ [last] ∧
        (bs ++ [B]).length = body.rows.length+5 := by
  intro bs last
  have witness : ∃ B : AttentionBlock.Parameters p 2 p (2+body.width), lower B = last := by
    rw [fit]
    exact ⟨A7.terminal (baseBlock D eps K heps) K
      (A7.withCommit (A7.cleanup L A) (install L pc q₀ * body.commit)),rfl⟩
  obtain ⟨B,hB⟩ := witness
  refine ⟨B,hB,by simp [hB],?_⟩
  rw [List.length_append]
  exact timed_depth D body hp eps K scalar heps

section
open F6PhysicalDecodeEntry (Device Entry output frontSlot ctrl slot elapsed decode_to_handoff
  output_ports restore_error finalFrame cells offset_bound image_slot)
open ReturnSlots F4SameRunRecordConsumer
open RobustCodeStackDecode (symbol)

/-- An embedding of the decoder ports. The actual address of the exit
pulse comes from the device. No global PC is inferred from its local name. -/
structure DecoderSlots {F : ReturnSlots.Layout p} (T : Device F m)
    (L : A7.Layout p (nl F).base.states s) (pc : Fin s) : Prop where
  carrier : L.slot .carrier = DivisionConsumer.h F
  flag : L.slot (.other L.initFlag) = frontSlot F 6
  pulse : L.slot (.other pc) = slot T.ports (.pc .exit)
  left : L.slot .left = frontSlot F 22
  right : L.slot .right = frontSlot F 23
  control : ∀ j, L.slot (.control j) = ctrl F j
  accept : L.slot .accept = frontSlot F 21

variable {F : ReturnSlots.Layout p} {T : Device F m} {seed : Phys p} {n i k : ℕ}
  {raw : Fin n → Bool} {v : Vec p} {pc : Fin s}
  {loc : A7.Layout p (nl F).base.states s}

/-- F.8 itself supplies the stack, inactive target, PC and overwritten
cell bounds. Only the old registers not written by this decoder need
the source unit box; its general gain enclosure T.R is too coarse. -/
theorem decoded_exit (slots : DecoderSlots T loc pc)
    (E : Entry T seed raw i k v) (hk : 1 ≤ k) (hm : 2 ≤ m)
    (keep : ∀ j, (∀ b, slot T.ports b ≠ j) → |v j| ≤ 1) :
    let y := output T hm raw v k
    ExitFields loc pc y 1 (Stack.encode ((List.ofFn raw).map (symbol hm))) ∧
      y (loc.slot .accept) = 0 := by
  intro y
  obtain ⟨car,flag,left,right,_,_,_,_,_,onPC,dormant,acc,copy⟩ := output_ports E hm
  refine ⟨⟨by rw [slots.carrier]; exact car,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · rw [slots.left]; exact left
  · rw [slots.right,one_mul]; exact right
  · intro j; rw [slots.control]; exact dormant j
  · rw [slots.pulse]; exact (onPC.1 .exit).trans (if_pos rfl)
  · rw [slots.flag]; exact flag
  · intro j
    by_cases h : ∃ b, slot T.ports b = loc.slot (.other j)
    · obtain ⟨b,hb⟩ := h
      rw [← hb]
      unfold y F6PhysicalDecodeEntry.output
      rw [image_slot]
      cases b with
      | acc =>
        obtain ⟨lo,hi⟩ := (restore_error E hk).2.1
        exact (abs_of_nonneg lo).le.trans hi
      | off => exact offset_bound n
      | right =>
        have ss := Stack.encode_bounds ((List.ofFn raw).map (symbol hm))
        exact (abs_of_nonneg ss.1).le.trans (ss.2.trans ((Stack.cap_lt_half m).le.trans (by norm_num)))
      | pc j => by_cases e : j = F6PhysicalDecodeEntry.PC.exit <;> simp [cells,finalFrame,e]
      | clock | todo =>
        change |SeedCounter.code 0| ≤ 1
        have ss := Stack.encode_bounds (SeedCounter.word 0)
        exact (abs_of_nonneg ss.1).le.trans (ss.2.trans ((Stack.cap_lt_half _).le.trans (by norm_num)))
      | _ => norm_num [cells,finalFrame,SeedCounter.code]
    · push Not at h
      unfold y
      rw [copy _ h]
      exact keep _ h
  · rw [slots.accept]; exact acc

/-- The exact hidden at the decoder's true exit yields the F.9 first
normalization and the full installed residual on that input. This is
not an equality of a decoder-only cache and a deployed cache. -/
theorem decoded_terminal (slots : DecoderSlots T loc pc) (distinct : pc ≠ loc.initFlag)
    (E : Entry T seed raw i k v) (hn : 0 < n) (hk : 1 ≤ k) (hm : 2 ≤ m)
    (keep : ∀ j, (∀ b, slot T.ports b ≠ j) → |v j| ≤ 1)
    (B : AttentionBlock.Parameters p H d w) (K : ℚ)
    (u : Fin (nl F).base.states) (A : Finset (Fin (nl F).base.states)) :
    let x := (T.state seed raw (i+elapsed k n)).hidden
    let r := Stack.encode ((List.ofFn raw).map (symbol hm))
    ∃ a : ℝ, ∃ ref : Vec p, 0 < a ∧ layerNorm B.eps x = pair ref ∧
      ExitFields loc pc ref a r ∧
      residual loc pc u A B K (layerNorm B.eps x) =
        (K:ℝ) • pair (targetValues loc A u a 0 (a*r)) := by
  intro x r
  obtain ⟨κ,hκ,hidden⟩ := (decode_to_handoff E hn hk hm).1
  obtain ⟨exit,_⟩ := decoded_exit slots E hk hm keep
  obtain ⟨pos,mid,fields⟩ := exit.first_ln B.physical_pos B.eps_pos hκ hidden
  refine ⟨_,_,pos,mid,fields,?_⟩
  rw [mid]
  exact fields.commit pos distinct u A B K

end

/-- Wiring to the one-state demonstration layout. Its local PC1 at
the cleanup boundary is not the deployed program's global offset 1. -/
structure DemoSlots (d : ℕ) (L : Layout (C7R9Network.width d) 1 s) (pc : Fin s) : Prop where
  carrier : L.slot .carrier = C7R9FullLayout.fixedSlot d 0
  flag : L.slot (.other L.initFlag) = C7R9FullLayout.fixedSlot d 6
  pulse : L.slot (.other pc) = C7R9FullLayout.control d 1
  left : L.slot .left = C7R9FullLayout.targetLeft d
  right : L.slot .right = C7R9FullLayout.targetRight d
  control : ∀ j, L.slot (.control j) = C7R9FullLayout.targetState d j
  accept : L.slot .accept = C7R9FullLayout.accept d

open PostC7BudgetSetup.BudgetTape (cleared cleared_target cleared_data cleared_pc)
open C7R9Tap (base)

set_option maxRecDepth 8000 in
theorem demo_exit {d : ℕ} {L : Layout (C7R9Network.width d) 1 s} {pc : Fin s}
    (slots : DemoSlots d L pc) (v : Vec 13) (unit : v 10 = 1)
    (box : ∀ j, C7R9ReadyLayout.packet d v j ∈ Set.Icc (0:ℝ) 1) :
    let x := C7R9Network.stored d (cleared d v) 0
    ExitFields L pc x 1 0 ∧ x (L.slot .accept) = 0 ∧ pc ≠ L.initFlag := by
  intro x
  have read (j) : x (C7R9FullLayout.lift d j) = cleared d v j :=
    C7R9Network.lower _ _ _
  have h (j : Fin (base d)) : |cleared d v j| ≤ 1 := by
    by_cases high : 34 ≤ j.val
    · rw [cleared_data d v j high]; norm_num
    unfold cleared
    split
    · norm_num
    split
    · norm_num
    rw [abs_of_nonneg (box j).1]
    exact (box j).2
  have bound : ∀ j, |x j| ≤ 1 := by
    unfold x
    rw [C7R9Network.no_scratch]
    intro j
    refine Fin.addCases (m := base d) (n := C7R9FullLayout.extra d) (fun k => ?_) (fun k => ?_) j
    · rw [Fin.append_left]; exact h k
    · rw [Fin.append_right]; simp
  have ports := cleared_target d v
  refine ⟨⟨?_,?_,?_,?_,?_,?_,fun j => bound _⟩,?_,?_⟩
  · rw [slots.carrier,C7R9FullLayout.fixedSlot,read]; exact unit
  · rw [slots.left,C7R9FullLayout.targetLeft,read]; exact ports.2.1
  · rw [slots.right,C7R9FullLayout.targetRight,read,one_mul]; exact ports.2.2.1
  · intro j
    rw [slots.control,C7R9FullLayout.targetState,read]; exact ports.2.2.2 j
  · rw [slots.pulse,C7R9FullLayout.control,read,cleared_pc]; simp
  · rw [slots.flag,C7R9FullLayout.fixedSlot,read]; exact unit
  · rw [slots.accept,C7R9FullLayout.accept,read]; exact ports.1
  · intro eq
    have e := slots.pulse.symm.trans ((congrArg (fun j => L.slot (.other j)) eq).trans slots.flag)
    exact (by decide : (26:ℕ) ≠ 6) (congrArg Fin.val e)


set_option maxRecDepth 8500 in
/-- Feed the At witness exported by empty_cleanup_time (or the empty
projection of BudgetTape.from_empty_kv) directly to the terminal.
Here t+3 still belongs to the demonstration net. We do not identify
its history with any later, extended deployment. -/
theorem empty_terminal {b r a t : ℕ} {eps gain : ℚ} {hp : 0 < eps}
    {demo : C7R9Network.Program b r a} {fs : List (List Bool)} (hf : fs.length = 6)
    {seed : Phys (C7R9Network.width b)} {raw : Fin 0 → Bool}
    (d₁ : Bool) (v z : List Bool)
    (atExit : C7R9Network.At demo eps gain hp fs seed raw (t+3)
      (cleared b (C7R9Tap.data 0 fs hf d₁ v z)) 0)
    {L : Layout (C7R9Network.width b) 1 s} {pc : Fin s}
    (slots : DemoSlots b L pc)
    (B : AttentionBlock.Parameters (C7R9Network.width b) H d w)
    (u : Fin 1) (A : Finset (Fin 1)) :
    let x := (C7R9Network.run demo eps gain hp fs seed raw (t+3)).hidden
    ∃ c : ℝ, ∃ ref : Vec (C7R9Network.width b), 0 < c ∧
      layerNorm B.eps x = pair ref ∧ ExitFields L pc ref c 0 ∧
      residual L pc u A B gain (layerNorm B.eps x) =
        (gain:ℝ) • pair (targetValues L A u c 0 0) := by
  intro x
  obtain ⟨κ,hκ,hidden⟩ := atExit
  obtain ⟨exit,_,distinct⟩ := demo_exit slots (C7R9Tap.data 0 fs hf d₁ v z) rfl
    (C7R9Tap.entry b 0 fs hf d₁ v z).bounded
  obtain ⟨pos,mid,fields⟩ := exit.first_ln B.physical_pos B.eps_pos hκ hidden
  refine ⟨_,_,pos,mid,fields,?_⟩
  rw [mid]
  simpa only [mul_zero] using fields.commit pos distinct u A B gain

theorem installed_merge (L : Layout p q s) (pc : Fin s) (q₀ : Fin q)
    (A : Finset (Fin q)) (B : AttentionBlock.Parameters p H d w) (K : ℚ)
    {r : ℕ} (g : Groups.Group p r) (linear : g.D = 0) (z : Phys p) :
    z + (lower (A7.terminal B K
      (A7.withCommit (A7.cleanup L A) (install L pc q₀ * g.A)))).feedForward z =
    residual L pc q₀ A B K (pair (Groups.eval g (A7Half.half z))) := by
  have eq (x : Vec p) : Groups.eval g x = qmul g.A x := by
    funext i
    simp [Groups.eval,source,linear,qmul]
  rw [deployed_residual,A7.proposed,merge_eval,eq,residual,A7.terminal_residual,
    A7.withCommit_eval,A7Half.half_pair]

/-- On the exact pre-handoff path the caller only needs the uninstalled
merge outputs at the live addresses. The terminal's full input may be
unpaired. A separate proof must still establish that the loader reaches
these addresses in this model. -/
theorem merge_loading (L : Layout p q s) (pc : Fin s) (q₀ : Fin q)
    (A : Finset (Fin q)) (B : AttentionBlock.Parameters p H d w) (K : ℚ)
    (Q : Matrix (Fin p) (Fin p) ℚ) (z : Phys p)
    (hc : 0 ≤ A7.proposed Q z (L.slot .carrier))
    (hw : A7.proposed Q z (L.slot (.other pc)) = 0)
    (hχ : ∀ j, A7.proposed Q z (L.slot (.control j)) = 0)
    (ha : A7.proposed Q z (L.slot .accept) = 0) :
    z + (lower (A7.terminal B K
      (A7.withCommit (A7.cleanup L A) (install L pc q₀ * Q)))).feedForward z =
      (K:ℝ) • pair (A7.proposed Q z) := by
  have keep : qmul (install L pc q₀) (A7.proposed Q z) = A7.proposed Q z := by
    funext i
    by_cases e : i = L.slot (.other pc)
    · subst i
      simp [install_eval,hw]
    · simp [install_eval,e,hw]
  rw [deployed_residual,A7.proposed,merge_eval,← A7.proposed,keep,
    A7.cleanup_loading L A _ hc hχ ha]

/-- The fixed rational stack and its physical source agree on the
whole interface required for the exact prefill and feedback bridge. -/
def compatible : NoPEExactPathBridge.Compatible
    (lower : AttentionBlock.Parameters p H d w → Layer (Fin p ⊕ Fin p)) where
  index := fun _ => Equiv.refl _
  width := fun _ _ => rfl
  Q := fun _ _ _ => rfl
  KVeq := fun _ _ _ => rfl
  mix := lower_mix
  ffn := lower_FFN
  eps := fun _ => rfl

section
open NoPEExactPathBridge (stateAt stream terminalMid state_input state_step state_history
  terminalMid_zero last_mid_zero)

theorem end_output {i : ℕ} (B : AttentionBlock.Parameters p H d w)
    (bs : Network p H d w) (k : Caches (bs ++ [B]) i) (x : Phys p) :
    (pass (bs ++ [B]) k x).1 =
      let z := terminalMid B bs k x
      layerNorm B.eps (z + (lower B).feedForward z) := by
  induction bs generalizing x with
  | nil =>
    dsimp only
    rw [lower_FFN]
    rfl
  | cons b bs ih => exact ih k.2 (AttentionBlock.step b k.1 x).1

/-- A physical input to the final FFN on the old exact loader. -/
def mergeInput (T : Alphabet (Fin p ⊕ Fin p)) (bs : Network p H d w)
    (B : AttentionBlock.Parameters p H d w) (raw : List Bool) (i : ℕ) :=
  terminalMid B bs (stateAt T (bs ++ [B]) raw i).caches (stream T (bs ++ [B]) raw i)

/-- Pre-exit facts about the actual projected addresses. -/
structure Quiet (L : Layout p q s) (pc : Fin s) (v : Vec p) : Prop where
  carrier : 0 ≤ v (L.slot .carrier)
  off : v (L.slot (.other pc)) = 0
  dormant : ∀ j, v (L.slot (.control j)) = 0
  accept : v (L.slot .accept) = 0

/-- Replace the linear merge by the installed full-residual FFN. The
equality of the two *exact* input prefixes is derived from BOS. Neither
the old terminal cache nor an old numerical suffix is reused. -/
theorem transport_merge {w' : ℕ} (L : Layout p q s) (pc : Fin s) (q₀ : Fin q)
    (A : Finset (Fin q)) (K : ℚ) (Q : Matrix (Fin p) (Fin p) ℚ)
    (T : Alphabet (Fin p ⊕ Fin p)) (bs : Network p H d w)
    (B : AttentionBlock.Parameters p H d w')
    (old new : AttentionBlock.Parameters p H d w)
    (actual : lower new = finalLayer L pc q₀ Q A B K)
    (hz : ∀ x, (lower old).mix x = 0)
    (hn : ∀ x, (lower new).mix x = 0)
    (same : new.eps = old.eps)
    (raw : List Bool) (I : ℕ)
    (live : ∀ i < I, let z := mergeInput T bs old raw i
      Quiet L pc (A7.proposed Q z) ∧
      z + (lower old).feedForward z = (K:ℝ) • pair (A7.proposed Q z)) :
    let oldNet := bs ++ [old]
    let newNet := bs ++ [new]
    (∀ i ≤ I, (stateAt T newNet raw i).hidden = (stateAt T oldNet raw i).hidden) ∧
    (∀ i ≤ I, stream T newNet raw i = stream T oldNet raw i) ∧
    (NoPERawRecordError.reference T (bs.map lower) (finalLayer L pc q₀ Q A B K)
      raw (I+1)).mid = mergeInput T bs old raw I := by
  intro oldNet newNet
  have input (i) (h : (stateAt T newNet raw i).hidden = (stateAt T oldNet raw i).hidden) :
      stream T newNet raw i = stream T oldNet raw i := by
    rw [← state_input,← state_input,h]
  have mid (i : ℕ) (h : ∀ j ≤ i, (stateAt T newNet raw j).hidden =
      (stateAt T oldNet raw j).hidden) :
      mergeInput T bs new raw i = mergeInput T bs old raw i := by
    have past : CausalNetwork.history bs (stream T newNet raw) i =
        CausalNetwork.history bs (stream T oldNet raw) i :=
      history_causal _ _ _ _ fun j hj => input j (h j hj.le)
    unfold mergeInput
    rw [state_history,state_history,terminalMid_zero compatible new bs _ i hn,
      terminalMid_zero compatible old bs _ i hz,same,past,input i (h i le_rfl)]
  have chain (i : ℕ) (hi : i ≤ I) : ∀ j ≤ i,
      (stateAt T newNet raw j).hidden = (stateAt T oldNet raw j).hidden := by
    induction i with
    | zero =>
      intro j hj
      obtain rfl : j = 0 := by omega
      rfl
    | succ i ih =>
      intro j hj
      have prev := ih (by omega)
      by_cases le : j ≤ i
      · exact prev j le
      obtain rfl : j = i+1 := by omega
      obtain ⟨qs,original⟩ := live i hi
      have replace : let z := mergeInput T bs old raw i
          z + (lower new).feedForward z = z + (lower old).feedForward z := by
        intro z
        rw [actual,original]
        exact merge_loading L pc q₀ A B K Q z qs.carrier qs.off qs.dormant qs.accept
      unfold newNet oldNet
      rw [state_step,state_step]
      dsimp only
      rw [end_output,end_output]
      change layerNorm new.eps (mergeInput T bs new raw i +
          (lower new).feedForward (mergeInput T bs new raw i)) =
        layerNorm old.eps (mergeInput T bs old raw i +
          (lower old).feedForward (mergeInput T bs old raw i))
      rw [mid i prev,replace,same]
  have done := chain I le_rfl
  refine ⟨done,fun j hj => input j (done j hj),?_⟩
  rw [← actual,NoPEExactPathBridge.last_mid_eq compatible]
  exact mid I done

end

/-- The original, pre-installation G.2 merge only has to agree on
paired inputs along the exact loader trajectory. Its zero projection
does not discard the physical KV written by the heads. -/
theorem old_merge (hp : 0 < p) (hh : 0 < H) (eps K : ℚ) (heps : 0 < eps)
    (heads : Fin H → Head p d) (g : Groups.Group p w) (linear : g.D = 0)
    (z : Phys p) (hz : ∃ v, z = pair v) :
    let old := MultiHeadPhysical.block hp hh eps K heps heads g
    z + (lower old).feedForward z = (K:ℝ) • pair (A7.proposed g.A z) := by
  intro old
  obtain ⟨v,rfl⟩ := hz
  have eq : AttentionBlock.feedForward old (pair v) = ffn K g.A g.C g.D (pair v) := by
    simp [AttentionBlock.feedForward,old,MultiHeadPhysical.block,ffn]
    rfl
  rw [lower_FFN,eq,residual_ffn_pair,pair_smul,A7.proposed,A7Half.half_pair]
  have lin : source g.A g.C g.D v = qmul g.A v := by
    funext i
    simp [source,linear,qmul]
  rw [lin]


/-- This zero is about the ideal loading row, not the rounded row. -/
theorem Quiet.output_zero {L : Layout p q s} {pc : Fin s}
    {v : Vec p} (h : Quiet L pc v) (eps K : ℚ) (hp : 0 < p) :
    read (layerNorm eps ((K:ℝ) • pair v)) (L.slot .accept) = 0 := by
  rw [layerNorm_pair hp]
  simp [read,h.accept]

/-- Build the new terminal, rerun its own numerical evaluator from
the raw word, and identify the pre-exit and exit inputs by exact
transport only. The remaining caller obligations concern the loader
circuit and its exact pre-exit and exit fields, never a numerical row. -/
theorem installed_readout [Nonempty (Fin p ⊕ Fin p)] (W : Wiring L D P)
    (pc : Fin s) (q₀ : Fin q) (distinct : pc ≠ L.initFlag)
    (M : Machine.Program q m) (body : Body L P M) (ports : ClockPorts L D)
    (A : Finset (Fin q))
    (hp : 0 < p) (eps K scalar : ℚ) (heps : 0 < eps)
    (hk : ScaleBounds.gain eps ≤ K) (μ : ℝ) (hμ : 0 < μ)
    (floor : μ ≤ targetFloor D body eps) (large : (eps:ℝ) ≤ ((K:ℝ)*μ)^2)
    (T : Alphabet (Fin p ⊕ Fin p)) (bit : Bool → Fin m)
    (fit : 2+body.width = p+p+A7.Gates q s)
    (heads : Fin 2 → Head p p) (g : Groups.Group p (2+body.width))
    (linear : g.D = 0) (matchA : g.A = body.commit) :
    let old := MultiHeadPhysical.block hp (by decide : 0 < 2) eps K heps heads g
    let bs := timedNetwork D body hp eps K scalar heps
    let last := finalLayer L pc q₀ body.commit A (baseBlock D eps K heps) K
    let pre := bs.map lower
    let model := pre ++ [last]
    let guard := storeBits (radiusQ T) model
    ∃ new : AttentionBlock.Parameters p 2 p (2+body.width),
      lower new = last ∧ (bs ++ [new]).map lower = model ∧
      (bs ++ [new]).length = body.rows.length+5 ∧
    ∃ G Λ : ℝ, 1 ≤ G ∧ 1 ≤ Λ ∧ ∀ D₀ : ℕ,
      ∃ a b γ ρ, Precision m D₀ a b q Λ (mergeGain L pc q₀ body.commit) μ (max Λ G) G γ ρ eps K ∧
      ∀ (raw : List Bool) (i : ℕ),
      let r := run T model a raw
      let n := raw.length
      let word := raw.map bit
      n+2 ≤ i+1 → i+1 ≤ n+2+D₀*(n+1)^8 →
      (∀ j < i, let z := mergeInput T bs old raw j
        Quiet L pc (A7.proposed body.commit z) ∧
        ∃ v, z = pair v) →
      ∀ c : ℝ, μ ≤ c →
      ExitFields L pc (A7.proposed body.commit (mergeInput T bs old raw i))
        c (Stack.encode word) →
      (∀ j < i, |read (liftVec (r.output j)) (L.slot .accept)| ≤ 1/16) ∧
      ∀ t : ℕ, let y := liftVec (r.output (i+t))
               let C := (Machine.step M)^[t] (initial q₀ word)
               Frame L A C y (allowance γ t) (dyadic (rowBits a n (i+t+1)+guard)) ∧
               allowance γ t ≤ TargetRow.margin m ∧
               (1/8 ≤ read y (L.slot .accept) ↔ C.state ∈ A) := by
  intro old bs last pre model guard
  obtain ⟨new,actual,model_eq,depth⟩ := common_width D body pc q₀ A hp eps K scalar heps fit
  have hz : ∀ x, (lower old).mix x = 0 := by
    intro x
    erw [lower_mix old x]
    funext i
    simp [AttentionBlock.mix,old,MultiHeadPhysical.block,qmul]
  have hn : ∀ x, (lower new).mix x = 0 := by
    rw [actual]
    exact final_zero_mix L pc q₀ body.commit A D eps K heps
  have eps_eq : new.eps = old.eps := by
    exact congrArg T7FirstLower.Layer.eps actual
  obtain ⟨G,Λ,hG,hΛ,select⟩ :=
    native_rows W pc q₀ distinct M body ports A hp eps K scalar heps hk μ hμ floor large T bit
  refine ⟨new,actual,model_eq,depth,G,Λ,hG,hΛ,?_⟩
  intro D₀
  obtain ⟨a,b,γ,ρ,plan,all⟩ := select D₀
  refine ⟨a,b,γ,ρ,plan,?_⟩
  intro raw i r n word lo hi live c hc exit
  have before (j : ℕ) (hj : j < i) :
      let z := mergeInput T bs old raw j
      Quiet L pc (A7.proposed body.commit z) ∧
        z + (lower old).feedForward z = (K:ℝ) • pair (A7.proposed body.commit z) := by
    intro z
    refine ⟨(live j hj).1,?_⟩
    rw [← matchA]
    exact old_merge hp (by decide : 0 < 2) eps K heps heads g linear z (live j hj).2
  have agreed := transport_merge L pc q₀ A K body.commit T bs (baseBlock D eps K heps)
    old new actual hz hn eps_eq raw i before
  have early (j : ℕ) (hj : j < i) :
      |read (liftVec (r.output j)) (L.slot .accept)| ≤ 1/16 := by
    let z := mergeInput T bs old raw j
    have silent : read (NoPEExactPathBridge.stateAt T (bs ++ [old]) raw (j+1)).hidden
        (L.slot .accept) = 0 := by
      rw [NoPEExactPathBridge.state_step]
      dsimp only
      rw [end_output]
      change read (layerNorm old.eps (z + (lower old).feedForward z)) _ = _
      rw [(before j hj).2]
      exact (before j hj).1.output_zero _ _ hp
    have eq0 : read (NoPERawRecordError.reference T pre last raw (j+1)).hidden
        (L.slot .accept) = 0 := by
      unfold last pre
      rw [← actual,(NoPEExactPathBridge.reference_eq compatible new T bs raw (j+1)).1,
        agreed.1 (j+1) hj]
      exact silent
    have err := (all raw i lo hi).1 j hj (.inl (L.slot .accept))
    change |read (liftVec (r.output j)) (L.slot .accept) -
      read (NoPERawRecordError.reference T pre last raw (j+1)).hidden (L.slot .accept)| ≤ 1/16 at err
    rwa [eq0,sub_zero] at err
  refine ⟨early,?_⟩
  apply (all raw i lo hi).2 c hc
  rw [agreed.2.2]
  exact exit

/-- Build the new terminal, rerun its own numerical evaluator from
the raw word, and identify the pre-exit and exit inputs by exact
transport only. The remaining caller obligations concern the loader
circuit and its exact pre-exit and exit fields, never a numerical row. -/
theorem installed_suffix [Nonempty (Fin p ⊕ Fin p)] (W : Wiring L D P)
    (pc : Fin s) (q₀ : Fin q) (distinct : pc ≠ L.initFlag)
    (M : Machine.Program q m) (body : Body L P M) (ports : ClockPorts L D)
    (A : Finset (Fin q))
    (hp : 0 < p) (eps K scalar : ℚ) (heps : 0 < eps)
    (hk : ScaleBounds.gain eps ≤ K) (μ : ℝ) (hμ : 0 < μ)
    (floor : μ ≤ targetFloor D body eps) (large : (eps:ℝ) ≤ ((K:ℝ)*μ)^2)
    (T : Alphabet (Fin p ⊕ Fin p)) (bit : Bool → Fin m)
    (fit : 2+body.width = p+p+A7.Gates q s)
    (heads : Fin 2 → Head p p) (g : Groups.Group p (2+body.width))
    (linear : g.D = 0) (matchA : g.A = body.commit) :
    let old := MultiHeadPhysical.block hp (by decide : 0 < 2) eps K heps heads g
    let bs := timedNetwork D body hp eps K scalar heps
    let last := finalLayer L pc q₀ body.commit A (baseBlock D eps K heps) K
    let pre := bs.map lower
    let model := pre ++ [last]
    let guard := storeBits (radiusQ T) model
    ∃ new : AttentionBlock.Parameters p 2 p (2+body.width),
      lower new = last ∧ (bs ++ [new]).map lower = model ∧
      (bs ++ [new]).length = body.rows.length+5 ∧
    ∃ G Λ : ℝ, 1 ≤ G ∧ 1 ≤ Λ ∧ ∀ D₀ : ℕ,
      ∃ a b γ ρ, Precision m D₀ a b q Λ (mergeGain L pc q₀ body.commit) μ (max Λ G) G γ ρ eps K ∧
      ∀ (raw : List Bool) (i : ℕ),
      let r := run T model a raw
      let n := raw.length
      let word := raw.map bit
      n+2 ≤ i+1 → i+1 ≤ n+2+D₀*(n+1)^8 →
      (∀ j < i, let z := mergeInput T bs old raw j
        Quiet L pc (A7.proposed body.commit z) ∧
        ∃ v, z = pair v) →
      ∀ c : ℝ, μ ≤ c →
      ExitFields L pc (A7.proposed body.commit (mergeInput T bs old raw i))
        c (Stack.encode word) →
      ∀ t : ℕ, let y := liftVec (r.output (i+t))
               let C := (Machine.step M)^[t] (initial q₀ word)
               Frame L A C y (allowance γ t) (dyadic (rowBits a n (i+t+1)+guard)) ∧
               allowance γ t ≤ TargetRow.margin m ∧
               (1/8 ≤ read y (L.slot .accept) ↔ C.state ∈ A) := by
  intro old bs last pre model guard
  obtain ⟨new,actual,model_eq,depth,G,Λ,hG,hΛ,select⟩ :=
    installed_readout W pc q₀ distinct M body ports A hp eps K scalar heps hk μ hμ floor large T bit
      fit heads g linear matchA
  refine ⟨new,actual,model_eq,depth,G,Λ,hG,hΛ,?_⟩
  intro D₀
  obtain ⟨a,b,γ,ρ,plan,all⟩ := select D₀
  refine ⟨a,b,γ,ρ,plan,?_⟩
  intro raw i r n word lo hi live c hc exit
  exact (all raw i lo hi live c hc exit).2

section
open C7FixedTrialToRecords
open ConstantParserPrefixCost (parserTicks)
open C7R7BinaryPublish (rawWidth nativeBody radius)
open C7R6Recirculate (ports)
open PostC7BudgetSetup
set_option maxRecDepth 8500
set_option maxHeartbeats 1100000
set_option quotPrecheck false

variable {q' k : ℕ} (prog : C7R6StackTable.Program q' 2 k) (st : Fin q') (pin pout : Fin k)
local notation "engine" => nativeBody prog st pin pout
local notation "rows0" => C7R8Retire.rows engine radius

/-- Empty-word entry of the actual demonstration program. It gets its
own t+3 witness from the prompt, before evaluation of the terminal. -/
def EmptyPrompt : Prop :=
  ∀ (m : ℕ) (room : BudgetTape.Room (rawWidth q' k m+4)) (P : G5SharpLoadTime.Program)
      (eps gain : ℚ) (hp : 0 < eps) (_ : 0 < gain)
      (seed : Phys (C7R9Network.width (rawWidth q' k m+4))) (raw : Fin 0 → Bool),
    let rs := BudgetTape.suffix (BudgetTape.place (rawWidth q' k m+4) room)
    let net := C7R9Handoff.program (ports engine) rows0 m rs
    let x := (C7R9Network.run net eps gain hp P.payloads seed raw (parserTicks P.payloads+3)).hidden
    C7R9Network.History net eps gain hp P.payloads seed raw ∧
      ∀ {s : ℕ} {L : Layout (C7R9Network.width (rawWidth q' k m+4)) 1 s} {pc : Fin s},
        DemoSlots (rawWidth q' k m+4) L pc →
        ∀ {H d w : ℕ} (B : AttentionBlock.Parameters (C7R9Network.width (rawWidth q' k m+4)) H d w)
          (u : Fin 1) (A : Finset (Fin 1)),
          ∃ c : ℝ, ∃ ref : Vec (C7R9Network.width (rawWidth q' k m+4)), 0 < c ∧
            layerNorm B.eps x = pair ref ∧ ExitFields L pc ref c 0 ∧
            residual L pc u A B gain (layerNorm B.eps x) =
              (gain:ℝ) • pair (targetValues L A u c 0 0)

private theorem bind_empty (checked : BudgetTape.FromPrompt prog st pin pout) :
    EmptyPrompt prog st pin pout := by
  intro m room P eps gain hp hK seed raw rs net x
  obtain ⟨t,b,c,v,z,del,short,_,entry,_⟩ := checked m room P eps gain hp hK seed 0 raw
  have here := entry rfl
  rw [short (by decide)] at here
  refine ⟨del.history,?_⟩
  intro s L pc slots H d w B u A
  exact empty_terminal (t := parserTicks P.payloads) (fs := P.payloads) rfl b v (c::z) here slots B u A

theorem empty_from_prompt : EmptyPrompt C7R6ThresholdProgram.program C7R7ThresholdNative.entry
    C7R7ThresholdNative.inputPort C7R7ThresholdNative.outputPort :=
  bind_empty _ _ _ _ BudgetTape.from_empty_kv

end

section
open RobustCodeStackDecode (symbol)

/-- The original tape compilation starts at the very configuration
stored in the F.9 frame. Its time zero is included. -/
theorem source_time (M : TapeMachine.Program q m) (hm : 2 ≤ m)
    (q₀ : Fin q) (w : List Bool) (t : ℕ) :
    MachineScale.configurations (TapeMachine.compile M) ⟨q₀, [], w.map (symbol hm)⟩ t =
      (Machine.step (TapeMachine.compile M))^[t] (initial q₀ (w.map (symbol hm))) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [MachineScale.configurations,ih,Function.iterate_succ_apply']

/-- The first observation s=0 is EOS. The handoff occurs at s=i-(n+1).
Each later observation is at exactly that offset plus a machine time. -/
theorem observation_clock {n i s : ℕ} (hi : n+2 ≤ i+1) :
    (s < i-(n+1) ↔ n+1+s < i) ∧
      (∀ t : ℕ, n+1+(i-(n+1)+t) = i+t) ∧
      (i-(n+1) ≤ s → n+1+s = i+(s-(i-(n+1)))) := by
  exact ⟨by omega,fun _ => by omega,fun _ => by omega⟩

/-- The exact source-machine step at time t is read from position i+t
of this same output sequence. This includes t=0 and the empty word. -/
theorem source_readout (M : TapeMachine.Program q m) (hm : 2 ≤ m) (q₀ : Fin q)
    (A : Finset (Fin q)) (raw : List Bool) {i t : ℕ} {e unit : ℝ}
    (out : ℕ → (Fin p ⊕ Fin p) → ℚ)
    (fr : Frame L A ((Machine.step (TapeMachine.compile M))^[t]
      (initial q₀ (raw.map (symbol hm)))) (liftVec (out (i+t))) e unit) :
    1/8 ≤ read (liftVec (out (i+t))) (L.slot .accept) ↔
      (MachineScale.configurations (TapeMachine.compile M)
        ⟨q₀, [], raw.map (symbol hm)⟩ t).state ∈ A := by
  rw [source_time]
  exact fr.readout.2.2

end

section
open G2TerminalTransport (Silent Through prefixRows commit promptZ feedbackZ Selected
  inclusive_value afterRead commit_D extend_active)
open C7DeployedLayout (Fits entrySlot targetAt)
open C7R9Network (Program)
set_option maxRecDepth 8500
set_option maxHeartbeats 1400000
set_option quotPrecheck false

/-- The wire after the analog region is reserved for the one-shot
installation proposal. It is not a decoder-local program counter. -/
structure DeployedSlots (N : NoPELayout.Layout p) (L : Layout p q s) (pc : Fin s) : Prop where
  carrier : L.slot .carrier = Initialization.slot N.base 0
  control : ∀ j, ∃ i, L.slot (.control j) = targetAt N i
  accept : L.slot .accept = entrySlot N 21
  flag : L.slot (.other L.initFlag) = entrySlot N 6
  pulse : (L.slot (.other pc)).val = NoPELayout.workStart N

variable {N : NoPELayout.Layout p} {pc : Fin s}

theorem DeployedSlots.distinct (slots : DeployedSlots N L pc) : pc ≠ L.initFlag := by
  intro same
  have bad := slots.pulse
  rw [same,slots.flag] at bad
  change 6 = NoPELayout.workStart N at bad
  unfold NoPELayout.workStart NoPELayout.analogStart NoPELayout.shadowStart
    NoPELayout.digitalStart Initialization.constant at bad
  have := N.analog_ge
  omega

/-- The physical action of the unmodified H after the linear proposal,
and of H with the joint installation if the pulse is still off. -/
def LoadingWrite (L : Layout p q s) (pc : Fin s) (q₀ : Fin q) (A : Finset (Fin q))
    (B : AttentionBlock.Parameters p H d w) (K : ℚ) (J : Matrix (Fin p) (Fin p) ℚ)
    (z : Phys p) : Prop :=
  (z + (lower (A7.terminal B K (A7.withCommit (A7.cleanup L A) J))).feedForward z =
    (K:ℝ) • pair (A7.proposed J z)) ∧
  (A7.proposed J z (L.slot (.other pc)) = 0 →
    Quiet L pc (A7.proposed J z) ∧
    z + (finalLayer L pc q₀ J A B K).feedForward z = (K:ℝ) • pair (A7.proposed J z))

theorem DeployedSlots.write (slots : DeployedSlots N L pc) (q₀ : Fin q) (A : Finset (Fin q))
    (B : AttentionBlock.Parameters p H d w) (K : ℚ) (J : Matrix (Fin p) (Fin p) ℚ)
    (z : Phys p) (quiet : Silent N (G2TerminalTransport.proposed J z)) :
    LoadingWrite L pc q₀ A B K J z := by
  have hc : 0 ≤ A7.proposed J z (L.slot .carrier) := by
    rw [slots.carrier]
    exact quiet.1
  have ha : A7.proposed J z (L.slot .accept) = 0 := by
    rw [slots.accept]
    exact quiet.2.2
  have hχ (j) : A7.proposed J z (L.slot (.control j)) = 0 := by
    obtain ⟨i,h⟩ := slots.control j
    rw [h]
    exact quiet.2.1 i
  constructor
  · rw [lower_FFN]
    exact A7.terminal_loading L A B K J z hc hχ ha
  · intro off
    exact ⟨⟨hc,off,hχ,ha⟩,merge_loading L pc q₀ A B K J z hc off hχ ha⟩

variable {r h n : ℕ} {fit : Fits d N} {pr : Program d r h} {seed : Phys p}
  {fs : List (List Bool)} {raw : Fin n → Bool} {eps K : ℚ} {hp : 0 < eps}
local notation "frontG" => prefixRows fit pr
local notation "lastG" => commit fit pr
local notation "zPr" => promptZ N frontG lastG eps K hp fs seed raw
local notation "zFb" => feedbackZ N frontG lastG eps K hp fs seed raw
local notation "blk" => C7R3ReaderPrefix.compute N eps K hp lastG

/-- Includes BOS, each data token and EOS. Row j of the second part
is the actual feedback pass with absolute zero-based index n+2+j. -/
def LoadingWindow (L : Layout p q s) (pc : Fin s) (q₀ : Fin q) (A : Finset (Fin q))
    (fit : Fits d N) (pr : Program d r h) (eps K : ℚ) (hp : 0 < eps) (fs : List (List Bool))
    (seed : Phys p) (raw : Fin n → Bool) (k : ℕ) : Prop :=
  let gs := prefixRows fit pr
  let g := commit fit pr
  let B := C7R3ReaderPrefix.compute N eps K hp g
  Through fit pr eps K hp fs seed raw k ∧
  (∀ i, LoadingWrite L pc q₀ A B K g.A (promptZ N gs g eps K hp fs seed raw i)) ∧
  (∀ j < k, LoadingWrite L pc q₀ A B K g.A (feedbackZ N gs g eps K hp fs seed raw j))

theorem loading_window (slots : DeployedSlots N L pc) (q₀ : Fin q) (A : Finset (Fin q))
    {k : ℕ} (trace : Through fit pr eps K hp fs seed raw k) :
    LoadingWindow L pc q₀ A fit pr eps K hp fs seed raw k :=
  ⟨trace,fun i => slots.write q₀ A blk K (lastG).A (zPr i) (trace.prompt i),
    fun j hj => slots.write q₀ A blk K (lastG).A (zFb j) (trace.feedback j hj)⟩

/-- The same two-reader result is evaluated on its own inclusive
cache. No clock-idle hypothesis is used. -/
theorem inclusive_write (slots : DeployedSlots N L pc) (q₀ : Fin q) (A : Finset (Fin q))
    {k : ℕ} (trace : Through fit pr eps K hp fs seed raw k) (hK : 0 < K)
    (j : ℕ) (hj : j < k) (v : Vec p)
    (readers : afterRead N frontG lastG eps K hp fs seed raw j = pair v) :
    let z := zFb j
    let next := Groups.run (frontG ++ [lastG]) v
    ∃ a : ℝ, 0 < a ∧
      z + (lower (A7.terminal blk K
        (A7.withCommit (A7.cleanup L A) (lastG).A))).feedForward z =
          (K:ℝ) • pair (a • next) ∧
      (A7.proposed (lastG).A z (L.slot (.other pc)) = 0 →
        z + (finalLayer L pc q₀ (lastG).A A blk K).feedForward z =
          (K:ℝ) • pair (a • next)) := by
  intro z next
  obtain ⟨⟨a,ha,out⟩,_⟩ :=
    inclusive_value N frontG lastG eps K hp fs seed raw hK (commit_D fit pr) j v readers
  have eq : A7.proposed (lastG).A z = a • next := out
  obtain ⟨plain,installed⟩ := (loading_window slots q₀ A trace).2.2 j hj
  refine ⟨a,ha,?_,fun off => ?_⟩
  · rw [← eq]
    exact plain
  · rw [← eq]
    exact (installed off).2

end

section
open C7DeployedLayout (Fits)
open C7R9Network (width)
open C7R9Tap (base)
open G2TerminalTransport (prefixRows commit Selected extend_active)
open G2DeployedParameters (Execution)
set_option maxRecDepth 8500
set_option maxHeartbeats 1400000
set_option quotPrecheck false

variable {Q h r n : ℕ} {N : NoPELayout.Layout p}
    {bank : C7R6SearchBank.Ports Q} {work : List (Groups.Group Q h)} {m : ℕ}
    {next : List (Groups.Group (base (C7R4CommonRead.w m Q+4)) r)}
    {fit : Fits (C7R4CommonRead.w m Q+4) N}
    {eps K : ℚ} {hp : 0<eps} {fs : List (List Bool)}
    {old : Phys (width (C7R4CommonRead.w m Q+4))} {seed : Phys p} {raw : Fin n→Bool}
    {hf : fs.length=6} {C t : ℕ} {b c : Bool} {v z : List Bool}
local notation "netG" => C7R9Handoff.program bank work m next

/-- Extend the verified prompt and C.7 release by k actual selected
passes. The selected read programs need only satisfy the upstream
circuit condition, never a zero or gain premise on the new FFN. -/
theorem active_window {pc : Fin s} (slots : DeployedSlots N L pc) (q₀ : Fin q)
    (A : Finset (Fin q)) (hK : 0<K)
    (e : Execution bank work m next fit eps K hp fs old seed raw hf C t b c v z)
    (k : ℕ) (actions : ∀ i < k,
      Selected N (prefixRows fit netG) (commit fit netG) eps K hp fs seed raw (t+2+i)) :
    LoadingWindow L pc q₀ A fit netG eps K hp fs seed raw (t+2+k) :=
  loading_window slots q₀ A (extend_active hK e k actions).1

end

section
open C7DeployedLayout (Fits rootBound squareLayout square_fits)
open C7R6StackTable (Program)
open C7R7BinaryPublish (rawWidth nativeBody radius)
open C7R6Recirculate (ports)
open C7R9Network (width)
open G2DeployedParameters (groups gain config Plan Costs Frozen)
open G2TerminalTransport (MachineSetup shield shield_safe)
open PostC7BudgetSetup
set_option maxRecDepth 9000
set_option maxHeartbeats 1600000
set_option quotPrecheck false

variable {Q k : ℕ} (prog : Program Q 2 k) (st : Fin Q) (pin pout : Fin k)
local notation "srcBody" => nativeBody prog st pin pout
local notation "srcRows" => C7R8Retire.rows srcBody radius

/-- The actual wrapped setup on the layout chosen for the machine.
All observations refer to its own last FFN input. For a nonempty word
only setup is complete at the end of this window. -/
def MachineWindow : Prop :=
  ∀ {mq alphabet : ℕ} (M : Machine.Program mq alphabet) (u : Fin mq)
      (plan : Machine.Program mq alphabet → Plan mq) (eps : ℚ) (hp : 0<eps),
    let a := shield (plan M)
    let dim := rawWidth Q k a.m+4
    let shape := a.shape.withMachine mq alphabet
    ∀ (root : ℕ) (hr : rootBound dim shape ≤ root),
      let N := squareLayout dim shape root hr
      let fit := square_fits dim shape root hr
      let safe := shield_safe (plan M) Q k
      let rs := BudgetTape.callerRows dim safe
      let net := C7R9Handoff.program (ports srcBody) srcRows a.m rs
      let P := config a.costs (root*root) (groups net) eps
      let K : ℚ := gain eps
      Frozen fit net eps hp a.costs ∧
        ∀ {s : ℕ} {loc : Layout (root*root) mq s} {pc : Fin s},
          DeployedSlots N loc pc → ∀ (A : Finset (Fin mq))
            (_old : Phys (width dim)) (seed : Phys (root*root)) (n : ℕ) (raw : Fin n → Bool),
          let window := LoadingWindow loc pc u A fit net eps K hp P.payloads seed raw
          ∃ t, PostC7BudgetSetup.Charge P n t ∧ (n≤1 → t=ConstantParserPrefixCost.parserTicks P.payloads) ∧
            window (t+2) ∧ (n=0 → window (t+3)) ∧
            (0<n → ∃ j, j+1 ≤ 6000*(P.sigma+G5SharpLoadTime.logN n+2)^2 ∧ window (t+2+(j+2)))

private theorem bind_machine_window (source : MachineSetup prog st pin pout) :
    MachineWindow prog st pin pout := by
  intro mq alphabet M u plan eps hp a dim shape root hr N fit safe rs net P K
  obtain ⟨_,_,_,frozen,go⟩ := source M u plan eps hp root hr
  refine ⟨frozen,?_⟩
  intro s loc pc slots A old seed n raw window
  obtain ⟨t,b,c,v,z,path,time,short,_⟩ := go old seed n raw
  refine ⟨t,time,short,loading_window slots u A path.packet,
    fun hn => loading_window slots u A (path.empty hn).2,?_⟩
  intro hn
  obtain ⟨j,y,full⟩ := path.nonempty hn
  exact ⟨j,full.limit,loading_window slots u A full.terminal⟩

theorem machine_window : MachineWindow C7R6ThresholdProgram.program C7R7ThresholdNative.entry
    C7R7ThresholdNative.inputPort C7R7ThresholdNative.outputPort :=
  bind_machine_window _ _ _ _ G2TerminalTransport.from_empty_kv_machine

end

section
open G2TerminalTransport (prefixRows commit rawCommit rawOrdinary)
open G2DeployedParameters (hidden rows)
open C7DeployedLayout (Fits network)
open C7SameNetworkBoot (constant)
set_option maxRecDepth 8200
set_option maxHeartbeats 1200000
variable {r h : ℕ} (fit : Fits d D.base) (pr : C7R9Network.Program d r h)

/-- The clean-mode equation concerns only the fixed deployed matrices.
It is independent of any numerical or exact trajectory. -/
def TargetAction (L : Layout p q s) (P : NativeTarget.Layout q m p)
    (M : Machine.Program q m) : Prop :=
  ∀ A u l r, |l| ≤ (1:ℝ) → |r| ≤ (1:ℝ) →
    qmul (rawCommit fit pr).A (Groups.run (rawOrdinary fit pr) (clean L A u l r)) =
      Groups.run (NativeTarget.groups P M) (clean L A u l r)

def deployedBody {M : Machine.Program q m} (act : TargetAction fit pr L P M) :
    Body L P M := ⟨hidden d r h,rawOrdinary fit pr,(rawCommit fit pr).A,act⟩

/-- The model before terminal replacement is exactly the deployment
of the clocked program on the very same reader parameters. -/
theorem deployed_network {M : Machine.Program q m} (act : TargetAction fit pr L P M)
    (hp : 0 < p) (eps K : ℚ) (heps : 0 < eps) (fs : List (List Bool)) :
    let body := deployedBody fit pr act
    let bs : Network p 2 p (2+hidden d r h) := timedNetwork D body hp eps K (constant fs) heps
    let old := MultiHeadPhysical.block hp (by decide : 0 < 2) eps K heps
      (fun _ => BootNetwork.zeroHead D.base) (commit fit pr)
    bs = network D.base (prefixRows fit pr) eps K heps fs ∧
      network D.base (rows fit pr) eps K heps fs = bs ++ [old] ∧
      (commit fit pr).A = body.commit ∧ (commit fit pr).D = 0 := by
  intro body bs old
  refine ⟨rfl,?_,rfl,G2TerminalTransport.commit_D fit pr⟩
  exact G2TerminalTransport.network_eq fit pr eps K heps fs

end

section
open BosRead (slot)
open C7DeployedLayout (Fits network word)
open NoPEExactPathBridge (promptRows stateAt stream terminalMid state_continue state_prompt)
open G2TerminalTransport (prefixRows commit promptZ feedbackZ)

def rawEmbed (N : NoPELayout.Layout p) (t : BosProtocol.Token) : (Fin p ⊕ Fin p) → ℚ :=
  let v (i : Fin p) : ℚ := (if i = slot N.base.reader.base 0 then 1 else 0) +
    (if i = slot N.base.reader.base (BosProtocol.tag t) then 1 else 0)
  Sum.elim v (fun i => -v i)

theorem lift_embed (N : NoPELayout.Layout p) (t : BosProtocol.Token) :
    liftVec (rawEmbed N t) = BosProtocol.embed N.base.reader.base t := by
  funext j
  rcases j with j|j <;>
    simp [liftVec,rawEmbed,BosProtocol.embed,BosProtocol.half,BosRead.unit,
      apply_ite (fun z : ℚ => (z : ℝ))]

def rawAlphabet (N : NoPELayout.Layout p) : Alphabet (Fin p ⊕ Fin p) :=
  ⟨rawEmbed N .bos,fun b => rawEmbed N (if b then .bit1 else .bit0),rawEmbed N .eos⟩

/-- Pointwise equality of the very prompt used by prefill and the
four rational tokens used by the numerical evaluator. -/
theorem raw_tokens (N : NoPELayout.Layout p) (raw : List Bool) :
    promptRows (rawAlphabet N) raw (raw.length+2) = word N raw.get := by
  funext i
  by_cases hb : i.val = 0
  · obtain rfl : i = 0 := Fin.ext hb
    rw [NoPEExactPathBridge.bos]
    simp [rawAlphabet,lift_embed,word,BootSampleInput.prompt]
  by_cases he : i.val = raw.length+1
  · obtain rfl : i = Fin.last (raw.length+1) := Fin.ext he
    rw [NoPEExactPathBridge.eos]
    simp [rawAlphabet,lift_embed,word,BootSampleInput.prompt]
  let j : Fin raw.length := ⟨i.val-1,by omega⟩
  have eq : i = j.succ.castSucc := by
    apply Fin.ext
    simp [j]
    omega
  rw [eq,NoPEExactPathBridge.bit]
  change liftVec (rawEmbed N (if raw.get j then .bit1 else .bit0)) = _
  rw [lift_embed,word]
  simp [BootSampleInput.prompt,show j.val ≠ raw.length from ne_of_lt j.isLt]

set_option maxRecDepth 8000
set_option maxHeartbeats 950000
set_option quotPrecheck false
variable {N : NoPELayout.Layout p} {r h : ℕ} (fit : Fits d N)
  (pr : C7R9Network.Program d r h) (eps K : ℚ) (hp : 0 < eps)
  (fs : List (List Bool)) (raw : List Bool)
local notation "fg" => prefixRows fit pr
local notation "cg" => commit fit pr
local notation "bb" => network N fg eps K hp fs
local notation "lastB" => C7R3ReaderPrefix.compute N eps K hp cg
local notation "rawMid" => mergeInput (rawAlphabet N) bb lastB raw

theorem merge_prompt (i : Fin (raw.length+2)) :
    rawMid i.val = promptZ N fg cg eps K hp fs 0 raw.get i := by
  have tokens : promptRows (rawAlphabet N) raw i.val =
      fun j : Fin i.val => word N raw.get (j.castLE i.isLt.le) := by
    funext j
    exact congrFun (raw_tokens N raw) (j.castLE i.isLt.le)
  have current : stream (rawAlphabet N) (bb ++ [lastB]) raw i.val = word N raw.get i := by
    unfold stream
    rw [raw_tokens]
    exact Prefill.combined_prompt _ _ _ i
  unfold mergeInput
  rw [state_prompt _ _ _ i.isLt.le,tokens,current]
  rfl

theorem merge_feedback (j : ℕ) :
    rawMid (raw.length+2+j) = feedbackZ N fg cg eps K hp fs 0 raw.get j := by
  unfold mergeInput
  rw [state_continue,stream,raw_tokens,Prefill.combined_generated]
  rfl

end

section
open C7DeployedLayout (Fits network)
open C7SameNetworkBoot (constant)
open G2TerminalTransport (prefixRows commit commit_D rawCommit promptZ feedbackZ)
open G2DeployedParameters (hidden)
open RobustCodeStackDecode (symbol)
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
set_option quotPrecheck false

/-- This separate upstream obligation concerns the one-shot pulse,
not the target-state slots. Pairing here is for the original linear
merge in the exact run only. -/
def PrePulse (L : Layout p q s) (pc : Fin s) (J : Matrix (Fin p) (Fin p) ℚ)
    (z : Phys p) : Prop :=
  A7.proposed J z (L.slot (.other pc)) = 0 ∧ ∃ v, z = pair v

variable {r h : ℕ} (fit : Fits d D.base) (pr : C7R9Network.Program d r h)
local notation "frontRows" => prefixRows fit pr
local notation "cmt" => commit fit pr

/-- The inputs for transport_merge are the actual prompt and feedback
vectors at the absolute clock. The only supplementary row facts are
pairing and the reserved pulse, not silence of the other target slots. -/
theorem pre_inputs {pc : Fin s} {u : Fin q} {A : Finset (Fin q)}
    {eps K : ℚ} {heps : 0 < eps} {fs : List (List Bool)} {raw : List Bool} {k : ℕ}
    (window : LoadingWindow L pc u A fit pr eps K heps fs 0 raw.get k)
    (prompt : ∀ i, PrePulse L pc (cmt).A
      (promptZ D.base frontRows cmt eps K heps fs 0 raw.get i))
    (fb : ∀ j < k, PrePulse L pc (cmt).A
      (feedbackZ D.base frontRows cmt eps K heps fs 0 raw.get j)) :
    let bs := network D.base frontRows eps K heps fs
    let old := C7R3ReaderPrefix.compute D.base eps K heps cmt
    ∀ j < raw.length+2+k, let z := mergeInput (rawAlphabet D.base) bs old raw j
      Quiet L pc (A7.proposed (cmt).A z) ∧ ∃ v, z = pair v := by
  intro bs old j hj z
  unfold z bs old
  by_cases small : j < raw.length+2
  · let i : Fin (raw.length+2) := ⟨j,small⟩
    rw [merge_prompt fit pr eps K heps fs raw i]
    exact ⟨((window.2.1 i).2 (prompt i).1).1,(prompt i).2⟩
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt small)
  have ha : a < k := by omega
  rw [merge_feedback fit pr eps K heps fs raw a]
  exact ⟨((window.2.2 a ha).2 (fb a ha).1).1,(fb a ha).2⟩

/-- One fixed caller before any raw word. The data and histories are
the deployed prompt and feedback histories. Only the new, installed
network is evaluated numerically. -/
theorem deployed_readout [Nonempty (Fin p ⊕ Fin p)] (W : Wiring L D P)
    (pc : Fin s) (u : Fin q) (slots : DeployedSlots D.base L pc)
    (M : Machine.Program q m) (act : TargetAction fit pr L P M)
    (ports : ClockPorts L D) (A : Finset (Fin q))
    (hp : 0 < p) (eps K : ℚ) (heps : 0 < eps) (fs : List (List Bool))
    (hk : ScaleBounds.gain eps ≤ K) (μ : ℝ) (hμ : 0 < μ)
    (floor : μ ≤ targetFloor D (deployedBody fit pr act) eps)
    (large : (eps:ℝ) ≤ ((K:ℝ)*μ)^2) (hm : 2 ≤ m)
    (width : 2+hidden d r h = p+p+A7.Gates q s) :
    let bs := network D.base frontRows eps K heps fs
    let last := finalLayer L pc u (cmt).A A (baseBlock D eps K heps) K
    let model := bs.map lower ++ [last]
    let T := rawAlphabet D.base
    let guard := storeBits (radiusQ T) model
    ∃ new : AttentionBlock.Parameters p 2 p (2+hidden d r h),
      lower new = last ∧ (bs ++ [new]).map lower = model ∧
      (bs ++ [new]).length = G2DeployedParameters.groups pr+5 ∧
    ∃ G Λ : ℝ, 1 ≤ G ∧ 1 ≤ Λ ∧ ∀ D₀ : ℕ,
      ∃ a b γ ρ, Precision m D₀ a b q Λ (mergeGain L pc u (cmt).A) μ (max Λ G) G γ ρ eps K ∧
      ∀ (raw : List Bool) (k : ℕ),
      let r := run T model a raw
      let n := raw.length
      let word := raw.map (symbol hm)
      let i := n+2+k
      k+1 ≤ D₀*(n+1)^8 →
      LoadingWindow L pc u A fit pr eps K heps fs 0 raw.get k →
      (∀ j, PrePulse L pc (cmt).A
        (promptZ D.base frontRows cmt eps K heps fs 0 raw.get j)) →
      (∀ j < k, PrePulse L pc (cmt).A
        (feedbackZ D.base frontRows cmt eps K heps fs 0 raw.get j)) →
      ∀ c : ℝ, μ ≤ c →
      ExitFields L pc (A7.proposed (cmt).A
        (feedbackZ D.base frontRows cmt eps K heps fs 0 raw.get k)) c (Stack.encode word) →
      (∀ j < i, |read (liftVec (r.output j)) (L.slot .accept)| ≤ 1/16) ∧
      ∀ t : ℕ, let y := liftVec (r.output (i+t))
               let C := (Machine.step M)^[t] (initial u word)
               Frame L A C y (allowance γ t) (dyadic (rowBits a n (i+t+1)+guard)) ∧
               allowance γ t ≤ TargetRow.margin m ∧
               (1/8 ≤ read y (L.slot .accept) ↔ C.state ∈ A) := by
  intro bs last model T guard
  obtain ⟨new,actual,model_eq,depth,G,Λ,hG,hΛ,select⟩ :=
    installed_readout W pc u slots.distinct M (deployedBody fit pr act) ports A hp eps K
      (constant fs) heps hk μ hμ floor large T (symbol hm) width
      (fun _ => BootNetwork.zeroHead D.base) cmt (commit_D fit pr) rfl
  have size : (deployedBody fit pr act).rows.length = G2DeployedParameters.groups pr := by
    have len := G2TerminalTransport.ordinary_length fit pr
    rw [G2TerminalTransport.ordinary,List.length_map] at len
    exact len
  refine ⟨new,actual,model_eq,depth.trans (congrArg (· + 5) size),G,Λ,hG,hΛ,?_⟩
  intro D₀
  obtain ⟨a,b,γ,ρ,plan,all⟩ := select D₀
  refine ⟨a,b,γ,ρ,plan,?_⟩
  intro raw k r n word i cap window prompt fb c hc exit
  have entry := pre_inputs fit pr (raw := raw) window prompt fb
  have pre : raw.length+2 ≤ i+1 := by unfold i n; omega
  have stop : i+1 ≤ raw.length+2+D₀*(raw.length+1)^8 := by unfold i n; unfold n at cap; omega
  apply all raw i pre stop entry c hc
  rw [← merge_feedback fit pr eps K heps fs raw k] at exit
  exact exit

end

section
open NoPERawRecordError (Bank emptyBank exactStep rowInput reference)
set_option maxRecDepth 9000
set_option maxHeartbeats 1400000

/-- Synchronize just the common layers of two real runs. The two final
layers may have different FFN widths, head parameters and histories. -/
def FrontAgreement {ι : Type} (i : ℕ) (B C : Layer ι) :
    (bs : List (Layer ι)) → Bank i B bs → Bank i C bs → Prop
  | [], _, _ => True
  | _ :: bs, x, y => x.1 = y.1 ∧ FrontAgreement i B C bs x.2 y.2

private theorem front_empty {ι : Type} (B C : Layer ι) (bs : List (Layer ι)) :
    FrontAgreement 0 B C bs (emptyBank B bs) (emptyBank C bs) := by
  induction bs with
  | nil => exact True.intro
  | cons _ _ ih => exact ⟨rfl,ih⟩

private theorem front_step {ι : Type} [Fintype ι] (i : ℕ) (B C : Layer ι)
    (zeroB : ∀ x, B.mix x = 0) (zeroC : ∀ x, C.mix x = 0)
    (same : B.eps = C.eps) (bs : List (Layer ι))
    (x : Bank i B bs) (y : Bank i C bs) (v : ι → ℝ)
    (h : FrontAgreement i B C bs x y) :
    FrontAgreement (i+1) B C bs (exactStep i B bs x v).kv (exactStep i C bs y v).kv ∧
    (exactStep i B bs x v).mid = (exactStep i C bs y v).mid := by
  induction bs generalizing v with
  | nil =>
    refine ⟨True.intro,?_⟩
    simp only [exactStep,midFormula,zeroB,zeroC,same]
  | cons b bs ih =>
    obtain ⟨x,xs⟩ := x
    obtain ⟨y,ys⟩ := y
    change x = y ∧ FrontAgreement i B C bs xs ys at h
    obtain ⟨rfl,tail⟩ := h
    obtain ⟨agree,mid⟩ := ih xs ys
      (outFormula b v fun j => exactRead (b.heads j) (x j) v) tail
    exact ⟨⟨rfl,agree⟩,mid⟩

private theorem exact_hidden {ι : Type} [Fintype ι] (i : ℕ) (B : Layer ι)
    (bs : List (Layer ι)) (x : Bank i B bs) (v : ι → ℝ) :
    let r := exactStep i B bs x v
    r.hidden = layerNorm B.eps (r.mid + B.feedForward r.mid) := by
  induction bs generalizing v with
  | nil => rfl
  | cons b bs ih =>
    exact ih x.2 (outFormula b v fun j => exactRead (b.heads j) (x.1 j) v)

/-- A single exact replacement under heterogeneous layer widths. The
input of the new terminal at the first firing pass is transported even
though the two outputs on that pass need not agree. -/
theorem transfer_layer (L : Layout p q s) (pc : Fin s) (T : Alphabet (Fin p ⊕ Fin p)) (hp : 0 < p)
    (K : ℚ) (J : Matrix (Fin p) (Fin p) ℚ)
    (bs : Network p H d w) (old : AttentionBlock.Parameters p H d w)
    (last : Layer (Fin p ⊕ Fin p))
    (hz : ∀ x, (lower old).mix x = 0)
    (hn : ∀ x, last.mix x = 0)
    (eps : last.eps = old.eps) (raw : List Bool) (i : ℕ)
    (live : ∀ j < i, let z := mergeInput T bs old raw j
      Quiet L pc (A7.proposed J z) ∧
      z + (lower old).feedForward z = (K:ℝ) • pair (A7.proposed J z) ∧
      z + last.feedForward z = (K:ℝ) • pair (A7.proposed J z)) :
    let pre := bs.map lower
    let new := last
    (∀ j < i, read (reference T pre new raw (j+1)).hidden (L.slot .accept) = 0) ∧
    (reference T pre new raw (i+1)).mid = mergeInput T bs old raw i := by
  intro pre new
  let n := reference T pre new raw
  let o := reference T pre (lower old) raw
  have he : new.eps = (lower old).eps := eps
  have next (j : ℕ) (h : (n j).hidden = (o j).hidden)
      (agree : FrontAgreement j new (lower old) pre (n j).kv (o j).kv) :
      FrontAgreement (j+1) new (lower old) pre (n (j+1)).kv (o (j+1)).kv ∧
      (n (j+1)).mid = mergeInput T bs old raw j ∧
      (n (j+1)).mid = (o (j+1)).mid := by
    have e := front_step j new (lower old) hn hz he pre (n j).kv (o j).kv
      (rowInput T raw j (n j).hidden) agree
    have x := NoPEExactPathBridge.last_mid_eq compatible old T bs raw j
    change (o (j+1)).mid = mergeInput T bs old raw j at x
    rw [← x]
    change FrontAgreement (j+1) new (lower old) pre
      (exactStep j new pre (n j).kv (rowInput T raw j (n j).hidden)).kv
      (exactStep j (lower old) pre (o j).kv (rowInput T raw j (o j).hidden)).kv ∧
      (exactStep j new pre (n j).kv (rowInput T raw j (n j).hidden)).mid =
      (exactStep j (lower old) pre (o j).kv (rowInput T raw j (o j).hidden)).mid ∧ _
    have middle : (n (j+1)).mid = (o (j+1)).mid := by
      change (exactStep j new pre (n j).kv (rowInput T raw j (n j).hidden)).mid =
        (exactStep j (lower old) pre (o j).kv (rowInput T raw j (o j).hidden)).mid
      rw [← h]
      exact e.2
    rw [← h]
    exact ⟨e.1,e.2,middle⟩
  have head (j : ℕ) (B' : Layer (Fin p ⊕ Fin p)) :
      let r := reference T pre B' raw (j+1)
      r.hidden = layerNorm B'.eps (r.mid + B'.feedForward r.mid) :=
    exact_hidden j B' pre (reference T pre B' raw j).kv (rowInput T raw j (reference T pre B' raw j).hidden)
  have chain (j : ℕ) (hj : j ≤ i) : (n j).hidden = (o j).hidden ∧
      FrontAgreement j new (lower old) pre (n j).kv (o j).kv := by
    induction j with
    | zero => exact ⟨rfl,front_empty _ _ _⟩
    | succ j ih =>
      obtain ⟨h,agree⟩ := ih (by omega)
      obtain ⟨ok,mid,original⟩ := next j h agree
      obtain ⟨_,prior,replacement⟩ := live j hj
      refine ⟨(head j new).trans (Eq.trans ?_ (head j (lower old)).symm),ok⟩
      change layerNorm new.eps ((n (j+1)).mid + new.feedForward (n (j+1)).mid) =
        layerNorm (lower old).eps ((o (j+1)).mid + (lower old).feedForward (o (j+1)).mid)
      rw [← original,mid,prior,he]
      exact congrArg (layerNorm (lower old).eps) replacement
  refine ⟨?_,(next i (chain i le_rfl).1 (chain i le_rfl).2).2.1⟩
  intro j hj
  have quiet := live j hj
  rw [(chain (j+1) hj).1,head j (lower old)]
  change read (layerNorm _ ((o (j+1)).mid + (lower old).feedForward (o (j+1)).mid)) _ = _
  have mid := next j (chain j hj.le).1 (chain j hj.le).2
  rw [← mid.2.2,mid.2.1,quiet.2.1]
  exact quiet.1.output_zero _ _ hp

theorem transfer_first (L : Layout p q s) (pc : Fin s) (u : Fin q)
    (A : Finset (Fin q)) (T : Alphabet (Fin p ⊕ Fin p)) (hp : 0 < p)
    (K : ℚ) (J : Matrix (Fin p) (Fin p) ℚ)
    (bs : Network p H d w) (old : AttentionBlock.Parameters p H d w)
    {d' w' H' : ℕ} (B : AttentionBlock.Parameters p H' d' w')
    (hz : ∀ x, (lower old).mix x = 0)
    (hn : ∀ x, (finalLayer L pc u J A B K).mix x = 0)
    (eps : B.eps = old.eps) (raw : List Bool) (i : ℕ)
    (live : ∀ j < i, let z := mergeInput T bs old raw j
      Quiet L pc (A7.proposed J z) ∧
      z + (lower old).feedForward z = (K:ℝ) • pair (A7.proposed J z)) :
    let pre := bs.map lower
    let new := finalLayer L pc u J A B K
    (∀ j < i, read (reference T pre new raw (j+1)).hidden (L.slot .accept) = 0) ∧
    (reference T pre new raw (i+1)).mid = mergeInput T bs old raw i := by
  refine transfer_layer L pc T hp K J bs old _ hz hn eps raw i ?_
  intro j hj z
  obtain ⟨quiet,eq⟩ := live j hj
  exact ⟨quiet,eq,merge_loading L pc u A B K J z quiet.carrier quiet.off quiet.dormant quiet.accept⟩

end

section
open FiniteCircuit (basis dot_add dot_smul dot_sub dot_neg dot_sum dot_basis)
open NoPEPostloadRoundedRun.A7Platform (D_loading D_target)
set_option maxHeartbeats 1000000

private def signal (L : Layout p q s) : Fin p → ℚ :=
  ∑ j : Fin q, basis (L.slot (.control j))

private def samplePort (L : Layout p q s) (j : Fin 3) : Fin p :=
  if j = 0 then L.slot .carrier else if j = 1 then L.slot .left else L.slot .right

private def correction (L : Layout p q s) : Slot q s → Fin 3 → ℚ
  | .carrier => basis 0
  | .left => basis 1
  | .right => basis 2
  | .other j => fixedBit L j • basis 0
  | _ => 0

private def branchK (K Kout : ℚ) : Slot q s → ℚ
  | .other _ => K
  | _ => Kout

private def shiftK (L : Layout p q s) (K Kout : ℚ) : Slot q s → Fin p → ℚ
  | .other j => ((Kout-K)*fixedBit L j) • basis (L.slot .carrier)
  | _ => 0

/-- Keep the existing A.7 features. Six new preactivations compute
D(h,T), D(left,T), D(right,T). The initialization flag shares D(h,T).
All four field corrections are in the same FFN as the cleanup. -/
def dualCleanup (L : Layout p q s) (A : Finset (Fin q)) (K Kout : ℚ) :
    Groups.Group p (A7.Gates q s + 6) where
  A i := branchK K Kout (L.slot.symm i) • (A7.cleanup L A).A i +
    shiftK L K Kout (L.slot.symm i)
  C := Fin.append (A7.cleanup L A).C (Fin.append
    (fun j : Fin 3 => basis (samplePort L j) - (8:ℚ) • signal L)
    (fun j : Fin 3 => -basis (samplePort L j) - (8:ℚ) • signal L))
  D i := let row := (K-Kout) • correction L (L.slot.symm i)
    Fin.append (branchK K Kout (L.slot.symm i) • (A7.cleanup L A).D i)
      (Fin.append row (-row))

private theorem appended_eval {a b : ℕ} (u : Fin a → ℚ) (v : Fin b → ℚ)
    (X : Fin a → Fin p → ℚ) (Y : Fin b → Fin p → ℚ) (x : Vec p) :
    dot (Fin.append u v) (fun i => relu (dot (Fin.append X Y i) x)) =
      dot u (fun i => relu (dot (X i) x)) + dot v (fun i => relu (dot (Y i) x)) := by
  simp only [dot,Fin.sum_univ_add,Fin.append_left,Fin.append_right]

theorem dual_eval (L : Layout p q s) (A : Finset (Fin q)) (K Kout : ℚ)
    (x : Vec p) (k : Slot q s) :
    let v := Groups.eval (A7.cleanup L A) x (L.slot k)
    let h := x (L.slot .carrier)
    let diff (i : Fin p) := A7Platform.D (x i) (A7.controlSum L x)
    Groups.eval (dualCleanup L A K Kout) x (L.slot k) =
      match k with
      | .carrier => (Kout:ℝ)*v + ((K:ℝ)-Kout)*diff (L.slot .carrier)
      | .left => (Kout:ℝ)*v + ((K:ℝ)-Kout)*diff (L.slot .left)
      | .right => (Kout:ℝ)*v + ((K:ℝ)-Kout)*diff (L.slot .right)
      | .other j => (K:ℝ)*v + ((Kout:ℝ)-K)*(fixedBit L j:ℝ)*(h-diff (L.slot .carrier))
      | _ => (Kout:ℝ)*v := by
  intro v h diff
  have act {r : ℕ} (g : Groups.Group p r) (i : Fin p) : Groups.eval g x i =
      dot (g.A i) x + dot (g.D i) (fun j => relu (dot (g.C j) x)) := rfl
  rw [act]
  dsimp only [dualCleanup,Equiv.symm_apply_apply]
  erw [dot_add,dot_smul,appended_eval,appended_eval,dot_smul,dot_neg,dot_smul,dot_smul]
  unfold v
  rw [act]
  cases k <;>
    simp [correction,branchK,shiftK,diff,h,samplePort,signal,A7.controlSum,A7Platform.D] <;> ring

/-- No assumption on the two stacks or on the other loading coordinates. -/
theorem dual_loading (L : Layout p q s) (A : Finset (Fin q)) (K Kout : ℚ)
    (x : Vec p) (hc : 0 ≤ x (L.slot .carrier))
    (off : ∀ j, x (L.slot (.control j)) = 0) (ha : x (L.slot .accept) = 0) :
    Groups.eval (dualCleanup L A K Kout) x = (K:ℝ) • x := by
  have total : A7.controlSum L x = 0 := by simp [A7.controlSum,off]
  have eq := A7.cleanup_loading L A x hc off ha
  funext i
  obtain ⟨k,rfl⟩ := L.slot.surjective i
  rw [dual_eval]
  cases k <;> simp [total,D_loading,eq,off,ha] <;> ring

theorem dual_target (L : Layout p q s) (A : Finset (Fin q)) (K Kout : ℚ)
    (x : Vec p) (u : Fin q)
    (hh : 0 < x (L.slot .carrier))
    (hT : x (L.slot .carrier)/2 < A7.controlSum L x)
    (hl : |x (L.slot .left)| < 2*x (L.slot .carrier))
    (hr : |x (L.slot .right)| < 2*x (L.slot .carrier))
    (eq : Groups.eval (A7.cleanup L A) x = targetValues L A u
      (x (L.slot .carrier)) (x (L.slot .left)) (x (L.slot .right))) :
    Groups.eval (dualCleanup L A K Kout) x = (Kout:ℝ) • Groups.eval (A7.cleanup L A) x := by
  have hc := D_target hh hT (show |x (L.slot .carrier)| < 2*x (L.slot .carrier)
    from by rw [abs_of_pos hh]; linarith)
  have l := D_target hh hT hl
  have r := D_target hh hT hr
  funext i
  obtain ⟨k,rfl⟩ := L.slot.surjective i
  rw [dual_eval]
  cases k <;> simp [eq,targetValues,hc,l,r]
  ring

def dualLayer (L : Layout p q s) (pc : Fin s) (u : Fin q) (J : Matrix (Fin p) (Fin p) ℚ)
    (A : Finset (Fin q)) (B : AttentionBlock.Parameters p H d w) (K Kout : ℚ) :=
  lower (A7.terminal B 1 (A7.withCommit (dualCleanup L A K Kout) (install L pc u * J)))

theorem dual_residual (L : Layout p q s) (pc : Fin s) (u : Fin q)
    (J : Matrix (Fin p) (Fin p) ℚ) (A : Finset (Fin q))
    (B : AttentionBlock.Parameters p H d w) (K Kout : ℚ) (z : Phys p) :
    z + (dualLayer L pc u J A B K Kout).feedForward z =
      pair (Groups.eval (dualCleanup L A K Kout) (A7.proposed (install L pc u * J) z)) := by
  rw [dualLayer,lower_FFN,A7.terminal_residual,A7.withCommit_eval,Rat.cast_one,one_smul]
  rfl

theorem dual_quiet (L : Layout p q s) (pc : Fin s) (u : Fin q)
    (J : Matrix (Fin p) (Fin p) ℚ) (A : Finset (Fin q))
    (B : AttentionBlock.Parameters p H d w) (K Kout : ℚ) (z : Phys p)
    (quiet : Quiet L pc (A7.proposed J z)) :
    z + (dualLayer L pc u J A B K Kout).feedForward z = (K:ℝ) • pair (A7.proposed J z) := by
  have keep : A7.proposed (install L pc u * J) z = A7.proposed J z := by
    rw [A7.proposed,merge_eval,← A7.proposed]
    funext i
    by_cases e : i = L.slot (.other pc)
    · subst i
      simp [install_eval,quiet.off]
    · simp [install_eval,e,quiet.off]
  rw [dual_residual,keep,dual_loading L A K Kout _ quiet.carrier quiet.dormant quiet.accept,
    pair_smul]

end

section
set_option maxHeartbeats 1800000

/-- An independent, fixed rational gain. No terminal gain is fed back
into the definition of the scale floor. -/
def outputGain (eps : ℚ) (μ : ℝ) : ℚ :=
  (⌈Real.sqrt (eps:ℝ) / μ⌉₊ : ℚ) + 1

theorem outputGain_pos (eps : ℚ) (μ : ℝ) : 0 < outputGain eps μ := by
  unfold outputGain
  positivity

theorem outputGain_large {eps : ℚ} (heps : 0 < eps) {μ : ℝ} (hμ : 0 < μ) :
    (eps:ℝ) ≤ ((outputGain eps μ:ℝ)*μ)^2 := by
  have he : 0 < (eps:ℝ) := by exact_mod_cast heps
  have row : Real.sqrt (eps:ℝ) ≤ (outputGain eps μ:ℝ)*μ := by
    apply (div_le_iff₀ hμ).mp
    unfold outputGain
    push_cast
    exact (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)
  exact (Real.sq_sqrt he.le).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) row 2)

def dualResidual (L : Layout p q s) (pc : Fin s) (u : Fin q)
    (Q : Matrix (Fin p) (Fin p) ℚ) (A : Finset (Fin q))
    (B : AttentionBlock.Parameters p H d w) (K Kout : ℚ) (z : Phys p) :=
  z + (dualLayer L pc u Q A B K Kout).feedForward z

/-- Exact equality on the numerical terminal input, before its actual
last normalization. No equality between numerical executions is used. -/
theorem dual_safe {L : Layout p q s} {pc : Fin s} {q₀ : Fin q}
    (A : Finset (Fin q)) (B : AttentionBlock.Parameters p H d w) (K Kout : ℚ)
    {Q : Matrix (Fin p) (Fin p) ℚ} {z : Phys p} {ref : Vec p} {c δ : ℝ}
    (hc : 0 < c) (hd : 0 ≤ δ) (close : ∀ j, |A7Half.half z j - ref j| ≤ δ)
    (hs : mergeGain L pc q₀ Q * δ * ((q:ℝ)+1) ≤ c/32)
    {u : Fin q} {l r : ℝ} (car : qmul (install L pc q₀) (qmul Q ref) (L.slot .carrier) = c)
    (left : qmul (install L pc q₀) (qmul Q ref) (L.slot .left) = c*l)
    (right : qmul (install L pc q₀) (qmul Q ref) (L.slot .right) = c*r)
    (state : ∀ j, qmul (install L pc q₀) (qmul Q ref) (L.slot (.control j)) = control c u j)
    (work : ∀ j, |qmul (install L pc q₀) (qmul Q ref) (L.slot (.other j)) - (fixedBit L j:ℝ)*c| ≤ c)
    (hl : |l| ≤ 1) (hr : |r| ≤ 1) :
    dualResidual L pc q₀ Q A B K Kout z = mergedResidual L pc q₀ Q A B Kout z := by
  let J := install L pc q₀ * Q
  let v := A7.proposed J z
  let e := mergeGain L pc q₀ Q * δ
  have he : 0 ≤ e := mul_nonneg (by
    unfold mergeGain
    exact_mod_cast GroupBudget.matrixBudget_nonneg J) hd
  have small : e ≤ c/32 :=
    (le_mul_of_one_le_right he (by simp : (1:ℝ) ≤ (q:ℝ)+1)).trans hs
  have pert (j : Fin p) : |v j - qmul (install L pc q₀) (qmul Q ref) j| ≤ e := by
    have bound : ScaleBounds.Bounded δ (A7Half.half z - ref) := close
    have lin : qmul J (A7Half.half z - ref) = qmul J (A7Half.half z) - qmul J ref := by
      funext k
      simp [qmul,mul_sub,Finset.sum_sub_distrib]
    have h := GroupBudget.matrix_bound J hd (A7Half.half z - ref) bound j
    rw [lin,Pi.sub_apply] at h
    rw [← merge_eval]
    exact h
  have car' : |v (L.slot .carrier) - c| ≤ e := by rw [← car]; exact pert _
  have st' (j) : |v (L.slot (.control j)) - control c u j| ≤ e := by
    rw [← state]
    exact pert _
  obtain ⟨hh,hT,hcontrol⟩ := A7Platform.target_control_neighborhood u
    (fun j => v (L.slot (.control j))) hc he hs car' st'
  have box (j) : |v (L.slot (.other j)) - (fixedBit L j:ℝ)*v (L.slot .carrier)| <
      2*v (L.slot .carrier) := by
    have h₁ := abs_le.mp (pert (L.slot (.other j)))
    have h₂ := abs_le.mp (work j)
    have h₃ := abs_le.mp car'
    by_cases hj : j = L.initFlag <;>
      simp only [fixedBit,hj,if_true,if_false,Rat.cast_zero,Rat.cast_one,zero_mul,one_mul] at h₁ h₂ ⊢ <;>
      apply abs_lt.mpr <;> constructor <;> linarith only [h₁,h₂,h₃,small,hc]
  have clean := A7.cleanup_target_plateaus L A u v hh hT hcontrol box
  have stk (i : Fin p) (a : ℝ) (ha : |a| ≤ 1)
      (val : qmul (install L pc q₀) (qmul Q ref) i = c*a) : |v i| < 2*v (L.slot .carrier) := by
    have h₁ := pert i
    rw [val] at h₁
    have h₂ : |c*a| ≤ c := by rw [abs_mul,abs_of_pos hc]; exact mul_le_of_le_one_right hc.le ha
    have h₃ := abs_le.mp car'
    have h₄ := abs_add_le (v i - c*a) (c*a)
    rw [sub_add_cancel] at h₄
    linarith only [h₁,h₂,h₃,h₄,small,hc]
  have eg := dual_target L A K Kout v u hh hT (stk _ _ hl left) (stk _ _ hr right) clean
  rw [dualResidual,dual_residual,mergedResidual,A7.terminal_residual,A7.withCommit_eval]
  change pair (Groups.eval (dualCleanup L A K Kout) v) =
    (Kout:ℝ) • pair (Groups.eval (A7.cleanup L A) v)
  rw [eg,pair_smul]

theorem dual_store {a n guard : ℕ} {B : AttentionBlock.Parameters p H d w}
    {pc : Fin s} {q₀ : Fin q} {Q : Matrix (Fin p) (Fin p) ℚ}
    {A : Finset (Fin q)} {K Kout : ℚ} {x : ℕ → (Fin p ⊕ Fin p) → ℚ}
    (b : Block a (n+2) guard (dualLayer L pc q₀ Q A B K Kout) true x) (i : ℕ) :
    let z := dualResidual L pc q₀ Q A B K Kout (liftVec (b.mid i))
    ∃ div width : ℝ, Upper B.eps z div width ∧
      width ≤ rowNoise a n (i+1) * (B.eps:ℝ) / 4 ∧
      liftVec (b.output i) = store (rowBits a n (i+1)+guard) div z := by
  have out := last_store b i
  dsimp only at out
  rw [T7FirstLower.Reached.lift_residual₂] at out
  exact out

end

section
variable {D₀ a b : ℕ} {Λ μ C₂ G γ ρ : ℝ} {K Kout : ℚ}
  {A : Finset (Fin q)} {pc : Fin s} {q₀ : Fin q}
  {B : AttentionBlock.Parameters p H d w}
set_option maxHeartbeats 1200000

theorem dual_handoff {Q : Matrix (Fin p) (Fin p) ℚ} (plan : Precision m D₀ a b q Λ (mergeGain L pc q₀ Q) μ C₂ G γ ρ B.eps Kout)
    (word : List (Fin m)) {n : ℕ} (length : word.length = n) (distinct : pc ≠ L.initFlag) {i guard : ℕ}
    (hI : n+2 ≤ i+1) (endI : i+1 ≤ n+2+D₀*(n+1)^8)
    {x : ℕ → (Fin p ⊕ Fin p) → ℚ}
    (block : Block a (n+2) guard (dualLayer L pc q₀ Q A B K Kout) true x)
    (E : ℕ → ℝ) (start : E 0 = 0)
    (step : ∀ j < i, E (j+1) ≤ Λ*E j + rowError a (n+2) j)
    {ref : Phys p} {c : ℝ} (hc : μ ≤ c)
    (mid : Near (liftVec (block.mid i)) ref (C₂ * (E i + rowError a (n+2) i)))
    (exit : ExitFields L pc (A7.proposed Q ref) c (Stack.encode word)) :
    let y := liftVec (block.output i)
    let unit := dyadic (rowBits a n (i+1)+guard)
    Frame L A (initial q₀ word) y (γ/2) unit ∧
    (1/8 ≤ read y (L.slot .accept) ↔ q₀ ∈ A) := by
  subst n
  intro y unit
  have close := handoff_input_bound E plan.expanding plan.local_nonneg start step mid
  let δ := C₂ * (((i+1:ℕ):ℝ)*Λ^(i+1)*rowNoise a word.length 0)
  have hd : 0 ≤ δ := mul_nonneg plan.local_nonneg (mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans plan.expanding) _))
    (dyadic_nonneg _))
  have pay := (plan.loader word.length (i+1) hI endI).2 guard c δ hc hd le_rfl
  obtain ⟨div,width,root,hw,eq⟩ := dual_store block i
  obtain ⟨small,large,tol,fine⟩ := plan.guards hc hw
    (pay.trans (half_le_self plan.positive_cap.le))
  unfold A7.proposed at exit
  have same := dual_safe (L := L) (pc := pc) (q₀ := q₀) (Q := Q) (u := q₀)
    (l := 0) (r := Stack.encode word) A B K Kout (plan.lower_scale.trans_le hc) hd (half_near close) small
    (by simp [install_eval,exit.carrier]) (by simp [install_eval,exit.left])
    (by simp [install_eval,exit.right])
    (by intro j; simp [install_eval,exit.dormant,exit.pulse,A7Platform.control]) (by
      intro j
      by_cases hj : j = pc
      · subst j
        simpa [install_eval,fixedBit,distinct] using (plan.lower_scale.trans_le hc).le
      by_cases hf : j = L.initFlag
      · subst j
        simpa [install_eval,fixedBit,hj,exit.flag] using (plan.lower_scale.trans_le hc).le
      simpa [install_eval,fixedBit,hj,hf] using exit.box j) (by norm_num)
    (by rw [abs_of_nonneg (Stack.encode_bounds word).1]
        linarith [(Stack.encode_bounds word).2,Stack.cap_lt_half m])
  rw [same] at root eq
  have acc : TerminalAccuracy L pc q₀ Q A B Kout (liftVec (block.mid i)) (A7Half.half ref) c δ div width
      (rowBits a word.length (i+1)+guard) :=
    ⟨plan.lower_scale.trans_le hc,plan.gain,hd,half_near close,small,large,root,tol,fine⟩
  have frame := exit_install acc word distinct exit
  rw [← eq] at frame
  exact ⟨⟨frame.stored,frame.left.trans pay,frame.right.trans pay⟩,frame.readout.2.2⟩

end

section
set_option maxHeartbeats 1400000

theorem dual_rounded_target (W : Wiring L D P)
    (pc : Fin s) (q₀ : Fin q) (distinct : pc ≠ L.initFlag)
    (M : Machine.Program q m) (body : Body L P M) (ports : ClockPorts L D)
    (A : Finset (Fin q)) (C : Machine.Config q m)
    (hp : 0 < p) (eps K scalar : ℚ) (heps : 0 < eps) (hk : 0 < K) (Kout : ℚ) (hout : 0 < Kout)
    (B : AttentionBlock.Parameters p 2 p w) (same : B.eps = eps)
    (a n guard i : ℕ)
    (x : ℕ → Fin (timedNetwork D body hp eps K scalar heps).length → Phys p)
    (old z : Phys p) (l r e unit C₂ gain div width : ℝ)
    (current : Stored L A C.state old l r e unit)
    (hl : err C.left (ratio L old (L.slot .left)) ≤ TargetRow.margin m)
    (hr : err C.right (ratio L old (L.slot .right)) ≤ TargetRow.margin m)
    (pre : Before (beforeFFN D body hp eps K scalar heps a n guard i x)
      old z unit (C₂ * rowNoise a n (i+1)) gain)
    (hC₂ : 0 ≤ C₂) (hg : 0 ≤ gain) (hu : 0 ≤ unit) :
    let c := referenceScale D body A C.state eps K old
    let b := rowBits a n (i+1)+guard
    let δ := C₂ * rowNoise a n (i+1) + gain * unit
    let data := dualResidual L pc q₀ body.commit A B K Kout z
    let y := TargetRow.selectedValue M
      (decoded C.state (ratio L old (L.slot .left)) (ratio L old (L.slot .right))) (Machine.active C)
    mergeGain L pc q₀ body.commit * δ * ((q:ℝ)+1) ≤ c/32 →
    (eps:ℝ) ≤ ((Kout:ℝ)*c)^2 →
    Upper eps data div width → width ≤ (Kout:ℝ)*c → dyadic b ≤ 1/32 →
    Stored L A (Machine.step M C).state (store b div data) y.left y.right
      (12*dyadic b + 4*(mergeGain L pc q₀ body.commit * δ)/c) (dyadic b) := by
  intro c b δ data y small large root tol fine
  let past := history (timedNetwork D body hp eps K scalar heps) a n guard x i
  let tail := MultiHeadPhysical.network hp (by decide : 0 < 2) eps K heps
    (fun _ => BootNetwork.zeroHead D.base) (timedGroups D body)
  have hist := paired_history D eps K scalar heps tail a n guard x i
  have ha : 0 < read old (L.slot .carrier) := by linarith [current.base]
  obtain ⟨hc,eq,prop⟩ := native_comparison W pc q₀ distinct M body ports A C hp eps K scalar heps hk
    past hist _ _ _ ha hl hr
  let v := clean L A C.state (ratio L old (L.slot .left)) (ratio L old (L.slot .right))
  let ref := c • Groups.run (timedGroups D body) v
  have hcmp : beforeFFN D body hp eps K scalar heps a n guard i x
      (comparison L A C.state old) = pair ref := eq
  have hclose := pre.compare current
  rw [hcmp] at hclose
  have hδ : 0 ≤ δ := add_nonneg (mul_nonneg hC₂ (dyadic_nonneg _)) (mul_nonneg hg hu)
  have box := legal_candidate M C _ _ hl hr
  have near := A7Half.half_of_coordinate_error z ref δ hclose
  have heq := dual_safe (c := c) (L := L) (pc := pc) (q₀ := q₀) (Q := body.commit)
    A B K Kout hc hδ near small prop.carrier prop.left prop.right prop.state
    (fun j => by
      have vj : qmul (install L pc q₀) (qmul body.commit ref) (L.slot (.other j)) =
          (fixedBit L j:ℝ)*c := prop.work j
      rw [vj,sub_self,abs_zero]; exact hc.le) box.1 box.2
  unfold data at root ⊢
  rw [heq] at root ⊢
  have hacc : TerminalAccuracy L pc q₀ body.commit A B Kout z ref c δ div width b :=
    ⟨hc,hout,hδ,near,small,by rw [same]; exact large,by rw [same]; exact root,tol,fine⟩
  exact writeback hacc prop box.1 box.2

theorem dual_step (W : Wiring L D P)
    (pc : Fin s) (q₀ : Fin q) (distinct : pc ≠ L.initFlag)
    (M : Machine.Program q m) (body : Body L P M) (ports : ClockPorts L D)
    (A : Finset (Fin q))
    (hp : 0 < p) (eps K scalar : ℚ) (heps : 0 < eps) (hk : 0 < K) {Kout : ℚ}
    {D₀ a b n I t guard : ℕ} {Λ μ C₂ G γ ρ : ℝ}
    (plan : Precision m D₀ a b q Λ (mergeGain L pc q₀ body.commit) μ C₂ G γ ρ eps Kout)
    (hI : n+2 ≤ I) (hG : G ≤ C₂)
    (C : Machine.Config q m) (len : ∀ k, (stackWord (Machine.step M C) k).length ≤ n+2*(t+1))
    {v : ℕ → (Fin p ⊕ Fin p) → ℚ}
    (block : Block a (n+2) guard (dualLayer L pc q₀ body.commit A (baseBlock D eps K heps) K Kout) true v)
    (x : ℕ → Fin (timedNetwork D body hp eps K scalar heps).length → Phys p)
    (old : Phys p)
    (hc : μ ≤ referenceScale D body A C.state eps K old)
    (current : Frame L A C old (allowance γ t) (dyadic (rowBits a n (I+t)+guard)))
    (pre : Before (beforeFFN D body hp eps K scalar heps a n guard (I+t) x)
      old (liftVec (block.mid (I+t))) (dyadic (rowBits a n (I+t)+guard))
      (G * rowNoise a n (I+t+1)) G) :
    Frame L A (Machine.step M C) (liftVec (block.output (I+t))) (allowance γ (t+1))
      (dyadic (rowBits a n (I+t+1)+guard)) := by
  let i := I+t
  let z := liftVec (block.mid i)
  let unit := dyadic (rowBits a n i+guard)
  let c := referenceScale D body A C.state eps K old
  let δ := C₂*rowNoise a n (i+1)+G*unit
  let e := 12*dyadic (rowBits a n (i+1)+guard)+4*(mergeGain L pc q₀ body.commit*δ)/c
  have paid : Stack.base m^(n+2*(t+1))*e ≤ γ/2*(1-1/2)*(1/2)^t :=
    plan.target n I t _ guard hI (by omega) c hc
  have hg := plan.positive_cap.le
  have charge_le : γ/2*(1-1/2)*(1/2)^t ≤ γ := by
    have pow : (1/2:ℝ)^t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith only [hg,mul_le_mul_of_nonneg_left pow hg]
  obtain ⟨div,width,root,hw,eq⟩ := dual_store block i
  obtain ⟨small,large,tol,fine⟩ := plan.guards hc hw (paid.trans charge_le)
  have close : Before (beforeFFN D body hp eps K scalar heps a n guard i x)
      old z unit (C₂ * rowNoise a n (i+1)) G :=
    ⟨fun j => (pre.eval j).trans (mul_le_mul_of_nonneg_right hG (dyadic_nonneg _)),pre.stable⟩
  have margin := (allowance_le hg t).trans plan.margin
  obtain ⟨l,r,noise,stored⟩ := current.stored
  have h := dual_rounded_target W pc q₀ distinct M body ports A C hp eps K scalar heps hk Kout plan.gain
    (baseBlock D eps K heps) rfl a n guard i x old z l r noise unit C₂ G div width stored
    (current.left.trans margin) (current.right.trans margin) close plan.local_nonneg
    plan.gain_nonneg (dyadic_nonneg _) small large root tol fine
  rw [← eq] at h
  refine frame_weaken (current.advance M _ e _ _ len h) ?_
  unfold allowance
  rw [pow_succ]
  linarith only [paid]

end

/-- The storage grid and the weighted stack allowance are different
quantities. Bound the former at the same physical index by the loader
budget and the monotonicity of the absolute precision clock. -/
theorem Precision.unit_margin {m D₀ a b q : ℕ} {Λ M μ C₂ G γ ρ : ℝ} {eps K : ℚ}
    (plan : Precision m D₀ a b q Λ M μ C₂ G γ ρ eps K)
    (n i t guard : ℕ) (lo : n+2 ≤ i+1) :
    dyadic (rowBits a n (i+t+1)+guard) ≤ TargetRow.margin m := by
  have le : rowBits a n (n+2)+guard ≤ rowBits a n (i+t+1)+guard := by
    unfold rowBits
    exact Nat.add_le_add_right (Nat.mul_le_mul_left a (by omega)) _
  have hΛ := zero_le_one.trans plan.expanding
  have pay := (plan.loader n (n+2) le_rfl (Nat.le_add_right _ _)).2 guard μ 0 le_rfl le_rfl
    (mul_nonneg plan.local_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg hΛ _)) (dyadic_nonneg _)))
  simp only [mul_zero,zero_div,add_zero] at pay
  have pos := dyadic_nonneg (rowBits a n (n+2)+guard)
  have small := (le_mul_of_one_le_left (mul_nonneg (by norm_num : (0:ℝ) ≤ 12) pos)
    (one_le_pow₀ (n := n) (Stack.base_gt_one m).le)).trans pay
  exact (dyadic_antitone le).trans (le_trans (by linarith only [small,pos]) plan.margin)

section
open NoPERawRecordError (reference)
set_option maxRecDepth 9000
set_option maxHeartbeats 1400000

/-- A fresh numerical run of the installed model through the first target
row. This needs neither the transition circuit nor any common FFN width.
Λ and a are fixed before any raw input. -/
theorem first_record [Nonempty (Fin p ⊕ Fin p)] (L : Layout p q s)
    (pc : Fin s) (u : Fin q) (distinct : pc ≠ L.initFlag)
    (A : Finset (Fin q)) (T : Alphabet (Fin p ⊕ Fin p)) (m : ℕ)
    (pre : List (Layer (Fin p ⊕ Fin p))) (B : AttentionBlock.Parameters p H d w)
    (K : ℚ) (J : Matrix (Fin p) (Fin p) ℚ)
    (μ : ℝ) (hμ : 0 < μ) :
    let Kout := outputGain B.eps μ
    let last := dualLayer L pc u J A B K Kout
    let model := pre ++ [last]
    let guard := storeBits (radiusQ T) model
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ D₀ : ℕ,
      ∃ a b γ ρ, Precision m D₀ a b q Λ (mergeGain L pc u J) μ Λ 0 γ ρ B.eps Kout ∧
      ∀ (raw : List Bool) (word : List (Fin m)) (i : ℕ),
        let n := raw.length
        let ref := reference T pre last raw
        let r := run T model a raw
        word.length = n → n+2 ≤ i+1 → i+1 ≤ n+2+D₀*(n+1)^8 →
        (∀ j < i, read (ref (j+1)).hidden (L.slot .accept) = 0) →
        (∀ j < i, |read (liftVec (r.output j)) (L.slot .accept)| ≤ 1/16) ∧
        ∀ c : ℝ, μ ≤ c →
          ExitFields L pc (A7.proposed J (ref (i+1)).mid) c (Stack.encode word) →
          Frame L A (initial u word) (liftVec (r.output i)) (γ/2)
            (dyadic (rowBits a n (i+1)+guard)) ∧
          (1/8 ≤ read (liftVec (r.output i)) (L.slot .accept) ↔ u ∈ A) := by
  intro Kout last model guard
  obtain ⟨Λ,hΛ,record⟩ := NoPERawRecordError.record_and_mid T pre last
  refine ⟨Λ,hΛ,?_⟩
  intro D₀
  have amp : 0 ≤ mergeGain L pc u J := by
    unfold mergeGain
    exact_mod_cast GroupBudget.matrixBudget_nonneg _
  obtain ⟨a,b,γ,ρ,plan⟩ := choose_precision m D₀ q Λ _ μ Λ 0 B.eps Kout
    hΛ amp hμ (zero_le_one.trans hΛ) le_rfl B.eps_pos (outputGain_pos _ _) (outputGain_large B.eps_pos hμ)
  refine ⟨a,b,γ,ρ,plan,?_⟩
  intro raw word i n ref r len lo hi silent
  let pi := path T pre last a raw
  let E := NoPERawRecordError.error T pre last a raw
  have start : E 0 = 0 := NoPERawRecordError.error_zero T pre last a raw
  have step (j : ℕ) : E (j+1) ≤ Λ*E j + rowError a (n+2) j := (record a raw j).1
  constructor
  · intro j hj
    have cap := prefix_sixteenth plan.toBudgetPlan hΛ lo hi E start
      (fun l _ => step l) (j+1) (by omega)
    have err := (NoPERawRecordError.hidden_error T pre last a raw j (.inl (L.slot .accept))).trans cap
    change |read (liftVec (r.output j)) (L.slot .accept) -
      read (ref (j+1)).hidden (L.slot .accept)| ≤ 1/16 at err
    rwa [silent j hj,sub_zero] at err
  intro c hc exit
  have hand := dual_handoff (B := B) (A := A) (K := K) (Q := J) plan word len distinct
    lo hi pi.lastBlock E start (fun j _ => step j) hc (record a raw i).2 exit
  have output : pi.lastBlock.output = r.output := path_output T pre last a raw
  rw [output] at hand
  exact hand
end

section
open G2TerminalTransport (QuietPair marker marker_off marker_bounded marker_carrier marker_exit
  marker_flag marker_target exitSlot)
variable {N : NoPELayout.Layout p} {pc : Fin s} {J : Matrix (Fin p) (Fin p) ℚ}

theorem DeployedSlots.pulse_eq (slots : DeployedSlots N L pc) :
    L.slot (.other pc) = exitSlot N := Fin.ext slots.pulse

/-- The two stack addresses need not be named. Injectivity keeps each
of them off all three nonzero marker coordinates. -/
theorem DeployedSlots.marker_fields (slots : DeployedSlots N L pc) :
    ExitFields L pc (marker N) 1 0 := by
  refine ⟨by rw [slots.carrier,marker_carrier],?_,?_,?_,?_,?_,fun _ => marker_bounded _ _⟩
  · apply marker_off <;> simp [← slots.carrier,← slots.flag,← slots.pulse_eq]
  · rw [mul_zero]
    apply marker_off <;> simp [← slots.carrier,← slots.flag,← slots.pulse_eq]
  · intro j
    obtain ⟨i,h⟩ := slots.control j
    rw [h,marker_target]
  · rw [slots.pulse_eq,marker_exit]
  · rw [slots.flag,marker_flag]

theorem DeployedSlots.quiet (slots : DeployedSlots N L pc) {z : Phys p}
    (h : QuietPair N J z) :
    Quiet L pc (A7.proposed J z) ∧ ∃ v, z = pair v := by
  refine ⟨⟨?_,?_,?_,?_⟩,h.2⟩
  · rw [slots.carrier]
    exact h.1.1.1
  · rw [slots.pulse_eq]
    exact h.1.2
  · intro j
    obtain ⟨i,eq⟩ := slots.control j
    rw [eq]
    exact h.1.1.2.1 i
  · rw [slots.accept]
    exact h.1.1.2.2

/-- The full residual cancels at the actual pulse, including when the
FFN input has unequal positive and negative halves. -/
theorem DeployedSlots.fire (slots : DeployedSlots N L pc) (u : Fin q)
    (A : Finset (Fin q)) (B : AttentionBlock.Parameters p H d w) (K : ℚ)
    {r : ℕ} (g : Groups.Group p r) (lin : g.D = 0) (z : Phys p)
    {c : ℝ} (hc : 0 < c) (pulse : A7.proposed g.A z = c • marker N) :
    ExitFields L pc (A7.proposed g.A z) c 0 ∧
    z + (finalLayer L pc u g.A A B K).feedForward z =
      (K:ℝ) • pair (targetValues L A u c 0 0) := by
  have fields : ExitFields L pc (A7.proposed g.A z) c 0 := by
    rw [pulse]
    exact slots.marker_fields.scale hc
  refine ⟨fields,?_⟩
  have ev : Groups.eval g (A7Half.half z) = A7.proposed g.A z := by
    funext j
    simp [Groups.eval,source,lin,qmul,A7.proposed]
  rw [finalLayer,installed_merge L pc u A B K g lin,ev,
    fields.commit hc slots.distinct,mul_zero]

theorem alphabet_agrees (N : NoPELayout.Layout p) :
    rawAlphabet N = G2TerminalTransport.alphabet N := rfl

end

section
open G2TerminalTransport (marker QuietPair exitSlot)
open NoPERawRecordError (reference)
set_option maxRecDepth 9000
set_option maxHeartbeats 1800000

/-- The scale at the exit is the actual proposal, not a guessed
normalization factor. The two histories start separately from BOS. -/
def EmptyWrite (N : NoPELayout.Layout p) (L : Layout p q s)
    (pc : Fin s) (u : Fin q) (A : Finset (Fin q)) (m : ℕ)
    (T : Alphabet (Fin p ⊕ Fin p)) (bs : Network p H d w)
    (old : AttentionBlock.Parameters p H d w)
    (J : Matrix (Fin p) (Fin p) ℚ) (K : ℚ) (i : ℕ) : Prop :=
  letI : Nonempty (Fin p ⊕ Fin p) := ⟨.inl (L.slot .carrier)⟩
  ∃ c : ℝ, 0 < c ∧ A7.proposed J (mergeInput T bs old [] i) (exitSlot N) = c ∧
  ∀ μ : ℝ, 0 < μ → μ ≤ c →
  let Kout := outputGain old.eps μ
  let last := dualLayer L pc u J A old K Kout
  let model := bs.map lower ++ [last]
  let guard := storeBits (radiusQ T) model
  let ref := reference T (bs.map lower) last []
  let z := (ref (i+1)).mid
  z = mergeInput T bs old [] i ∧
    ExitFields L pc (A7.proposed J z) c 0 ∧
    z + last.feedForward z = (Kout:ℝ) • pair (targetValues L A u c 0 0) ∧
    (∀ j < i, read (ref (j+1)).hidden (L.slot .accept) = 0) ∧
    ∃ Λ : ℝ, 1 ≤ Λ ∧
      ∀ D₀ : ℕ, ∃ a b γ ρ, Precision m D₀ a b q Λ (mergeGain L pc u J) μ Λ 0 γ ρ old.eps Kout ∧
        let r := run T model a []
        i+1 ≤ 2+D₀ →
        (∀ j < i, |read (liftVec (r.output j)) (L.slot .accept)| ≤ 1/16) ∧
        (Frame L A (initial u ([] : List (Fin m))) (liftVec (r.output i))
            (γ/2) (dyadic (rowBits a 0 (i+1)+guard)) ∧
          (1/8 ≤ read (liftVec (r.output i)) (L.slot .accept) ↔ u ∈ A))

theorem empty_write [Nonempty (Fin p ⊕ Fin p)] {N : NoPELayout.Layout p}
    (pc : Fin s) (u : Fin q) (slots : DeployedSlots N L pc)
    (A : Finset (Fin q)) (m : ℕ) (T : Alphabet (Fin p ⊕ Fin p))
    (hp : 0 < p) (hh : 0 < H) (eps K : ℚ) (heps : 0 < eps)
    (heads : Fin H → Head p d) (g : Groups.Group p w) (lin : g.D = 0)
    (bs : Network p H d w) (i : ℕ) (lo : 1 ≤ i)
    (data : let old := MultiHeadPhysical.block hp hh eps K heps heads g
      let z := mergeInput T bs old []
      (∀ j < i, QuietPair N g.A (z j)) ∧
        ∃ c : ℝ, 0 < c ∧ G2TerminalTransport.proposed g.A (z i) = c • marker N ∧
          G2TerminalTransport.proposed g.A (z i) (exitSlot N) = c) :
    EmptyWrite N L pc u A m T bs
      (MultiHeadPhysical.block hp hh eps K heps heads g) g.A K i := by
  let old := MultiHeadPhysical.block hp hh eps K heps heads g
  obtain ⟨silent,c,hc,pulse,addr⟩ := data
  let z := mergeInput T bs old []
  have pass (j : ℕ) (hj : j < i) :
      Quiet L pc (A7.proposed g.A (z j)) ∧
      z j + (lower old).feedForward (z j) = (K:ℝ) • pair (A7.proposed g.A (z j)) := by
    obtain ⟨quiet,pairing⟩ := slots.quiet (silent j hj)
    exact ⟨quiet,old_merge hp hh eps K heps heads g lin _ pairing⟩
  have hz : ∀ x, (lower old).mix x = 0 := by
    intro x
    erw [lower_mix old x]
    funext j
    simp [AttentionBlock.mix,old,MultiHeadPhysical.block,qmul]
  have atSlot : A7.proposed g.A (z i) (exitSlot N) = c := addr
  unfold EmptyWrite
  dsimp only
  refine ⟨c,hc,atSlot,?_⟩
  intro μ hμ bound
  let Kout := outputGain old.eps μ
  let last := dualLayer L pc u g.A A old K Kout
  have hn : ∀ x, last.mix x = 0 := hz
  obtain ⟨early,eq⟩ := transfer_layer L pc T hp K g.A bs old last hz hn rfl [] i (by
    intro j hj y
    obtain ⟨quiet,act⟩ := pass j hj
    exact ⟨quiet,act,dual_quiet L pc u g.A A old K Kout y quiet⟩)
  obtain ⟨fields,res⟩ := slots.fire u A old Kout g lin (z i) hc pulse
  have new : dualResidual L pc u g.A A old K Kout (z i) =
      mergedResidual L pc u g.A A old Kout (z i) := by
    unfold A7.proposed at fields
    refine dual_safe (u := u) (l := 0) (r := 0) A old K Kout hc
      (show (0:ℝ) ≤ 0 from le_rfl) (ref := A7Half.half (z i))
      (by intro j; simp) (by simp; positivity) ?_ ?_ ?_ ?_ ?_ (by norm_num) (by norm_num)
    · simp [install_eval,fields.carrier]
    · simp [install_eval,fields.left]
    · simp [install_eval,fields.right]
    · intro j
      simp [install_eval,fields.dormant,fields.pulse,A7Platform.control]
    · intro j
      by_cases hj : j = pc
      · subst j
        simpa [install_eval,fixedBit,slots.distinct] using hc.le
      by_cases hf : j = L.initFlag
      · subst j
        simpa [install_eval,fixedBit,hj,fields.flag] using hc.le
      simpa [install_eval,fixedBit,hj,hf] using fields.box j
  have actual : z i + last.feedForward (z i) =
      (Kout:ℝ) • pair (targetValues L A u c 0 0) := by
    refine new.trans ?_
    rw [finalLayer,lower_FFN] at res
    exact res
  refine ⟨eq,?_,?_,early,?_⟩
  · rw [eq]; exact fields
  · rw [eq]; exact actual
  obtain ⟨Λ,hΛ,select⟩ := first_record L pc u slots.distinct A T m
    (bs.map lower) old K g.A μ hμ
  refine ⟨Λ,hΛ,?_⟩
  intro D₀
  obtain ⟨a,b,γ,ρ,plan,all⟩ := select D₀
  refine ⟨a,b,γ,ρ,plan,?_⟩
  intro cap
  have limits : 2 ≤ i+1 ∧ i+1 ≤ 2+D₀*(0+1)^8 := by simp; omega
  obtain ⟨before,hand⟩ := all [] [] i rfl limits.1 limits.2 early
  refine ⟨before,hand c bound ?_⟩
  rw [eq]
  exact fields
end

section
open C7DeployedLayout (Fits network)
open C7R6StackTable (Program)
open C7R7BinaryPublish (rawWidth nativeBody radius)
open C7R6Recirculate (ports)
open ConstantParserPrefixCost (parserTicks)
open G2DeployedParameters (groups gain config Costs Frozen clocks widen)
open G2TerminalTransport (armedRows prefixRows commit ArmedDispatch)
open PostC7BudgetSetup
set_option maxRecDepth 11500
set_option maxHeartbeats 2400000
set_option quotPrecheck false

/-- Count the extra groups at their actual location, after the two
clock blocks and before the compiled ordinary rows. -/
theorem inserted_depth {N : NoPELayout.Layout p} {r k : ℕ}
    (pr : C7R9Network.Program d r k) (h : ℕ) (extra main : List (Groups.Group p w))
    (len : extra.length = h) (rest : main.length = groups pr)
    (eps K : ℚ) (hp : 0<eps) (fs : List (List Bool)) (last : Layer (Fin p ⊕ Fin p)) :
    let gs := clocks N w ++ (extra ++ main).map widen
    let bs := network N gs eps K hp fs
    (bs.map lower ++ [last]).length = h + groups pr + 5 := by
  simp only [C7DeployedLayout.network,C7R3ReaderPrefix.net,List.length_cons,List.length_map,List.length_append,
    G2DeployedParameters.clocks_length,len,rest,List.length_nil]
  omega

variable {Q k : ℕ} (prog : Program Q 2 k) (st : Fin Q) (pin pout : Fin k)
local notation "sourceBody" => nativeBody prog st pin pout
local notation "sourceRows" => C7R8Retire.rows sourceBody radius

/-- The armed loader itself, with no extra target groups. In particular
its empty-word pulse does not come from the old callerRows table. -/
def ArmedWrite : Prop :=
  ∀ (sz : ℕ) (safe : BudgetTape.SafeRoom (rawWidth Q k sz+4))
    {p : ℕ} (N : NoPELayout.Layout p) (fit : Fits (rawWidth Q k sz+4) N)
    (eps : ℚ) (heps : 0<eps) (costs : Costs),
    let rs := armedRows (rawWidth Q k sz+4) safe
    let net := C7R9Handoff.program (ports sourceBody) sourceRows sz rs
    let cfg := config costs p (groups net) eps
    let K : ℚ := gain eps
    let bs := network N (prefixRows fit net) eps K heps cfg.payloads
    let g := commit fit net
    let old := C7R3ReaderPrefix.compute N eps K heps g
    let i := 2+(parserTicks cfg.payloads+3)
    Frozen fit net eps heps costs ∧ ∀ {q s : ℕ} {L : Layout p q s} {pc : Fin s},
      DeployedSlots N L pc → ∀ (u : Fin q) (A : Finset (Fin q)) (m : ℕ),
      (∀ Kout : ℚ, (bs.map lower ++ [dualLayer L pc u g.A A old K Kout]).length = groups net+5) ∧
      EmptyWrite N L pc u A m (rawAlphabet N) bs old g.A K i

private theorem from_armed (checked : ArmedDispatch prog st pin pout) :
    ArmedWrite prog st pin pout := by
  intro sz safe p N fit eps heps costs rs net cfg K bs g old i
  obtain ⟨frozen,go⟩ := checked sz safe N fit eps heps costs
  refine ⟨frozen,?_⟩
  intro q s L pc slots u A m
  constructor
  · intro Kout
    have size := G2DeployedParameters.depth fit net eps K heps cfg.payloads
    rw [G2TerminalTransport.network_eq] at size
    simp only [List.length_append,List.length_cons,List.length_nil,List.length_map] at size ⊢
    exact size
  have hp : 0<p := by have := N.base.room; omega
  let : Nonempty (Fin p ⊕ Fin p) := ⟨.inl ⟨0,hp⟩⟩
  obtain ⟨t,b,c,v,z,trace,_,short,_⟩ := go 0 0 0 ([] : List Bool).get
  have pulse := trace.empty rfl
  have eq := short (by decide)
  subst t
  have raw := G2TerminalTransport.EmptyPulse.absolute (ports sourceBody) sourceRows sz
    safe fit eps K heps cfg 0 [] (parserTicks cfg.payloads) b c v z pulse
  apply empty_write pc u slots A m (rawAlphabet N) hp (by decide : 0 < 2) eps K heps
    (fun _ => BootNetwork.zeroHead N) g (G2TerminalTransport.commit_D fit net) bs i
    (by unfold i; omega)
  exact ⟨raw.1,raw.2.2⟩

theorem armed_from_empty_kv : ArmedWrite C7R6ThresholdProgram.program C7R7ThresholdNative.entry
    C7R7ThresholdNative.inputPort C7R7ThresholdNative.outputPort :=
  from_armed _ _ _ _ G2TerminalTransport.exit_from_empty_kv

end

section
open C7DeployedLayout (entrySlot targetAt)
open G2TerminalTransport (exitSlot exit_ne_entry exit_ne_target)
set_option maxHeartbeats 1000000

/-- All other addresses, including the retained flag and the exit,
form the A.7 work part. -/
def WorkAddress (N : NoPELayout.Layout p) (x : Fin p) : Prop :=
  x ≠ entrySlot N 0 ∧ x ≠ entrySlot N 22 ∧ x ≠ entrySlot N 23 ∧
  x ≠ entrySlot N 21 ∧ ∀ j, x ≠ targetAt N j

/-- Construct the A.7 bijection on exactly the deployed dimension.
The numbering may put the initial state at 24. -/
theorem deployed_slots (N : NoPELayout.Layout p) (num : Fin q ≃ Fin N.base.states) :
    ∃ s : ℕ, ∃ L : Layout p q s, ∃ pc : Fin s, DeployedSlots N L pc ∧
      L.slot .left = entrySlot N 22 ∧ L.slot .right = entrySlot N 23 ∧
      ∀ j, L.slot (.control j) = targetAt N (num j) := by
  classical
  let W := {x : Fin p // WorkAddress N x}
  let s := Fintype.card W
  let e : Fin s ≃ W := (Fintype.equivFin W).symm
  let idx (j : Fin s) := (e j).val
  have wit (j : Fin s) : WorkAddress N (idx j) := (e j).property
  have inx : Function.Injective idx := fun _ _ eq => e.injective (Subtype.ext eq)
  let f : Slot q s → Fin p
    | .carrier => entrySlot N 0
    | .left => entrySlot N 22
    | .right => entrySlot N 23
    | .control j => targetAt N (num j)
    | .accept => entrySlot N 21
    | .other j => idx j
  have neq (i : Fin 24) (j : Fin N.base.states) : entrySlot N i ≠ targetAt N j := by
    intro h
    have eq : i.val = 24+j.val := congrArg Fin.val h
    omega
  have tgt : Function.Injective (targetAt N) := by
    intro i j he
    have eq : 24+i.val = 24+j.val := congrArg Fin.val he
    exact Fin.ext (Nat.add_left_cancel eq)
  have ent : Function.Injective (entrySlot N) := by
    intro i j eq
    have v : (entrySlot N i).val = (entrySlot N j).val := congrArg Fin.val eq
    exact Fin.ext v
  have aux (j : Fin s) : idx j ≠ entrySlot N 0 := (wit j).1
  have x22 (j : Fin s) : idx j ≠ entrySlot N 22 := (wit j).2.1
  have x23 (j : Fin s) : idx j ≠ entrySlot N 23 := (wit j).2.2.1
  have x21 (j : Fin s) : idx j ≠ entrySlot N 21 := (wit j).2.2.2.1
  have xχ (j : Fin s) (i) : idx j ≠ targetAt N i := (wit j).2.2.2.2 i
  have inj : Function.Injective f := by
    intro a b eq
    cases a <;> cases b <;> simp only [f] at eq <;> first
      | rfl
      | exact congrArg Slot.other (inx eq)
      | exact congrArg Slot.control (num.injective (tgt eq))
      | exact (neq _ _ eq).elim
      | exact (neq _ _ eq.symm).elim
      | exact (aux _ eq).elim
      | exact (aux _ eq.symm).elim
      | exact (x22 _ eq).elim
      | exact (x22 _ eq.symm).elim
      | exact (x23 _ eq).elim
      | exact (x23 _ eq.symm).elim
      | exact (x21 _ eq).elim
      | exact (x21 _ eq.symm).elim
      | exact (xχ _ _ eq).elim
      | exact (xχ _ _ eq.symm).elim
      | have bad := ent eq; exfalso; revert bad; decide
  have surj : Function.Surjective f := by
    intro x
    by_cases a : x = entrySlot N 0
    · exact ⟨.carrier,a.symm⟩
    by_cases b : x = entrySlot N 22
    · exact ⟨.left,b.symm⟩
    by_cases c : x = entrySlot N 23
    · exact ⟨.right,c.symm⟩
    by_cases d : x = entrySlot N 21
    · exact ⟨.accept,d.symm⟩
    by_cases h : ∃ j, x = targetAt N j
    · obtain ⟨j,rfl⟩ := h
      obtain ⟨k,rfl⟩ := num.surjective j
      exact ⟨.control k,rfl⟩
    have hw : WorkAddress N x := ⟨a,b,c,d,fun i he => h ⟨i,he⟩⟩
    obtain ⟨j,hj⟩ := e.surjective ⟨x,hw⟩
    exact ⟨.other j,congrArg Subtype.val hj⟩
  have init : WorkAddress N (entrySlot N 6) := by
    refine ⟨fun eq => ?_,fun eq => ?_,fun eq => ?_,fun eq => ?_,neq _⟩ <;>
      have bad := ent eq <;> revert bad <;> decide
  have fire : WorkAddress N (exitSlot N) :=
    ⟨exit_ne_entry _ _,exit_ne_entry _ _,exit_ne_entry _ _,exit_ne_entry _ _,exit_ne_target _⟩
  obtain ⟨flag,hf⟩ := e.surjective ⟨_,init⟩
  obtain ⟨pc,hp⟩ := e.surjective ⟨_,fire⟩
  let L : Layout p q s := ⟨Equiv.ofBijective f ⟨inj,surj⟩,flag⟩
  have hp' : L.slot (.other pc) = exitSlot N := congrArg Subtype.val hp
  exact ⟨s,L,pc,⟨rfl,fun j => ⟨num j,rfl⟩,rfl,congrArg Subtype.val hf,
    congrArg Fin.val hp'⟩,rfl,rfl,fun _ => rfl⟩

end

section
open G2TerminalTransport (exitSlot)
open NoPERawRecordError (reference)

/-- No time bound or precision is supplied by the caller. This is the
empty input only. A common all-words coefficient is a separate task.
Choose the positive scale of the unique empty-word pulse itself. -/
theorem EmptyWrite.numerical {N : NoPELayout.Layout p} {pc : Fin s} {u : Fin q}
    {A : Finset (Fin q)} {T : Alphabet (Fin p ⊕ Fin p)} {bs : Network p H d w}
    {old : AttentionBlock.Parameters p H d w} {J : Matrix (Fin p) (Fin p) ℚ} {K : ℚ} {i : ℕ}
    (out : EmptyWrite N L pc u A m T bs old J K i) :
    letI : Nonempty (Fin p ⊕ Fin p) := ⟨.inl (L.slot .carrier)⟩
    ∃ c : ℝ, 0 < c ∧ A7.proposed J (mergeInput T bs old [] i) (exitSlot N) = c ∧
    let last := dualLayer L pc u J A old K (outputGain old.eps c)
    let model := bs.map lower ++ [last]
    let guard := storeBits (radiusQ T) model
    let z := (reference T (bs.map lower) last [] (i+1)).mid
    z = mergeInput T bs old [] i ∧
    ∃ a : ℕ, ∃ γ : ℝ, 0 < γ ∧ γ ≤ TargetRow.margin m ∧
      let r := run T model a []
      (∀ j < i, |read (liftVec (r.output j)) (L.slot .accept)| ≤ 1/16) ∧
      (Frame L A (initial u ([] : List (Fin m))) (liftVec (r.output i))
          (γ/2) (dyadic (rowBits a 0 (i+1)+guard)) ∧
        (u ∉ A → read (liftVec (r.output i)) (L.slot .accept) = 0) ∧
        (u ∈ A → 1/4 ≤ read (liftVec (r.output i)) (L.slot .accept)) ∧
        (1/8 ≤ read (liftVec (r.output i)) (L.slot .accept) ↔ u ∈ A)) := by
  dsimp only
  obtain ⟨c,hc,addr,choose⟩ := out
  obtain ⟨eq,_,_,_,Λ,_,plan⟩ := choose c hc le_rfl
  obtain ⟨a,b,γ,ρ,budget,use⟩ := plan (i+1)
  obtain ⟨early,fr,_⟩ := use (by omega)
  exact ⟨c,hc,addr,eq,a,γ,budget.positive_cap,budget.margin,early,fr,fr.readout⟩
end

section
open C7DeployedLayout (Fits network)
open C7R6StackTable (Program)
open C7R7BinaryPublish (rawWidth nativeBody radius)
open C7R6Recirculate (ports)
open ConstantParserPrefixCost (parserTicks)
open G2DeployedParameters (groups gain config Costs Frozen clocks widen)
open G2TerminalTransport (armedRows prefixRows commit ArmedDispatch)
open PostC7BudgetSetup
set_option maxRecDepth 11500
set_option maxHeartbeats 2400000
set_option quotPrecheck false

variable {Q k : ℕ} (prog : Program Q 2 k) (st : Fin Q) (pin pout : Fin k)
local notation "sourceBody" => nativeBody prog st pin pout
local notation "sourceRows" => C7R8Retire.rows sourceBody radius


/-- Use all target states and the designated physical stacks. No
external initial frame, exit packet or slot bijection is required. -/
theorem ArmedWrite.on_layout (src : ArmedWrite prog st pin pout)
    (sz : ℕ) (safe : BudgetTape.SafeRoom (rawWidth Q k sz+4))
    {p : ℕ} (N : NoPELayout.Layout p) (fit : Fits (rawWidth Q k sz+4) N)
    (eps : ℚ) (heps : 0<eps) (costs : Costs)
    (num : Fin q ≃ Fin N.base.states) (u : Fin q) (A : Finset (Fin q)) (m : ℕ) :
    let rs := armedRows (rawWidth Q k sz+4) safe
    let net := C7R9Handoff.program (ports sourceBody) sourceRows sz rs
    let cfg := config costs p (groups net) eps
    let K : ℚ := gain eps
    let bs := network N (prefixRows fit net) eps K heps cfg.payloads
    let g := commit fit net
    let old := C7R3ReaderPrefix.compute N eps K heps g
    let i := 2+(parserTicks cfg.payloads+3)
    Frozen fit net eps heps costs ∧
      ∃ s : ℕ, ∃ L : Layout p q s, ∃ pc : Fin s,
        DeployedSlots N L pc ∧ L.slot .left = C7DeployedLayout.entrySlot N 22 ∧
        L.slot .right = C7DeployedLayout.entrySlot N 23 ∧
        (∀ j, L.slot (.control j) = C7DeployedLayout.targetAt N (num j)) ∧
        (∀ Kout : ℚ, (bs.map lower ++ [dualLayer L pc u g.A A old K Kout]).length = groups net+5) ∧
        EmptyWrite N L pc u A m (rawAlphabet N) bs old g.A K i := by
  intro rs net cfg K bs g old i
  obtain ⟨frozen,readout⟩ := src sz safe N fit eps heps costs
  obtain ⟨s,L,pc,slots,left,right,χ⟩ := deployed_slots N num
  exact ⟨frozen,s,L,pc,slots,left,right,χ,readout slots u A m⟩
end

section
set_option maxHeartbeats 2200000
set_option maxRecDepth 10500

theorem dual_zero_mix (L : Layout p q s) (pc : Fin s) (q₀ : Fin q) (Q : Matrix (Fin p) (Fin p) ℚ) (A : Finset (Fin q))
    (D : SampleSlots.Layout p) (eps K : ℚ) (heps : 0 < eps) (Kout : ℚ) :
    ∀ s, (dualLayer L pc q₀ Q A (baseBlock D eps K heps) K Kout).mix s = 0 := by
  intro s
  funext j
  change (∑ k : (Σ _ : Fin 2, Fin p), ((0:ℚ):ℝ) * s k.1 k.2) + ((0:ℚ):ℝ) = 0
  simp

theorem dual_rows [Nonempty (Fin p ⊕ Fin p)] (W : Wiring L D P)
    (pc : Fin s) (q₀ : Fin q) (distinct : pc ≠ L.initFlag)
    (M : Machine.Program q m) (body : Body L P M) (ports : ClockPorts L D)
    (A : Finset (Fin q))
    (hp : 0 < p) (eps K scalar : ℚ) (heps : 0 < eps)
    (hk : ScaleBounds.gain eps ≤ K) (μ : ℝ) (hμ : 0 < μ)
    (floor : μ ≤ targetFloor D body eps)
    (T : Alphabet (Fin p ⊕ Fin p)) (bit : Bool → Fin m) :
    let bs := timedNetwork D body hp eps K scalar heps
    let last := dualLayer L pc q₀ body.commit A (baseBlock D eps K heps) K (outputGain eps μ)
    let pre := bs.map lower
    let model := pre ++ [last]
    let guard := storeBits (radiusQ T) model
    ∃ G Λ : ℝ, 1 ≤ G ∧ 1 ≤ Λ ∧ ∀ D₀ : ℕ,
      ∃ a b γ ρ, Precision m D₀ a b q Λ (mergeGain L pc q₀ body.commit) μ (max Λ G) G γ ρ eps (outputGain eps μ) ∧
      ∀ (raw : List Bool) (i : ℕ),
      let r := run T model a raw
      let n := raw.length
      let word := raw.map bit
      n+2 ≤ i+1 → i+1 ≤ n+2+D₀*(n+1)^8 →
      (∀ j < i, Near (liftVec (r.output j))
        (NoPERawRecordError.reference T pre last raw (j+1)).hidden (1/16)) ∧
      ∀ c : ℝ, μ ≤ c →
      ExitFields L pc (A7.proposed body.commit
        (NoPERawRecordError.reference T pre last raw (i+1)).mid) c (Stack.encode word) →
      ∀ t : ℕ, let y := liftVec (r.output (i+t))
               let C := (Machine.step M)^[t] (initial q₀ word)
               Frame L A C y (allowance γ t) (dyadic (rowBits a n (i+t+1)+guard)) ∧
               allowance γ t ≤ TargetRow.margin m ∧
               (1/8 ≤ read y (L.slot .accept) ↔ C.state ∈ A) := by
  intro bs last pre model guard
  obtain ⟨G,hG,all⟩ := run_before T bs last (dual_zero_mix L pc q₀ body.commit A D eps K heps (outputGain eps μ))
  obtain ⟨Λ,hΛ,record⟩ := NoPERawRecordError.record_and_mid T pre last
  refine ⟨G,Λ,hG,hΛ,?_⟩
  intro D₀
  have bound : ScaleFloor D body A eps K μ :=
    fun u l r h hl hr hh => floor.trans (native_floor D body A hp heps hk u l r h hl hr hh)
  have amp : 0 ≤ mergeGain L pc q₀ body.commit := by
    unfold mergeGain
    exact_mod_cast GroupBudget.matrixBudget_nonneg _
  have leG : G ≤ max Λ G := le_max_right _ _
  obtain ⟨a,b,γ,ρ,plan⟩ :=
    choose_precision m D₀ q Λ _ μ (max Λ G) G eps (outputGain eps μ) hΛ amp hμ
      ((zero_le_one.trans hG).trans leG) (zero_le_one.trans hG)
      heps (outputGain_pos eps μ) (outputGain_large heps hμ)
  refine ⟨a,b,γ,ρ,plan,?_⟩
  intro raw i r n word hI endI
  let pi := path T pre last a raw
  let E := NoPERawRecordError.error T pre last a raw
  have start : E 0 = 0 := NoPERawRecordError.error_zero T pre last a raw
  have step (j : ℕ) (_ : j < i) : E (j+1) ≤ Λ*E j + rowError a (n+2) j :=
    (record a raw j).1
  constructor
  · intro j hj k
    have cap := prefix_sixteenth plan.toBudgetPlan hΛ hI endI E start
      (fun l _ => (record a raw l).1) (j+1) (by omega)
    exact (NoPERawRecordError.hidden_error T pre last a raw j k).trans cap
  intro c hc exit t
  have mid := (record a raw i).2
  let ref := (NoPERawRecordError.reference T pre last raw (i+1)).mid
  have hmid : Near (liftVec (pi.lastBlock.mid i)) ref
      (max Λ G * (E i + rowError a (n+2) i)) := by
    intro j
    have hn := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (mid j))
      (zero_lt_one.trans_le hΛ)
    exact (mid j).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hn)
  have output : pi.lastBlock.output = r.output := path_output T pre last a raw
  have length : word.length = n := List.length_map _
  have margin (j) := (allowance_le plan.positive_cap.le j).trans plan.margin
  suffices frames : ∀ j : ℕ,
      Frame L A ((Machine.step M)^[j] (initial q₀ word)) (liftVec (r.output (i+j)))
        (allowance γ j) (dyadic (rowBits a n (i+j+1)+guard)) from
    ⟨frames t,margin t,(frames t).readout.2.2⟩
  intro j
  induction j with
  | zero =>
    have frame := (dual_handoff (K := K) (B := baseBlock D eps K heps) (A := A) plan word length distinct
      hI endI pi.lastBlock E start step hc hmid exit).1
    rw [output] at frame
    rw [show allowance γ 0 = γ/2 by unfold allowance; ring]
    exact frame
  | succ j ih =>
    have ev := all a raw (i+1+j) (by change n+2 ≤ _; omega)
    dsimp only at ev
    rw [show i+1+j-1 = i+j by omega] at ev
    have len (k) : (stackWord (Machine.step M ((Machine.step M)^[j] (initial q₀ word))) k).length
        ≤ n+2*(j+1) := by
      have h := stack_length q₀ M word (j+1) k
      rwa [Function.iterate_succ_apply', length] at h
    have current := ih
    rw [show i+j+1 = i+1+j by omega] at current
    have next := dual_step W pc q₀ distinct M body ports A hp eps K scalar heps ((ScaleBounds.gain_pos heps).trans_le hk) (t := j) (guard := guard) plan hI leG _ len
      pi.lastBlock (sourceInputs bs pi.layerInputs) (liftVec (r.output (i+j)))
      (ih.scale_floor (margin j) body bound) current ev
    rw [output,show i+1+j = i+j.succ by omega] at next
    rw [Function.iterate_succ_apply']
    exact next

/-- The clocked loading gains are unchanged. Only the final FFN
and the actual guard of the resulting model are replaced. -/
theorem dual_readout [Nonempty (Fin p ⊕ Fin p)] (W : Wiring L D P)
    (pc : Fin s) (q₀ : Fin q) (distinct : pc ≠ L.initFlag)
    (M : Machine.Program q m) (body : Body L P M) (ports : ClockPorts L D)
    (A : Finset (Fin q))
    (hp : 0 < p) (eps K scalar : ℚ) (heps : 0 < eps)
    (hk : ScaleBounds.gain eps ≤ K) (μ : ℝ) (hμ : 0 < μ)
    (floor : μ ≤ targetFloor D body eps)
    (T : Alphabet (Fin p ⊕ Fin p)) (bit : Bool → Fin m)
    (heads : Fin 2 → Head p p) (g : Groups.Group p (2+body.width))
    (linear : g.D = 0) (matchA : g.A = body.commit) :
    let old := MultiHeadPhysical.block hp (by decide : 0 < 2) eps K heps heads g
    let bs := timedNetwork D body hp eps K scalar heps
    let last := dualLayer L pc q₀ body.commit A (baseBlock D eps K heps) K (outputGain eps μ)
    let pre := bs.map lower
    let model := pre ++ [last]
    let guard := storeBits (radiusQ T) model
    model.length = body.rows.length+5 ∧
    ∃ G Λ : ℝ, 1 ≤ G ∧ 1 ≤ Λ ∧ ∀ D₀ : ℕ,
      ∃ a b γ ρ, Precision m D₀ a b q Λ (mergeGain L pc q₀ body.commit) μ (max Λ G) G γ ρ eps (outputGain eps μ) ∧
      ∀ (raw : List Bool) (i : ℕ),
      let r := run T model a raw
      let n := raw.length
      let word := raw.map bit
      n+2 ≤ i+1 → i+1 ≤ n+2+D₀*(n+1)^8 →
      (∀ j < i, let z := mergeInput T bs old raw j
        Quiet L pc (A7.proposed body.commit z) ∧
        ∃ v, z = pair v) →
      ∀ c : ℝ, μ ≤ c →
      ExitFields L pc (A7.proposed body.commit (mergeInput T bs old raw i))
        c (Stack.encode word) →
      (∀ j < i, |read (liftVec (r.output j)) (L.slot .accept)| ≤ 1/16) ∧
      ∀ t : ℕ, let y := liftVec (r.output (i+t))
               let C := (Machine.step M)^[t] (initial q₀ word)
               Frame L A C y (allowance γ t) (dyadic (rowBits a n (i+t+1)+guard)) ∧
               allowance γ t ≤ TargetRow.margin m ∧
               (1/8 ≤ read y (L.slot .accept) ↔ C.state ∈ A) := by
  intro old bs last pre model guard
  have depth : model.length = body.rows.length+5 := by
    simp only [model,pre,List.length_append,List.length_map,List.length_cons,List.length_nil]
    exact timed_depth D body hp eps K scalar heps
  have hz : ∀ x, (lower old).mix x = 0 := by
    intro x
    erw [lower_mix old x]
    funext i
    simp [AttentionBlock.mix,old,MultiHeadPhysical.block,qmul]
  have hn := dual_zero_mix L pc q₀ body.commit A D eps K heps (outputGain eps μ)
  obtain ⟨G,Λ,hG,hΛ,select⟩ :=
    dual_rows W pc q₀ distinct M body ports A hp eps K scalar heps hk μ hμ floor T bit
  refine ⟨depth,G,Λ,hG,hΛ,?_⟩
  intro D₀
  obtain ⟨a,b,γ,ρ,plan,all⟩ := select D₀
  refine ⟨a,b,γ,ρ,plan,?_⟩
  intro raw i r n word lo hi live c hc exit
  have before (j : ℕ) (hj : j < i) :
      let z := mergeInput T bs old raw j
      Quiet L pc (A7.proposed body.commit z) ∧
        z + (lower old).feedForward z = (K:ℝ) • pair (A7.proposed body.commit z) := by
    intro z
    refine ⟨(live j hj).1,?_⟩
    rw [← matchA]
    exact old_merge hp (by decide : 0 < 2) eps K heps heads g linear z (live j hj).2
  have agreed := transfer_layer L pc T hp K body.commit bs old last hz hn rfl raw i (by
    intro j hj z
    obtain ⟨quiet,e⟩ := before j hj
    exact ⟨quiet,e,dual_quiet L pc q₀ body.commit A (baseBlock D eps K heps) K
      (outputGain eps μ) z quiet⟩)
  have early (j : ℕ) (hj : j < i) :
      |read (liftVec (r.output j)) (L.slot .accept)| ≤ 1/16 := by
    have eq0 := agreed.1 j hj
    have err := (all raw i lo hi).1 j hj (.inl (L.slot .accept))
    change |read (liftVec (r.output j)) (L.slot .accept) -
      read (NoPERawRecordError.reference T pre last raw (j+1)).hidden (L.slot .accept)| ≤ 1/16 at err
    rwa [eq0,sub_zero] at err
  refine ⟨early,?_⟩
  apply (all raw i lo hi).2 c hc
  rw [agreed.2]
  exact exit

end

section
set_option maxHeartbeats 1200000

/-- The source parameter is the extra width over the first 2p hidden
units. The evaluator enumerates every physical neuron. -/
theorem dual_width (L : Layout p q s) (pc : Fin s) (u : Fin q)
    (Q : Matrix (Fin p) (Fin p) ℚ) (A : Finset (Fin q))
    (B : AttentionBlock.Parameters p H d w) (K Kout : ℚ) :
    (dualLayer L pc u Q A B K Kout).r = 4*p+2*(q+s)+6 ∧
    (dualLayer L pc u Q A B K Kout).r = (finalLayer L pc u Q A B K).r+6 := by
  change Fintype.card (Hidden p (p+p+(A7.Gates q s+6))) = _ ∧
    Fintype.card (Hidden p (p+p+(A7.Gates q s+6))) =
      Fintype.card (Hidden p (p+p+A7.Gates q s))+6
  simp only [Hidden,A7.Gates,A7.Key,Fintype.card_sum,Fintype.card_fin,
    Fintype.card_prod,Fintype.card_bool]
  omega

private theorem relu_distance (x y : ℝ) : |relu x - relu y| ≤ |x-y| := by
  have a := le_abs_self (x-y)
  have b := neg_le_abs (x-y)
  rw [abs_le]
  simp only [relu,max_def]
  split_ifs <;> constructor <;> linarith

/-- Valid even for a negative uncorrected sum. This is the added
feature's bound, before the fixed rational output matrices. -/
theorem dual_feature_distance (x y T U : ℝ) :
    |A7Platform.D x T - A7Platform.D y U| ≤ 2*|x-y| + 16*|T-U| := by
  have pos := relu_distance (x-8*T) (y-8*U)
  have neg := relu_distance (-x-8*T) (-y-8*U)
  have a := abs_le.mp pos
  have b := abs_le.mp neg
  have h : |x-8*T-(y-8*U)| ≤ |x-y|+8*|T-U| := by
    apply abs_le.mpr
    constructor <;> linarith [le_abs_self (x-y),neg_le_abs (x-y),le_abs_self (T-U),neg_le_abs (T-U)]
  have k : |-x-8*T-(-y-8*U)| ≤ |x-y|+8*|T-U| := by
    apply abs_le.mpr
    constructor <;> linarith [le_abs_self (x-y),neg_le_abs (x-y),le_abs_self (T-U),neg_le_abs (T-U)]
  unfold A7Platform.D
  apply abs_le.mpr
  constructor <;> linarith only [a,b,h,k]

theorem dual_feature_bound (L : Layout p q s) (x y : Vec p) (δ : ℝ)
    (near : ∀ j, |x j-y j| ≤ δ) (i : Fin p) :
    |A7Platform.D (x i) (A7.controlSum L x) - A7Platform.D (y i) (A7.controlSum L y)| ≤
      (2+16*(q:ℝ))*δ := by
  have h : |A7.controlSum L x-A7.controlSum L y| ≤ (q:ℝ)*δ := by
    unfold A7.controlSum
    rw [← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simpa using (Finset.sum_le_sum
      (s := Finset.univ) (fun j _ => near (L.slot (.control j))))
  exact (dual_feature_distance _ _ _ _).trans (by linarith only [near i,h])

end

section
set_option maxHeartbeats 2400000
set_option maxRecDepth 11000

section
open T7FirstLower.Reached (Run)
open NoPEPrefixToK (Path path_gain)

theorem reached_before [Nonempty (Fin p ⊕ Fin p)] (T : Alphabet (Fin p ⊕ Fin p)) (bs : Network p 2 p w)
    (last : Layer (Fin p ⊕ Fin p)) (hz : ∀ s, last.mix s = 0)
    (R : ℝ) (hr : 1 ≤ R) :
    ∃ G : ℝ, 1 ≤ G ∧ ∀ {a g : ℕ} {word : List Bool}
      (r : Run T (bs.map lower ++ [last]) a g word)
      (pi : Path a (word.length+2) g last (bs.map lower) r.input),
      (∀ t, Bounded (liftVec (r.input t)) R) →
      ∀ i : ℕ, word.length+2 ≤ i →
      let x := sourceInputs bs pi.layerInputs
      let past := history bs a word.length g x i
      Before (fun v => layerNorm last.eps (pass bs past v).1)
        (liftVec (r.output (i-1))) (liftVec (pi.lastBlock.mid i))
        (dyadic (rowBits a word.length i+g)) (G*rowNoise a word.length (i+1)) G := by
  have big : 1 ≤ R+1 := by linarith
  obtain ⟨G,hG,near⟩ := path_gain (bs.map lower) last big
  refine ⟨G,hG,?_⟩
  intro a g word r pi bounded i hi x past
  have eq : pi.before i = fun v => layerNorm last.eps (pass bs past v).1 := by
    funext v
    exact (pi.before_zero_mix i v hz).trans
      (congrArg (layerNorm last.eps) (prefix_pass bs a word.length g i pi.layerInputs v))
  have fb := r.feedback (i-1) (by omega)
  rw [show i-1+1 = i by omega] at fb
  rw [← eq,← fb]
  have hb : ∀ j, Bounded (liftVec (r.input j)) (R+1) :=
    fun t k => (bounded t k).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨ev,st⟩ := near pi i hb
  constructor
  · rw [← evaluator_error]
    exact ev _ _ le_rfl (hb i) (fun j => by simp [rowError])
  · intro y h
    refine st _ _ _ (dyadic_nonneg _) (hb i) ?_ h
    intro j
    have b := (h j).trans (dyadic_le_one _)
    rw [abs_sub_comm] at b
    linarith [abs_sub_abs_le_abs_sub (y j) (liftVec (r.input i) j),bounded i j]

end

theorem loading_expanded {a n : ℕ} (E : ℕ → ℝ) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (start : E 0 = 0) {I : ℕ}
    (step : ∀ j < I, E (j+1) ≤ Λ*(E j + rowNoise a n (j+1))) :
    ∀ j ≤ I, E j ≤ (j:ℝ)*Λ^j*rowNoise a n 0 := by
  intro j hj
  induction j with
  | zero => simp [start]
  | succ j ih =>
    have hp : 0 ≤ Λ := zero_le_one.trans hΛ
    have h := mul_le_mul_of_nonneg_left (ih (by omega)) hp
    have hη : rowNoise a n (j+1) ≤ Λ^j*rowNoise a n 0 :=
      (noise_le (Nat.zero_le _)).trans
        (le_mul_of_one_le_left (dyadic_nonneg _) (one_le_pow₀ hΛ))
    refine (step j hj).trans ?_
    rw [mul_add]
    refine (add_le_add h (mul_le_mul_of_nonneg_left hη hp)).trans_eq ?_
    push_cast
    rw [pow_succ]
    ring
theorem expanded_input {a n i : ℕ} {Λ C₂ : ℝ} (E : ℕ → ℝ)
    (hΛ : 1 ≤ Λ) (hC₂ : 0 ≤ C₂)
    (start : E 0 = 0) (step : ∀ j < i, E (j+1) ≤ Λ*(E j + rowError a (n+2) j))
    {z ref : Phys p} (mid : Near z ref (C₂ * (E i + rowError a (n+2) i))) :
    Near z ref (C₂ * (((i+1:ℕ):ℝ)*Λ^(i+1)*rowNoise a n 0)) := by
  simp only [evaluator_error] at step mid
  have hi := loading_expanded (a := a) (n := n) E hΛ start step i le_rfl
  have hη : rowNoise a n (i+1) ≤ Λ^(i+1)*rowNoise a n 0 :=
    (noise_le (Nat.zero_le _)).trans
      (le_mul_of_one_le_left (dyadic_nonneg _) (one_le_pow₀ hΛ))
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΛ (Nat.le_add_right i 1)) (Nat.cast_nonneg (α := ℝ) i))
    (show 0 ≤ rowNoise a n 0 from dyadic_nonneg _)
  intro k
  refine (mid k).trans (mul_le_mul_of_nonneg_left ((add_le_add (hi.trans h) hη).trans_eq ?_) hC₂)
  push_cast
  ring

theorem expanded_sixteenth {n D a b I : ℕ} {Λ M μ C₂ G γ ρ : ℝ}
    (plan : BudgetPlan m D a b Λ M μ C₂ G γ ρ) (hΛ : 1 ≤ Λ)
    (hI : n+2 ≤ I) (endI : I ≤ n+2+D*(n+1)^8)
    (E : ℕ → ℝ) (zero : E 0 = 0)
    (step : ∀ j < I, E (j+1) ≤ Λ*(E j + rowError a (n+2) j))
    (j : ℕ) (hj : j ≤ I) : E j ≤ 1/16 := by
  have each (k : ℕ) (hk : k < I) : E (k+1) ≤ Λ*(E k + rowNoise a n (k+1)) := by
    rw [← evaluator_error]
    exact step k hk
  have h := loading_expanded E hΛ zero each j hj
  have mono : (j:ℝ)*Λ^j*rowNoise a n 0 ≤ (I:ℝ)*Λ^I*rowNoise a n 0 :=
    mul_le_mul_of_nonneg_right (mul_le_mul (by exact_mod_cast hj)
      (pow_le_pow_right₀ hΛ hj) (pow_nonneg (zero_le_one.trans hΛ) _) (by positivity))
        (dyadic_nonneg _)
  have hb : (2:ℝ) ≤ Stack.base m := by simp [Stack.base]
  have power : (16:ℝ) ≤ Stack.base m^(n+4) :=
    calc
      (16:ℝ) = 2^4 := by norm_num
      _ ≤ Stack.base m^4 := pow_le_pow_left₀ (by norm_num) hb 4
      _ ≤ Stack.base m^(n+4) := pow_le_pow_right₀ (Stack.base_gt_one m).le (by omega)
  refine h.trans (mono.trans ((plan.loader n I hI endI).1.trans ?_))
  apply (div_le_iff₀ (pow_pos (Stack.base_pos m) _)).mpr
  linarith only [dyadic_le_one b,power]


section
variable {D₀ a b : ℕ} {Λ μ C₂ G γ ρ : ℝ} {K Kout : ℚ}
  {A : Finset (Fin q)} {pc : Fin s} {q₀ : Fin q}
  {B : AttentionBlock.Parameters p H d w}
set_option maxHeartbeats 1200000

theorem expanded_handoff {Q : Matrix (Fin p) (Fin p) ℚ} (plan : Precision m D₀ a b q Λ (mergeGain L pc q₀ Q) μ C₂ G γ ρ B.eps Kout)
    (word : List (Fin m)) {n : ℕ} (length : word.length = n) (distinct : pc ≠ L.initFlag) {i guard : ℕ}
    (hI : n+2 ≤ i+1) (endI : i+1 ≤ n+2+D₀*(n+1)^8)
    {x : ℕ → (Fin p ⊕ Fin p) → ℚ}
    (block : Block a (n+2) guard (dualLayer L pc q₀ Q A B K Kout) true x)
    (E : ℕ → ℝ) (start : E 0 = 0)
    (step : ∀ j < i, E (j+1) ≤ Λ*(E j + rowError a (n+2) j))
    {ref : Phys p} {c : ℝ} (hc : μ ≤ c)
    (mid : Near (liftVec (block.mid i)) ref (C₂ * (E i + rowError a (n+2) i)))
    (exit : ExitFields L pc (A7.proposed Q ref) c (Stack.encode word)) :
    let y := liftVec (block.output i)
    let unit := dyadic (rowBits a n (i+1)+guard)
    Frame L A (initial q₀ word) y (γ/2) unit ∧
    (1/8 ≤ read y (L.slot .accept) ↔ q₀ ∈ A) := by
  subst n
  intro y unit
  have close := expanded_input E plan.expanding plan.local_nonneg start step mid
  let δ := C₂ * (((i+1:ℕ):ℝ)*Λ^(i+1)*rowNoise a word.length 0)
  have hd : 0 ≤ δ := mul_nonneg plan.local_nonneg (mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans plan.expanding) _))
    (dyadic_nonneg _))
  have pay := (plan.loader word.length (i+1) hI endI).2 guard c δ hc hd le_rfl
  obtain ⟨div,width,root,hw,eq⟩ := dual_store block i
  obtain ⟨small,large,tol,fine⟩ := plan.guards hc hw
    (pay.trans (half_le_self plan.positive_cap.le))
  unfold A7.proposed at exit
  have same := dual_safe (L := L) (pc := pc) (q₀ := q₀) (Q := Q) (u := q₀)
    (l := 0) (r := Stack.encode word) A B K Kout (plan.lower_scale.trans_le hc) hd (half_near close) small
    (by simp [install_eval,exit.carrier]) (by simp [install_eval,exit.left])
    (by simp [install_eval,exit.right])
    (by intro j; simp [install_eval,exit.dormant,exit.pulse,A7Platform.control]) (by
      intro j
      by_cases hj : j = pc
      · subst j
        simpa [install_eval,fixedBit,distinct] using (plan.lower_scale.trans_le hc).le
      by_cases hf : j = L.initFlag
      · subst j
        simpa [install_eval,fixedBit,hj,exit.flag] using (plan.lower_scale.trans_le hc).le
      simpa [install_eval,fixedBit,hj,hf] using exit.box j) (by norm_num)
    (by rw [abs_of_nonneg (Stack.encode_bounds word).1]
        linarith [(Stack.encode_bounds word).2,Stack.cap_lt_half m])
  rw [same] at root eq
  have acc : TerminalAccuracy L pc q₀ Q A B Kout (liftVec (block.mid i)) (A7Half.half ref) c δ div width
      (rowBits a word.length (i+1)+guard) :=
    ⟨plan.lower_scale.trans_le hc,plan.gain,hd,half_near close,small,large,root,tol,fine⟩
  have frame := exit_install acc word distinct exit
  rw [← eq] at frame
  exact ⟨⟨frame.stored,frame.left.trans pay,frame.right.trans pay⟩,frame.readout.2.2⟩

end

open NoPERawRecordError (reference)

/-- A fresh numerical run of the installed model through the first target
row. This needs neither the transition circuit nor any common FFN width.
Λ and a are fixed before any raw input. -/
theorem reached_first [Nonempty (Fin p ⊕ Fin p)] (L : Layout p q s)
    (pc : Fin s) (u : Fin q) (distinct : pc ≠ L.initFlag)
    (A : Finset (Fin q)) (T : Alphabet (Fin p ⊕ Fin p)) (m : ℕ)
    (pre : List (Layer (Fin p ⊕ Fin p))) (B : AttentionBlock.Parameters p H d w)
    (K : ℚ) (J : Matrix (Fin p) (Fin p) ℚ)
    (μ : ℝ) (hμ : 0 < μ) :
    let Kout := outputGain B.eps μ
    let last := dualLayer L pc u J A B K Kout
    let model := pre ++ [last]
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ D₀ : ℕ,
      ∃ a b γ ρ, Precision m D₀ a b q Λ (mergeGain L pc u J) μ Λ 0 γ ρ B.eps Kout ∧
      ∀ (raw : List Bool) (word : List (Fin m)) (i guard : ℕ) (r : T7FirstLower.Reached.Run T model a guard raw),
        let n := raw.length
        let ref := reference T pre last raw
        word.length = n → n+2 ≤ i+1 → i+1 ≤ n+2+D₀*(n+1)^8 →
        (∀ j < i, read (ref (j+1)).hidden (L.slot .accept) = 0) →
        (∀ j < i, |read (liftVec (r.output j)) (L.slot .accept)| ≤ 1/16) ∧
        ∀ c : ℝ, μ ≤ c →
          ExitFields L pc (A7.proposed J (ref (i+1)).mid) c (Stack.encode word) →
          Frame L A (initial u word) (liftVec (r.output i)) (γ/2)
            (dyadic (rowBits a n (i+1)+guard)) ∧
          (1/8 ≤ read (liftVec (r.output i)) (L.slot .accept) ↔ u ∈ A) := by
  intro Kout last model
  obtain ⟨_,Λ,_,hΛ,data⟩ := NoPEGeneralRecord.record_and_mid T pre last
  refine ⟨Λ,hΛ,?_⟩
  intro D₀
  have amp : 0 ≤ mergeGain L pc u J := by
    unfold mergeGain
    exact_mod_cast GroupBudget.matrixBudget_nonneg _
  obtain ⟨a,b,γ,ρ,plan⟩ := choose_precision m D₀ q Λ _ μ Λ 0 B.eps Kout
    hΛ amp hμ (zero_le_one.trans hΛ) le_rfl B.eps_pos (outputGain_pos _ _) (outputGain_large B.eps_pos hμ)
  refine ⟨a,b,γ,ρ,plan,?_⟩
  intro raw word i guard r n ref len lo hi silent
  obtain ⟨pi,output,_,E,start,record⟩ := data r plan.positive
  have step (j : ℕ) : E (j+1) ≤ Λ*(E j + rowError a (n+2) j) := (record j).1
  constructor
  · intro j hj
    have cap := expanded_sixteenth plan.toBudgetPlan hΛ lo hi E start
      (fun l _ => step l) (j+1) (by omega)
    have err := ((record j).2.1 (.inl (L.slot .accept))).trans cap
    change |read (liftVec (r.output j)) (L.slot .accept) -
      read (ref (j+1)).hidden (L.slot .accept)| ≤ 1/16 at err
    rwa [silent j hj,sub_zero] at err
  intro c hc exit
  have hand := expanded_handoff (B := B) (A := A) (K := K) (Q := J) plan word len distinct
    lo hi pi.lastBlock E start (fun j _ => step j) hc (record i).2.2 exit
  rw [output] at hand
  exact hand

theorem reached_rows_gain [Nonempty (Fin p ⊕ Fin p)] (W : Wiring L D P)
    (pc : Fin s) (q₀ : Fin q) (distinct : pc ≠ L.initFlag)
    (M : Machine.Program q m) (body : Body L P M) (ports : ClockPorts L D)
    (A : Finset (Fin q))
    (hp : 0 < p) (eps K scalar : ℚ) (heps : 0 < eps)
    (hk : ScaleBounds.gain eps ≤ K) (μ : ℝ) (hμ : 0 < μ)
    (floor : μ ≤ targetFloor D body eps)
    (Kout : ℚ) (hout : 0<Kout) (large : (eps:ℝ) ≤ ((Kout:ℝ)*μ)^2)
    (T : Alphabet (Fin p ⊕ Fin p)) (bit : Bool → Fin m) :
    let bs := timedNetwork D body hp eps K scalar heps
    let last := dualLayer L pc q₀ body.commit A (baseBlock D eps K heps) K Kout
    let pre := bs.map lower
    let model := pre ++ [last]
    ∃ G Λ : ℝ, 1 ≤ G ∧ 1 ≤ Λ ∧ ∀ D₀ : ℕ,
      ∃ a b γ ρ, Precision m D₀ a b q Λ (mergeGain L pc q₀ body.commit) μ (max Λ G) G γ ρ eps Kout ∧
      ∀ (raw : List Bool) (i guard : ℕ) (r : T7FirstLower.Reached.Run T model a guard raw),
      let n := raw.length
      let word := raw.map bit
      n+2 ≤ i+1 → i+1 ≤ n+2+D₀*(n+1)^8 →
      (∀ j < i, Near (liftVec (r.output j))
        (NoPERawRecordError.reference T pre last raw (j+1)).hidden (1/16)) ∧
      ∀ c : ℝ, μ ≤ c →
      ExitFields L pc (A7.proposed body.commit
        (NoPERawRecordError.reference T pre last raw (i+1)).mid) c (Stack.encode word) →
      ∀ t : ℕ, let y := liftVec (r.output (i+t))
               let C := (Machine.step M)^[t] (initial q₀ word)
               Frame L A C y (allowance γ t) (dyadic (rowBits a n (i+t+1)+guard)) ∧
               allowance γ t ≤ TargetRow.margin m ∧
               (1/8 ≤ read y (L.slot .accept) ↔ C.state ∈ A) := by
  intro bs last pre model
  obtain ⟨R,Λ,hR,hΛ,data⟩ := NoPEGeneralRecord.record_and_mid T pre last
  obtain ⟨G,hG,all⟩ := reached_before T bs last
    (dual_zero_mix L pc q₀ body.commit A D eps K heps Kout) R hR
  refine ⟨G,Λ,hG,hΛ,?_⟩
  intro D₀
  have bound : ScaleFloor D body A eps K μ :=
    fun u l r h hl hr hh => floor.trans (native_floor D body A hp heps hk u l r h hl hr hh)
  have amp : 0 ≤ mergeGain L pc q₀ body.commit := by
    unfold mergeGain
    exact_mod_cast GroupBudget.matrixBudget_nonneg _
  have leG : G ≤ max Λ G := le_max_right _ _
  obtain ⟨a,b,γ,ρ,plan⟩ :=
    choose_precision m D₀ q Λ _ μ (max Λ G) G eps Kout hΛ amp hμ
      ((zero_le_one.trans hG).trans leG) (zero_le_one.trans hG)
      heps hout large
  refine ⟨a,b,γ,ρ,plan,?_⟩
  intro raw i guard r n word hI endI
  obtain ⟨pi,output,bounded,E,start,record⟩ := data r plan.positive
  have step (j : ℕ) (_ : j < i) : E (j+1) ≤ Λ*(E j + rowError a (n+2) j) :=
    (record j).1
  constructor
  · intro j hj k
    have cap := expanded_sixteenth plan.toBudgetPlan hΛ hI endI E start
      (fun l _ => (record l).1) (j+1) (by omega)
    exact ((record j).2.1 k).trans cap
  intro c hc exit t
  have mid := (record i).2.2
  let ref := (NoPERawRecordError.reference T pre last raw (i+1)).mid
  have hmid : Near (liftVec (pi.lastBlock.mid i)) ref
      (max Λ G * (E i + rowError a (n+2) i)) := by
    intro j
    have hn := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (mid j))
      (zero_lt_one.trans_le hΛ)
    exact (mid j).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hn)
  have length : word.length = n := List.length_map _
  have margin (j) := (allowance_le plan.positive_cap.le j).trans plan.margin
  suffices frames : ∀ j : ℕ,
      Frame L A ((Machine.step M)^[j] (initial q₀ word)) (liftVec (r.output (i+j)))
        (allowance γ j) (dyadic (rowBits a n (i+j+1)+guard)) from
    ⟨frames t,margin t,(frames t).readout.2.2⟩
  intro j
  induction j with
  | zero =>
    have frame := (expanded_handoff (K := K) (B := baseBlock D eps K heps) (A := A) plan word length distinct
      hI endI pi.lastBlock E start step hc hmid exit).1
    rw [output] at frame
    rw [show allowance γ 0 = γ/2 by unfold allowance; ring]
    exact frame
  | succ j ih =>
    have ev := all r pi bounded (i+1+j) (by change n+2 ≤ _; omega)
    dsimp only at ev
    rw [show i+1+j-1 = i+j by omega] at ev
    have len (k) : (stackWord (Machine.step M ((Machine.step M)^[j] (initial q₀ word))) k).length
        ≤ n+2*(j+1) := by
      have h := stack_length q₀ M word (j+1) k
      rwa [Function.iterate_succ_apply', length] at h
    have current := ih
    rw [show i+j+1 = i+1+j by omega] at current
    have next := dual_step W pc q₀ distinct M body ports A hp eps K scalar heps ((ScaleBounds.gain_pos heps).trans_le hk) (t := j) (guard := guard) plan hI leG _ len
      pi.lastBlock (sourceInputs bs pi.layerInputs) (liftVec (r.output (i+j)))
      (ih.scale_floor (margin j) body bound) current ev
    rw [output,show i+1+j = i+j.succ by omega] at next
    rw [Function.iterate_succ_apply']
    exact next

theorem reached_rows [Nonempty (Fin p ⊕ Fin p)] (W : Wiring L D P)
    (pc : Fin s) (q₀ : Fin q) (distinct : pc ≠ L.initFlag)
    (M : Machine.Program q m) (body : Body L P M) (ports : ClockPorts L D)
    (A : Finset (Fin q))
    (hp : 0 < p) (eps K scalar : ℚ) (heps : 0 < eps)
    (hk : ScaleBounds.gain eps ≤ K) (μ : ℝ) (hμ : 0 < μ)
    (floor : μ ≤ targetFloor D body eps)
    (T : Alphabet (Fin p ⊕ Fin p)) (bit : Bool → Fin m) :
    let bs := timedNetwork D body hp eps K scalar heps
    let last := dualLayer L pc q₀ body.commit A (baseBlock D eps K heps) K (outputGain eps μ)
    let pre := bs.map lower
    let model := pre ++ [last]
    ∃ G Λ : ℝ, 1 ≤ G ∧ 1 ≤ Λ ∧ ∀ D₀ : ℕ,
      ∃ a b γ ρ, Precision m D₀ a b q Λ (mergeGain L pc q₀ body.commit) μ (max Λ G) G γ ρ eps (outputGain eps μ) ∧
      ∀ (raw : List Bool) (i guard : ℕ) (r : T7FirstLower.Reached.Run T model a guard raw),
      let n := raw.length
      let word := raw.map bit
      n+2 ≤ i+1 → i+1 ≤ n+2+D₀*(n+1)^8 →
      (∀ j < i, Near (liftVec (r.output j))
        (NoPERawRecordError.reference T pre last raw (j+1)).hidden (1/16)) ∧
      ∀ c : ℝ, μ ≤ c →
      ExitFields L pc (A7.proposed body.commit
        (NoPERawRecordError.reference T pre last raw (i+1)).mid) c (Stack.encode word) →
      ∀ t : ℕ, let y := liftVec (r.output (i+t))
               let C := (Machine.step M)^[t] (initial q₀ word)
               Frame L A C y (allowance γ t) (dyadic (rowBits a n (i+t+1)+guard)) ∧
               allowance γ t ≤ TargetRow.margin m ∧
               (1/8 ≤ read y (L.slot .accept) ↔ C.state ∈ A) :=
  reached_rows_gain W pc q₀ distinct M body ports A hp eps K scalar heps hk μ hμ floor
    (outputGain eps μ) (outputGain_pos eps μ) (outputGain_large heps hμ) T bit


/-- A single head width p at every head, one epsilon for the whole
stack and the full persistent dimension 2p. FFN width is independent. -/
theorem dual_shape_gain {M : Machine.Program q m} (body : Body L P M)
    (D : SampleSlots.Layout p) (pc : Fin s) (u : Fin q) (A : Finset (Fin q))
    (hp : 0<p) (eps K scalar : ℚ) (heps : 0<eps) (Kout : ℚ) :
    let bs := timedNetwork D body hp eps K scalar heps
    let last := dualLayer L pc u body.commit A (baseBlock D eps K heps) K Kout
    NoPEStandardWindowRun.Shape (bs.map lower ++ [last]) eps (2*p) := by
  intro bs last
  have ew (b : AttentionBlock.Parameters p 2 p (2+body.width)) (mem : b ∈ bs) :
      b.eps = eps := by
    simp only [bs,timedNetwork,NativeReaders.calculation,NativeReaders.withTail,
      MultiHeadPhysical.network,List.mem_cons,List.mem_map] at mem
    rcases mem with rfl | rfl | ⟨_,_,rfl⟩ <;> rfl
  refine ⟨heps,?_,?_,?_⟩
  · intro b hb
    rcases List.mem_append.mp hb with pre | tail
    · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp pre
      exact ew g hg
    · rw [List.mem_singleton.mp tail]
      rfl
  · simp only [Fintype.card_sum,Fintype.card_fin]; omega
  · intro b hb
    rcases List.mem_append.mp hb with pre | tail
    · obtain ⟨g,_,rfl⟩ := List.mem_map.mp pre
      intro j
      change p ≤ 2*p
      omega
    · rw [List.mem_singleton.mp tail]
      intro j
      change p ≤ 2*p
      omega

theorem dual_shape {M : Machine.Program q m} (body : Body L P M)
    (D : SampleSlots.Layout p) (pc : Fin s) (u : Fin q) (A : Finset (Fin q))
    (hp : 0<p) (eps K scalar : ℚ) (heps : 0<eps) (μ : ℝ) :
    let bs := timedNetwork D body hp eps K scalar heps
    let last := dualLayer L pc u body.commit A (baseBlock D eps K heps) K (outputGain eps μ)
    NoPEStandardWindowRun.Shape (bs.map lower ++ [last]) eps (2*p) :=
  dual_shape_gain body D pc u A hp eps K scalar heps (outputGain eps μ)

theorem reached_readout [Nonempty (Fin p ⊕ Fin p)] (W : Wiring L D P)
    (pc : Fin s) (q₀ : Fin q) (distinct : pc ≠ L.initFlag)
    (M : Machine.Program q m) (body : Body L P M) (ports : ClockPorts L D)
    (A : Finset (Fin q))
    (hp : 0 < p) (eps K scalar : ℚ) (heps : 0 < eps)
    (hk : ScaleBounds.gain eps ≤ K) (μ : ℝ) (hμ : 0 < μ)
    (floor : μ ≤ targetFloor D body eps)
    (T : Alphabet (Fin p ⊕ Fin p)) (bit : Bool → Fin m)
    (heads : Fin 2 → Head p p) (g : Groups.Group p (2+body.width))
    (linear : g.D = 0) (matchA : g.A = body.commit) :
    let old := MultiHeadPhysical.block hp (by decide : 0 < 2) eps K heps heads g
    let bs := timedNetwork D body hp eps K scalar heps
    let last := dualLayer L pc q₀ body.commit A (baseBlock D eps K heps) K (outputGain eps μ)
    let pre := bs.map lower
    let model := pre ++ [last]
    model.length = body.rows.length+5 ∧
    ∃ G Λ : ℝ, 1 ≤ G ∧ 1 ≤ Λ ∧ ∀ D₀ : ℕ,
      ∃ a b γ ρ, Precision m D₀ a b q Λ (mergeGain L pc q₀ body.commit) μ (max Λ G) G γ ρ eps (outputGain eps μ) ∧
      ∀ (raw : List Bool) (i guard : ℕ) (r : T7FirstLower.Reached.Run T model a guard raw),
      let n := raw.length
      let word := raw.map bit
      n+2 ≤ i+1 → i+1 ≤ n+2+D₀*(n+1)^8 →
      (∀ j < i, let z := mergeInput T bs old raw j
        Quiet L pc (A7.proposed body.commit z) ∧
        ∃ v, z = pair v) →
      ∀ c : ℝ, μ ≤ c →
      ExitFields L pc (A7.proposed body.commit (mergeInput T bs old raw i))
        c (Stack.encode word) →
      (∀ j < i, |read (liftVec (r.output j)) (L.slot .accept)| ≤ 1/16) ∧
      ∀ t : ℕ, let y := liftVec (r.output (i+t))
               let C := (Machine.step M)^[t] (initial q₀ word)
               Frame L A C y (allowance γ t) (dyadic (rowBits a n (i+t+1)+guard)) ∧
               allowance γ t ≤ TargetRow.margin m ∧
               (1/8 ≤ read y (L.slot .accept) ↔ C.state ∈ A) := by
  intro old bs last pre model
  have depth : model.length = body.rows.length+5 := by
    simp only [model,pre,List.length_append,List.length_map,List.length_cons,List.length_nil]
    exact timed_depth D body hp eps K scalar heps
  have hz : ∀ x, (lower old).mix x = 0 := by
    intro x
    erw [lower_mix old x]
    funext i
    simp [AttentionBlock.mix,old,MultiHeadPhysical.block,qmul]
  have hn := dual_zero_mix L pc q₀ body.commit A D eps K heps (outputGain eps μ)
  obtain ⟨G,Λ,hG,hΛ,select⟩ :=
    reached_rows W pc q₀ distinct M body ports A hp eps K scalar heps hk μ hμ floor T bit
  refine ⟨depth,G,Λ,hG,hΛ,?_⟩
  intro D₀
  obtain ⟨a,b,γ,ρ,plan,all⟩ := select D₀
  refine ⟨a,b,γ,ρ,plan,?_⟩
  intro raw i guard r n word lo hi live c hc exit
  have before (j : ℕ) (hj : j < i) :
      let z := mergeInput T bs old raw j
      Quiet L pc (A7.proposed body.commit z) ∧
        z + (lower old).feedForward z = (K:ℝ) • pair (A7.proposed body.commit z) := by
    intro z
    refine ⟨(live j hj).1,?_⟩
    rw [← matchA]
    exact old_merge hp (by decide : 0 < 2) eps K heps heads g linear z (live j hj).2
  have agreed := transfer_layer L pc T hp K body.commit bs old last hz hn rfl raw i (by
    intro j hj z
    obtain ⟨quiet,e⟩ := before j hj
    exact ⟨quiet,e,dual_quiet L pc q₀ body.commit A (baseBlock D eps K heps) K
      (outputGain eps μ) z quiet⟩)
  have early (j : ℕ) (hj : j < i) :
      |read (liftVec (r.output j)) (L.slot .accept)| ≤ 1/16 := by
    have eq0 := agreed.1 j hj
    have err := (all raw i guard r lo hi).1 j hj (.inl (L.slot .accept))
    change |read (liftVec (r.output j)) (L.slot .accept) -
      read (NoPERawRecordError.reference T pre last raw (j+1)).hidden (L.slot .accept)| ≤ 1/16 at err
    rwa [eq0,sub_zero] at err
  refine ⟨early,?_⟩
  apply (all raw i guard r lo hi).2 c hc
  rw [agreed.2]
  exact exit


theorem standard_readout [Nonempty (Fin p ⊕ Fin p)] (W : Wiring L D P)
    (pc : Fin s) (q₀ : Fin q) (distinct : pc ≠ L.initFlag)
    (M : Machine.Program q m) (body : Body L P M) (ports : ClockPorts L D)
    (A : Finset (Fin q))
    (hp : 0 < p) (eps K scalar : ℚ) (heps : 0 < eps)
    (hk : ScaleBounds.gain eps ≤ K) (μ : ℝ) (hμ : 0 < μ)
    (floor : μ ≤ targetFloor D body eps)
    (T : Alphabet (Fin p ⊕ Fin p)) (bit : Bool → Fin m)
    (heads : Fin 2 → Head p p) (g : Groups.Group p (2+body.width))
    (linear : g.D = 0) (matchA : g.A = body.commit) :
    let old := MultiHeadPhysical.block hp (by decide : 0 < 2) eps K heps heads g
    let bs := timedNetwork D body hp eps K scalar heps
    let last := dualLayer L pc q₀ body.commit A (baseBlock D eps K heps) K (outputGain eps μ)
    let pre := bs.map lower
    let model := pre ++ [last]
    let guard := NoPEStandardWindowRun.guard T model (2*p)
    let shape := dual_shape body D pc q₀ A hp eps K scalar heps μ
    model.length = body.rows.length+5 ∧
    ∃ G Λ : ℝ, 1 ≤ G ∧ 1 ≤ Λ ∧ ∀ D₀ : ℕ,
      ∃ a b γ ρ, Precision m D₀ a b q Λ (mergeGain L pc q₀ body.commit) μ (max Λ G) G γ ρ eps (outputGain eps μ) ∧
      ∀ (raw : List Bool) (i : ℕ),
      let r := NoPEStandardWindowRun.run T model a (2*p) shape raw
      let n := raw.length
      let word := raw.map bit
      n+2 ≤ i+1 → i+1 ≤ n+2+D₀*(n+1)^8 →
      (∀ j < i, let z := mergeInput T bs old raw j
        Quiet L pc (A7.proposed body.commit z) ∧
        ∃ v, z = pair v) →
      ∀ c : ℝ, μ ≤ c →
      ExitFields L pc (A7.proposed body.commit (mergeInput T bs old raw i))
        c (Stack.encode word) →
      (∀ j < i, |read (liftVec (r.output j)) (L.slot .accept)| ≤ 1/16) ∧
      ∀ t : ℕ, let y := liftVec (r.output (i+t))
               let C := (Machine.step M)^[t] (initial q₀ word)
               Frame L A C y (allowance γ t) (dyadic (rowBits a n (i+t+1)+guard)) ∧
               allowance γ t ≤ TargetRow.margin m ∧
               (1/8 ≤ read y (L.slot .accept) ↔ C.state ∈ A) := by
  intro old bs last pre model guard shape
  obtain ⟨depth,G,Λ,hG,hΛ,select⟩ :=
    reached_readout W pc q₀ distinct M body ports A hp eps K scalar heps hk μ hμ floor
      T bit heads g linear matchA
  refine ⟨depth,G,Λ,hG,hΛ,?_⟩
  intro D₀
  obtain ⟨a,b,γ,ρ,plan,all⟩ := select D₀
  exact ⟨a,b,γ,ρ,plan,fun raw i =>
    all raw i guard (NoPEStandardWindowRun.run T model a (2*p) shape raw)⟩
end

section
open G2TerminalTransport (exitSlot commit)
open C7DeployedLayout (Fits network)
open G2TargetPrefix (frontRows ordinaryRows Pulse inlet ClearAt)
open NoPERawRecordError (reference)
set_option maxHeartbeats 2800000
set_option maxRecDepth 11500

/-- The old front and the installed last block determine the window guard.
There is a single feedback run from BOS, with an actual stored first frame.
The caller may lower the floor before choosing the terminal gain. -/
def StandardEmpty (N : NoPELayout.Layout p) (L : Layout p q s)
    (pc : Fin s) (u : Fin q) (A : Finset (Fin q)) (m : ℕ)
    (T : Alphabet (Fin p ⊕ Fin p)) (bs : Network p 2 p w)
    (old : AttentionBlock.Parameters p 2 p w)
    (J : Matrix (Fin p) (Fin p) ℚ) (K : ℚ) (i : ℕ) : Prop :=
  letI : Nonempty (Fin p ⊕ Fin p) := ⟨.inl (L.slot .carrier)⟩
  ∃ c : ℝ, 0 < c ∧ A7.proposed J (mergeInput T bs old [] i) (exitSlot N) = c ∧
    A7.proposed J (mergeInput T bs old [] i) (L.slot .carrier) = c ∧
  ∀ μ : ℝ, 0 < μ → μ ≤ c →
    let Kout := outputGain old.eps μ
    let last := dualLayer L pc u J A old K Kout
    let model := bs.map lower ++ [last]
    let guard := NoPEStandardWindowRun.guard T model (2*p)
    let ref := reference T (bs.map lower) last []
    let z := (ref (i+1)).mid
    z = mergeInput T bs old [] i ∧
    ExitFields L pc (A7.proposed J z) c 0 ∧
    z + last.feedForward z = (Kout:ℝ) • pair (targetValues L A u c 0 0) ∧
    (∀ j < i, read (ref (j+1)).hidden (L.slot .accept) = 0) ∧
    ∃ hs : NoPEStandardWindowRun.Shape model old.eps (2*p),
      ∃ a : ℕ, ∃ γ : ℝ, 0 < a ∧ 0 < γ ∧ γ ≤ TargetRow.margin m ∧
        let r := NoPEStandardWindowRun.run T model a (2*p) hs []
        NoPEStandardWindowRun.Execution a 2 guard (NoPEStandardWindowRun.Cev T model)
          (NoPEStandardWindowRun.noPERadius T) model r.input r.output ∧
        (∀ j < i, |read (liftVec (r.output j)) (L.slot .accept)| ≤ 1/16) ∧
        (Frame L A (initial u ([] : List (Fin m))) (liftVec (r.output i))
            (γ/2) (dyadic (rowBits a 0 (i+1)+guard)) ∧
          (u ∉ A → read (liftVec (r.output i)) (L.slot .accept) = 0) ∧
          (u ∈ A → 1/4 ≤ read (liftVec (r.output i)) (L.slot .accept)) ∧
          (1/8 ≤ read (liftVec (r.output i)) (L.slot .accept) ↔ u ∈ A))

/-- Only the exact-model equalities in EmptyWrite are used. The numerical
records, grid and guard are reconstructed for the new standard run. -/
theorem EmptyWrite.standard {N : NoPELayout.Layout p} {pc : Fin s} {u : Fin q}
    {A : Finset (Fin q)} {T : Alphabet (Fin p ⊕ Fin p)} {bs : Network p 2 p w}
    {old : AttentionBlock.Parameters p 2 p w} {J : Matrix (Fin p) (Fin p) ℚ} {K : ℚ} {i : ℕ}
    (out : EmptyWrite N L pc u A m T bs old J K i)
    (distinct : pc ≠ L.initFlag) (lo : 1 ≤ i)
    (eps : ∀ b ∈ bs, b.eps = old.eps) :
    StandardEmpty N L pc u A m T bs old J K i := by
  let : Nonempty (Fin p ⊕ Fin p) := ⟨.inl (L.slot .carrier)⟩
  obtain ⟨c,hc,addr,cases⟩ := out
  refine ⟨c,hc,addr,?_,?_⟩
  · obtain ⟨eq,fields,_⟩ := cases c hc le_rfl
    rw [← eq]
    exact fields.carrier
  intro μ hμ bound Kout last model guard ref z
  obtain ⟨eq,fields,res,silent,_⟩ := cases μ hμ bound
  refine ⟨eq,fields,res,silent,?_⟩
  have hs : NoPEStandardWindowRun.Shape model old.eps (2*p) := by
    refine ⟨old.eps_pos,?_,?_,?_⟩
    · intro b hb
      rcases List.mem_append.mp hb with pre | tail
      · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp pre
        exact eps g hg
      · rw [List.mem_singleton.mp tail]
        rfl
    · simp only [Fintype.card_sum,Fintype.card_fin]; omega
    · intro b hb
      rcases List.mem_append.mp hb with pre | tail
      · obtain ⟨g,_,rfl⟩ := List.mem_map.mp pre
        intro j
        change p ≤ 2*p
        omega
      · rw [List.mem_singleton.mp tail]
        intro j
        change p ≤ 2*p
        omega
  obtain ⟨Λ,_,select⟩ := reached_first L pc u distinct A T m (bs.map lower) old K J μ hμ
  obtain ⟨a,b,γ,ρ,plan,go⟩ := select (i+1)
  let r := NoPEStandardWindowRun.run T model a (2*p) hs []
  have limits : 2 ≤ i+1 ∧ i+1 ≤ 2+(i+1)*(0+1)^8 := by simp; omega
  obtain ⟨early,hand⟩ := go [] [] i guard r rfl limits.1 limits.2 silent
  have fr := (hand c bound fields).1
  exact ⟨hs,a,γ,plan.positive,plan.positive_cap,plan.margin,
    NoPEStandardWindowRun.run_exact T model a (2*p) hs [],early,fr,fr.readout⟩

theorem pulse_standard {r t h k : ℕ} {N : NoPELayout.Layout p}
    {fit : Fits d N} {pr : C7R9Network.Program d r t}
    {eps K : ℚ} {heps : 0 < eps} {fs : List (List Bool)}
    (pulse : Pulse h fit pr eps K heps fs 0 ([] : List Bool).get k)
    {pc : Fin s} (slots : DeployedSlots N L pc) (u : Fin q)
    (A : Finset (Fin q)) (m : ℕ) :
    let bs := network N (frontRows h fit pr) eps K heps fs
    let g := commit fit pr
    let old := C7R3ReaderPrefix.compute N eps K heps g
    let i := 2+k
    (∀ Kout : ℚ, (bs.map lower ++ [dualLayer L pc u g.A A old K Kout]).length =
      h + G2DeployedParameters.groups pr + 5) ∧
    (∀ j ≤ i, ClearAt fit (inlet N (ordinaryRows h fit pr) g eps K heps fs [] j)) ∧
    StandardEmpty N L pc u A m (rawAlphabet N) bs old g.A K i := by
  intro bs g old i
  obtain ⟨prior,clear,_,c,pos,eq,addr,_⟩ := pulse.absolute []
  refine ⟨?_,clear,?_⟩
  · intro Kout
    have size := G2TargetPrefix.full_depth h fit pr eps K heps fs
    rw [G2TargetPrefix.full_network] at size
    simp only [List.length_append,List.length_cons,List.length_nil,List.length_map] at size ⊢
    exact size
  have hp : 0<p := by have := N.base.room; omega
  let : Nonempty (Fin p ⊕ Fin p) := ⟨.inl ⟨0,hp⟩⟩
  have lo : 1 ≤ i := by unfold i; omega
  have exactOut := empty_write pc u slots A m (rawAlphabet N) hp (by decide : 0 < 2) eps K heps
    (fun _ => BootNetwork.zeroHead N) g (G2TerminalTransport.commit_D fit pr) bs i lo
    ⟨prior,c,pos,eq,addr⟩
  apply exactOut.standard slots.distinct lo
  intro b hb
  simp only [bs,C7DeployedLayout.network,C7R3ReaderPrefix.net,List.mem_cons,List.mem_map] at hb
  rcases hb with rfl | rfl | ⟨_,_,rfl⟩ <;> rfl

end

section
open C7DeployedLayout (Fits network)
open C7R6StackTable (Program)
open C7R7BinaryPublish (rawWidth nativeBody radius)
open C7R6Recirculate (ports)
open ConstantParserPrefixCost (parserTicks)
open G2DeployedParameters (groups gain config Costs Frozen clocks widen)
open G2TerminalTransport (armedRows prefixRows commit ArmedDispatch)
open PostC7BudgetSetup
set_option maxRecDepth 11500
set_option maxHeartbeats 2400000
set_option quotPrecheck false

variable {Q k : ℕ} (prog : Program Q 2 k) (st : Fin Q) (pin pout : Fin k)
local notation "sourceBody" => nativeBody prog st pin pout
local notation "sourceRows" => C7R8Retire.rows sourceBody radius
open G2TargetPrefix (frontRows ordinaryRows Pulse inlet ClearAt)

/-- Every reserved layer is present before fixing the payloads and
calculating the empty prompt clock. -/
def PrefixWrite : Prop :=
  ∀ (h sz : ℕ) (safe : BudgetTape.SafeRoom (rawWidth Q k sz+4))
    {p : ℕ} (N : NoPELayout.Layout p) (fit : Fits (rawWidth Q k sz+4) N)
    (eps : ℚ) (heps : 0<eps) (costs : Costs)
    {q : ℕ} (num : Fin q ≃ Fin N.base.states) (u : Fin q) (A : Finset (Fin q)) (m : ℕ),
    let rs := armedRows (rawWidth Q k sz+4) safe
    let net := C7R9Handoff.program (ports sourceBody) sourceRows sz rs
    let cfg := config costs p (h+groups net) eps
    let K : ℚ := gain eps
    let bs := network N (frontRows h fit net) eps K heps cfg.payloads
    let g := commit fit net
    let old := C7R3ReaderPrefix.compute N eps K heps g
    let k₀ := parserTicks cfg.payloads+3
    let i := 2+k₀
    G2TargetPrefix.Fixed h fit net eps heps costs ∧
      Pulse h fit net eps K heps cfg.payloads 0 ([] : List Bool).get k₀ ∧
      ∃ s : ℕ, ∃ L : Layout p q s, ∃ pc : Fin s,
        DeployedSlots N L pc ∧ L.slot .left = C7DeployedLayout.entrySlot N 22 ∧
        L.slot .right = C7DeployedLayout.entrySlot N 23 ∧
        (∀ j, L.slot (.control j) = C7DeployedLayout.targetAt N (num j)) ∧
        (∀ Kout : ℚ, (bs.map lower ++ [dualLayer L pc u g.A A old K Kout]).length =
          h + groups net + 5) ∧
        (∀ j ≤ i, ClearAt fit (inlet N (ordinaryRows h fit net) g eps K heps cfg.payloads [] j)) ∧
        StandardEmpty N L pc u A m (rawAlphabet N) bs old g.A K i

theorem prefix_standard (dispatch : G2TargetPrefix.PrefixDispatch prog st pin pout) :
    PrefixWrite prog st pin pout := by
  intro h sz safe p N fit eps heps costs q num u A m rs net cfg K bs g old k₀ i
  obtain ⟨fixed,go⟩ := dispatch h sz safe N fit eps heps costs
  obtain ⟨t,b,c,v,z,trace,_,short,_⟩ := go 0 0 0 ([] : List Bool).get
  have pulse := (trace.empty rfl).pulse
  have eq := short (by decide)
  subst t
  obtain ⟨s,L,pc,slots,left,right,χ⟩ := deployed_slots N num
  exact ⟨fixed,pulse,s,L,pc,slots,left,right,χ,pulse_standard pulse slots u A m⟩

theorem standard_from_empty_kv : PrefixWrite C7R6ThresholdProgram.program C7R7ThresholdNative.entry
    C7R7ThresholdNative.inputPort C7R7ThresholdNative.outputPort :=
  prefix_standard _ _ _ _ G2TargetPrefix.from_empty_kv

end

namespace TargetInsert
open FiniteCircuit (basis dot_add dot_sub dot_basis dot_sum dot_zero)
open C7DeployedLayout (push push_image push_off compile compile_run compile_on compile_off)
open Groups (Group)
variable {k r : ℕ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 9500

private theorem appended (f : Fin k → ℚ) (g : Fin r → ℚ) (x : Fin (k+r) → ℝ) :
    dot (Fin.append f g) x =
      dot f (fun i => x (Fin.castAdd r i)) + dot g (fun i => x (Fin.natAdd k i)) := by
  simp only [dot,Fin.sum_univ_add,Fin.append_left,Fin.append_right]

def leftPad (r : ℕ) (g : Group p k) : Group p (k+r) where
  A := g.A
  C := Fin.append g.C 0
  D i := Fin.append (g.D i) 0

def rightPad (k : ℕ) (g : Group p r) : Group p (k+r) where
  A := g.A
  C := Fin.append 0 g.C
  D i := Fin.append 0 (g.D i)

theorem left_eval (r : ℕ) (g : Group p k) (v : Vec p) :
    Groups.eval (leftPad r g) v = Groups.eval g v := by
  funext i
  change dot (g.A i) v + dot (Fin.append (g.D i) (0 : Fin r → ℚ))
    (fun j => relu (dot ((leftPad r g).C j) v)) = dot (g.A i) v + dot (g.D i) _
  rw [appended,dot_zero,add_zero]
  have first (j : Fin k) : (leftPad r g).C (Fin.castAdd r j) = g.C j :=
    Fin.append_left g.C (0 : Fin r → Fin p → ℚ) j
  simp only [first]
  rfl

theorem right_eval (k : ℕ) (g : Group p r) (v : Vec p) :
    Groups.eval (rightPad k g) v = Groups.eval g v := by
  funext i
  change dot (g.A i) v + dot (Fin.append (0 : Fin k → ℚ) (g.D i))
    (fun j => relu (dot ((rightPad k g).C j) v)) = dot (g.A i) v + dot (g.D i) _
  rw [appended,dot_zero,zero_add]
  have last (j : Fin r) : (rightPad k g).C (Fin.natAdd k j) = g.C j :=
    Fin.append_right (0 : Fin k → Fin p → ℚ) g.C j
  simp only [last]
  rfl

theorem left_run (r : ℕ) (gs : List (Group p k)) (v : Vec p) :
    Groups.run (gs.map (leftPad r)) v = Groups.run gs v := by
  induction gs generalizing v with
  | nil => rfl
  | cons g gs ih => simp only [List.map_cons,Groups.run,left_eval,ih]

theorem right_run (k : ℕ) (gs : List (Group p r)) (v : Vec p) :
    Groups.run (gs.map (rightPad k)) v = Groups.run gs v := by
  induction gs generalizing v with
  | nil => rfl
  | cons g gs ih => simp only [List.map_cons,Groups.run,right_eval,ih]

open Classical in
def routed (e : Fin k ↪ Fin p) (f : Fin k → Fin r → ℚ) (j : Fin p) : Fin r → ℚ :=
  if h : ∃ i, e i=j then f h.choose else 0

theorem routed_dot (e : Fin k ↪ Fin p) (f : Fin k → Fin r → ℚ) (j : Fin p)
    (v : Vec r) : dot (routed e f j) v = push e (fun i => dot (f i) v) j := by
  classical
  by_cases h : ∃ i, e i=j <;> simp [routed,push,h]

def total (L : Layout p q s) : Fin p → ℚ := ∑ i, basis (L.slot (.control i))

theorem total_dot (L : Layout p q s) (v : Vec p) : dot (total L) v = A7.controlSum L v := by
  simp only [total,dot_sum,dot_basis,A7.controlSum]

/-- A single group moves the live part into a private target area on
clean inputs. When all target controls are off it is the identity on
every coordinate, with no size restriction on the other registers. -/
def switch (L : Layout p q s) (live sh : Fin k ↪ Fin p) : Group p (k+k) where
  A i := basis i - routed sh (fun _ => total L) i + routed live (fun _ => total L) i
  C := Fin.append (fun j => basis (live j) + total L) (fun j => basis (live j) - total L)
  D i := Fin.append (routed sh basis i - routed live basis i)
    (routed live basis i - routed sh basis i)

def moveValue (x t : ℝ) := relu (x+t) - relu (x-t) - t

theorem switch_eval (L : Layout p q s) (live sh : Fin k ↪ Fin p) (v : Vec p) :
    let y := fun j => moveValue (v (live j)) (A7.controlSum L v)
    Groups.eval (switch L live sh) v = v - push live y + push sh y := by
  classical
  intro y
  funext i
  change dot ((switch L live sh).A i) v + dot ((switch L live sh).D i)
    (fun j => relu (dot ((switch L live sh).C j) v)) = _
  simp only [switch,appended,Fin.append_left,Fin.append_right,dot_add,dot_sub,dot_basis,
    routed_dot,total_dot,Pi.add_apply,Pi.sub_apply,y,moveValue]
  by_cases h : ∃ j, live j=i <;> by_cases g : ∃ j, sh j=i <;> simp [push,h,g] <;> ring

theorem push_nil (e : Fin k ↪ Fin p) : push e 0 = 0 := by
  funext i
  by_cases h : ∃ j, e j=i <;> simp [push,h]

theorem switch_off (L : Layout p q s) (live sh : Fin k ↪ Fin p) (v : Vec p)
    (off : ∀ j, v (L.slot (.control j))=0) :
    Groups.eval (switch L live sh) v = v := by
  have zero : (fun j => moveValue (v (live j)) (A7.controlSum L v)) = 0 := by
    funext j
    simp [moveValue,A7.controlSum,off]
  rw [switch_eval,zero,push_nil,push_nil,sub_zero,add_zero]

theorem switch_on (L : Layout p q s) (live sh : Fin k ↪ Fin p) (v : Vec p)
    (one : A7.controlSum L v = 1) (box : ∀ j, |v (live j)| ≤ 1)
    (supported : push live (v ∘ live) = v) :
    Groups.eval (switch L live sh) v = push sh (v ∘ live) := by
  have take : (fun j => moveValue (v (live j)) (A7.controlSum L v)) = v ∘ live := by
    funext j
    have b := abs_le.mp (box j)
    simp only [moveValue,one,relu,Function.comp_apply,max_eq_left (show 0 ≤ v (live j)+1 by linarith),
      max_eq_right (show v (live j)-1 ≤ 0 by linarith)]
    ring
  rw [switch_eval,take,supported,sub_self,zero_add]

def restore (live sh : Fin k ↪ Fin p) : Matrix (Fin p) (Fin p) ℚ :=
  fun i => basis i - routed sh (fun j => basis (sh j)) i + routed live (fun j => basis (sh j)) i

theorem restore_eval (live sh : Fin k ↪ Fin p) (v : Vec p) :
    qmul (restore live sh) v = v - push sh (v ∘ sh) + push live (v ∘ sh) := by
  funext i
  change dot (restore live sh i) v = _
  simp only [restore,dot_add,dot_sub,dot_basis,routed_dot,Pi.add_apply,Pi.sub_apply]
  rfl

theorem restore_off (live sh : Fin k ↪ Fin p) (v : Vec p) (zero : ∀ j, v (sh j)=0) :
    qmul (restore live sh) v = v := by
  have hz : v ∘ sh = 0 := funext zero
  rw [restore_eval,hz,push_nil,push_nil,sub_zero,add_zero]

theorem restore_on (live sh : Fin k ↪ Fin p) (v : Vec k) :
    qmul (restore live sh) (push sh v) = push live v := by
  have eq : (push sh v) ∘ sh = v := funext (push_image sh v)
  rw [restore_eval,eq,sub_self,zero_add]

end TargetInsert

namespace TargetInsert
open C7DeployedLayout (push push_image push_off compile compile_run compile_on compile_off)
open Groups (Group)
set_option maxHeartbeats 1500000
set_option maxRecDepth 9500

abbrev size (q m : ℕ) := MachineCircuit.width q m + 2
abbrev bank (q m : ℕ) := (size q m + size q m) + MachineCircuit.hidden q m

def pick (q m : ℕ) : NativeTarget.Layout q m (size q m) := Fin.castAddEmb 2
def placed (live : Fin (size q m) ↪ Fin p) : NativeTarget.Layout q m p :=
  (pick q m).trans live

def rows (L : Layout p q s) (live sh : Fin (size q m) ↪ Fin p)
    (M : Machine.Program q m) : List (Group p (bank q m)) :=
  leftPad (MachineCircuit.hidden q m) (switch L live sh) ::
    (compile sh (NativeTarget.groups (pick q m) M)).map (rightPad (size q m + size q m))

theorem depth (L : Layout p q s) (live sh : Fin (size q m) ↪ Fin p)
    (M : Machine.Program q m) :
    (rows L live sh M).length = 1 + (Circuit.compile (TargetRow.program M)).length := by
  simp [rows,compile,NativeTarget.groups,extendGroups,Nat.add_comm]

private theorem zero_action {a b r : ℕ} (sh : Fin a ↪ Fin b) (g : Group a r) (v : Vec b)
    (free : ∀ i, v (sh i)=0) :
    Groups.eval (C7DeployedLayout.compileGroup sh g) v = v := by
  funext i
  by_cases hit : ∃ j, sh j=i
  · obtain ⟨j,rfl⟩ := hit
    rw [compile_on,free]
    have hz : v ∘ sh = 0 := funext free
    rw [hz]
    simp [Groups.eval,source,relu,qmul]
  · exact compile_off sh g v i hit

/-- Every reserved group, hence every prefix, acts as the identity
during loading. No assumptions on any clock or caller register. -/
theorem loading (L : Layout p q s) (live sh : Fin (size q m) ↪ Fin p)
    (M : Machine.Program q m) (v : Vec p)
    (off : ∀ j, v (L.slot (.control j))=0) (free : ∀ j, v (sh j)=0) :
    ∀ g ∈ rows L live sh M, Groups.eval g v = v := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl | past
  · rw [left_eval,switch_off L live sh v off]
  obtain ⟨g,mem,rfl⟩ := List.mem_map.mp past
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp mem
  rw [right_eval,zero_action sh b v free]

theorem loading_take (L : Layout p q s) (live sh : Fin (size q m) ↪ Fin p)
    (M : Machine.Program q m) (v : Vec p)
    (off : ∀ j, v (L.slot (.control j))=0) (free : ∀ j, v (sh j)=0) (n : ℕ) :
    Groups.run ((rows L live sh M).take n) v = v := by
  have all : ∀ gs : List (Group p (bank q m)), (∀ g ∈ gs, Groups.eval g v = v) →
      Groups.run gs v = v := by
    intro gs h
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      rw [Groups.run,h g List.mem_cons_self]
      exact ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
  exact all _ (fun g hg => loading L live sh M v off free g (List.mem_of_mem_take hg))

/-- The compressed and physical copies execute the same compiled target
and retain all other coordinates in their own register spaces. -/
theorem target_push (live : Fin (size q m) ↪ Fin p) (M : Machine.Program q m)
    (v : Vec (size q m)) :
    Groups.run (NativeTarget.groups (placed (q:=q) (m:=m) live) M) (push live v) =
      push live (Groups.run (NativeTarget.groups (pick q m) M) v) := by
  let act := Circuit.compile (TargetRow.program M)
  let hidden := Function.Embedding.refl (Fin (MachineCircuit.hidden q m))
  have agree : (fun j => push live v (placed (q:=q) (m:=m) live j)) =
      (fun j => v (pick q m j)) := funext (fun j => push_image live v (pick q m j))
  unfold NativeTarget.groups
  funext i
  by_cases onLive : ∃ j, live j=i
  · obtain ⟨j,rfl⟩ := onLive
    rw [push_image]
    by_cases onMachine : ∃ t, pick q m t=j
    · obtain ⟨t,rfl⟩ := onMachine
      exact (congrFun (extendGroups_reads (placed (q:=q) (m:=m) live) hidden act (push live v)) t).trans
        ((congrArg (fun x => Groups.run act x t) agree).trans
          (congrFun (extendGroups_reads (pick q m) hidden act v) t).symm)
    · have miss : ∀ t, placed (q:=q) (m:=m) live t ≠ live j :=
        fun t he => onMachine ⟨t,live.injective he⟩
      rw [extendGroups_keeps _ _ _ _ _ miss,push_image,
        extendGroups_keeps _ _ _ _ _ (fun t he => onMachine ⟨t,he⟩)]
  · have miss : ∀ t, placed (q:=q) (m:=m) live t ≠ i :=
      fun t he => onLive ⟨pick q m t,he⟩
    rw [extendGroups_keeps _ _ _ _ _ miss,push_off live v i onLive,push_off live _ i onLive]

theorem target (live sh : Fin (size q m) ↪ Fin p) (M : Machine.Program q m)
    (A : Finset (Fin q)) (u : Fin q) (l r : ℝ)
    (hl : |l| ≤ 1) (hr : |r| ≤ 1)
    (support : push live (clean L A u l r ∘ live) = clean L A u l r) :
    let v := clean L A u l r
    let out := Groups.run (NativeTarget.groups (pick q m) M) (v ∘ live)
    Groups.run (rows L live sh M) v = push sh out ∧
      push live out = Groups.run (NativeTarget.groups (placed (q:=q) (m:=m) live) M) v := by
  intro v out
  have one : A7.controlSum L v = 1 := by
    simp [v,clean,targetValues,A7.controlSum,A7Platform.control]
  have box (j) : |v (live j)| ≤ 1 := by
    obtain ⟨i,h⟩ := L.slot.surjective (live j)
    rw [← h]
    cases i with
    | control j => by_cases hu : j = u <;> simp [v,clean,targetValues,A7Platform.control,hu]
    | accept => by_cases hu : u ∈ A <;> simp [v,clean,targetValues,hu]
    | other j => by_cases hu : j = L.initFlag <;> simp [v,clean,targetValues,fixedBit,hu]
    | _ => simp [v,clean,targetValues,hl,hr]
  constructor
  · rw [rows,Groups.run,left_eval,switch_on L live sh v one box support,right_run,compile_run]
  · have back := target_push live M (v ∘ live)
    rw [show push live (v ∘ live) = v from support] at back
    exact back.symm

end TargetInsert

namespace TargetInsert
open C7DeployedLayout (push push_image push_off)
open Groups (Group)

variable (live sh : Fin (size q m) ↪ Fin p) (M : Machine.Program q m)

theorem support (wires : Wiring L D (placed (q:=q) (m:=m) live))
    (keep : ∃ i, live i = L.slot (.other L.initFlag)) (readout : ∃ i, live i = L.slot .accept)
    (A : Finset (Fin q)) (u : Fin q) (l r : ℝ) :
    push live (clean L A u l r ∘ live) = clean L A u l r := by
  funext i
  by_cases hit : ∃ j, live j = i
  · obtain ⟨j,rfl⟩ := hit
    rw [push_image]
    rfl
  rw [push_off _ _ _ hit]
  obtain ⟨i,rfl⟩ := L.slot.surjective i
  cases i with
  | carrier => exact (hit ⟨pick q m (regIndex q m MachineCircuit.carrier),wires.carrier⟩).elim
  | control j => exact (hit ⟨pick q m (regIndex q m (MachineCircuit.old (.inl j))),wires.control j⟩).elim
  | left => exact (hit ⟨pick q m (regIndex q m (MachineCircuit.old (.inr 0))),wires.left⟩).elim
  | right => exact (hit ⟨pick q m (regIndex q m (MachineCircuit.old (.inr 1))),wires.right⟩).elim
  | accept => exact (hit readout).elim
  | other i =>
    have hi : i ≠ L.initFlag := by rintro rfl; exact hit keep
    simp [clean,targetValues,fixedBit,hi]

/-- Restore the full computation after ordinary groups acting on a
disjoint area. The matrix belongs to the same final layer. -/
def body (wires : Wiring L D (placed (q:=q) (m:=m) live))
    (keep : ∃ i, live i = L.slot (.other L.initFlag)) (readout : ∃ i, live i = L.slot .accept)
    (gs : List (Group p w)) (J : Matrix (Fin p) (Fin p) ℚ)
    (fixed : ∀ y, qmul J (Groups.run gs (push sh y)) = push sh y) :
    Body L (placed (q:=q) (m:=m) live) M where
  width := bank q m + w
  rows := (rows L live sh M).map (leftPad w) ++ gs.map (rightPad (bank q m))
  commit := restore live sh * J
  onTarget := by
    intro A u l r hl hr
    obtain ⟨entry,exit⟩ := target live sh M A u l r hl hr
      (support (q:=q) (m:=m) live wires keep readout A u l r)
    rw [Groups.run_append,left_run,right_run,entry,merge_eval,fixed,restore_on,exit]

end TargetInsert

namespace TargetInsert
open C7DeployedLayout (push push_image push_off compile compile_run compile_on compile_off)
open Groups (Group)
set_option maxHeartbeats 2400000
set_option maxRecDepth 9400

variable (live sh : Fin (size q m) ↪ Fin p) (M : Machine.Program q m)

/-- Neither side of the routing uses any of the five work cells or
clock cells. Each such cell is left unchanged even on intermediate rows. -/
theorem keeps (L : Layout p q s) (i : Fin p)
    (left : ∀ j, live j ≠ i) (right : ∀ j, sh j ≠ i) (v : Vec p) :
    ∀ g ∈ rows L live sh M, Groups.eval g v i = v i := by
  have a : ¬ ∃ j, live j=i := fun ⟨j,e⟩ => left j e
  have b : ¬ ∃ j, sh j=i := fun ⟨j,e⟩ => right j e
  intro g mem
  rcases List.mem_cons.mp mem with rfl | past
  · rw [left_eval,switch_eval]
    simp only [Pi.add_apply,Pi.sub_apply,push_off _ _ _ a,push_off _ _ _ b,sub_zero,add_zero]
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp past
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp hg
  rw [right_eval,compile_off _ _ _ _ b]

theorem keeps_prefix (L : Layout p q s) (i : Fin p)
    (left : ∀ j, live j ≠ i) (right : ∀ j, sh j ≠ i) (v : Vec p) (n : ℕ) :
    Groups.run ((rows L live sh M).take n) v i = v i := by
  have all (gs : List (Group p (bank q m))) (sub : ∀ g ∈ gs, g ∈ rows L live sh M) :
      Groups.run gs v i = v i := by
    induction gs generalizing v with
    | nil => rfl
    | cons g gs ih =>
      rw [Groups.run,ih _ (fun x hx => sub x (List.mem_cons_of_mem _ hx))]
      exact keeps live sh M L i left right v g (sub g List.mem_cons_self)
  exact all _ (fun _ hg => List.mem_of_mem_take hg)

/-- For any differing values in unused work cells, all outputs other
than the identity residual on those cells are equal. -/
theorem independent (L : Layout p q s) (v x : Vec p)
    (cl : ∀ j, v (live j) = x (live j))
    (cs : ∀ j, v (sh j) = x (sh j))
    (cc : ∀ j, v (L.slot (.control j)) = x (L.slot (.control j))) :
    ∀ g ∈ rows L live sh M, Groups.eval g v - v = Groups.eval g x - x := by
  intro g mem
  rcases List.mem_cons.mp mem with rfl | past
  · have tc : A7.controlSum L v = A7.controlSum L x := by simp only [A7.controlSum,cc]
    rw [left_eval,left_eval,switch_eval,switch_eval]
    simp only [cl,tc]
    abel
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp past
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp hg
  rw [right_eval,right_eval]
  have eq : v ∘ sh = x ∘ sh := funext cs
  funext i
  by_cases inSh : ∃ j, sh j=i
  · obtain ⟨j,rfl⟩ := inSh
    rw [Pi.sub_apply,Pi.sub_apply,compile_on,compile_on,eq,cs]
  · rw [Pi.sub_apply,Pi.sub_apply,compile_off _ _ _ _ inSh,compile_off _ _ _ _ inSh,sub_self,sub_self]

end TargetInsert

namespace TargetInsert
open C7DeployedLayout (push push_image push_off extraAt extra_injective extra_disjoint Fits)
open MachineCircuit (Reg width)
set_option maxHeartbeats 2300000
set_option maxRecDepth 9800

variable {N : NoPELayout.Layout p} {pc : Fin s}

theorem spare_if (slots : DeployedSlots N L pc)
    (ll : L.slot .left = C7DeployedLayout.entrySlot N 22)
    (rr : L.slot .right = C7DeployedLayout.entrySlot N 23)
    (i : Fin p) (good : (1 ≤ i.val ∧ i.val ≤ 5) ∨ (9 ≤ i.val ∧ i.val ≤ 14) ∨
      24+N.base.states ≤ i.val) :
    spare L i := by
  obtain ⟨j,rfl⟩ := L.slot.surjective i
  cases j with
  | carrier => rw [slots.carrier] at good; change (1≤0 ∧ 0≤5) ∨ (9≤0 ∧ 0≤14) ∨ 24+N.base.states≤0 at good; omega
  | left => rw [ll] at good; change (1≤22 ∧ 22≤5) ∨ (9≤22 ∧ 22≤14) ∨ 24+N.base.states≤22 at good; omega
  | right => rw [rr] at good; change (1≤23 ∧ 23≤5) ∨ (9≤23 ∧ 23≤14) ∨ 24+N.base.states≤23 at good; omega
  | accept => rw [slots.accept] at good; change (1≤21 ∧ 21≤5) ∨ (9≤21 ∧ 21≤14) ∨ 24+N.base.states≤21 at good; omega
  | control j =>
    obtain ⟨a,eq⟩ := slots.control j
    rw [eq] at good
    change (1≤24+a.val ∧ 24+a.val≤5) ∨ (9≤24+a.val ∧ 24+a.val≤14) ∨
      24+N.base.states≤24+a.val at good
    omega
  | other j =>
    refine ⟨j,?_,rfl⟩
    intro eq
    rw [eq,slots.flag] at good
    change (1≤6 ∧ 6≤5) ∨ (9≤6 ∧ 6≤14) ∨ 24+N.base.states≤6 at good
    omega

def regPort (L : Layout p q s) (sh : Fin (size q m) ↪ Fin p) : Reg q m → Fin p
  | .inl _ => L.slot .carrier
  | .inr (.inl (.inl j)) => L.slot (.control j)
  | .inr (.inl (.inr b)) => if b=0 then L.slot .left else L.slot .right
  | .inr (.inr t) => sh (pick q m (regIndex q m (.inr (.inr t))))

theorem reg_injective (L : Layout p q s) (sh : Fin (size q m) ↪ Fin p)
    (fresh : ∀ j, spare L (sh j)) :
    Function.Injective (regPort (m:=m) L sh) := by
  have vs (i) : sh i ≠ L.slot .carrier ∧ sh i ≠ L.slot .left ∧ sh i ≠ L.slot .right ∧
      ∀ c, sh i ≠ L.slot (.control c) := by
    obtain ⟨j,_,h⟩ := fresh i
    simp [h]
  have u := fun i => (vs i).1
  have v := fun i => (vs i).2.1
  have w := fun i => (vs i).2.2.1
  have z := fun i => (vs i).2.2.2
  intro a b
  rcases a with i | ((c | k) | x) <;> rcases b with j | ((d | n) | y)
  all_goals try fin_cases i
  all_goals try fin_cases j
  all_goals try fin_cases k
  all_goals try fin_cases n
  all_goals simp [regPort,u,v,w,z,fun i => (u i).symm,fun i => (v i).symm,
    fun i => (w i).symm,fun i c => (z i c).symm]


variable (L : Layout p q s) (sh : Fin (size q m) ↪ Fin p)

def extras (i : Fin 2) := if i=0 then L.slot (.other L.initFlag) else L.slot .accept

theorem disjoint (fresh : ∀ j, spare L (sh j)) (a : Reg q m) (b : Fin 2) :
    regPort L sh a ≠ extras L b := by
  rcases a with i | ((c | k) | x)
  · simp [regPort,extras]; split <;> simp
  · simp [regPort,extras]; split <;> simp
  · fin_cases k <;> fin_cases b <;> simp [regPort,extras]
  · obtain ⟨j,ne,h⟩ := fresh (pick q m (regIndex q m (.inr (.inr x))))
    fin_cases b <;> simp [regPort,extras,h,ne]

def livePorts (fresh : ∀ j, spare L (sh j)) : Fin (size q m) ↪ Fin p where
  toFun := Fin.append (regPort L sh ∘ (regIndex q m).symm) (extras L)
  inj' := by
    intro i j
    refine Fin.addCases ?_ ?_ i <;> intro a <;> refine Fin.addCases ?_ ?_ j <;> intro b
    · rw [Fin.append_left,Fin.append_left]
      intro e
      exact congrArg _ ((regIndex q m).symm.injective (reg_injective L sh fresh e))
    · rw [Fin.append_left,Fin.append_right]
      exact fun e => (disjoint L sh fresh _ _ e).elim
    · rw [Fin.append_left,Fin.append_right]
      exact fun e => (disjoint L sh fresh _ _ e.symm).elim
    · rw [Fin.append_right,Fin.append_right]
      fin_cases a <;> fin_cases b <;> simp [extras]

theorem placed_port (fresh : ∀ j, spare L (sh j)) (a : Reg q m) :
    placed (q:=q) (m:=m) (livePorts L sh fresh) (regIndex q m a) = regPort L sh a := by
  change Fin.append _ _ (Fin.castAdd 2 _) = _
  rw [Fin.append_left,Function.comp_apply,Equiv.symm_apply_apply]

theorem keep_read (fresh : ∀ j, spare L (sh j)) :
    (∃ i, livePorts L sh fresh i = L.slot (.other L.initFlag)) ∧
      ∃ i, livePorts L sh fresh i = L.slot .accept := by
  constructor
  · refine ⟨Fin.natAdd _ (0 : Fin 2),?_⟩
    exact Fin.append_right _ _ _
  · refine ⟨Fin.natAdd _ (1 : Fin 2),?_⟩
    exact Fin.append_right _ _ _

theorem wires (fresh : ∀ j, spare L (sh j))
    (slots : DeployedSlots D.base L pc)
    (ll : L.slot .left = C7DeployedLayout.entrySlot D.base 22)
    (rr : L.slot .right = C7DeployedLayout.entrySlot D.base 23) :
    Wiring L D (placed (q:=q) (m:=m) (livePorts L sh fresh)) ∧ ClockPorts L D := by
  have eq := placed_port (m:=m) L sh fresh
  refine ⟨⟨slots.carrier.symm,slots.flag.symm,fun i h => spare_if slots ll rr i (.inl h),
    spare_if slots ll rr _ (.inr (.inl (by change 9≤9 ∧ 9≤14; decide))),?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · rw [NativeTarget.carrier,eq]; rfl
  · intro j
    rw [NativeTarget.controlSlot,eq]; rfl
  · rw [NativeTarget.stackSlot,eq]
    rfl
  · rw [NativeTarget.stackSlot,eq]
    rfl
  · intro j; rw [eq]; exact fresh _
  · intro j; rw [eq]; exact fresh _
  · intro j; rw [eq]; exact fresh _
  · intro j lo hi
    exact spare_if slots ll rr _ (.inr (.inl ⟨Nat.le_trans (by decide : 9≤10) lo,hi⟩))


theorem live_avoids (fresh : ∀ j, spare L (sh j)) (i : Fin p) (hi : spare L i)
    (exclude : ∀ j, sh j ≠ i) :
    ∀ j, livePorts L sh fresh j ≠ i := by
  intro j
  obtain ⟨t,ne,rfl⟩ := hi
  refine Fin.addCases ?_ ?_ j
  · intro a
    change Fin.append _ _ (Fin.castAdd 2 a) ≠ _
    rw [Fin.append_left,Function.comp_apply]
    rcases (regIndex q m).symm a with b | ((c | k) | x)
    · simp [regPort]
    · simp [regPort]
    · fin_cases k <;> simp [regPort]
    · exact exclude _
  · intro a
    change Fin.append _ _ (Fin.natAdd _ a) ≠ _
    rw [Fin.append_right]
    fin_cases a <;> simp [extras,ne.symm]

end TargetInsert

namespace TargetInsert
open C7DeployedLayout (push push_image push_off extraAt extra_injective extra_disjoint Fits)
open G2TerminalTransport (rawOrdinary rawCommit)
set_option maxHeartbeats 2200000
set_option maxRecDepth 10500

variable {N : NoPELayout.Layout p} {pc : Fin s} {k : ℕ}
  (room : (5+k)+(C7R9Network.width d-205) ≤ NoPELayout.workCount N)

def area : Fin k ↪ Fin p where
  toFun i := extraAt room (Fin.natAdd 5 i)
  inj' := fun _ _ h => (Fin.natAddEmb 5).injective (extra_injective room h)

def swapAt (i : Fin 5) := extraAt room (Fin.castAdd k i)

theorem apart (j : Fin k) (i : Fin 5) : area room j ≠ swapAt room i := by
  intro e
  have bad : 5+j.val=i.val := congrArg Fin.val (extra_injective room e)
  omega

theorem area_off (fit : Fits d N) (j : Fin k) (i) :
    area room j ≠ C7DeployedLayout.move fit i :=
  extra_disjoint fit room _ i

theorem unused (slots : DeployedSlots N L pc)
    (ll : L.slot .left = C7DeployedLayout.entrySlot N 22)
    (rr : L.slot .right = C7DeployedLayout.entrySlot N 23)
    (i : Fin (5+k)) : spare L (extraAt room i) := by
  apply spare_if slots ll rr
  right; right
  refine le_trans ?_ (NoPELayout.compiled_range N _)
  change 24+N.base.states ≤ 24+N.base.states+N.base.controls+
    N.digitalCount+N.shadowCount+N.analogCount
  omega

theorem area_fixed {r t : ℕ} (fit : Fits d N) (pr : C7R9Network.Program d r t)
    (v : Vec k) :
    qmul (rawCommit fit pr).A (Groups.run (rawOrdinary fit pr) (push (area room) v)) =
      push (area room) v := by
  let x := push (area room) v
  have empty (j) : x (C7DeployedLayout.move fit j)=0 :=
    push_off _ _ _ (fun ⟨i,h⟩ => area_off room fit i j h)
  have step {w : ℕ} (a : Groups.Group (C7R9Network.width d) w) :
      Groups.eval (C7DeployedLayout.compileGroup (C7DeployedLayout.move fit) a) x=x :=
    zero_action _ a x empty
  have plain (gs : List (Groups.Group (C7R9Network.width d) (G2DeployedParameters.hidden d r t))) :
      Groups.run (C7DeployedLayout.compile (C7DeployedLayout.move fit) gs) x=x := by
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      simp only [C7DeployedLayout.compile,List.map_cons,Groups.run,step] at ih ⊢
      exact ih
  change qmul (rawCommit fit pr).A
    (Groups.run (C7DeployedLayout.compile _ (G2TerminalTransport.baseOrdinary pr)) x) = x
  rw [plain]
  have same : Groups.eval (rawCommit fit pr) x=x := step _
  funext i
  simpa [Groups.eval,source,G2TerminalTransport.rawCommit_D,qmul] using congrFun same i

end TargetInsert

namespace TargetInsert
open C7DeployedLayout (push push_off Fits extraAt)
open G2TerminalTransport (rawOrdinary rawCommit)
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

variable {pc : Fin s} {r t : ℕ}
  (fit : Fits d D.base) (pr : C7R9Network.Program d r t)
  (room : (5+size q m)+(C7R9Network.width d-205) ≤ NoPELayout.workCount D.base)
  (slots : DeployedSlots D.base L pc)
  (ll : L.slot .left = C7DeployedLayout.entrySlot D.base 22)
  (rr : L.slot .right = C7DeployedLayout.entrySlot D.base 23)

include slots ll rr in
theorem private_area (j) : spare L (area room j) := unused room slots ll rr _

def live : Fin (size q m) ↪ Fin p :=
  livePorts L (area room) (private_area room slots ll rr)

set_option quotPrecheck false
local notation "a" => live room slots ll rr
local notation "sh" => area room

theorem wire_layout :
    Wiring L D (placed (q:=q) (m:=m) a) ∧ ClockPorts L D :=
  wires _ _ (private_area room slots ll rr) slots ll rr

theorem disjoint_swap (i : Fin 5) : ∀ j, a j ≠ swapAt room i :=
  live_avoids _ _ (private_area room slots ll rr) _ (unused room slots ll rr _) (fun j => apart room j i)

theorem swap_prefix (M : Machine.Program q m) (n : ℕ) (i : Fin 5) (v : Vec p) :
    Groups.run ((rows L a sh M).take n) v (swapAt room i) = v (swapAt room i) :=
  keeps_prefix a sh M L _ (disjoint_swap room slots ll rr i) (fun j => apart room j i) v n

theorem swap_target (M : Machine.Program q m) (n : ℕ) (i : Fin 5)
    (A : Finset (Fin q)) (u : Fin q) (l r : ℝ) :
    Groups.run ((rows L a sh M).take n) (clean L A u l r) (swapAt room i) = 0 := by
  rw [swap_prefix]
  exact clean_spare A u l r (unused room slots ll rr _)

include fit in
theorem clock_off (i : Fin 17) (j) :
    sh j ≠ BootTransition.reg D.base i := by
  have outside := G2TargetPrefix.outside_front fit (sh j)
    (fun ⟨k,h⟩ => area_off room fit j k h.symm)
  intro e
  rw [e] at outside
  change 25 ≤ i.val at outside
  omega

include fit in
theorem clock_prefix (M : Machine.Program q m) (n : ℕ) (i : Fin 17)
    (lo : 10 ≤ i.val) (hi : i.val ≤ 14) (v : Vec p) :
    Groups.run ((rows L a sh M).take n) v (BootTransition.reg D.base i) =
      v (BootTransition.reg D.base i) :=
  keeps_prefix a sh M L _
    (live_avoids _ _ (private_area room slots ll rr) _
      ((wire_layout room slots ll rr).2 i lo hi) (clock_off fit room i)) (clock_off fit room i) v n

theorem load_inlet (M : Machine.Program q m) {z : Phys p} (clear : G2TargetPrefix.ClearAt fit z) :
    ∃ v, z = pair v ∧ (∀ g ∈ rows L a sh M, Groups.eval g v = v) ∧
      ∀ n, Groups.run ((rows L a sh M).take n) v = v := by
  obtain ⟨v,eq,off,free⟩ := clear.extra room
  have ho (j) : v (L.slot (.control j))=0 := by
    obtain ⟨k,h⟩ := slots.control j
    rw [h,off]
  have hz (j) : v (sh j)=0 := free _
  exact ⟨v,eq,loading _ _ _ M v ho hz,loading_take _ _ _ M v ho hz⟩

def oldBody (M : Machine.Program q m) : Body L (placed a) M :=
  body a sh M (wire_layout room slots ll rr).1
    (keep_read L sh (private_area room slots ll rr)).1
    (keep_read L sh (private_area room slots ll rr)).2
    (rawOrdinary fit pr) (rawCommit fit pr).A (area_fixed room fit pr)

end TargetInsert

namespace CommonWidth
open T7FirstLower.Reached
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

variable {ι : Type} [Fintype ι]

def width (bs : List (Layer ι)) := bs.foldr (fun b u => max b.r u) 0

def pad (w : ℕ) (B : Layer ι) : Layer ι where
  H := B.H
  width := B.width
  heads := B.heads
  eps := B.eps
  eps_pos := B.eps_pos
  WO := B.WO
  bO := B.bO
  r := B.r+(w-B.r)
  W1 := Fin.append B.W1 0
  b1 := Fin.append B.b1 0
  W2 i := Fin.append (B.W2 i) 0
  b2 := B.b2

def model (bs : List (Layer ι)) := bs.map (pad (width bs))

omit [Fintype ι] in
theorem common (bs : List (Layer ι)) :
    (model bs).length = bs.length ∧ ∀ b ∈ model bs, b.r = width bs := by
  have le (gs : List (Layer ι)) : ∀ b ∈ gs, b.r ≤ width gs := by
    induction gs with
    | nil => simp
    | cons g gs ih =>
      intro b hb
      rcases List.mem_cons.mp hb with rfl | mem
      · exact le_max_left _ _
      · exact (ih b mem).trans (le_max_right _ _)
  refine ⟨List.length_map _,?_⟩
  intro b mem
  obtain ⟨c,h,rfl⟩ := List.mem_map.mp mem
  exact Nat.add_sub_of_le (le _ c h)

theorem exact_residual (w : ℕ) (B : Layer ι) (x : ι → ℚ) :
    residual₂ (pad w B) x = residual₂ B x := by
  funext j
  let k := w - B.r
  have atLeft (i : Fin B.r) : (pad w B).W1 (Fin.castAdd k i) = B.W1 i :=
    Fin.append_left B.W1 (0 : Fin k → ι → ℚ) i
  have splitSum (f : Fin (pad w B).r → ℚ) :
      ∑ i, f i = (∑ i : Fin B.r, f (Fin.castAdd k i)) + ∑ i : Fin k, f (Fin.natAdd B.r i) :=
    Fin.sum_univ_add f
  simp only [residual₂, Pi.add_apply, affine, splitSum, atLeft]
  simp [pad,k]

variable {a N g : ℕ} {B : Layer ι} {x y : ℕ → ι → ℚ}

/-- Remove only the certified zero products from an actual evaluation.
Both layer-normalization calls and all history data are retained. -/
def block (w : ℕ) {last t : Bool} (same : last=t)
    (c : Block a N g (pad w B) last x) : Block a N g B t x where
  heads := c.heads
  mid := c.mid
  output := c.output
  first := c.first
  second i := by
    have h := c.second i
    rw [exact_residual] at h
    rw [← same]
    exact h

theorem graph (w : ℕ) (bs : List (Layer ι))
    (trace : Graph a N g (bs.map (pad w)) x y) : Graph a N g bs x y := by
  induction bs generalizing x with
  | nil => exact trace
  | cons b bs ih =>
    cases trace with
    | cons c next =>
      have e : (bs.map (pad w)).isEmpty = bs.isEmpty := by cases bs <;> rfl
      exact Graph.cons (block w e c) (ih next)

def project {T : Alphabet ι} (bs : List (Layer ι)) {raw : List Bool}
    (r : Run T (model bs) a g raw) : Run T bs a g raw where
  input := r.input
  output := r.output
  graph := graph (width bs) bs r.graph
  prompt := r.prompt
  feedback := r.feedback

theorem shape {bs : List (Layer ι)} {eps : ℚ} {dmax : ℕ}
    (hs : NoPEStandardWindowRun.Shape bs eps dmax) :
    NoPEStandardWindowRun.Shape (model bs) eps dmax := by
  refine ⟨hs.positive,?_,hs.hidden,?_⟩
  · intro b hb
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
    exact hs.uniform c hc
  · intro b hb
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
    exact hs.heads c hc

end CommonWidth

section
set_option maxHeartbeats 2400000
set_option maxRecDepth 11000

theorem common_readout [Nonempty (Fin p ⊕ Fin p)] (W : Wiring L D P)
    (pc : Fin s) (q₀ : Fin q) (distinct : pc ≠ L.initFlag)
    (M : Machine.Program q m) (body : Body L P M) (ports : ClockPorts L D)
    (A : Finset (Fin q))
    (hp : 0 < p) (eps K scalar : ℚ) (heps : 0 < eps)
    (hk : ScaleBounds.gain eps ≤ K) (μ : ℝ) (hμ : 0 < μ)
    (floor : μ ≤ targetFloor D body eps)
    (T : Alphabet (Fin p ⊕ Fin p)) (bit : Bool → Fin m)
    (heads : Fin 2 → Head p p) (g : Groups.Group p (2+body.width))
    (linear : g.D = 0) (matchA : g.A = body.commit) :
    let old := MultiHeadPhysical.block hp (by decide : 0 < 2) eps K heps heads g
    let bs := timedNetwork D body hp eps K scalar heps
    let last := dualLayer L pc q₀ body.commit A (baseBlock D eps K heps) K (outputGain eps μ)
    let pre := bs.map lower
    let base := pre ++ [last]
    let model := CommonWidth.model base
    let guard := NoPEStandardWindowRun.guard T model (2*p)
    let shape := CommonWidth.shape (dual_shape body D pc q₀ A hp eps K scalar heps μ)
    model.length = body.rows.length+5 ∧
    (∀ B ∈ model, B.r = CommonWidth.width base) ∧
    ∃ G Λ : ℝ, 1 ≤ G ∧ 1 ≤ Λ ∧ ∀ D₀ : ℕ,
      ∃ a b γ ρ, Precision m D₀ a b q Λ (mergeGain L pc q₀ body.commit) μ (max Λ G) G γ ρ eps (outputGain eps μ) ∧
      ∀ (raw : List Bool) (i : ℕ),
      let r := NoPEStandardWindowRun.run T model a (2*p) shape raw
      let n := raw.length
      let word := raw.map bit
      NoPEStandardWindowRun.Execution a (n+2) guard (NoPEStandardWindowRun.Cev T model)
        (NoPEStandardWindowRun.noPERadius T) model r.input r.output ∧
      (n+2 ≤ i+1 → i+1 ≤ n+2+D₀*(n+1)^8 →
      (∀ j < i, let z := mergeInput T bs old raw j
        Quiet L pc (A7.proposed body.commit z) ∧
        ∃ v, z = pair v) →
      ∀ c : ℝ, μ ≤ c →
      ExitFields L pc (A7.proposed body.commit (mergeInput T bs old raw i))
        c (Stack.encode word) →
      (∀ j < i, |read (liftVec (r.output j)) (L.slot .accept)| ≤ 1/16) ∧
      ∀ t : ℕ, let y := liftVec (r.output (i+t))
               let C := (Machine.step M)^[t] (initial q₀ word)
               Frame L A C y (allowance γ t) (dyadic (rowBits a n (i+t+1)+guard)) ∧
               allowance γ t ≤ TargetRow.margin m ∧
               (1/8 ≤ read y (L.slot .accept) ↔ C.state ∈ A)) := by
  intro old bs last pre base model guard shape
  obtain ⟨depth,G,Λ,hG,hΛ,select⟩ :=
    reached_readout W pc q₀ distinct M body ports A hp eps K scalar heps hk μ hμ floor
      T bit heads g linear matchA
  obtain ⟨length,width⟩ := CommonWidth.common base
  refine ⟨length.trans depth,width,G,Λ,hG,hΛ,?_⟩
  intro D₀
  obtain ⟨a,b,γ,ρ,plan,all⟩ := select D₀
  refine ⟨a,b,γ,ρ,plan,?_⟩
  intro raw i r n word
  exact ⟨NoPEStandardWindowRun.run_exact T model a (2*p) shape raw,
    all raw i guard (CommonWidth.project base r)⟩

end

section
set_option maxHeartbeats 2400000
set_option maxRecDepth 11000

theorem restored_readout_gain [Nonempty (Fin p ⊕ Fin p)] (W : Wiring L D P)
    (pc : Fin s) (q₀ : Fin q) (distinct : pc ≠ L.initFlag)
    (M : Machine.Program q m) (body : Body L P M) (ports : ClockPorts L D)
    (A : Finset (Fin q))
    (hp : 0 < p) (eps K scalar : ℚ) (heps : 0 < eps)
    (hk : ScaleBounds.gain eps ≤ K) (μ : ℝ) (hμ : 0 < μ)
    (floor : μ ≤ targetFloor D body eps)
    (Kout : ℚ) (hout : 0<Kout) (large : (eps:ℝ) ≤ ((Kout:ℝ)*μ)^2)
    (T : Alphabet (Fin p ⊕ Fin p)) (bit : Bool → Fin m)
    (heads : Fin 2 → Head p p) (g : Groups.Group p (2+body.width))
    (linear : g.D = 0)
    {k : ℕ} (live sh : Fin k ↪ Fin p)
    (matchA : body.commit = TargetInsert.restore live sh * g.A) :
    let old := MultiHeadPhysical.block hp (by decide : 0 < 2) eps K heps heads g
    let bs := timedNetwork D body hp eps K scalar heps
    let last := dualLayer L pc q₀ body.commit A (baseBlock D eps K heps) K Kout
    let pre := bs.map lower
    let base := pre ++ [last]
    let model := CommonWidth.model base
    let guard := NoPEStandardWindowRun.guard T model (2*p)
    let shape := CommonWidth.shape (dual_shape_gain body D pc q₀ A hp eps K scalar heps Kout)
    model.length = body.rows.length+5 ∧
    (∀ B ∈ model, B.r = CommonWidth.width base) ∧
    ∃ G Λ : ℝ, 1 ≤ G ∧ 1 ≤ Λ ∧ ∀ D₀ : ℕ,
      ∃ a b γ ρ, Precision m D₀ a b q Λ (mergeGain L pc q₀ body.commit) μ (max Λ G) G γ ρ eps Kout ∧
      ∀ (raw : List Bool) (i : ℕ),
      let r := NoPEStandardWindowRun.run T model a (2*p) shape raw
      let n := raw.length
      let word := raw.map bit
      NoPEStandardWindowRun.Execution a (n+2) guard (NoPEStandardWindowRun.Cev T model)
        (NoPEStandardWindowRun.noPERadius T) model r.input r.output ∧
      (n+2 ≤ i+1 → i+1 ≤ n+2+D₀*(n+1)^8 →
      (∀ j ≤ i, ∀ e, A7.proposed g.A (mergeInput T bs old raw j) (sh e)=0) →
      (∀ j < i, let z := mergeInput T bs old raw j
        Quiet L pc (A7.proposed g.A z) ∧
        ∃ v, z = pair v) →
      ∀ c : ℝ, μ ≤ c →
      ExitFields L pc (A7.proposed g.A (mergeInput T bs old raw i))
        c (Stack.encode word) →
      (∀ j < i, |read (liftVec (r.output j)) (L.slot .accept)| ≤ 1/16) ∧
      ∀ t : ℕ, let y := liftVec (r.output (i+t))
               let C := (Machine.step M)^[t] (initial q₀ word)
               Frame L A C y (allowance γ t) (dyadic (rowBits a n (i+t+1)+guard)) ∧
               allowance γ t ≤ TargetRow.margin m ∧
               (1/8 ≤ read y (L.slot .accept) ↔ C.state ∈ A)) := by
  intro old bs last pre base model guard shape
  have depth : base.length = body.rows.length+5 := by
    simp only [base,pre,List.length_append,List.length_map,List.length_cons,List.length_nil]
    exact timed_depth D body hp eps K scalar heps
  have hz : ∀ x, (lower old).mix x = 0 := by
    intro x
    erw [lower_mix old x]
    funext i
    simp [AttentionBlock.mix,old,MultiHeadPhysical.block,qmul]
  have hn := dual_zero_mix L pc q₀ body.commit A D eps K heps Kout
  obtain ⟨G,Λ,hG,hΛ,select⟩ :=
    reached_rows_gain W pc q₀ distinct M body ports A hp eps K scalar heps hk μ hμ floor Kout hout large T bit
  obtain ⟨length,width⟩ := CommonWidth.common base
  refine ⟨length.trans depth,width,G,Λ,hG,hΛ,?_⟩
  intro D₀
  obtain ⟨a,b,γ,ρ,plan,all⟩ := select D₀
  refine ⟨a,b,γ,ρ,plan,?_⟩
  intro raw i r n word
  refine ⟨NoPEStandardWindowRun.run_exact T model a (2*p) shape raw,?_⟩
  intro lo hi free prior c hc fields
  have take := all raw i guard (CommonWidth.project base r) lo hi
  have eq (j : ℕ) (h : j ≤ i) : A7.proposed body.commit (mergeInput T bs old raw j) =
      A7.proposed g.A (mergeInput T bs old raw j) := by
    unfold A7.proposed
    rw [matchA,merge_eval]
    exact TargetInsert.restore_off live sh _ (free j h)
  have moved := transfer_layer L pc T hp K body.commit bs old last hz hn rfl raw i (by
    intro j hj z
    have quiet : Quiet L pc (A7.proposed body.commit z) := by
      rw [show A7.proposed body.commit z = A7.proposed g.A z from eq j hj.le]
      exact (prior j hj).1
    refine ⟨quiet,?_,dual_quiet L pc q₀ body.commit A (baseBlock D eps K heps) K
      Kout z quiet⟩
    rw [show A7.proposed body.commit z = A7.proposed g.A z from eq j hj.le]
    exact old_merge hp (by decide : 0 < 2) eps K heps heads g linear z (prior j hj).2)
  constructor
  · intro j hj
    have err := take.1 j hj (.inl (L.slot .accept))
    change |read (liftVec (r.output j)) (L.slot .accept) -
      read (NoPERawRecordError.reference T pre last raw (j+1)).hidden (L.slot .accept)| ≤ 1/16 at err
    rwa [moved.1 j hj,sub_zero] at err
  · apply take.2 c hc
    rw [moved.2,eq i le_rfl]
    exact fields

theorem restored_readout [Nonempty (Fin p ⊕ Fin p)] (W : Wiring L D P)
    (pc : Fin s) (q₀ : Fin q) (distinct : pc ≠ L.initFlag)
    (M : Machine.Program q m) (body : Body L P M) (ports : ClockPorts L D)
    (A : Finset (Fin q))
    (hp : 0 < p) (eps K scalar : ℚ) (heps : 0 < eps)
    (hk : ScaleBounds.gain eps ≤ K) (μ : ℝ) (hμ : 0 < μ)
    (floor : μ ≤ targetFloor D body eps)
    (T : Alphabet (Fin p ⊕ Fin p)) (bit : Bool → Fin m)
    (heads : Fin 2 → Head p p) (g : Groups.Group p (2+body.width))
    (linear : g.D = 0)
    {k : ℕ} (live sh : Fin k ↪ Fin p)
    (matchA : body.commit = TargetInsert.restore live sh * g.A) :
    let old := MultiHeadPhysical.block hp (by decide : 0 < 2) eps K heps heads g
    let bs := timedNetwork D body hp eps K scalar heps
    let last := dualLayer L pc q₀ body.commit A (baseBlock D eps K heps) K (outputGain eps μ)
    let pre := bs.map lower
    let base := pre ++ [last]
    let model := CommonWidth.model base
    let guard := NoPEStandardWindowRun.guard T model (2*p)
    let shape := CommonWidth.shape (dual_shape body D pc q₀ A hp eps K scalar heps μ)
    model.length = body.rows.length+5 ∧
    (∀ B ∈ model, B.r = CommonWidth.width base) ∧
    ∃ G Λ : ℝ, 1 ≤ G ∧ 1 ≤ Λ ∧ ∀ D₀ : ℕ,
      ∃ a b γ ρ, Precision m D₀ a b q Λ (mergeGain L pc q₀ body.commit) μ (max Λ G) G γ ρ eps (outputGain eps μ) ∧
      ∀ (raw : List Bool) (i : ℕ),
      let r := NoPEStandardWindowRun.run T model a (2*p) shape raw
      let n := raw.length
      let word := raw.map bit
      NoPEStandardWindowRun.Execution a (n+2) guard (NoPEStandardWindowRun.Cev T model)
        (NoPEStandardWindowRun.noPERadius T) model r.input r.output ∧
      (n+2 ≤ i+1 → i+1 ≤ n+2+D₀*(n+1)^8 →
      (∀ j ≤ i, ∀ e, A7.proposed g.A (mergeInput T bs old raw j) (sh e)=0) →
      (∀ j < i, let z := mergeInput T bs old raw j
        Quiet L pc (A7.proposed g.A z) ∧
        ∃ v, z = pair v) →
      ∀ c : ℝ, μ ≤ c →
      ExitFields L pc (A7.proposed g.A (mergeInput T bs old raw i))
        c (Stack.encode word) →
      (∀ j < i, |read (liftVec (r.output j)) (L.slot .accept)| ≤ 1/16) ∧
      ∀ t : ℕ, let y := liftVec (r.output (i+t))
               let C := (Machine.step M)^[t] (initial q₀ word)
               Frame L A C y (allowance γ t) (dyadic (rowBits a n (i+t+1)+guard)) ∧
               allowance γ t ≤ TargetRow.margin m ∧
               (1/8 ≤ read y (L.slot .accept) ↔ C.state ∈ A)) :=
  restored_readout_gain W pc q₀ distinct M body ports A hp eps K scalar heps hk μ hμ floor
    (outputGain eps μ) (outputGain_pos eps μ) (outputGain_large heps hμ) T bit heads g linear live sh matchA

end

namespace TargetInsert
open C7DeployedLayout (Fits Shape squareLayout square_work square_fits rootBound numbering
  numbering_first targetAt entrySlot)
set_option maxHeartbeats 2000000
set_option maxRecDepth 11000

/-- Reserve the exchange area and the target bank in addition to any
earlier request. The width and the READY bound are fixed before BOOT. -/
def squareShape (a : Shape) (k : ℕ) : Shape :=
  let b : Shape := {a with
    controls := max 11 a.controls
    controls_ge := Nat.le_trans (by decide : 9≤11) (le_max_left _ _)}
  {b with reserve := (5+k)+b.workStart+10+a.reserve}

theorem square (d : ℕ) (M : Machine.Program q m) (u : Fin q)
    (a : Shape) (sz : q=a.states) (root : ℕ)
    (hr : rootBound d (squareShape a (size q m)) ≤ root) :
    let N := squareLayout d (squareShape a (size q m)) root hr
    ∃ R : ReadySlots.Layout (root*root), R.base.base=N ∧
      ∃ fit : Fits d R.base.base,
      ∃ room : (5+size q m)+(C7R9Network.width d-205) ≤ NoPELayout.workCount R.base.base,
      ∃ s : ℕ, ∃ L : Layout (root*root) q s, ∃ pc : Fin s,
      ∃ slots : DeployedSlots R.base.base L pc,
      ∃ ll : L.slot .left = entrySlot R.base.base 22,
      ∃ rr : L.slot .right = entrySlot R.base.base 23,
        let a₀ := live room slots ll rr
        let sh := area room
        let t := rows L a₀ sh M
        (L.slot (.control u)).val = 24 ∧
        Wiring L R.base (placed (q:=q) (m:=m) a₀) ∧ ClockPorts L R.base ∧
        t.length = 1+(Circuit.compile (TargetRow.program M)).length ∧
        (∀ n i A v l r, Groups.run (t.take n) (clean L A v l r) (swapAt room i) = 0) ∧
        (∀ z, G2TargetPrefix.ClearAt fit z →
          ∃ x, z=pair x ∧ (∀ g ∈ t, Groups.eval g x=x) ∧ ∀ n, Groups.run (t.take n) x=x) := by
  intro N
  have cap := (square_work d (squareShape a (size q m)) root hr).1
  change (5+size q m)+NoPELayout.workStart N+10+a.reserve+(C7R9Network.width d-205)
      ≤ NoPELayout.workCount N at cap
  let D : SampleSlots.Layout (root*root) := ⟨N,le_max_left _ _,by omega⟩
  let R : ReadySlots.Layout (root*root) := ⟨D,show NoPELayout.workStart N ≤ NoPELayout.workCount N by omega⟩
  let fit : Fits d R.base.base := square_fits d (squareShape a (size q m)) root hr
  have room : (5+size q m)+(C7R9Network.width d-205) ≤ NoPELayout.workCount N := by omega
  obtain ⟨s,L,pc,slots,ll,rr,χ⟩ := deployed_slots N (numbering u a sz)
  obtain ⟨W,ports⟩ := wire_layout (D:=D) (m:=m) room slots ll rr
  refine ⟨R,rfl,fit,room,s,L,pc,slots,ll,rr,?_,W,ports,depth _ _ _ _,
    swap_target room slots ll rr M,fun _ h => load_inlet fit room slots ll rr M h⟩
  rw [χ]
  change 24+(numbering u a sz u).val=24
  rw [numbering_first]

end TargetInsert

section
open G2TerminalTransport (feedbackZ QuietPair exitSlot)
open C7SameNetworkBoot (constant)
open G2DeployedParameters (gain gain_bos)
set_option maxHeartbeats 2800000
set_option maxRecDepth 12500

/-- A fixed empty input can have at most one first pulse. The same
positive floor can therefore be fixed before inspecting any word. -/
theorem first_positive (x : ℕ → ℝ) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ i, (∀ j < i, x j = 0) → 0 < x i → μ ≤ x i := by
  by_cases h : ∃ i, (∀ j < i, x j=0) ∧ 0 < x i
  · obtain ⟨k,before,pos⟩ := h
    refine ⟨x k,pos,?_⟩
    intro i quiet hp
    rcases lt_trichotomy i k with lo | eq | hi
    · exact (hp.ne' (before i lo)).elim
    · rw [eq]
    · exact (pos.ne' (quiet k hi)).elim
  exact ⟨1,one_pos,fun i q p => (h ⟨i,q,p⟩).elim⟩

theorem deployed_gain {eps : ℚ} (he : 0<eps) : ScaleBounds.gain eps ≤ gain eps := by
  have lower : 4*(eps+1) ≤ (gain eps : ℚ) := Nat.le_ceil _
  unfold ScaleBounds.gain
  linarith

/-- The reference premise only concerns the original loading program.
For nonempty words the lower bound on the carrier comes from the
same actual history, with a transient prefix and a bounded tail.
For the empty word it comes from uniqueness of the first pulse.
Nothing about numerical outputs or precision is passed in. -/
theorem recovery_readout [Nonempty (Fin p ⊕ Fin p)] (W : Wiring L D P)
    (pc : Fin s) (q₀ : Fin q) (slots : DeployedSlots D.base L pc)
    (M : Machine.Program q m) (body : Body L P M) (ports : ClockPorts L D)
    (A : Finset (Fin q)) (hp : 0 < p) (eps : ℚ) (heps : 0 < eps)
    (fs : List (List Bool)) (bit : Bool → Fin m)
    (g : Groups.Group p (2+body.width)) (linear : g.D = 0)
    {k : ℕ} (live sh : Fin k ↪ Fin p)
    (matchA : body.commit = TargetInsert.restore live sh * g.A)
    (τ C : ℕ) (B : ℝ) (box : 4 + |((constant fs):ℝ)| ≤ B)
    (boot : ∀ j, Groups.run (timedGroups D body ++ [g])
      (InitProtocol.bootState D.base.base (constant fs) (BosRead.fingerprint j))
      (Initialization.slot D.base.base 0) = 1) :
    let K : ℚ := gain eps
    let T := rawAlphabet D.base
    let gs := timedGroups D body
    let bs := C7DeployedLayout.network D.base gs eps K heps fs
    let old := C7R3ReaderPrefix.compute D.base eps K heps g
    ∃ μ : ℝ, 0<μ ∧ μ ≤ targetFloor D body eps ∧
    let last := dualLayer L pc q₀ body.commit A (baseBlock D eps K heps) K (outputGain eps μ)
    let base := bs.map lower ++ [last]
    let model := CommonWidth.model base
    let guard := NoPEStandardWindowRun.guard T model (2*p)
    let shape := CommonWidth.shape (dual_shape body D pc q₀ A hp eps K (constant fs) heps μ)
    model.length = body.rows.length+5 ∧
    (∀ b ∈ model, b.r = CommonWidth.width base) ∧
    ∃ G Λ : ℝ, 1 ≤ G ∧ 1 ≤ Λ ∧ ∀ D₀ : ℕ,
      ∃ a b γ ρ, Precision m D₀ a b q Λ (mergeGain L pc q₀ body.commit) μ (max Λ G) G γ ρ eps (outputGain eps μ) ∧
      ∀ (raw : List Bool) (j : ℕ),
      let r := NoPEStandardWindowRun.run T model a (2*p) shape raw
      let n := raw.length
      let word := raw.map bit
      let i := n+2+j
      NoPEStandardWindowRun.Execution a (n+2) guard (NoPEStandardWindowRun.Cev T model)
        (NoPEStandardWindowRun.noPERadius T) model r.input r.output ∧
      (j+1 ≤ D₀*(n+1)^8 →
      (raw ≠ [] → ∃ cut : ℕ, cut ≤ τ+C*C7R5Sizes.L (n+2)^5 ∧
        cut ≤ j ∧ cut+n ≤ j+1 ∧
        (∀ t < cut, G2CarrierRecovery.Transient D.base gs g eps K heps fs 0 raw.get t) ∧
        (∀ t, cut ≤ t → t ≤ j → G2ExitCarrierBound.Legal D.base gs g eps K heps fs 0 raw.get B t)) →
      (∀ t ≤ i, ∀ e, A7.proposed g.A (mergeInput T bs old raw t) (sh e)=0) →
      (∀ t < i, QuietPair D.base g.A (mergeInput T bs old raw t)) →
      ∀ c : ℝ, 0<c →
      ExitFields L pc (A7.proposed g.A (feedbackZ D.base gs g eps K heps fs 0 raw.get j))
        c (Stack.encode word) →
      (∀ t < i, |read (liftVec (r.output t)) (L.slot .accept)| ≤ 1/16) ∧
      ∀ t : ℕ, let y := liftVec (r.output (i+t))
               let C := (Machine.step M)^[t] (initial q₀ word)
               Frame L A C y (allowance γ t) (dyadic (rowBits a n (i+t+1)+guard)) ∧
               allowance γ t ≤ TargetRow.margin m ∧
               (1/8 ≤ read y (L.slot .accept) ↔ C.state ∈ A)) := by
  intro K T gs bs old
  obtain ⟨δ,pos,first⟩ := first_positive
    (fun i => A7.proposed g.A (mergeInput T bs old [] i) (exitSlot D.base))
  obtain ⟨μ,_,hμ,floor,_,_,lower⟩ := G2CarrierRecovery.uniform_recovery D.base gs g eps K heps fs
    (gain_bos eps heps) linear box boot τ C (lt_min (targetFloor_pos D body heps) pos)
  have ht := floor.trans (min_le_left _ _)
  obtain ⟨depth,width,G,Λ,hG,hΛ,select⟩ := restored_readout W pc q₀ slots.distinct M body ports A
    hp eps K (constant fs) heps (deployed_gain heps) μ hμ ht T bit
    (fun _ => BootNetwork.zeroHead D.base) g linear live sh matchA
  refine ⟨μ,hμ,ht,depth,width,G,Λ,hG,hΛ,?_⟩
  intro D₀
  obtain ⟨a,b,γ,ρ,plan,go⟩ := select D₀
  refine ⟨a,b,γ,ρ,plan,?_⟩
  intro raw j r n word i
  obtain ⟨actual,all⟩ := go raw i
  refine ⟨actual,?_⟩
  intro time source free quiet c hc fields
  have eq : mergeInput T bs old raw i = feedbackZ D.base gs g eps K heps fs 0 raw.get j :=
    G2TerminalTransport.native_feedback D.base gs g eps K heps fs T raw (raw_tokens D.base raw) j
  have bound : μ ≤ c := by
    by_cases empty : raw = []
    · have pulse : A7.proposed g.A (mergeInput T bs old raw i) (exitSlot D.base) = c := by
        rw [eq,← slots.pulse_eq,fields.pulse]
      have low : ∀ u < i, A7.proposed g.A (mergeInput T bs old raw u) (exitSlot D.base)=0 :=
        fun u hu => (quiet u hu).1.2
      rw [empty] at pulse low
      have e := first i low (pulse.symm ▸ hc)
      rw [pulse] at e
      exact (floor.trans (min_le_right _ _)).trans e
    · rw [← fields.carrier,slots.carrier]
      obtain ⟨cut,cost,before,count,early,later⟩ := source empty
      exact lower raw cut j cost before count early later
  have hi : i+1 ≤ n+2+D₀*(n+1)^8 := by unfold i; omega
  apply all (by unfold i; omega) hi free
    (fun t ht => slots.quiet (quiet t ht)) c bound
  rw [← eq] at fields
  exact fields

end

/-- Legality of the actual model after padding. The same reader width
and zero output bias are retained by the dual-gain terminal. -/
theorem common_bias_gain {M : Machine.Program q m} (body : Body L P M)
    (D : SampleSlots.Layout p) (pc : Fin s) (u : Fin q) (A : Finset (Fin q))
    (hp : 0<p) (eps K scalar : ℚ) (heps : 0<eps) (Kout : ℚ) :
    let bs := timedNetwork D body hp eps K scalar heps
    let last := dualLayer L pc u body.commit A (baseBlock D eps K heps) K Kout
    ∀ b ∈ CommonWidth.model (bs.map lower ++ [last]), b.bO = 0 := by
  intro bs last z hz
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hz
  change b.bO = 0
  rcases List.mem_append.mp hb with pre | tail
  · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp pre
    simp only [bs,timedNetwork,NativeReaders.calculation,NativeReaders.withTail,
      MultiHeadPhysical.network,List.mem_cons,List.mem_map] at hg
    rcases hg with rfl | rfl | ⟨_,_,rfl⟩ <;> rfl
  · rw [List.mem_singleton.mp tail]
    rfl

theorem common_bias {M : Machine.Program q m} (body : Body L P M)
    (D : SampleSlots.Layout p) (pc : Fin s) (u : Fin q) (A : Finset (Fin q))
    (hp : 0<p) (eps K scalar : ℚ) (heps : 0<eps) (μ : ℝ) :
    let bs := timedNetwork D body hp eps K scalar heps
    let last := dualLayer L pc u body.commit A (baseBlock D eps K heps) K (outputGain eps μ)
    ∀ b ∈ CommonWidth.model (bs.map lower ++ [last]), b.bO = 0 :=
  common_bias_gain body D pc u A hp eps K scalar heps (outputGain eps μ)

namespace TargetInsert
open Groups (Group)
open G2TargetPrefix (reserve)
variable {u : ℕ}

/-- An arbitrary fixed physical pause. The count participates in the
comparison budget, guard and first-read clock. -/
def start (h : ℕ) (xs : List (Group p u)) := reserve p u h ++ xs

theorem start_length (h : ℕ) (xs : List (Group p u)) :
    (start h xs).length = h + xs.length := by
  simp [start,reserve]

theorem reserve_run (h : ℕ) (x : Vec p) :
    Groups.run (reserve p u h) x = x := by
  induction h with
  | zero => rfl
  | succ h ih =>
    change Groups.run (reserve p u h) (Groups.eval (G2TargetPrefix.blank p u) x) = _
    rw [G2TargetPrefix.blank_eval,ih]

theorem start_run (h : ℕ) (xs : List (Group p u)) (x : Vec p) :
    Groups.run (start h xs) x = Groups.run xs x := by
  rw [start,Groups.run_append,reserve_run]

theorem start_take (h : ℕ) (xs : List (Group p u)) (x : Vec p) (n : ℕ) :
    Groups.run ((start h xs).take n) x = Groups.run (xs.take (n-h)) x := by
  induction h generalizing n with
  | zero => simp [start,reserve]
  | succ h ih =>
    cases n with
    | zero => simp
    | succ n =>
      change Groups.run ((start h xs).take n) (Groups.eval (G2TargetPrefix.blank p u) x) = _
      rw [G2TargetPrefix.blank_eval,ih,Nat.succ_sub_succ_eq_sub]

end TargetInsert

namespace Gated
open C7DeployedLayout (Fits entrySlot push)
open TargetInsert
open G2WaitCommit (Room Passive ClearPrefixes J «prefix» gs span frontRows)
set_option maxRecDepth 14000
set_option maxHeartbeats 3000000
set_option quotPrecheck false

variable {r t : ℕ} {pc : Fin s}
    (h : ℕ) (fit : Fits d D.base) (pr : C7R9Network.Program d r t)
    (room : Room d (size q m) D.base)
    (slots : DeployedSlots D.base L pc)
    (ll : L.slot .left = entrySlot D.base 22)
    (rr : L.slot .right = entrySlot D.base 23)
    (M : Machine.Program q m)
local notation "src" => live (D:=D) (m:=m) room slots ll rr
local notation "dst" => area room
local notation "ts" => start h (rows L src dst M)
local notation "P₀" => placed (q:=q) (m:=m) src

theorem passive : Passive room ts := by
  intro x zero free g hg
  rcases List.mem_append.mp hg with blank | active
  · exact G2WaitCommit.reserve_passive room _ _ x zero free g blank
  refine loading L src dst M x ?_ free g active
  intro j
  obtain ⟨i,h⟩ := slots.control j
  rw [h,zero]

theorem dormant (A : Finset (Fin q)) (v : Fin q) (l r : ℝ) :
    G2DeployedParameters.Dormant D.base (clean L A v l r) ∧
      ClearPrefixes room ts (clean L A v l r) := by
  obtain ⟨_,clk⟩ := wire_layout (D:=D) (m:=m) room slots ll rr
  refine ⟨fun i lo hi => clean_spare A v l r (clk i lo hi),
    ?_⟩
  intro n i
  rw [start_take]
  exact swap_target (D:=D) room slots ll rr M (n-h) i A v l r

/-- All ordinary groups, including the target groups, are conjugated
and WAIT-gated. The final linear map restores the active workspace from
the output of that exact same gated stack. -/
def body : Body L P₀ M where
  width := span p (bank q m) d r t
  rows := «prefix» d r t room ts ++ gs (bank q m) fit pr room
  commit := restore src dst * J fit pr room
  onTarget := by
    intro A v left right bl br
    obtain ⟨idle,clear⟩ := dormant h room slots ll rr M A v left right
    obtain ⟨wires,_⟩ := wire_layout (D:=D) (m:=m) room slots ll rr
    obtain ⟨keep,readout⟩ := keep_read L dst (private_area (D:=D) (m:=m) room slots ll rr)
    have supp := support (q:=q) (m:=m) src wires keep readout A v left right
    obtain ⟨entry,ret⟩ := target src dst M A v left right bl br supp
    let y := Groups.run (NativeTarget.groups (pick q m) M) (clean L A v left right ∘ src)
    have transfer := G2WaitCommit.target_transfer ts fit pr room _ idle clear y
      ((start_run h _ _).trans entry)
    rw [merge_eval,transfer]
    exact (restore_on src dst y).trans ret

theorem deployed :
    let b := body h fit pr room slots ll rr M
    let g := G2WaitCommit.commit (bank q m) fit pr room
    timedGroups D b = frontRows ts fit pr room ∧
      b.commit = restore src dst * g.A ∧ g.D = 0 ∧
      b.rows.length = (ts).length+G2DeployedParameters.groups pr := by
  intro b g
  refine ⟨rfl,rfl,G2WaitCommit.commit_D ..,?_⟩
  have e := G2WaitCommit.ordinary_count ts fit pr room
  rw [G2WaitCommit.ordinaryRows,List.length_map] at e
  exact e

end Gated

namespace Gated
open C7DeployedLayout (Fits entrySlot push)
open TargetInsert
open G2WaitCommit (Room Passive ClearPrefixes J «prefix» gs span frontRows)
set_option maxRecDepth 14000
set_option maxHeartbeats 3000000
set_option quotPrecheck false

variable {r t : ℕ} {pc : Fin s}
    (h : ℕ) (fit : Fits d D.base) (pr : C7R9Network.Program d r t)
    (room : Room d (size q m) D.base)
    (slots : DeployedSlots D.base L pc)
    (ll : L.slot .left = entrySlot D.base 22)
    (rr : L.slot .right = entrySlot D.base 23)
    (M : Machine.Program q m)
local notation "src" => live (D:=D) (m:=m) room slots ll rr
local notation "dst" => area room
local notation "ts" => start h (rows L src dst M)
local notation "P₀" => placed (q:=q) (m:=m) src


open C7SameNetworkBoot (constant)
open G2DeployedParameters (gain groups)
open G2WaitCommit (Pulse)

local notation "bg" => Gated.body h fit pr room slots ll rr M
local notation "cg" => G2WaitCommit.commit (bank q m) fit pr room

/-- Numerical output of the installed empty branch, starting from BOS.
Its clock and its precision plan refer to the same padded model. -/
def Empty (q₀ : Fin q) (A : Finset (Fin q)) (eps : ℚ) (heps : 0<eps)
    (fs : List (List Bool)) (j : ℕ) : Prop :=
  letI : Nonempty (Fin p ⊕ Fin p) := ⟨.inl (L.slot .carrier)⟩
  let hp : 0<p := by have := D.base.base.room; omega
  let K : ℚ := gain eps
  let T := rawAlphabet D.base
  let bs := timedNetwork D bg hp eps K (constant fs) heps
  let i := 2+j
  ∃ μ : ℝ, 0<μ ∧ μ ≤ targetFloor D bg eps ∧
  let last := dualLayer L pc q₀ (bg).commit A (baseBlock D eps K heps) K (outputGain eps μ)
  let base := bs.map lower ++ [last]
  let model := CommonWidth.model base
  let guard := NoPEStandardWindowRun.guard T model (2*p)
  let shape := CommonWidth.shape (dual_shape bg D pc q₀ A hp eps K (constant fs) heps μ)
  model.length = (ts).length+groups pr+5 ∧
  (∀ b ∈ model, b.r = CommonWidth.width base) ∧
  ∃ G Λ : ℝ, 1 ≤ G ∧ 1 ≤ Λ ∧ ∀ D₀ : ℕ, j+1 ≤ D₀ →
    ∃ a b γ ρ, Precision m D₀ a b q Λ (mergeGain L pc q₀ (bg).commit) μ (max Λ G) G γ ρ eps (outputGain eps μ) ∧
    let result := NoPEStandardWindowRun.run T model a (2*p) shape []
    NoPEStandardWindowRun.Execution a 2 guard (NoPEStandardWindowRun.Cev T model)
      (NoPEStandardWindowRun.noPERadius T) model result.input result.output ∧
    (∀ l < i, |read (liftVec (result.output l)) (L.slot .accept)| ≤ 1/16) ∧
    ∀ t : ℕ, let y := liftVec (result.output (i+t))
             let C := (Machine.step M)^[t] (initial q₀ [])
             Frame L A C y (allowance γ t) (dyadic (rowBits a 0 (i+t+1)+guard)) ∧
             allowance γ t ≤ TargetRow.margin m ∧
             (1/8 ≤ read y (L.slot .accept) ↔ C.state ∈ A)

theorem empty (q₀ : Fin q) (A : Finset (Fin q)) (hm : 0<m) (eps : ℚ) (heps : 0<eps)
    (fs : List (List Bool)) (j : ℕ)
    (pulse : Pulse ts room fit pr eps (gain eps) heps fs 0 ([] : List Bool).get j) :
    Empty h fit pr room slots ll rr M q₀ A eps heps fs j := by
  unfold Empty
  let : Nonempty (Fin p ⊕ Fin p) := ⟨.inl (L.slot .carrier)⟩
  intro hp K T bs i
  obtain ⟨wires,ports⟩ := wire_layout (D:=D) (m:=m) room slots ll rr
  obtain ⟨_,matchA,linear,len⟩ := deployed h fit pr room slots ll rr M
  obtain ⟨quiet,_,_,c,hc,eq,_,_⟩ := pulse.absolute []
  let μ := min (targetFloor D bg eps) c
  have hμ := lt_min (targetFloor_pos D bg heps) hc
  have ht : μ ≤ targetFloor D bg eps := min_le_left _ _
  obtain ⟨depth,width,G,Λ,hG,hΛ,select⟩ := restored_readout wires pc q₀ slots.distinct M bg ports A hp
    eps K (constant fs) heps (deployed_gain heps) μ hμ ht T (fun _ => ⟨0,hm⟩)
    (fun _ => BootNetwork.zeroHead D.base) cg linear src dst matchA
  refine ⟨μ,hμ,ht,depth.trans (congrArg (·+5) len),width,G,Λ,hG,hΛ,?_⟩
  intro D₀ bound
  obtain ⟨a,b,γ,ρ,plan,go⟩ := select D₀
  obtain ⟨actual,all⟩ := go [] i
  refine ⟨a,b,γ,ρ,plan,actual,?_⟩
  have hi : i+1 ≤ ([] : List Bool).length+2+D₀*(([] : List Bool).length+1)^8 := by
    simp only [List.length_nil,zero_add,one_pow,mul_one]; unfold i; omega
  apply all (by simp only [List.length_nil]; unfold i; omega) hi
    (pulse.all_sh [] (passive h room slots ll rr M))
    (fun l lt => slots.quiet (quiet l lt)) c (min_le_right _ _)
  exact Eq.mp (congrArg (fun z => ExitFields L pc z c 0) eq.symm) (slots.marker_fields.scale hc)

end Gated

namespace Gated
open C7DeployedLayout (Fits entrySlot)
open C7R6StackTable (Program)
open C7R7BinaryPublish (rawWidth nativeBody radius)
open C7R6Recirculate (ports)
open ConstantParserPrefixCost (parserTicks)
open G2DeployedParameters (groups gain config Costs)
open G2TerminalTransport (armedRows)
open PostC7BudgetSetup
open TargetInsert
open G2WaitCommit (Room Pulse)
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000
set_option quotPrecheck false

variable {Q k : ℕ} (prog : Program Q 2 k) (st : Fin Q) (pin pout : Fin k)
local notation "sourceBody" => nativeBody prog st pin pout
local notation "sourceRows" => C7R8Retire.rows sourceBody radius

/-- The installed target segment is fixed before computing the payloads,
the empty parser time and the guard. There is no supplied initial frame. -/
def EmptyDispatch : Prop :=
  ∀ (h sz : ℕ) (safe : BudgetTape.SafeRoom (rawWidth Q k sz+4))
    {p : ℕ} (D : SampleSlots.Layout p) (fit : Fits (rawWidth Q k sz+4) D.base)
    (eps : ℚ) (heps : 0<eps) (costs : Costs)
    {q m : ℕ} (num : Fin q ≃ Fin D.base.base.states)
    (M : Machine.Program q m) (q₀ : Fin q) (A : Finset (Fin q)) (_hm : 0<m)
    (room : Room (rawWidth Q k sz+4) (size q m) D.base),
    let rs := armedRows (rawWidth Q k sz+4) safe
    let pr := C7R9Handoff.program (ports sourceBody) sourceRows sz rs
    ∃ s : ℕ, ∃ L : Layout p q s, ∃ pc : Fin s,
    ∃ slots : DeployedSlots D.base L pc,
    ∃ ll : L.slot .left = entrySlot D.base 22,
    ∃ rr : L.slot .right = entrySlot D.base 23,
      let ts := start h (rows L (live (D:=D) (m:=m) room slots ll rr) (area room) M)
      let cfg := config costs p (ts.length+groups pr) eps
      let j := parserTicks cfg.payloads+3
      (∀ a, L.slot (.control a) = C7DeployedLayout.targetAt D.base (num a)) ∧
      ts.length = h + (1 + (Circuit.compile (TargetRow.program M)).length) ∧
      G2WaitCommit.Fixed ts room fit pr eps heps costs ∧
      Pulse ts room fit pr eps (gain eps) heps cfg.payloads 0 ([] : List Bool).get j ∧
      Empty h fit pr room slots ll rr M q₀ A eps heps cfg.payloads j

theorem bind_empty (dispatch : G2WaitCommit.PrefixDispatch prog st pin pout) :
    EmptyDispatch prog st pin pout := by
  intro h sz safe p D fit eps heps costs q m num M q₀ A hm room rs pr
  obtain ⟨s,L,pc,slots,ll,rr,χ⟩ := deployed_slots D.base num
  let ts := start h (rows L (live (D:=D) (m:=m) room slots ll rr) (area room) M)
  obtain ⟨fixed,go⟩ := dispatch sz safe D.base fit ts room eps heps costs
    (passive h room slots ll rr M)
  obtain ⟨t,b,c,v,z,trace,_,short,_⟩ := go 0 0 0 ([] : List Bool).get
  have pulse := (trace.empty rfl).pulse
  have eq := short (by decide)
  subst t
  exact ⟨s,L,pc,slots,ll,rr,χ,(start_length h _).trans (congrArg (h+·) (depth _ _ _ _)),fixed,pulse,
    empty h fit pr room slots ll rr M q₀ A hm eps heps _ _ pulse⟩

theorem empty_from_kv : EmptyDispatch C7R6ThresholdProgram.program C7R7ThresholdNative.entry
    C7R7ThresholdNative.inputPort C7R7ThresholdNative.outputPort :=
  bind_empty _ _ _ _ G2WaitCommit.from_empty_kv

end Gated

section
open G2ExitCarrierBound (Legal logicalRead prefix_exact commit_exact)
open G2TerminalTransport (feedbackZ)

set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

/-- On a legal row the actual next hidden vector and the proposal
have the same coordinate support. This also covers active reads. -/
theorem proposal_zero {n r : ℕ} {N : NoPELayout.Layout p}
    {gs : List (Groups.Group p r)} {g : Groups.Group p r}
    {eps K : ℚ} {he : 0 < eps} {fs : List (List Bool)}
    {seed : Phys p} {raw : Fin n → Bool} {B : ℝ} {j : ℕ}
    (hk : 0<K) (linear : g.D=0)
    (legal : Legal N gs g eps K he fs seed raw B j)
    (l : Fin p)
    (zero : (C7DeployedLayout.run N (gs++[g]) eps K he fs seed raw (j+1)).hidden (.inl l) = 0) :
    A7.proposed g.A (feedbackZ N gs g eps K he fs seed raw j) l = 0 := by
  obtain ⟨a,x,ha,row,_,ready,_⟩ := legal
  let y := logicalRead N gs g eps K he fs seed raw j a x
  let b := BosProtocol.gainScale eps K (BosProtocol.gainScale eps K a x) y
  let z := Groups.run gs y
  let c := Groups.runScale eps K gs b y
  have hb : 0 < b := BosProtocol.gainScale_pos he hk (BosProtocol.gainScale_pos he hk ha x) y
  have hc : 0 < c := Groups.runScale_pos eps K he hk gs hb _
  have pre := prefix_exact N gs g eps K he fs seed raw hk j ha x row ready
  obtain ⟨prop,out⟩ := commit_exact N gs g eps K he fs seed raw hk linear j hc z pre
  have pos := nextScale_pos he hk g.A g.C g.D hc z
  unfold C7DeployedLayout.run at zero
  have append : C7DeployedLayout.network N (gs++[g]) eps K he fs =
      C7DeployedLayout.network N gs eps K he fs ++ [C7R3ReaderPrefix.compute N eps K he g] := by
    simp [C7DeployedLayout.network,C7R3ReaderPrefix.net]
  rw [append] at zero
  rw [out,Pi.smul_apply,pair_inl,smul_eq_mul] at zero
  dsimp only at prop
  change G2TerminalTransport.proposed g.A _ l = 0
  rw [prop,Pi.smul_apply,(mul_eq_zero.mp zero).resolve_left pos.ne',smul_zero]

end

namespace Gated
open C7DeployedLayout (Fits entrySlot)
open G2WaitCommit (Room Before Pulse Passive frontRows sh sh_off)
open G2TerminalTransport (feedbackZ QuietPair native_feedback)
open G2ExitCarrierBound (Legal)
set_option maxRecDepth 13000
set_option maxHeartbeats 2700000
set_option quotPrecheck false
variable {r t u k : ℕ} {N : NoPELayout.Layout p} {pc : Fin s}
    (ts : List (Groups.Group p u)) (room : Room d k N)
    (fit : Fits d N) (pr : C7R9Network.Program d r t)
    (eps K : ℚ) (he : 0 < eps) (fs : List (List Bool))
    (w : List Bool) {j : ℕ} {B : ℝ}

local notation "front" => frontRows ts fit pr room
local notation "g" => G2WaitCommit.commit u fit pr room
local notation "ctx" => C7DeployedLayout.network N front eps K he fs
local notation "old" => C7R3ReaderPrefix.compute N eps K he g
local notation "input" => mergeInput (rawAlphabet N) ctx old w
local notation "mid" => feedbackZ N front g eps K he fs 0 w.get
local notation "full" => G2WaitCommit.fullRows ts fit pr room
local notation "runs" => C7DeployedLayout.run N full eps K he fs 0 w.get

/-- Include the proposal on the firing row in the zero-workspace
assertion. The preceding quiet interval is strictly shorter. -/
structure Checkpoint (L : Layout p q s) (pc : Fin s) (j : ℕ) (right : ℝ) : Prop where
  free : ∀ l ≤ w.length+2+j, ∀ e, A7.proposed (g).A (input l) (sh room e)=0
  quiet : ∀ l < w.length+2+j, QuietPair N (g).A (input l)
  exit : ∃ c, 0<c ∧ ExitFields L pc (A7.proposed (g).A (mid j)) c right

variable {ts room fit pr eps K he fs w}

theorem empty_checkpoint (slots : DeployedSlots N L pc)
    (silent : Passive room ts)
    (pulse : Pulse ts room fit pr eps K he fs 0 ([] : List Bool).get j) :
    Checkpoint ts room fit pr eps K he fs [] L pc j 0 := by
  obtain ⟨c,hc,eq⟩ := pulse.fires
  exact ⟨pulse.all_sh [] silent,(pulse.absolute []).1,c,hc,
    Eq.mp (congrArg (fun z => ExitFields L pc z c 0) eq.symm) (slots.marker_fields.scale hc)⟩

/-- Support strictly before arrival comes from the gated prefix.
For each succeeding F.8 step, read it from the next physical state.
On the last proposal itself use the F.8 write footprint. -/
theorem join_checkpoint {T : ℕ} {right : ℝ} (silent : Passive room ts)
    (early : G2WaitCommit.Before ts room fit pr eps K he fs 0 w.get j)
    (legal : ∀ l, j ≤ l → l ≤ j+T → Legal N front g eps K he fs 0 w.get B l)
    (clear : ∀ t ≤ T, ∀ e, (runs (j+t)).hidden (.inl (sh room e)) = 0)
    (quiet : ∀ t < T, QuietPair N (g).A (mid (j+t)))
    (free : ∀ e, A7.proposed (g).A (mid (j+T)) (sh room e)=0)
    (fire : ∃ c, 0<c ∧ ExitFields L pc (A7.proposed (g).A (mid (j+T))) c right) :
    Checkpoint ts room fit pr eps K he fs w L pc (j+T) right := by
  have current (t : ℕ) : input (w.length+2+(j+t)) = mid (j+t) :=
    native_feedback N front g eps K he fs (rawAlphabet N) w (raw_tokens N w) (j+t)
  refine ⟨?_,?_,fire⟩
  · intro l le e
    by_cases h : l < w.length+2+j
    · exact early.all_free w silent l h _ (sh_off fit room e)
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    rw [Nat.add_assoc (w.length+2),current]
    rcases (show t ≤ T by omega).eq_or_lt with rfl | lt
    · exact free e
    exact proposal_zero early.positive (G2WaitCommit.commit_D ..) (legal (j+t) (by omega) (by omega))
      _ (clear (t+1) lt e)
  · intro l lt
    by_cases h : l < w.length+2+j
    · exact (early.absolute w).1 l h
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    rw [Nat.add_assoc (w.length+2),current]
    exact quiet t (by omega)

end Gated

namespace Gated
open C7DeployedLayout (Fits entrySlot)
open G2WaitCommit (Room Before Pulse Passive frontRows sh sh_off)
open G2TerminalTransport (feedbackZ QuietPair native_feedback)
open G2ExitCarrierBound (Legal)
set_option maxRecDepth 13000
set_option maxHeartbeats 2700000
set_option quotPrecheck false
variable {r t u k : ℕ} {N : NoPELayout.Layout p} {pc : Fin s}
    (ts : List (Groups.Group p u)) (room : Room d k N)
    (fit : Fits d N) (pr : C7R9Network.Program d r t)
    (eps K : ℚ) (he : 0 < eps) (fs : List (List Bool))
    (w : List Bool) {j : ℕ} {B : ℝ}

local notation "front" => frontRows ts fit pr room
local notation "g" => G2WaitCommit.commit u fit pr room
local notation "ctx" => C7DeployedLayout.network N front eps K he fs
local notation "old" => C7R3ReaderPrefix.compute N eps K he g
local notation "input" => mergeInput (rawAlphabet N) ctx old w
local notation "mid" => feedbackZ N front g eps K he fs 0 w.get
local notation "full" => G2WaitCommit.fullRows ts fit pr room
local notation "runs" => C7DeployedLayout.run N full eps K he fs 0 w.get


/-- The reference conditions left at the entrance to the fixed network.
The empty pulse needs no transient or recovery estimates. -/
structure Window (L : Layout p q s) (pc : Fin s) (j τ C : ℕ) (B right : ℝ) : Prop where
  checkpoint : Checkpoint ts room fit pr eps K he fs w L pc j right
  source : w ≠ [] → ∃ cut : ℕ, cut ≤ τ+C*C7R5Sizes.L (w.length+2)^5 ∧
      cut ≤ j ∧ cut+w.length ≤ j+1 ∧
      (∀ l < cut, G2CarrierRecovery.Transient N front g eps K he fs 0 w.get l) ∧
      (∀ l, cut ≤ l → l ≤ j → Legal N front g eps K he fs 0 w.get B l)

variable {ts room fit pr eps K he fs w}

theorem empty_window (slots : DeployedSlots N L pc)
    (silent : Passive room ts) (τ C : ℕ) (B : ℝ)
    (pulse : Pulse ts room fit pr eps K he fs 0 ([] : List Bool).get j) :
    Window ts room fit pr eps K he fs [] L pc j τ C B 0 :=
  ⟨empty_checkpoint slots silent pulse,fun h => (h rfl).elim⟩

theorem arrival_window {a τ C : ℕ} {right : ℝ}
    (stop : Checkpoint ts room fit pr eps K he fs w L pc j right)
    (later : ∀ cut ≤ a, cut+w.length ≤ j ∧
      ((∀ i, cut ≤ i → i < a → Legal N front g eps K he fs 0 w.get B i) →
        ∀ i, cut ≤ i → i ≤ j → Legal N front g eps K he fs 0 w.get B i))
    (bound : a ≤ j) {cut : ℕ} (lo : cut ≤ a)
    (start : cut ≤ τ+C*C7R5Sizes.L (w.length+2)^5)
    (early : ∀ i < cut, G2CarrierRecovery.Transient N front g eps K he fs 0 w.get i)
    (prior : ∀ i, cut ≤ i → i < a → Legal N front g eps K he fs 0 w.get B i) :
    Window ts room fit pr eps K he fs w L pc j τ C B right :=
  ⟨stop,fun _ => ⟨cut,start,lo.trans bound,(later cut lo).1.trans (Nat.le_succ _),early,
    (later cut lo).2 prior⟩⟩

end Gated

namespace Gated
open C7DeployedLayout (Fits entrySlot)
open G2WaitCommit (Room Before Passive frontRows sh sh_off)
open G2TerminalTransport (feedbackZ QuietPair)
open G2ExitCarrierBound (Legal)
open C7R9Tap (base)
open C7SameNetworkBoot (readerWidth)
open G2DeployedParameters (LowIdle)
open DecodePrecisionSchedule (accumulatorBits)
open F4ReciprocalBitStream
open ConstantParserPrefixCost (binary)
open BaseFourCodeInit (codeTolerance bitCode)
open RobustCodeStackDecode (symbol)
open F6PhysicalDecodeEntry (elapsed)
open F6PhysicalDecodeEntry.CounterTape
set_option maxRecDepth 14000
set_option maxHeartbeats 3200000
set_option quotPrecheck false

variable {r t u k : ℕ} {N : NoPELayout.Layout p} {pc : Fin s}
    {ts : List (Groups.Group p u)} {room : Room d k N}
    {fit : Fits d N} {pr : C7R9Network.Program d r t}
    {eps K : ℚ} {he : 0 < eps} {fs : List (List Bool)}
    {w : List Bool} {j : ℕ} {B : ℝ}

theorem fields (slots : DeployedSlots N L pc) (ll : L.slot .left = entrySlot N 22)
    (rr : L.slot .right = entrySlot N 23) {v : Vec p} {c right : ℝ}
    (ok : exitPorts N v c right) : ExitFields L pc v c right := by
  obtain ⟨car,left,stack,ctrl,pulse,flag,box,_⟩ := ok
  refine ⟨slots.carrier.symm ▸ car,?_,?_,?_,?_,?_,fun _ => box _⟩
  · rw [ll,left]
  · rw [rr,stack]
  · intro j
    obtain ⟨i,eq⟩ := slots.control j
    rw [eq,ctrl]
  · rw [slots.pulse_eq,pulse]
  · rw [slots.flag,flag]

local notation "front" => frontRows ts fit pr room
local notation "g" => G2WaitCommit.commit u fit pr room
local notation "mid" => feedbackZ N front g eps K he fs 0 w.get

/-- This last interval is produced by the actual caller, including its
extra request pass. No terminal fields or physical carrier are supplied. -/
theorem arrival
    (slots : DeployedSlots N L pc) (ll : L.slot .left = entrySlot N 22)
    (rr : L.slot .right = entrySlot N 23)
    (silent : Passive room ts)
    (early : G2WaitCommit.Before ts room fit pr eps K he fs 0 w.get j)
    (F : Plan (base d)) {x : Vec (base d)}
    (hb : 1 ≤ B) (precision : ℕ)
    (hm : 2 ≤ m) (hn : 0 < w.length) (prior : F6PhysicalDecodeEntry.CounterTape.Block (base d))
    (call : CallsNext F fit pr front g x)
    (tail : F.tail ≤ readerWidth d) (wire : Wired F pr m prior x)
    (here : current fit eps K he fs 0 w.get front g j x)
    (live : C7R9Network.Live d x) (idle : LowIdle d x)
    (unit : x (pins F).one = 1) (on : x (enable F) = 1) (blank : Unused F x)
    (record : x (pins F).src = Stack.encode (frame (binary (accumulatorBits precision w.length))))
    (tally : x F.Q = Stack.encode (List.replicate w.length (0:Glyph))) (sep : F.Q.val ≠ 23)
    (small : |x (low F 187 (by decide))| ≤ 1/4)
    (err : |(2:ℝ)^(accumulatorBits precision w.length) * x (low F 187 (by decide)) - bitCode w.get| <
      codeTolerance w.length)
    (accept : x (low F 21 (by decide)) = 0) (left : x (low F 22 (by decide)) = 0)
    (target : x (low F 24 (by decide)) = 0) (pulse : x (low F 205 (by decide)) = 0) :
    let z := accumulatorBits precision w.length
    ∃ a ≤ limit z, let T := a+1+elapsed z w.length
      j+T+1 = j+(z+4*w.length+2)+(a+3) ∧
      (∀ c, ReferenceLoaderCost.elapsed (ReferenceLoaderCost.closingEvents precision
        (finishTiming (n:=w.length) c a)) = T+1) ∧
      (∀ cut ≤ j, cut+w.length ≤ j+T ∧
        ((∀ l, cut ≤ l → l < j → Legal N front g eps K he fs 0 w.get B l) →
          ∀ l, cut ≤ l → l ≤ j+T → Legal N front g eps K he fs 0 w.get B l)) ∧
      Checkpoint ts room fit pr eps K he fs w L pc (j+T) (Stack.encode (w.map (symbol hm))) := by
  intro z
  obtain ⟨a,cost,states,quiet,_,_,legal,window,time,bill,_,fire,_⟩ :=
    legal_after_arrival F fit pr eps K he fs 0 w.get front g hb precision hm hn prior
      early.positive (G2WaitCommit.commit_D ..) call tail wire here live idle unit on blank
      record tally sep small err accept left target pulse
  let T := a+1+elapsed z w.length
  obtain ⟨c,pos,eq,ports⟩ := fire
  rw [List.ofFn_get] at eq ports
  have free : ∀ e, A7.proposed (g).A (mid (j+T)) (sh room e) = 0 := by
    intro e
    change G2TerminalTransport.proposed (g).A _ _ = 0
    rw [eq,← packet_image fit,Pi.smul_apply]
    exact (congrArg (fun b : ℝ => c • b)
      (G2TargetPrefix.free_push fit _ _ (sh_off fit room e))).trans (smul_zero c)
  refine ⟨a,cost,bill,time,window,join_checkpoint silent early legal ?_ quiet free
    ⟨c,pos,fields slots ll rr ports⟩⟩
  intro l hl e
  obtain ⟨b,_,state⟩ := states l hl
  change (C7DeployedLayout.run N (front++[g]) eps K he fs 0 w.get (j+l)).hidden
    (.inl (sh room e)) = 0
  rw [state,Pi.smul_apply,pair_inl]
  exact (congrArg (fun a : ℝ => b • a)
    (G2TargetPrefix.free_push fit _ _ (sh_off fit room e))).trans (smul_zero b)

end Gated

namespace Gated
open C7DeployedLayout (Fits entrySlot push)
open TargetInsert
open G2WaitCommit (Room Passive ClearPrefixes J «prefix» gs span frontRows)
set_option maxRecDepth 14000
set_option maxHeartbeats 4800000
set_option quotPrecheck false

variable {r t : ℕ} {pc : Fin s}
    (h : ℕ) (fit : Fits d D.base) (pr : C7R9Network.Program d r t)
    (room : Room d (size q m) D.base)
    (slots : DeployedSlots D.base L pc)
    (ll : L.slot .left = entrySlot D.base 22)
    (rr : L.slot .right = entrySlot D.base 23)
    (M : Machine.Program q m)
local notation "src" => live (D:=D) (m:=m) room slots ll rr
local notation "dst" => area room
local notation "ts" => start h (rows L src dst M)
local notation "P₀" => placed (q:=q) (m:=m) src


open C7SameNetworkBoot (constant)
open G2DeployedParameters (gain groups)
open G2WaitCommit (Pulse)
open RobustCodeStackDecode (symbol)

local notation "bg" => Gated.body h fit pr room slots ll rr M
local notation "cg" => G2WaitCommit.commit (bank q m) fit pr room

/-- The exact loader, clocked groups, restored FFN and rounded trajectory
use one fixed alphabet and one padded network, including on the empty word. -/
theorem readout [Nonempty (Fin p ⊕ Fin p)]
    (q₀ : Fin q) (A : Finset (Fin q)) (hm : 2≤m)
    (hp : 0<p) (eps : ℚ) (heps : 0<eps) (fs : List (List Bool))
    (τ C : ℕ) (B : ℝ) (box : 4 + |((constant fs):ℝ)| ≤ B)
    (boot : ∀ j, Groups.run (G2WaitCommit.fullRows ts fit pr room)
      (InitProtocol.bootState D.base.base (constant fs) (BosRead.fingerprint j))
      (Initialization.slot D.base.base 0) = 1) :
    let K : ℚ := gain eps
    let T := rawAlphabet D.base
    let gs := frontRows ts fit pr room
    let bs := C7DeployedLayout.network D.base gs eps K heps fs
    ∃ μ : ℝ, 0<μ ∧ μ ≤ targetFloor D bg eps ∧
    let last := dualLayer L pc q₀ (bg).commit A (baseBlock D eps K heps) K (outputGain eps μ)
    let base := bs.map lower ++ [last]
    let model := CommonWidth.model base
    let guard := NoPEStandardWindowRun.guard T model (2*p)
    let shape := CommonWidth.shape (dual_shape bg D pc q₀ A hp eps K (constant fs) heps μ)
    model.length = (ts).length+groups pr+5 ∧
    (∀ b ∈ model, b.bO = 0) ∧
    (∀ b ∈ model, b.r = CommonWidth.width base) ∧
    ∃ G Λ : ℝ, 1 ≤ G ∧ 1 ≤ Λ ∧ ∀ D₀ : ℕ,
      ∃ a b γ ρ, Precision m D₀ a b q Λ (mergeGain L pc q₀ (bg).commit) μ (max Λ G) G γ ρ eps (outputGain eps μ) ∧
      ∀ (raw : List Bool) (j : ℕ),
      let r := NoPEStandardWindowRun.run T model a (2*p) shape raw
      let n := raw.length
      let word := raw.map (symbol hm)
      let i := n+2+j
      NoPEStandardWindowRun.Execution a (n+2) guard (NoPEStandardWindowRun.Cev T model)
        (NoPEStandardWindowRun.noPERadius T) model r.input r.output ∧
      (j+1 ≤ D₀*(n+1)^8 →
      Window ts room fit pr eps K heps fs raw L pc j τ C B (Stack.encode word) →
      (∀ t < i, |read (liftVec (r.output t)) (L.slot .accept)| ≤ 1/16) ∧
      ∀ t : ℕ, let y := liftVec (r.output (i+t))
               let C := (Machine.step M)^[t] (initial q₀ word)
               Frame L A C y (allowance γ t) (dyadic (rowBits a n (i+t+1)+guard)) ∧
               allowance γ t ≤ TargetRow.margin m ∧
               (1/8 ≤ read y (L.slot .accept) ↔ C.state ∈ A)) := by
  intro K T gs bs
  obtain ⟨wires,ports⟩ := wire_layout (m:=m) (D:=D) room slots ll rr
  obtain ⟨_,matrix,linear,len⟩ := deployed h fit pr room slots ll rr M
  obtain ⟨μ,pos,floor,n,width,G,Λ,hG,hΛ,select⟩ :=
    recovery_readout wires pc q₀ slots M bg ports A hp eps heps fs (symbol hm)
      cg linear src dst matrix τ C B box boot
  refine ⟨μ,pos,floor,n.trans (congrArg (·+5) len),
    common_bias bg D pc q₀ A hp eps K (constant fs) heps μ,width,G,Λ,hG,hΛ,?_⟩
  intro D₀
  obtain ⟨a,b,γ,ρ,plan,go⟩ := select D₀
  refine ⟨a,b,γ,ρ,plan,?_⟩
  intro raw j result count word i
  obtain ⟨actual,all⟩ := go raw j
  refine ⟨actual,?_⟩
  intro time haveWindow
  obtain ⟨⟨free,quiet,c,hc,fields⟩,source⟩ := haveWindow
  exact all time source free quiet c hc fields

end Gated

namespace Gated
open C7DeployedLayout (Fits entrySlot push)
open TargetInsert
open G2WaitCommit (Room Passive ClearPrefixes J «prefix» gs span frontRows)
set_option maxRecDepth 14000
set_option maxHeartbeats 4800000
set_option quotPrecheck false

variable {r t : ℕ} {pc : Fin s}
    (h : ℕ) (fit : Fits d D.base) (pr : C7R9Network.Program d r t)
    (room : Room d (size q m) D.base)
    (slots : DeployedSlots D.base L pc)
    (ll : L.slot .left = entrySlot D.base 22)
    (rr : L.slot .right = entrySlot D.base 23)
    (M : Machine.Program q m)
local notation "src" => live (D:=D) (m:=m) room slots ll rr
local notation "dst" => area room
local notation "ts" => start h (rows L src dst M)
local notation "P₀" => placed (q:=q) (m:=m) src


open C7SameNetworkBoot (constant)
open G2DeployedParameters (gain groups)
open G2WaitCommit (Pulse)
open RobustCodeStackDecode (symbol)

local notation "bg" => Gated.body h fit pr room slots ll rr M
local notation "cg" => G2WaitCommit.commit (bank q m) fit pr room

/-- The exact loader, clocked groups, restored FFN and rounded trajectory
use one fixed alphabet and one padded network, including on the empty word. -/
theorem readout_gain [Nonempty (Fin p ⊕ Fin p)]
    (q₀ : Fin q) (A : Finset (Fin q)) (hm : 2≤m)
    (hp : 0<p) (eps : ℚ) (heps : 0<eps) (fs : List (List Bool))
    (μ : ℝ) (hμ : 0<μ) (floor : μ ≤ targetFloor D bg eps)
    (Kout : ℚ) (hout : 0<Kout) (large : (eps:ℝ) ≤ ((Kout:ℝ)*μ)^2) :
    let K : ℚ := gain eps
    let T := rawAlphabet D.base
    let gs := frontRows ts fit pr room
    let bs := C7DeployedLayout.network D.base gs eps K heps fs
    let last := dualLayer L pc q₀ (bg).commit A (baseBlock D eps K heps) K Kout
    let base := bs.map lower ++ [last]
    let model := CommonWidth.model base
    let guard := NoPEStandardWindowRun.guard T model (2*p)
    let shape := CommonWidth.shape (dual_shape_gain bg D pc q₀ A hp eps K (constant fs) heps Kout)
    model.length = (ts).length+groups pr+5 ∧
    (∀ b ∈ model, b.bO = 0) ∧
    (∀ b ∈ model, b.r = CommonWidth.width base) ∧
    ∃ G Λ : ℝ, 1 ≤ G ∧ 1 ≤ Λ ∧ ∀ D₀ : ℕ,
      ∃ a b γ ρ, Precision m D₀ a b q Λ (mergeGain L pc q₀ (bg).commit) μ (max Λ G) G γ ρ eps Kout ∧
      ∀ (raw : List Bool) (j : ℕ),
      let r := NoPEStandardWindowRun.run T model a (2*p) shape raw
      let n := raw.length
      let word := raw.map (symbol hm)
      let i := n+2+j
      NoPEStandardWindowRun.Execution a (n+2) guard (NoPEStandardWindowRun.Cev T model)
        (NoPEStandardWindowRun.noPERadius T) model r.input r.output ∧
      (j+1 ≤ D₀*(n+1)^8 →
      Checkpoint ts room fit pr eps K heps fs raw L pc j (Stack.encode word) →
      μ ≤ A7.proposed (cg).A (G2TerminalTransport.feedbackZ D.base gs cg eps K heps fs 0 raw.get j)
        (Initialization.slot D.base.base 0) →
      (∀ t < i, |read (liftVec (r.output t)) (L.slot .accept)| ≤ 1/16) ∧
      ∀ t : ℕ, let y := liftVec (r.output (i+t))
               let C := (Machine.step M)^[t] (initial q₀ word)
               Frame L A C y (allowance γ t) (dyadic (rowBits a n (i+t+1)+guard)) ∧
               allowance γ t ≤ TargetRow.margin m ∧
               (1/8 ≤ read y (L.slot .accept) ↔ C.state ∈ A)) := by
  intro K T gs bs
  obtain ⟨wires,ports⟩ := wire_layout (m:=m) (D:=D) room slots ll rr
  obtain ⟨_,matrix,linear,len⟩ := deployed h fit pr room slots ll rr M
  obtain ⟨n,width,G,Λ,hG,hΛ,select⟩ :=
    restored_readout_gain wires pc q₀ slots.distinct M bg ports A hp eps K (constant fs)
      heps (deployed_gain heps) μ hμ floor Kout hout large T (symbol hm)
      (fun _ => BootNetwork.zeroHead D.base) cg linear src dst matrix
  refine ⟨n.trans (congrArg (·+5) len),
    common_bias_gain bg D pc q₀ A hp eps K (constant fs) heps Kout,width,G,Λ,hG,hΛ,?_⟩
  intro D₀
  obtain ⟨a,b,γ,ρ,plan,go⟩ := select D₀
  refine ⟨a,b,γ,ρ,plan,?_⟩
  intro raw j result count word i
  obtain ⟨actual,all⟩ := go raw i
  refine ⟨actual,?_⟩
  intro time haveCheckpoint bound
  obtain ⟨free,quiet,c,_,fields⟩ := haveCheckpoint
  have lower : μ ≤ c := by
    rw [← fields.carrier,slots.carrier]
    exact bound
  have hi : i+1 ≤ count+2+D₀*(count+1)^8 := by unfold i; omega
  apply all (by unfold i; omega) hi free (fun t ht => slots.quiet (quiet t ht)) c lower
  have eq := G2TerminalTransport.native_feedback D.base gs cg eps K heps fs T raw
    (raw_tokens D.base raw) j
  rw [← eq] at fields
  exact fields

end Gated

namespace Gated
open C7DeployedLayout (Fits entrySlot)
open G2WaitCommit (Room Before Pulse Passive frontRows sh sh_off)
open G2TerminalTransport (feedbackZ QuietPair native_feedback)
open G2ExitCarrierBound (Legal)
set_option maxRecDepth 13000
set_option maxHeartbeats 2700000
set_option quotPrecheck false
variable {r t u k : ℕ} {N : NoPELayout.Layout p} {pc : Fin s}
    {ts : List (Groups.Group p u)} {room : Room d k N}
    {fit : Fits d N} {pr : C7R9Network.Program d r t}
    {eps K : ℚ} {he : 0 < eps} {fs : List (List Bool)}
    {w : List Bool} {j : ℕ} {μ right : ℝ}

local notation "front" => frontRows ts fit pr room
local notation "g" => G2WaitCommit.commit u fit pr room
local notation "ctx" => C7DeployedLayout.network N front eps K he fs
local notation "old" => C7R3ReaderPrefix.compute N eps K he g
local notation "input" => mergeInput (rawAlphabet N) ctx old w
local notation "mid" => feedbackZ N front g eps K he fs 0 w.get
local notation "full" => G2WaitCommit.fullRows ts fit pr room
local notation "runs" => C7DeployedLayout.run N full eps K he fs 0 w.get


/-- Expose one scalar at the actual absolute row, with its prescribed
floor. The witness extracted here also scales the written stack. -/
theorem Checkpoint.at_floor (cp : Checkpoint ts room fit pr eps K he fs w L pc j right)
    (slots : DeployedSlots N L pc)
    (lower : μ ≤ A7.proposed (g).A (mid j) (Initialization.slot N.base 0)) :
    let i := w.length+2+j
    let c := A7.proposed (g).A (mid j) (Initialization.slot N.base 0)
    (∀ a ≤ i, ∀ e, A7.proposed (g).A (input a) (sh room e)=0) ∧
      (∀ a < i, QuietPair N (g).A (input a)) ∧
      0 < c ∧ μ ≤ c ∧ ExitFields L pc (A7.proposed (g).A (input i)) c right := by
  intro i c
  obtain ⟨u,pos,fields⟩ := cp.exit
  have limit : c = u := by unfold c; rw [← slots.carrier,fields.carrier]
  have eq : input i = mid j :=
    native_feedback N front g eps K he fs (rawAlphabet N) w (raw_tokens N w) j
  refine ⟨cp.free,cp.quiet,?_,lower,?_⟩
  · rw [limit]; exact pos
  · rw [limit,eq]; exact fields

theorem empty_at_floor (slots : DeployedSlots N L pc)
    (silent : Passive room ts)
    (pulse : Pulse ts room fit pr eps K he fs 0 ([] : List Bool).get j)
    (lower : μ ≤ A7.proposed (g).A
      (feedbackZ N front g eps K he fs 0 ([] : List Bool).get j)
      (Initialization.slot N.base 0)) :
    let w : List Bool := []
    let i := w.length+2+j
    let z := mergeInput (rawAlphabet N) ctx old w
    let c := A7.proposed (g).A (feedbackZ N front g eps K he fs 0 w.get j)
      (Initialization.slot N.base 0)
    (∀ a ≤ i, ∀ e, A7.proposed (g).A (z a) (sh room e)=0) ∧
      (∀ a < i, QuietPair N (g).A (z a)) ∧
      0 < c ∧ μ ≤ c ∧ ExitFields L pc (A7.proposed (g).A (z i)) c 0 :=
  (empty_checkpoint slots silent pulse).at_floor slots lower

end Gated

namespace Gated
open C7DeployedLayout (Fits entrySlot)
open G2WaitCommit (Room Before Pulse Passive frontRows sh sh_off)
open G2TerminalTransport (feedbackZ QuietPair native_feedback)
open G2ExitCarrierBound (Legal)
set_option maxRecDepth 13000
set_option maxHeartbeats 2700000
set_option quotPrecheck false
variable {r t u k : ℕ} {N : NoPELayout.Layout p} {pc : Fin s}
    {ts : List (Groups.Group p u)} {room : Room d k N}
    {fit : Fits d N} {pr : C7R9Network.Program d r t}
    {eps K : ℚ} {he : 0 < eps} {fs : List (List Bool)}
    {w : List Bool} {j : ℕ} {μ right : ℝ}

local notation "front" => frontRows ts fit pr room
local notation "g" => G2WaitCommit.commit u fit pr room
local notation "ctx" => C7DeployedLayout.network N front eps K he fs
local notation "old" => C7R3ReaderPrefix.compute N eps K he g
local notation "input" => mergeInput (rawAlphabet N) ctx old w
local notation "mid" => feedbackZ N front g eps K he fs 0 w.get
local notation "full" => G2WaitCommit.fullRows ts fit pr room
local notation "runs" => C7DeployedLayout.run N full eps K he fs 0 w.get



/-- F.9 on the actual request. In particular the right stack, control
state and ACCEPT are written with the same terminal gain. -/
theorem Checkpoint.write (cp : Checkpoint ts room fit pr eps K he fs w L pc j right)
    (slots : DeployedSlots N L pc) (bounded : |right| ≤ 1)
    (live : Fin k ↪ Fin p) (q₀ : Fin q) (A : Finset (Fin q))
    {d' v : ℕ} (B : AttentionBlock.Parameters p H d' v) (Kout : ℚ) :
    let c := A7.proposed (g).A (mid j) (Initialization.slot N.base 0)
    let J := TargetInsert.restore live (G2WaitCommit.shEmbedding room) * (g).A
    let z := input (w.length+2+j)
    dualResidual L pc q₀ J A B K Kout z =
      (Kout:ℝ) • pair (targetValues L A q₀ c 0 (c*right)) := by
  intro c J z
  obtain ⟨_,_,pos,_,exit⟩ := cp.at_floor (μ:=c) slots le_rfl
  change 0 < c at pos
  have eq : A7.proposed J z = A7.proposed (g).A z := by
    unfold A7.proposed J
    rw [merge_eval]
    exact TargetInsert.restore_off live (G2WaitCommit.shEmbedding room) _ (cp.free _ le_rfl)
  have out : ExitFields L pc (A7.proposed J z) c right := by rw [eq]; exact exit
  have written := out.commit pos slots.distinct q₀ A B Kout
  unfold A7.proposed at out written
  have distinct := slots.distinct
  have same := dual_safe (L := L) (pc := pc) (q₀ := q₀) (Q := J) (u := q₀) (z:=z)
    (ref := A7Half.half z) (l:=0) (r:=right) (δ:=0) A B K Kout pos le_rfl
    (fun _ => by simp) (by simp only [mul_zero,zero_mul]; positivity)
    (by simp [install_eval,out.carrier]) (by simp [install_eval,out.left])
    (by simp [install_eval,out.right])
    (by intro a; simp [install_eval,out.dormant,out.pulse,A7Platform.control]) (by
      intro a
      by_cases ha : a = pc
      · subst a
        simpa [install_eval,fixedBit,distinct] using pos.le
      by_cases hf : a = L.initFlag
      · subst a
        simpa [install_eval,fixedBit,ha,out.flag] using pos.le
      simpa [install_eval,fixedBit,ha,hf] using out.box a) (by norm_num) bounded
  rw [same,mergedResidual,A7.terminal_residual,A7.withCommit_eval,merge_eval]
  rw [residual,A7.terminal_residual,A7.withCommit_eval,A7Half.half_pair] at written
  exact written

end Gated

namespace Gated
open C7DeployedLayout (Fits entrySlot)
open G2WaitCommit (Room Before Passive frontRows sh sh_off)
open G2TerminalTransport (feedbackZ QuietPair)
open G2ExitCarrierBound (Legal)
open C7R9Tap (base)
open C7SameNetworkBoot (readerWidth)
open G2DeployedParameters (LowIdle)
open DecodePrecisionSchedule (accumulatorBits)
open F4ReciprocalBitStream
open ConstantParserPrefixCost (binary)
open BaseFourCodeInit (codeTolerance bitCode)
open RobustCodeStackDecode (symbol)
open F6PhysicalDecodeEntry (elapsed)
open F6PhysicalDecodeEntry.CounterTape
set_option maxRecDepth 14000
set_option maxHeartbeats 3200000
set_option quotPrecheck false

variable {r t u k : ℕ} {N : NoPELayout.Layout p} {pc : Fin s}
    {ts : List (Groups.Group p u)} {room : Room d k N}
    {fit : Fits d N} {pr : C7R9Network.Program d r t}
    {eps K : ℚ} {he : 0 < eps} {fs : List (List Bool)}
    {w : List Bool} {j : ℕ} {B : ℝ}

local notation "front" => frontRows ts fit pr room
local notation "g" => G2WaitCommit.commit u fit pr room
local notation "mid" => feedbackZ N front g eps K he fs 0 w.get


/-- Use the real WAIT table in the entire binary-decoding tail, including
the billed request. Both the proposed scalar and the residual supplied
to the restored FFN are taken at this one index. -/
theorem wait_handoff
    (slots : DeployedSlots N L pc) (ll : L.slot .left = entrySlot N 22)
    (rr : L.slot .right = entrySlot N 23)
    (silent : Passive room ts)
    (early : G2WaitCommit.Before ts room fit pr eps K he fs 0 w.get j)
    (F : Plan (base d)) {x : Vec (base d)}
    (hb : 1 ≤ B) (precision : ℕ)
    (hm : 2 ≤ m) (hn : 0 < w.length) (prior : F6PhysicalDecodeEntry.CounterTape.Block (base d))
    (high : C7R9Network.HighRow pr)
    (tail : F.tail ≤ readerWidth d) (wire : Wired F pr m prior x)
    (here : current fit eps K he fs 0 w.get front g j x)
    (live : C7R9Network.Live d x) (idle : LowIdle d x)
    (unit : x (pins F).one = 1) (on : x (enable F) = 1) (blank : Unused F x)
    (record : x (pins F).src = Stack.encode (frame (binary (accumulatorBits precision w.length))))
    (tally : x F.Q = Stack.encode (List.replicate w.length (0:Glyph))) (sep : F.Q.val ≠ 23)
    (small : |x (low F 187 (by decide))| ≤ 1/4)
    (err : |(2:ℝ)^(accumulatorBits precision w.length) * x (low F 187 (by decide)) - bitCode w.get| <
      codeTolerance w.length)
    (accept : x (low F 21 (by decide)) = 0) (left : x (low F 22 (by decide)) = 0)
    (target : x (low F 24 (by decide)) = 0) (pulse : x (low F 205 (by decide)) = 0) :
    let z := accumulatorBits precision w.length
    ∃ a ≤ limit z, let i := j+(a+1+elapsed z w.length)
      let c := A7.proposed (g).A (mid i) (Initialization.slot N.base 0)
      G2WaitCommit.Before ts room fit pr eps K he fs 0 w.get i ∧
      (∀ l, j ≤ l → l ≤ i → Legal N front g eps K he fs 0 w.get B l) ∧
      (∀ cut ≤ j, cut+w.length ≤ i ∧
        ((∀ l, cut ≤ l → l < j → Legal N front g eps K he fs 0 w.get B l) →
          ∀ l, cut ≤ l → l ≤ i → Legal N front g eps K he fs 0 w.get B l)) ∧
      (∀ budget, j+ReferenceLoaderCost.elapsed (ReferenceLoaderCost.closingEvents precision
        (finishTiming (n:=w.length) budget a)) = i+1) ∧
      i+1 = j+(z+4*w.length+2)+(a+3) ∧
      Checkpoint ts room fit pr eps K he fs w L pc i (Stack.encode (w.map (symbol hm))) ∧
      0 < c ∧ ExitFields L pc (A7.proposed (g).A (mid i)) c (Stack.encode (w.map (symbol hm))) := by
  intro z
  obtain ⟨a,cost,past,legal,window,bill,time,_,_,free,eq,pos,ports⟩ :=
    wait_delivery F w 0 hb precision hm hn prior high silent tail wire early here live idle
      unit on blank record tally sep small err accept left target pulse
  let i := j+(a+1+elapsed z w.length)
  let c := A7.proposed (g).A (mid i) (Initialization.slot N.base 0)
  rw [eq] at ports
  have out : ExitFields L pc (A7.proposed (g).A (mid i)) c (Stack.encode (w.map (symbol hm))) :=
    fields slots ll rr ports
  refine ⟨a,cost,past,legal,window,bill,time,⟨?_,(past.absolute w).1,c,pos,out⟩,pos,out⟩
  intro l le e
  rcases le.eq_or_lt with rfl | lt
  · have released := free (w.length+2+i) le_rfl e
    rw [eq] at released
    have native : mergeInput (rawAlphabet N)
        (C7DeployedLayout.network N front eps K he fs)
        (C7R3ReaderPrefix.compute N eps K he g) w (w.length+2+i) = mid i :=
      G2TerminalTransport.native_feedback N front g eps K he fs (rawAlphabet N) w (raw_tokens N w) i
    exact (congrArg (fun z => A7.proposed (g).A z (sh room e)) native).trans released
  · exact past.all_free w silent l lt _ (sh_off fit room e)

end Gated

namespace Gated
open C7DeployedLayout (Fits push move)
open C7R9Tap (data base)
open C7R9ReadyLayout (packet)
open C7R9Network (Live stored)
open C7R9Handoff (program)
open G2WaitCommit (Room Passive frontRows)
open G2TerminalTransport (BankStatus Waiting flare silent_stored waiting_caller)
open G2DeployedParameters (rows_idle low_stored_iff)
open PostC7BudgetSetup
open F6PhysicalDecodeEntry.CounterTape (embedRow current legal_pass)
set_option maxRecDepth 16000
set_option maxHeartbeats 3500000
set_option quotPrecheck false

section
variable {r s u k : ℕ} {N : NoPELayout.Layout p}
    {ts : List (Groups.Group p u)} {room : Room d k N}
    {fit : Fits d N} {pr : C7R9Network.Program d r s}

theorem idle_action (silent : Passive room ts) (high : C7R9Network.HighRow pr)
    {x : Vec (base d)} (live : Live d x) (bank : BankStatus d x) :
    Groups.run (G2WaitCommit.fullRows ts fit pr room) (embedRow fit x) =
      embedRow fit (Groups.run pr.next x) := by
  obtain ⟨unit,accept,target,off⟩ := bank
  have lo := (low_stored_iff d x 0).mpr off
  have quiet := silent_stored fit x 0 (by rw [unit]; norm_num) accept target
  unfold embedRow
  rw [G2WaitCommit.full_run ts fit pr room silent _
    (G2DeployedParameters.dormant_push fit _ lo) quiet (G2TargetPrefix.free_push fit _)]
  rw [rows_idle fit pr _ lo]
  exact congrArg (push (move fit))
    (C7R9Join.active _ _ _ _ _ _ _ _ live.pc (by simpa using live.box) (high _ live.clear))

end

variable {U k s r t C m l : ℕ} {N : NoPELayout.Layout p}
    {ts : List (Groups.Group p U)} {room : Room (C7R4CommonRead.w m l+4) k N}
    {ports : C7R6SearchBank.Ports l} {work : List (Groups.Group l r)}
    {next : List (Groups.Group (base (C7R4CommonRead.w m l+4)) s)}
    {fit : Fits (C7R4CommonRead.w m l+4) N}
    {eps K : ℚ} {he : 0<eps} {fs : List (List Bool)} {hf : fs.length=6}
    {old : Phys (C7R9Network.width (C7R4CommonRead.w m l+4))}
    {b c : Bool} {v z : List Bool}

local notation "dim" => (C7R4CommonRead.w m l+4)
local notation "vals" => data 0 fs hf b v (c::z)
local notation "net" => program ports work m next
local notation "front" => frontRows ts fit net room
local notation "g" => G2WaitCommit.commit U fit net room
local notation "raw" => ([] : List Bool).get
local notation "first" => packet dim vals

/-- Actual empty-input support for the explicit carrier lower bound.
The two logical equations allow the same larger program to handle
nonempty words. No hidden row or legal interval is supplied. -/
theorem empty_legal
    (silent : Passive room ts) (hK : 0<K) {B : ℝ} (hb : 1 ≤ B)
    (pub : G2WaitCommit.Publication (m:=m) ts room ports work next fit eps K he fs old 0 raw
      hf C t b c v z)
    (path : G2WaitCommit.Continuation (m:=m) ts room ports work next fit eps K he fs 0 raw
      hf t b c v z)
    (safe : BudgetTape.SafeRoom dim)
    (release : Groups.run next first = Groups.run (BudgetTape.callerRows dim safe) first)
    (request : Groups.run next (BudgetTape.outer dim safe (BudgetTape.cleared dim vals)) = flare dim) :
    G2WaitCommit.Pulse ts room fit net eps K he fs 0 raw (t+3) ∧
    ∀ i, t+2 ≤ i → i ≤ t+3 →
      G2ExitCarrierBound.Legal N front g eps K he fs 0 raw B i := by
  have orig := C7R9Tap.entry dim 0 fs hf b v (c::z)
  have emp : BudgetTape.sense ((vals) 0)=1 := (BudgetTape.sense_eq 0).trans (if_pos rfl)
  let y := Groups.run next first
  have phase : y = BudgetTape.outer dim safe (BudgetTape.cleared dim vals) := by
    rw [show y = _ from release,← G2TerminalTransport.armed_first dim safe vals rfl orig]
    exact G2TerminalTransport.armed_clear dim safe vals rfl orig emp
  have done : Groups.run next y = flare dim := by rw [phase, request]
  have live := C7R9Handoff.live_entry dim vals rfl orig
  have after : Live dim y := by
    rw [phase]
    exact G2TerminalTransport.ready_exit dim safe vals rfl orig
  have waiting : Waiting dim first y := waiting_caller safe release
  have bank : BankStatus dim first := ⟨rfl,rfl,rfl,G2DeployedParameters.low_packet dim vals⟩
  have bank' := waiting.step.status bank
  have reaches : current fit eps K he fs 0 raw front g (t+2) first := pub.released.2
  have high := C7R9Handoff.high ports work m next
  have step : Groups.run (G2WaitCommit.fullRows ts fit net room) (embedRow fit first) = embedRow fit y :=
    idle_action silent high live bank
  obtain ⟨a,now,_⟩ := legal_pass fit eps K he fs 0 raw front g hb hK
    (G2WaitCommit.commit_D ..) reaches live bank.1 step bank'.1
  have finalStep : Groups.run (G2WaitCommit.fullRows ts fit net room) (embedRow fit y) =
      embedRow fit (flare dim) := by
    rw [idle_action silent high after bank']
    exact congrArg (embedRow fit) done
  have finalUnit : flare dim (Initialization.slot (C7SameNetworkBoot.layout dim).base 0) = 1 := by
    apply Eq.trans (F6PhysicalDecodeEntry.CounterTape.embed_unit fit).symm
    unfold embedRow
    rw [G2TerminalTransport.flare_image,G2TerminalTransport.marker_carrier]
  have a' := (legal_pass fit eps K he fs 0 raw front g hb hK (G2WaitCommit.commit_D ..)
    now after bank'.1 finalStep finalUnit).1
  constructor
  · refine G2WaitCommit.caller_pulse ts room path 1 ?_ ?_ done
    · intro i hi
      interval_cases i
      · exact live
      · exact after
    · intro i hi
      obtain rfl : i = 0 := by omega
      exact waiting
  · intro i lo hi
    rcases (show i = t+2 ∨ i=t+3 by omega) with rfl | rfl
    · exact a
    · exact a'

open G2TerminalTransport (armedRows armed_first trimmed caller_flare)

theorem armed_legal
    (silent : Passive room ts) (hK : 0<K) {B : ℝ} (hb : 1 ≤ B)
    (safe : BudgetTape.SafeRoom dim)
    (pub : G2WaitCommit.Publication (m:=m) ts room ports work (armedRows dim safe)
      fit eps K he fs old 0 raw hf C t b c v z)
    (path : G2WaitCommit.Continuation (m:=m) ts room ports work (armedRows dim safe)
      fit eps K he fs 0 raw hf t b c v z) :
    let pr := program ports work m (armedRows dim safe)
    G2WaitCommit.Pulse ts room fit pr eps K he fs 0 raw (t+3) ∧
    ∀ i, t+2 ≤ i → i ≤ t+3 → G2ExitCarrierBound.Legal N
      (frontRows ts fit pr room) (G2WaitCommit.commit U fit pr room) eps K he fs 0 raw B i := by
  have orig := C7R9Tap.entry dim 0 fs hf b v (c::z)
  refine empty_legal silent hK hb pub path safe (armed_first dim safe vals rfl orig) ?_
  rw [armedRows,Groups.run,Groups.run,trimmed dim safe vals rfl orig,caller_flare]

end Gated

namespace Gated

open C7DeployedLayout (Fits entrySlot)
open TargetInsert
open G2WaitCommit (Room frontRows Publication)
open G2DeployedParameters (groups gain gain_bos)
open C7SameNetworkBoot (constant)
open C7R7BinaryPublish (nativeBody rawWidth)
open C7R6Recirculate (ports)
open C7R7Loader (publicationCoefficient)
open C7R6ThresholdProgram (program)
open C7R7ThresholdNative (entry inputPort outputPort)
open C7R6StackTable (Program)
open ConstantParserPrefixCost (parserTicks)
open G2ExitGainBits (logWidth exponent cost)
open RobustCodeStackDecode (symbol)
set_option maxRecDepth 18000
set_option maxHeartbeats 1300000
set_option quotPrecheck false

section Installed
variable {p q m s d r u : ℕ} {L : Layout p q s} {D : SampleSlots.Layout p}
    [Nonempty (Fin p ⊕ Fin p)] {pc : Fin s}
    (h : ℕ) (fit : Fits d D.base) (pr : C7R9Network.Program d r u)
    (room : Room d (size q m) D.base)
    (slots : DeployedSlots D.base L pc)
    (ll : L.slot .left = entrySlot D.base 22)
    (rr : L.slot .right = entrySlot D.base 23)
    (M : Machine.Program q m) (q₀ : Fin q) (A : Finset (Fin q)) (hm : 2≤m)
    (hp : 0<p) (eps : ℚ) (heps : 0<eps)
    (fs : List (List Bool)) (μ : ℝ) (Kout : ℚ)
    (enabled : List Bool → ℕ → Prop)
local notation "xs" => start h (rows L (live (D:=D) (m:=m) room slots ll rr) (area room) M)
local notation "net" => body h fit pr room slots ll rr M
local notation "full" => frontRows xs fit pr room
local notation "tag" => G2WaitCommit.commit (bank q m) fit pr room

def OnInterval : Prop :=
      let ts := xs
      let K : ℚ := gain eps
      let gs := full
      let layers := ts.length+groups pr
      let bg := body h fit pr room slots ll rr M
      let T := rawAlphabet D.base
      let bs := C7DeployedLayout.network D.base gs eps K heps fs
      let last := dualLayer L pc q₀ bg.commit A (baseBlock D eps K heps) K Kout
      let base := bs.map lower ++ [last]
      let model := CommonWidth.model base
      let guard := NoPEStandardWindowRun.guard T model (2*p)
      let shape := CommonWidth.shape (dual_shape_gain bg D pc q₀ A hp eps K (constant fs) heps Kout)
      model.length = layers+5 ∧
      (∀ b ∈ model, b.bO=0) ∧
      (∀ b ∈ model, b.r=CommonWidth.width base) ∧
      ∃ G Λ : ℝ, 1 ≤ G ∧ 1 ≤ Λ ∧ ∀ D₀ : ℕ,
        ∃ a b γ ρ, Precision m D₀ a b q Λ (mergeGain L pc q₀ bg.commit) μ (max Λ G) G γ ρ eps Kout ∧
        ∀ (w : List Bool) (j : ℕ),
        let run := NoPEStandardWindowRun.run T model a (2*p) shape w
        let word := w.map (symbol hm)
        let i := w.length+2+j
        NoPEStandardWindowRun.Execution a (w.length+2) guard (NoPEStandardWindowRun.Cev T model)
          (NoPEStandardWindowRun.noPERadius T) model run.input run.output ∧
        (enabled w j →
        j+1 ≤ D₀*(w.length+1)^8 →
        Checkpoint ts room fit pr eps K heps fs w L pc j (Stack.encode word) →
        (∀ t < i, |read (liftVec (run.output t)) (L.slot .accept)| ≤ 1/16) ∧
        ∀ t : ℕ, let y := liftVec (run.output (i+t))
                 let C := (Machine.step M)^[t] (initial q₀ word)
                 Frame L A C y (allowance γ t) (dyadic (rowBits a w.length (i+t+1)+guard)) ∧
                 allowance γ t ≤ TargetRow.margin m ∧
                 (1/8 ≤ read y (L.slot .accept) ↔ C.state ∈ A))

omit [Nonempty (Fin p ⊕ Fin p)] in
private theorem installed_floor (cap : μ ≤ G2ExitCarrierBound.floorAt eps
    (max 2 (GroupBudget.radius full:ℝ))) : μ ≤ targetFloor D net eps := cap

omit [Nonempty (Fin p ⊕ Fin p)] in
private theorem proposed_bound (z : Phys p)
    (h : μ ≤ G2TerminalTransport.proposed (G2WaitCommit.J fit pr room) z
      (Initialization.slot D.base.base 0)) :
    μ ≤ A7.proposed (G2WaitCommit.commit (bank q m) fit pr room).A z
      (Initialization.slot D.base.base 0) := h

private theorem on_interval (pos : 0<μ) (cap : μ ≤ targetFloor D net eps)
    (out : 0<Kout) (large : (eps:ℝ) ≤ ((Kout:ℝ)*μ)^2)
    (recover : ∀ w j, enabled w j → μ ≤ A7.proposed (tag).A
      (G2TerminalTransport.feedbackZ D.base full tag eps (gain eps) heps fs 0 w.get j)
      (Initialization.slot D.base.base 0)) :
    OnInterval h fit pr room slots ll rr M q₀ A hm hp eps heps fs μ Kout enabled := by
  unfold OnInterval
  intro ts K gs layers bg T bs last base model guard shape
  have proof := readout_gain h fit pr room slots ll rr M q₀ A hm hp eps heps fs
    μ pos cap Kout out large
  refine ⟨proof.1,proof.2.1,proof.2.2.1,?_⟩
  refine proof.2.2.2.imp ?_
  intro G rest
  refine rest.imp ?_
  intro Λ sel
  refine ⟨sel.1,sel.2.1,?_⟩
  intro D₀
  refine (sel.2.2 D₀).imp ?_
  intro a ea
  refine ea.imp ?_
  intro b eb
  refine eb.imp ?_
  intro γ eg
  refine eg.imp ?_
  intro ρ spec
  refine ⟨spec.1,?_⟩
  intro w j run word i
  have row := spec.2 w j
  refine ⟨row.1,?_⟩
  intro src time cp
  exact row.2 time cp (recover w j src)

end Installed

variable {n k : ℕ} (prog : Program n 2 k) (st : Fin n) (pin pout : Fin k)
local notation "parser" => nativeBody prog st pin pout
local notation "ops" => C7R8Retire.rows parser C7R7BinaryPublish.radius
local notation "bus" => ports parser

/-- Select one output gain, one padded model and one precision plan before
the word. The carrier inequality at the exit is proved from the publication,
the length of the run and the legal interval, including on the empty word. -/
def ReadoutBits : Prop :=
  ∀ {p q m s : ℕ} {L : Layout p q s} {D : SampleSlots.Layout p}
    [Nonempty (Fin p ⊕ Fin p)] {pc : Fin s}
    (h r u : ℕ) (next : List (Groups.Group (C7R9Tap.base (rawWidth n k r+4)) u))
    (fit : Fits (rawWidth n k r+4) D.base)
    (room : Room (rawWidth n k r+4) (size q m) D.base)
    (slots : DeployedSlots D.base L pc)
    (ll : L.slot .left = entrySlot D.base 22)
    (rr : L.slot .right = entrySlot D.base 23)
    (M : Machine.Program q m) (q₀ : Fin q) (A : Finset (Fin q)) (hm : 2≤m)
    (hp : 0<p) (eps : ℚ) (heps : 0<eps)
    (fs : List (List Bool)) (hf : fs.length=6)
    (R : ℝ), 4+|((constant fs):ℝ)| ≤ R →
    let K : ℚ := gain eps
    let pr := C7R9Handoff.program bus ops r next
    let ts := start h (rows L (live (D:=D) (m:=m) room slots ll rr) (area room) M)
    let gs := frontRows ts fit pr room
    let cg := G2WaitCommit.commit (bank q m) fit pr room
    let layers := ts.length+groups pr
    ∀ (d v : ℕ), G2CaptureResidual.searchFactor bus ops r ≤ (2:ℝ)^d →
      G2ExitGainBits.Budget (gs ++ [cg]) R layers d (parserTicks fs) publicationCoefficient →
      max 2 (GroupBudget.radius gs:ℝ) ≤ (2:ℝ)^(logWidth p*v) →
      let E := exponent p layers v
      let μ := G2ExitGainBits.lower eps E
      let Kout := G2ExitGainBits.output eps E
      let access : List Bool → ℕ → Prop := (fun w j =>
        ∃ (old : Phys (C7R9Network.width (rawWidth n k r+4)))
          (t : ℕ) (b c : Bool) (x y : List Bool),
        Publication (m:=r) ts room bus ops next fit eps K heps fs old 0 w.get hf
          publicationCoefficient t b c x y ∧
        t+2 ≤ j ∧ t+2+w.length ≤ j+1 ∧
        ∀ l, t+2 ≤ l → l ≤ j → G2ExitCarrierBound.Legal D.base gs cg eps K heps fs 0 w.get R l)
      0 < μ ∧ μ ≤ targetFloor D (body h fit pr room slots ll rr M) eps ∧
      cost Kout ≤ (7+2*⌈eps⌉₊+2*(layers+2+v))*logWidth p ∧
      OnInterval h fit pr room slots ll rr M q₀ A hm hp eps heps fs μ Kout access

theorem bits_of_exit (source : G2ExitGainBits.FixedExit prog st pin pout) :
    ReadoutBits prog st pin pout := by
  intro p q m s L D inst pc h r u next fit room slots ll rr M q₀ A hm hp eps heps fs hf R hR
    K pr ts gs cg layers d v growth budget cap E μ Kout access
  have silent := passive h room slots ll rr M
  have bounds := source r u next fit ts room silent eps K heps
    (gain_bos eps heps) fs hf R hR d v growth budget cap
  have ht : μ ≤ targetFloor D (body h fit pr room slots ll rr M) eps :=
    installed_floor h fit pr room slots ll rr M eps μ bounds.2.1
  refine ⟨bounds.1,ht,bounds.2.2.2.2.1,?_⟩
  refine on_interval h fit pr room slots ll rr M q₀ A hm hp eps heps fs μ Kout access bounds.1 ht
    bounds.2.2.1 bounds.2.2.2.1 ?_
  rintro w j ⟨old,t,b,c,x,y,pub,le,steps,late⟩
  exact proposed_bound (q:=q) (m:=m) fit pr room μ
    (G2TerminalTransport.feedbackZ D.base gs cg eps K heps fs 0 w.get j)
    (bounds.2.2.2.2.2 w old t b c x y pub j le steps late)

theorem standard_bits : ReadoutBits program entry inputPort outputPort :=
  bits_of_exit _ _ _ _ G2ExitGainBits.fixed_exit

end Gated

end
end Coconut.NoPEPostload145
