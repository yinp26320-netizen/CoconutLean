import Coconut.F4SameRunRecordConsumer
import Coconut.NoPETargetWeightedCertificate
import Coconut.DecodedMachineHandoff
import Coconut.FeedbackPrefix
import Coconut.ReferenceMomentLoader
import Coconut.ScaleBounds
import Coconut.F4FixedFeedbackSchedule
import Coconut.MachineCircuit
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Appendix K for the coordinatewise NoPE target run. The project interfaces
below connect the F.9 projection and numerical record bound, the buffered
target circuit on native histories, and the stack/acceptance induction.
The native target theorems expose the finite row and its comparison estimates
so the caller can instantiate them at the actual same-network handoff. -/

namespace Coconut.NoPEPostloadRoundedRun

open NoPETargetWeightedCertificate

def stackWord {q m : ℕ} (c : Machine.Config q m) (k : Fin 2) : List (Fin m) :=
  if k = 0 then c.left else c.right

/-- The ordered operations of the rule selected by the old configuration.
An empty pop has the constant-zero behavior used in Appendix K. -/
def operations {q m : ℕ} (M : Machine.Program q m) (c : Machine.Config q m)
    (k : Fin 2) : List (Op m) :=
  match M.table c.state (c.right.headD M.blank) with
  | none => []
  | some r => match r.direction with
    | .right => if k = 0 then [.push r.write] else [.pop]
    | .left => if k = 0 then [.pop] else [.pop, .push r.write, .push (c.left.headD M.blank)]
    | .stay => if k = 0 then [] else [.pop, .push r.write]

theorem step_stack_ops {q m : ℕ} (M : Machine.Program q m) (c : Machine.Config q m) (k : Fin 2) :
    stackWord (Machine.step M c) k = runBranch (operations M c k) (stackWord c k) := by
  cases ht : M.table c.state (c.right.headD M.blank) with
  | none => simp only [Machine.step, operations, ht, runBranch]
  | some r =>
    simp only [Machine.step, operations, ht]
    cases hr : r.direction <;> by_cases hk : k = 0 <;>
      simp [hr, hk, stackWord, Machine.applyRule, runBranch, runOp]

theorem step_stack_length {q m : ℕ} (M : Machine.Program q m) (c : Machine.Config q m)
    (k : Fin 2) :
    (stackWord (Machine.step M c) k).length ≤ (stackWord c k).length + 2 := by
  rw [step_stack_ops]
  have htail : (stackWord c k).tail.length ≤ (stackWord c k).length := by
    cases stackWord c k <;> simp
  unfold operations
  split
  · simp [runBranch]
  · rename_i r _
    cases r.direction <;> by_cases hk : k = 0 <;>
      simp only [hk, if_true, if_false, runBranch, runOp, List.length_cons] at htail ⊢ <;> omega

def sourceRun {q m : ℕ} (M : Machine.Program q m) (c₀ : Machine.Config q m) :
    ℕ → Machine.Config q m
  | 0 => c₀
  | t + 1 => Machine.step M (sourceRun M c₀ t)

theorem source_stack_length {q m : ℕ} (M : Machine.Program q m) (c₀ : Machine.Config q m)
    (n : ℕ) (start : ∀ k, (stackWord c₀ k).length ≤ n) (t : ℕ) (k : Fin 2) :
    (stackWord (sourceRun M c₀ t) k).length ≤ n + 2*t := by
  induction t with
  | zero => simpa [sourceRun] using start k
  | succ t ih =>
    have h := step_stack_length M (sourceRun M c₀ t) k
    change (stackWord (Machine.step M (sourceRun M c₀ t)) k).length ≤ _
    omega

/-- The rounded evaluator supplies one typed transition. Its input is the
previous row's returned full hidden and all the caches of the same network. -/
abbrev RowUpdate {p H d r : ℕ} (bs : CausalNetwork.Network p H d r) :=
  (i : ℕ) → FeedbackPrefix.State bs i → FeedbackPrefix.State bs (i + 1)

def feedbackFrom {p H d r I : ℕ} {bs : CausalNetwork.Network p H d r}
    (row : RowUpdate bs) (handoff : FeedbackPrefix.State bs I) :
    (t : ℕ) → FeedbackPrefix.State bs (I + t)
  | 0 => handoff
  | t + 1 => row (I + t) (feedbackFrom row handoff t)

theorem feedbackFrom_zero {p H d r I : ℕ} {bs : CausalNetwork.Network p H d r}
    (row : RowUpdate bs) (handoff : FeedbackPrefix.State bs I) :
    feedbackFrom row handoff 0 = handoff := rfl

theorem feedbackFrom_succ {p H d r I : ℕ} {bs : CausalNetwork.Network p H d r}
    (row : RowUpdate bs) (handoff : FeedbackPrefix.State bs I) (t : ℕ) :
    feedbackFrom row handoff (t+1) = row (I+t) (feedbackFrom row handoff t) := rfl

noncomputable def stackRead {p : ℕ} (carrier : Fin p) (slots : Fin 2 → Fin p)
    (z : Phys p) (k : Fin 2) : ℝ :=
  z (.inl (slots k)) / z (.inl carrier)

/-- Use the two-stack bootstrap with an auxiliary value outside the
neighborhood whenever the control/carrier frame fails. Thus there is no
assumption that later frames hold, and the row estimate need only be proved
at a valid frame and at nearby stack values. -/
theorem framed_online {m : ℕ}
    (S : ℕ → Fin 2 → List (Fin m)) (z : ℕ → Fin 2 → ℝ)
    (ops : ℕ → Fin 2 → List (Op m)) (noise : ℕ → Fin 2 → ℝ) (frame : ℕ → Prop)
    (u g decay γ : ℝ) (hγ : 0 ≤ γ) (hg : 0 ≤ g) (hd : 0 ≤ decay)
    (hcap : u + g ≤ γ) (initialFrame : frame 0)
    (initialStack : ∀ k, err (S 0 k) (z 0 k) ≤ u)
    (reference : ∀ t k, S (t+1) k = runBranch (ops t k) (S t k))
    (row : ∀ t, frame t → (∀ k, err (S t k) (z t k) ≤ γ) →
      frame (t+1) ∧ ∀ k, |z (t+1) k - approxBranch (ops t k) (S t k) (z t k)| ≤ noise t k)
    (budget : ∀ t k, Stack.base m ^ (S (t+1) k).length * noise t k ≤ g*(1-decay)*decay^t) :
    ∀ t, frame t ∧ ∀ k, err (S t k) (z t k) ≤ u + g*(1-decay^t) ∧
      |z t k - Stack.encode (S t k)| ≤ γ := by
  classical
  let tracked (t : ℕ) (k : Fin 2) :=
    if frame t then z t k else Stack.encode (S t k) + (γ+1)
  have tracked_frame (t : ℕ) (h : |tracked t 0 - Stack.encode (S t 0)| ≤ γ) : frame t := by
    by_contra hn
    have eq : tracked t 0 - Stack.encode (S t 0) = γ+1 := by
      simp only [tracked, if_neg hn]
      ring
    rw [eq, abs_of_nonneg (by linarith)] at h
    linarith
  have localRow (t : ℕ) (ht : ∀ k, err (S t k) (tracked t k) ≤ γ) :
      ∀ k, |tracked (t+1) k - approxBranch (ops t k) (S t k) (tracked t k)| ≤ noise t k := by
    have hf := tracked_frame t ((absolute_le_weighted _ _).trans (ht 0))
    obtain ⟨hf', hn⟩ := row t hf (by simpa only [tracked, if_pos hf] using ht)
    simpa only [tracked, if_pos hf, if_pos hf'] using hn
  have htracked := two_stacks_online S tracked ops noise u g decay γ hg hd hcap
    (by simpa only [tracked, if_pos initialFrame] using initialStack) reference localRow budget
  intro t
  have ht := tracked_frame t (htracked t 0).2
  exact ⟨ht, by simpa only [tracked, if_pos ht] using htracked t⟩

/-- Consume a local row certificate on the actual stored trajectory. The
certificate's premise is restricted to a valid old frame and both decoding
neighborhoods. A frame may include the control, carrier and cache invariants. -/
theorem feedback_bootstrap {p H d r I q m : ℕ} {bs : CausalNetwork.Network p H d r}
    (stepRow : RowUpdate bs) (handoff : FeedbackPrefix.State bs I)
    (M : Machine.Program q m) (c₀ : Machine.Config q m)
    (carrier : Fin p) (slots : Fin 2 → Fin p)
    (frame : (t : ℕ) → FeedbackPrefix.State bs (I+t) → Prop)
    (noise : ℕ → Fin 2 → ℝ) (u g decay γ : ℝ)
    (hγ : 0 ≤ γ) (hg : 0 ≤ g) (hd : 0 ≤ decay) (hcap : u + g ≤ γ)
    (hframe : frame 0 handoff)
    (hstack : ∀ k, err (stackWord c₀ k) (stackRead carrier slots handoff.hidden k) ≤ u)
    (hrow : ∀ t (s : FeedbackPrefix.State bs (I+t)), frame t s →
      (∀ k, err (stackWord (sourceRun M c₀ t) k) (stackRead carrier slots s.hidden k) ≤ γ) →
      let next := stepRow (I+t) s
      frame (t+1) next ∧ ∀ k,
        |stackRead carrier slots next.hidden k -
          approxBranch (operations M (sourceRun M c₀ t) k) (stackWord (sourceRun M c₀ t) k)
            (stackRead carrier slots s.hidden k)| ≤ noise t k)
    (hbudget : ∀ t k, Stack.base m ^ (stackWord (sourceRun M c₀ (t+1)) k).length * noise t k ≤
      g*(1-decay)*decay^t) :
    ∀ t,
      let s := feedbackFrom stepRow handoff t
      frame t s ∧ ∀ k,
        err (stackWord (sourceRun M c₀ t) k) (stackRead carrier slots s.hidden k) ≤
          u + g*(1-decay^t) ∧
        |stackRead carrier slots s.hidden k - Stack.encode (stackWord (sourceRun M c₀ t) k)| ≤ γ := by
  apply framed_online (fun t => stackWord (sourceRun M c₀ t))
    (fun t => stackRead carrier slots (feedbackFrom stepRow handoff t).hidden)
    (fun t => operations M (sourceRun M c₀ t)) noise
    (fun t => frame t (feedbackFrom stepRow handoff t))
    u g decay γ hγ hg hd hcap hframe hstack
    (fun t => step_stack_ops M (sourceRun M c₀ t))
    (fun t ht hs => hrow t _ ht hs) hbudget

def referenceAccepts {q m : ℕ} (M : Machine.Program q m)
    (c₀ : Machine.Config q m) (A : Finset (Fin q)) (t : ℕ) : Prop :=
  (sourceRun M c₀ t).state ∈ A

theorem threshold_iff {s lo threshold hi : ℝ} {P : Prop} (hl : lo < threshold) (hh : threshold ≤ hi)
    (yes : P → hi ≤ s) (no : ¬ P → s ≤ lo) :
    threshold ≤ s ↔ P := by
  constructor
  · intro h
    by_contra hn
    exact (not_le_of_gt hl) (h.trans (no hn))
  · exact fun h => hh.trans (yes h)

/-- First threshold crossing of the stored acceptance coordinate, including
the handoff observation at step zero and arbitrarily long target runs. -/
theorem postload_first_acceptance {p H d r I q m : ℕ} {bs : CausalNetwork.Network p H d r}
    (stepRow : RowUpdate bs) (handoff : FeedbackPrefix.State bs I)
    (M : Machine.Program q m) (c₀ : Machine.Config q m) (A : Finset (Fin q))
    (acceptSlot : Fin p) (lo threshold hi : ℝ) (hl : lo < threshold) (hh : threshold ≤ hi)
    (gap : ∀ t, let s := (feedbackFrom stepRow handoff t).hidden (.inl acceptSlot)
      (referenceAccepts M c₀ A t → hi ≤ s) ∧ (¬ referenceAccepts M c₀ A t → s ≤ lo)) :
    let hit t := threshold ≤ (feedbackFrom stepRow handoff t).hidden (.inl acceptSlot)
    (∀ t, hit t ↔ referenceAccepts M c₀ A t) ∧
    (∀ t, (hit t ∧ ∀ j < t, ¬hit j) ↔
      (referenceAccepts M c₀ A t ∧ ∀ j < t, ¬referenceAccepts M c₀ A j)) ∧
    ((∀ t, ¬hit t) ↔ (∀ t, ¬referenceAccepts M c₀ A t)) := by
  intro hit
  have eq (t : ℕ) : hit t ↔ referenceAccepts M c₀ A t :=
    threshold_iff hl hh (gap t).1 (gap t).2
  exact ⟨eq, fun t => by simp only [eq], by simp only [eq]⟩

end Coconut.NoPEPostloadRoundedRun

/-! A single integer precision coefficient for the NoPE loader and every
subsequent target row of Appendix K. -/
namespace Coconut.NoPEPostloadRoundedRun.Budget

noncomputable section

def rowBits (a n i : ℕ) : ℕ := a * (n + i + 2)^9

def dyadic (a : ℕ) : ℝ := (1 / 2 : ℝ)^a

def rowNoise (a n i : ℕ) : ℝ := dyadic (rowBits a n i)

theorem dyadic_nonneg (a : ℕ) : 0 ≤ dyadic a := by unfold dyadic; positivity

theorem dyadic_le_one (a : ℕ) : dyadic a ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem dyadic_antitone {a b : ℕ} (h : a ≤ b) : dyadic b ≤ dyadic a := by
  rw [show b = a + (b-a) from (Nat.add_sub_of_le h).symm]
  unfold dyadic
  rw [pow_add]
  exact mul_le_of_le_one_right (dyadic_nonneg a) (dyadic_le_one (b-a))

private theorem dyadic_div (a : ℕ) : dyadic a = 1 / (2 : ℝ)^a := by
  simp [dyadic]

theorem row_noise_zpow (a n i : ℕ) :
    rowNoise a n i = (2 : ℝ)^(-(rowBits a n i : ℤ)) := by
  rw [rowNoise, dyadic_div, zpow_neg, zpow_natCast, one_div]

theorem row_noise_linear (a n i : ℕ) :
    rowNoise a n i ≤ dyadic a ^ (n+i+2) := by
  have hpow : n+i+2 ≤ (n+i+2)^9 := Nat.le_pow (by decide)
  rw [show dyadic a ^ (n+i+2) = dyadic (a*(n+i+2)) by
    unfold dyadic; rw [pow_mul]]
  exact dyadic_antitone (Nat.mul_le_mul_left a hpow)

theorem row_pair_noise (a n I t : ℕ) (hI : n+2 ≤ I) :
    rowNoise a n (I+t) + rowNoise a n (I+t+1) ≤
      2 * dyadic a^(n+4) * dyadic a^t := by
  have dp (i : ℕ) (hi : n+2+t ≤ i) : rowNoise a n i ≤ dyadic a^(n+4+t) := by
    refine (row_noise_linear a n i).trans ?_
    rw [show dyadic a^(n+i+2) = dyadic (a*(n+i+2)) by unfold dyadic; rw [pow_mul],
      show dyadic a^(n+4+t) = dyadic (a*(n+4+t)) by unfold dyadic; rw [pow_mul]]
    exact dyadic_antitone (Nat.mul_le_mul_left a (by omega))
  have hp := dp (I+t) (by omega)
  have hs := dp (I+t+1) (by omega)
  rw [pow_add] at hp hs
  linarith only [hp, hs]

/-- The initial comparison defect is charged only at the first target
transition. Its cutoff has the successor stack length (n+4). -/
def firstRowNoise (B C₀ e₀ : ℝ) (n t : ℕ) : ℝ :=
  if t = 0 then C₀ * (e₀ / B^(n+4)) else 0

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

/-- Amplification through the complete loader is bounded by one ninth-power
precision schedule, with explicit coefficient independent of input length. -/
theorem loader_noise_budget {n J D a k b : ℕ} {B K : ℝ}
    (hB : 0 < B) (hK : 0 ≤ K)
    (hJ : J ≤ n+2+D*(n+1)^9)
    (hBup : B ≤ (2:ℝ)^k) (hKup : K ≤ (2:ℝ)^k)
    (ha : (D+1)*(k+1)+2*k+b ≤ a) :
    (J:ℝ)*K^J*rowNoise a n 0 ≤ dyadic b / B^(n+4) := by
  let s := (n+2)^9
  have hn : n+2 ≤ s := Nat.le_pow (by decide)
  have hs : 1 ≤ s := by omega
  have hJ' : J ≤ (D+1)*s := by
    have hm : (n+1)^9 ≤ s := Nat.pow_le_pow_left (by omega) 9
    calc
      J ≤ n+2+D*(n+1)^9 := hJ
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
      (∀ n J, J ≤ n+2+D*(n+1)^9 →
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
    exact (dyadic_antitone (Nat.le_mul_of_pos_right _ (by positivity : 0 < (n+i+2)^9))).trans
      ((had.trans (min_le_right _ _)).trans (min_le_right _ _))
  · intro n J hJ
    exact loader_noise_budget hB hK hJ
      ((le_max_left _ _).trans (hk.trans hku)) ((le_max_right _ _).trans (hk.trans hku)) hbase
  · intro n I t L hI hL
    exact target_noise_budget hC hC₀ (dyadic_nonneg _) hg.le hI hL hcontract hregular hfirst

/-- A handoff ratio estimate at the loader's stronger scale supplies the
initial weighted error bound with a length-independent coefficient. -/
theorem handoff_weighted {m n : ℕ} (s : List (Fin m)) (z C e₀ : ℝ)
    (hC : 0 ≤ C) (he₀ : 0 ≤ e₀) (hlen : s.length ≤ n)
    (hclose : |z - Stack.encode s| ≤ C * (e₀ / Stack.base m^(n+4))) :
    NoPETargetWeightedCertificate.err s z ≤ C*e₀ := by
  let B := Stack.base m
  have hp : 0 < B := Stack.base_pos m
  have hb : 1 ≤ B := (Stack.base_gt_one m).le
  unfold NoPETargetWeightedCertificate.err
  calc
    _ ≤ B^s.length * (C*(e₀/B^(n+4))) :=
      mul_le_mul_of_nonneg_left hclose (pow_nonneg hp.le _)
    _ ≤ B^(n+4) * (C*(e₀/B^(n+4))) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (by omega : s.length ≤ n+4))
        (by positivity)
    _ = C*e₀ := by field_simp

end
end Coconut.NoPEPostloadRoundedRun.Budget

/-! Appendix K, the reference handoff and the exceptional first target row. -/
namespace Coconut.NoPEPostloadRoundedRun.Entry

open scoped BigOperators

noncomputable section

def readStack {p : ℕ} (h s : Fin p) (y : Phys p) : ℝ :=
  y (.inl s) / y (.inl h)

/-- Normalize only the two stack coordinates using the stored positive carrier.
The other logical coordinates are those prescribed by the reference target. -/
def comparison {p : ℕ} (h l r : Fin p) (v : Vec p) (y : Phys p) : Phys p :=
  y (.inl h) • pair (fun i =>
    if i = l then readStack h l y
    else if i = r then readStack h r y
    else v i)

theorem carrier_lower {p : ℕ} (h : Fin p) (v : Vec p) (y : Phys p)
    {c e : ℝ} (hc : 1 / 2 ≤ c) (hsmall : e ≤ 1 / 4) (hv : v h = 1)
    (err : ∀ i, |y i - (c • pair v) i| ≤ e) :
    1 / 4 ≤ y (.inl h) := by
  have hh := (abs_le.mp (err (.inl h))).1
  simp only [Pi.smul_apply, smul_eq_mul, pair_inl, hv, mul_one] at hh
  linarith

theorem readStack_error {p : ℕ} (h s : Fin p) (v : Vec p) (y : Phys p)
    {c e : ℝ} (he : 0 ≤ e) (hv : v h = 1) (hs : |v s| ≤ 1)
    (hk : 1 / 4 ≤ y (.inl h))
    (err : ∀ i, |y i - (c • pair v) i| ≤ e) :
    |readStack h s y - v s| ≤ 8 * e := by
  let k := y (.inl h)
  have hk' : 0 < k := by linarith only [show 1 / 4 ≤ k from hk]
  have hkc : |k - c| ≤ e := by
    simpa only [k, Pi.smul_apply, smul_eq_mul, pair_inl, hv, mul_one] using err (.inl h)
  have hsc : |y (.inl s) - c * v s| ≤ e := by
    simpa only [Pi.smul_apply, smul_eq_mul, pair_inl] using err (.inl s)
  have hformula :
      readStack h s y - v s = (y (.inl s) - c * v s - (k - c) * v s) / k := by
    change y (.inl s) / k - v s = _
    field_simp [hk'.ne']
    ring
  have hnum : |y (.inl s) - c * v s - (k - c) * v s| ≤ 2 * e := by
    calc
      _ ≤ |y (.inl s) - c * v s| + |(k - c) * v s| := abs_sub _ _
      _ ≤ e + e := add_le_add hsc (by
        rw [abs_mul]
        simpa using mul_le_mul hkc hs (abs_nonneg _) he)
      _ = _ := by ring
  rw [hformula, abs_div, abs_of_pos hk']
  apply (div_le_iff₀ hk').mpr
  have hk'' : 1 / 4 ≤ k := hk
  nlinarith

theorem comparison_carrier {p : ℕ} (h l r : Fin p) (v : Vec p) (y : Phys p)
    (hl : h ≠ l) (hr : h ≠ r) (hv : v h = 1) :
    comparison h l r v y (.inl h) = y (.inl h) := by
  simp [comparison, hl, hr, hv]

theorem comparison_stack {p : ℕ} (h l r : Fin p) (v : Vec p) (y : Phys p)
    (hk : 0 < y (.inl h)) {s : Fin p} (hs : s = l ∨ s = r) :
    comparison h l r v y (.inl s) = y (.inl s) := by
  rcases hs with hs | hs
  · rw [hs]
    simp [comparison, readStack, mul_div_cancel₀, hk.ne']
  · rw [hs]
    by_cases hr : r = l
    · simp [comparison, readStack, hr, mul_div_cancel₀, hk.ne']
    · simp [comparison, readStack, hr, mul_div_cancel₀, hk.ne']

theorem comparison_error {p : ℕ} (h l r : Fin p) (v : Vec p) (y : Phys p)
    {c e R : ℝ} (he : 0 ≤ e) (hR : 0 ≤ R) (hv : v h = 1)
    (hbox : ScaleBounds.Bounded R v) (hk : 0 < y (.inl h))
    (err : ∀ i, |y i - (c • pair v) i| ≤ e) :
    ∀ i, |y i - comparison h l r v y i| ≤ (R + 2) * e := by
  let k := y (.inl h)
  have hkc : |k - c| ≤ e := by
    simpa only [k, Pi.smul_apply, smul_eq_mul, pair_inl, hv, mul_one] using err (.inl h)
  have href (s : Fin p) : |c * v s - k * v s| ≤ R * e := by
    rw [← sub_mul, abs_mul, abs_sub_comm c k]
    simpa only [mul_comm e R] using mul_le_mul hkc (hbox s) (abs_nonneg _) he
  intro i
  rcases i with s | s
  · by_cases hs : s = l ∨ s = r
    · rw [comparison_stack h l r v y hk hs, sub_self, abs_zero]
      positivity
    · push Not at hs
      simp only [comparison, Pi.smul_apply, smul_eq_mul, pair_inl, if_neg hs.1, if_neg hs.2]
      exact (abs_sub_le _ (c * v s) _).trans (by
        have hp : |y (.inl s) - c * v s| ≤ e := by simpa using err (.inl s)
        have hh := add_le_add hp (href s)
        nlinarith)
  · by_cases hs : s = l ∨ s = r
    · have hnegative : comparison h l r v y (.inr s) = -y (.inl s) := by
        have hp := comparison_stack h l r v y hk hs
        simp only [comparison, Pi.smul_apply, smul_eq_mul, pair_inl] at hp
        simp [comparison, hp]
      rw [hnegative, sub_neg_eq_add]
      have hpos : |y (.inl s) - c * v s| ≤ e := by simpa using err (.inl s)
      have hneg : |y (.inr s) + c * v s| ≤ e := by
        simpa only [Pi.smul_apply, smul_eq_mul, pair_inr, mul_neg, sub_neg_eq_add]
          using err (.inr s)
      rw [show y (.inr s) + y (.inl s) =
        (y (.inr s) + c * v s) + (y (.inl s) - c * v s) by ring]
      exact (abs_add_le _ _).trans (by nlinarith [add_le_add hneg hpos])
    · push Not at hs
      simp only [comparison, Pi.smul_apply, smul_eq_mul, pair_inr, if_neg hs.1, if_neg hs.2,
        mul_neg]
      have hn : |-(c * v s) - -(k * v s)| ≤ R * e := by
        simpa only [neg_sub_neg, abs_sub_comm] using href s
      have hp : |y (.inr s) - -(c * v s)| ≤ e := by simpa using err (.inr s)
      exact (abs_sub_le _ (-(c * v s)) _).trans (by
        have hh := add_le_add hp hn
        nlinarith)

/-- Convert the coordinate bound to the Euclidean distance used in K. -/
theorem comparison_euclidean {p : ℕ} (h l r : Fin p) (v : Vec p) (y : Phys p)
    {c e R : ℝ} (he : 0 ≤ e) (hR : 0 ≤ R) (hv : v h = 1)
    (hbox : ScaleBounds.Bounded R v) (hk : 0 < y (.inl h))
    (err : ∀ i, |y i - (c • pair v) i| ≤ e) :
    Real.sqrt (∑ i, (y i - comparison h l r v y i) ^ 2) ≤
      Real.sqrt (2 * (p : ℝ)) * ((R + 2) * e) := by
  have hb : 0 ≤ (R + 2) * e := by positivity
  have hl i := comparison_error h l r v y he hR hv hbox hk err i
  calc
    _ ≤ Real.sqrt (∑ _ : Fin p ⊕ Fin p, ((R + 2) * e) ^ 2) := by
      apply Real.sqrt_le_sqrt
      apply Finset.sum_le_sum
      intro i _
      have hh := mul_le_mul (hl i) (hl i) (abs_nonneg _) hb
      simpa only [← pow_two, sq_abs] using hh
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
        nsmul_eq_mul, ← two_mul]
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hb]
      norm_cast

def handoffError (m n : ℕ) (ε : ℝ) : ℝ := ε / Stack.base m ^ (n + 4)

/-- The exceptional first-row term remains uniformly bounded after
weighting by the length of either successor stack. -/
theorem first_row_handoff_charge (m n length : ℕ) (hlen : length ≤ n + 4)
    {ε C : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C) :
    Stack.base m ^ length * (C * handoffError m n ε) ≤ C * ε := by
  have hb := Stack.base_pos m
  have hterm : 0 ≤ C * handoffError m n ε :=
    mul_nonneg hC (div_nonneg hε (pow_nonneg hb.le (n + 4)))
  calc
    _ ≤ Stack.base m ^ (n + 4) * (C * handoffError m n ε) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (Stack.base_gt_one m).le hlen) hterm
    _ = _ := by simp only [handoffError]; field_simp

theorem weighted_initial {p m n : ℕ} (h s : Fin p) (v : Vec p) (y : Phys p)
    (w : List (Fin m)) (hlen : w.length ≤ n) (ε : ℝ)
    (href : v s = Stack.encode w) (hnorm : |readStack h s y - v s| ≤ 8 * handoffError m n ε) :
    Stack.base m ^ w.length * |readStack h s y - Stack.encode w| ≤ 8 * ε := by
  have hB := Stack.base_pos m
  have hb : 1 ≤ Stack.base m := (Stack.base_gt_one m).le
  have hpow : Stack.base m ^ w.length ≤ Stack.base m ^ (n + 4) :=
    pow_le_pow_right₀ hb (by omega)
  calc
    _ ≤ Stack.base m ^ (n + 4) * (8 * handoffError m n ε) :=
      mul_le_mul hpow (by rwa [← href]) (abs_nonneg _)
        (pow_nonneg hB.le (n + 4))
    _ = _ := by simp only [handoffError]; field_simp

theorem acceptance_initial {p q : ℕ} (a : Fin p) (v : Vec p) (y : Phys p)
    (A : Finset (Fin q)) (q₀ : Fin q) {c e : ℝ} (hc : 1 / 2 ≤ c) (he : e < 1 / 16)
    (haccept : v a = DecodedMachineHandoff.accepted A q₀)
    (err : |y (.inl a) - (c • pair v) (.inl a)| ≤ e) :
    (q₀ ∉ A → y (.inl a) < 1 / 16) ∧ (q₀ ∈ A → 1 / 8 ≤ y (.inl a)) := by
  constructor
  · intro h
    simp only [Pi.smul_apply, smul_eq_mul, pair_inl, haccept, DecodedMachineHandoff.accepted,
      if_neg h, mul_zero, sub_zero] at err
    exact (abs_le.mp err).2.trans_lt he
  · intro h
    simp only [Pi.smul_apply, smul_eq_mul, pair_inl, haccept, DecodedMachineHandoff.accepted,
      if_pos h, mul_one] at err
    linarith [(abs_le.mp err).1]

/-- At the actual handoff output, a coordinatewise bound on the full record
supplies the initial weighted errors and a comparison vector with the
stored stack ratios. The reference projection must be checked against the
reference loader's F.9 result in the physical layout used by the caller. -/
theorem loader_handoff_initial {p q m n w t : ℕ}
    (hm : 2 ≤ m) (M : Machine.Program q m) (A : Finset (Fin q)) (q₀ : Fin q)
    (bits : Fin n → Bool) (nodes weights : Fin n → ℝ)
    (data : Fin n → ReferenceMomentLoader.RoundData)
    (hdata : 0 < n → ReferenceMomentLoader.DataBounds p bits nodes weights data)
    (work : Fin w → ℝ) (heads : Fin t → ℕ) (initFlag : ℝ)
    (h l r a : Fin p) (v : Vec p) (y : Phys p)
    (projection :
      let installed := (ReferenceMomentLoader.referenceLoader p M A q₀ data work heads initFlag).installed
      v h = installed.carrier ∧ v l = installed.target.left ∧
        v r = installed.target.right ∧ v a = installed.accept)
    {c ε R : ℝ} (hc : 1 / 2 ≤ c) (hε : 0 ≤ ε) (hR : 0 ≤ R)
    (hsmall : handoffError m n ε < 1 / 16)
    (hbox : ScaleBounds.Bounded R v)
    (err : ∀ i, |y i - (c • pair v) i| ≤ handoffError m n ε) :
    let word := (List.ofFn bits).map (RobustCodeStackDecode.symbol hm)
    1 / 4 ≤ y (.inl h) ∧
      Stack.base m ^ ([] : List (Fin m)).length *
        |readStack h l y - Stack.encode ([] : List (Fin m))| ≤ 8 * ε ∧
      Stack.base m ^ word.length * |readStack h r y - Stack.encode word| ≤ 8 * ε ∧
      (∀ i, |y i - comparison h l r v y i| ≤ (R + 2) * handoffError m n ε) ∧
      (q₀ ∉ A → y (.inl a) < 1 / 16) ∧ (q₀ ∈ A → 1 / 8 ≤ y (.inl a)) := by
  intro word
  have href := (ReferenceMomentLoader.referenceLoader_spec hm p M A q₀ bits nodes weights
    data hdata work heads initFlag).2.1
  dsimp only at projection
  rw [href] at projection
  obtain ⟨hh, hl, hr, ha⟩ := projection
  have hk := carrier_lower h v y hc (by linarith [hsmall]) hh err
  have he : 0 ≤ handoffError m n ε :=
    div_nonneg hε (pow_nonneg (Stack.base_pos m).le (n + 4))
  have henc (s : List (Fin m)) : |Stack.encode s| ≤ 1 := by
    rw [abs_of_nonneg (Stack.encode_bounds s).1]
    linarith only [(Stack.encode_bounds s).2, Stack.cap_lt_half m]
  have hleft : v l = Stack.encode ([] : List (Fin m)) := hl
  have hright : v r = Stack.encode word := hr
  have hwl : word.length ≤ n := by simp [word]
  have hbound (s : Fin p) (xs : List (Fin m)) (hlen : xs.length ≤ n) (hx : v s = Stack.encode xs) :=
    weighted_initial h s v y xs hlen ε hx
      (readStack_error h s v y he hh (hx ▸ henc xs) hk err)
  exact ⟨hk, hbound l [] (Nat.zero_le _) hleft, hbound r word hwl hright,
    comparison_error h l r v y he hR hh hbox (by linarith only [hk]) err,
    acceptance_initial a v y A q₀ hc hsmall ha (err (.inl a))⟩

end
end Coconut.NoPEPostloadRoundedRun.Entry

namespace Coconut.NoPEPostloadRoundedRun

open NoPETargetWeightedCertificate

def roundKV {d : ℕ} (keyGrid valueGrid : Fin d → ℝ → ℝ) (kv : KV d) : KV d :=
  ⟨fun j => keyGrid j (kv.key j), fun j => valueGrid j (kv.value j)⟩

/-- Each layer writes just the new entry using its actual layer input.
The grid for a given K/V coordinate is common to the paired heads. -/
noncomputable def roundedWrite {p H d r i : ℕ} (layer : AttentionBlock.Parameters p H d r)
    (keyGrid valueGrid : Fin d → ℝ → ℝ) (old : AttentionBlock.History H i d)
    (actualInput : Phys p) : AttentionBlock.History H (i+1) d :=
  fun h => appendKV (old h) (roundKV keyGrid valueGrid (bornKV (layer.heads h) actualInput))

theorem roundedWrite_old {p H d r i : ℕ} (layer : AttentionBlock.Parameters p H d r)
    (keyGrid valueGrid : Fin d → ℝ → ℝ) (old : AttentionBlock.History H i d)
    (actualInput : Phys p) (h : Fin H) (j : Fin i) :
    roundedWrite layer keyGrid valueGrid old actualInput h j.castSucc = old h j :=
  appendKV_old _ _ j

theorem roundedWrite_current {p H d r i : ℕ} (layer : AttentionBlock.Parameters p H d r)
    (keyGrid valueGrid : Fin d → ℝ → ℝ) (old : AttentionBlock.History H i d)
    (actualInput : Phys p) (h : Fin H) :
    roundedWrite layer keyGrid valueGrid old actualInput h (Fin.last i) =
      roundKV keyGrid valueGrid (bornKV (layer.heads h) actualInput) :=
  appendKV_current _ _

theorem roundedWrite_pair {p d r i : ℕ} (layer : AttentionBlock.Parameters p 2 d r)
    (keyGrid valueGrid : Fin d → ℝ → ℝ) (old : AttentionBlock.History 2 i d)
    (actualInput : Phys p) (samePast : old 1 = old 0)
    (sameBirth : bornKV (layer.heads 1) actualInput = bornKV (layer.heads 0) actualInput) :
    roundedWrite layer keyGrid valueGrid old actualInput 1 =
      roundedWrite layer keyGrid valueGrid old actualInput 0 := by
  unfold roundedWrite
  rw [samePast, sameBirth]

/-- The two native read layers preserve each pair of actual rounded
histories, also on rows whose active read changes the hidden. -/
theorem native_rounded_writes {p r i : ℕ} (L : SampleSlots.Layout p) (eps K scalar : ℚ)
    (heps : 0 < eps) (bos eos : AttentionBlock.History 2 i p)
    (keyB valueB keyE valueE : Fin p → ℝ → ℝ) (first second : Phys p)
    (hb : bos 1 = bos 0) (he : eos 1 = eos 0) :
    let B := BosRead.parameters (r := r) L.base.base.reader.base eps K heps
    let E := ReaderPadding.initial (r := r) L.base.base eps K scalar heps
    roundedWrite B keyB valueB bos first 1 = roundedWrite B keyB valueB bos first 0 ∧
    roundedWrite E keyE valueE eos second 1 = roundedWrite E keyE valueE eos second 0 := by
  exact ⟨roundedWrite_pair _ _ _ _ _ hb (BosRead.born_same _ _),
    roundedWrite_pair _ _ _ _ _ he (EosRead.born_same _ _)⟩

open CausalNetwork

/-- Apply native cancellation on the old cache supplied by the actual
stored trajectory. The paired vector is used only for the exact comparison. -/
theorem native_comparison_output {p r i : ℕ} (L : SampleSlots.Layout p)
    (eps K scalar : ℚ) (heps : 0 < eps) (hk : 0 < K) (tail : Network p 2 p r)
    (old : Caches (F4FixedFeedbackSchedule.NativeReaders.withTail L eps K scalar heps tail) i)
    (history : old.1 1 = old.1 0 ∧ old.2.1 1 = old.2.1 0)
    (v : Vec p) (ready : Initialization.Ready L.base.base v) (quiet : v (SampleSlots.reg L 9) = 0)
    {a : ℝ} (ha : 0 < a) :
    (pass (F4FixedFeedbackSchedule.NativeReaders.withTail L eps K scalar heps tail)
      old (a • pair v)).1 =
    (pass tail old.2.2
      (BosProtocol.gainScale eps K (BosProtocol.gainScale eps K a v) v • pair v)).1 :=
  congrArg Prod.fst (F4FixedFeedbackSchedule.NativeReaders.native_readers_then_tail
    L eps K scalar heps hk tail old history v ready quiet ha)

/-- Propagate the paired histories from one loader return using the write
equations of the actual evaluator. Its two inputs are the realized inputs to
the reader layers, not the hypothetical comparison vector. -/
theorem feedback_native_pairs {p r I : ℕ} (L : SampleSlots.Layout p)
    (eps K scalar : ℚ) (heps : 0 < eps) (tail : Network p 2 p r)
    (letRun : let bs := F4FixedFeedbackSchedule.NativeReaders.withTail L eps K scalar heps tail
      RowUpdate bs)
    (initial : FeedbackPrefix.State
      (F4FixedFeedbackSchedule.NativeReaders.withTail L eps K scalar heps tail) I)
    (start : initial.caches.1 1 = initial.caches.1 0 ∧ initial.caches.2.1 1 = initial.caches.2.1 0)
    (gridK gridV : ℕ → Fin 2 → Fin p → ℝ → ℝ)
    (readerInput : (i : ℕ) → FeedbackPrefix.State
      (F4FixedFeedbackSchedule.NativeReaders.withTail L eps K scalar heps tail) i → Phys p)
    (writes : ∀ i (s : FeedbackPrefix.State
      (F4FixedFeedbackSchedule.NativeReaders.withTail L eps K scalar heps tail) i),
      let current := letRun i s
      current.caches.1 =
        roundedWrite (BosRead.parameters (r := r) L.base.base.reader.base eps K heps)
          (gridK i 0) (gridV i 0) s.caches.1 s.hidden ∧
      current.caches.2.1 =
        roundedWrite (ReaderPadding.initial (r := r) L.base.base eps K scalar heps)
          (gridK i 1) (gridV i 1) s.caches.2.1 (readerInput i s)) :
    ∀ t, let c := (feedbackFrom letRun initial t).caches
      c.1 1 = c.1 0 ∧ c.2.1 1 = c.2.1 0 := by
  intro t
  induction t with
  | zero => exact start
  | succ t ih =>
    let s := feedbackFrom letRun initial t
    obtain ⟨hb, he⟩ := writes (I+t) s
    have paired := native_rounded_writes (r := r) L eps K scalar heps s.caches.1 s.caches.2.1
      (gridK (I+t) 0) (gridV (I+t) 0) (gridK (I+t) 1) (gridV (I+t) 1)
      s.hidden (readerInput (I+t) s) ih.1 ih.2
    change (letRun (I+t) s).caches.1 1 = (letRun (I+t) s).caches.1 0 ∧
      (letRun (I+t) s).caches.2.1 1 = (letRun (I+t) s).caches.2.1 0
    rw [hb, he]
    exact paired

theorem feedback_cache_frozen {p H d r I : ℕ} {bs : Network p H d r}
    (evalRow : RowUpdate bs) (initial : FeedbackPrefix.State bs I)
    (writeOld : ∀ i (s : FeedbackPrefix.State bs i) layer h (j : Fin i),
      cacheAt bs (evalRow i s).caches layer h j.castSucc = cacheAt bs s.caches layer h j)
    (t : ℕ) (layer : Fin bs.length) (h : Fin H) (j : Fin I) :
    cacheAt bs (feedbackFrom evalRow initial t).caches layer h (j.castAdd t) =
      cacheAt bs initial.caches layer h j := by
  induction t with
  | zero =>
    have hj : j.castAdd 0 = j := Fin.ext rfl
    simp only [feedbackFrom_zero, hj]
  | succ t ih =>
    rw [show j.castAdd (t+1) = (j.castAdd t).castSucc by apply Fin.ext; rfl,
      feedbackFrom_succ, writeOld, ih]

/-- With a positive output carrier, a coordinate error bound controls
the ratio read by the new row. This also applies to negative stack error. -/
theorem read_error {actualCarrier cleanCarrier actualStack cleanStack selected δ R : ℝ}
    (hcarrier : 1/4 ≤ actualCarrier) (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (hstack : |actualStack - cleanStack| ≤ δ) (hc : |actualCarrier - cleanCarrier| ≤ δ)
    (hexact : cleanStack = cleanCarrier * selected) (hselected : |selected| ≤ R) :
    |actualStack / actualCarrier - selected| ≤ 4*(1+R)*δ := by
  have hpos : 0 < actualCarrier := by linarith
  have hproduct : |(actualCarrier - cleanCarrier) * selected| ≤ δ*R := by
    rw [abs_mul]
    exact mul_le_mul hc hselected (abs_nonneg _) hδ
  have hdiff : |actualStack - actualCarrier*selected| ≤ δ + δ*R := by
    have eq : actualStack - actualCarrier*selected =
        (actualStack - cleanStack) - (actualCarrier - cleanCarrier)*selected := by
      rw [hexact]
      ring
    rw [eq]
    exact (abs_sub _ _).trans (add_le_add hstack hproduct)
  rw [show actualStack / actualCarrier - selected =
    (actualStack - actualCarrier*selected) / actualCarrier by
      field_simp [hpos.ne'], abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  have hnonneg : 0 ≤ 4*(1+R)*δ := by positivity
  calc
    |actualStack - actualCarrier*selected| ≤ δ + δ*R := hdiff
    _ = 4*(1+R)*δ*(1/4) := by ring
    _ ≤ 4*(1+R)*δ*actualCarrier := mul_le_mul_of_nonneg_left hcarrier hnonneg

/-- Compare the stored output to two exact passes on the same actual old
history. A coordinate-level row bound suffices to derive both instances of
stack noise; the stack error of the incoming row is not added to this noise.
The exact comparison stack equations are the selected-circuit obligation. -/
theorem rounded_target_row {p H d r i q m : ℕ} {bs : Network p H d r}
    (evalRow : RowUpdate bs) (s : FeedbackPrefix.State bs i) (pairedInput : Phys p)
    (M : Machine.Program q m) (c : Machine.Config q m) (carrier : Fin p) (slots : Fin 2 → Fin p)
    (η perturb R : ℝ) (hη : 0 ≤ η) (hd : 0 ≤ perturb) (hR : 0 ≤ R)
    (small : η + perturb ≤ 1/4)
    (rounding : ∀ j, |(evalRow i s).hidden j - (pass bs s.caches s.hidden).1 j| ≤ η)
    (stability : ∀ j, |(pass bs s.caches s.hidden).1 j - (pass bs s.caches pairedInput).1 j| ≤ perturb)
    (cleanCarrier : 1/2 ≤ (pass bs s.caches pairedInput).1 (.inl carrier))
    (shape : ∀ k,
      let selected := approxBranch (operations M c k) (stackWord c k)
        (stackRead carrier slots s.hidden k)
      |selected| ≤ R ∧ (pass bs s.caches pairedInput).1 (.inl (slots k)) =
        (pass bs s.caches pairedInput).1 (.inl carrier) * selected) :
    let out := (evalRow i s).hidden
    1/4 ≤ out (.inl carrier) ∧ ∀ k,
      |stackRead carrier slots out k -
        approxBranch (operations M c k) (stackWord c k) (stackRead carrier slots s.hidden k)| ≤
        4*(1+R)*(η+perturb) := by
  intro out
  let clean := (pass bs s.caches pairedInput).1
  let exactRow := (pass bs s.caches s.hidden).1
  have hc (j : Fin p ⊕ Fin p) : |out j - clean j| ≤ η+perturb := by
    rw [show out j - clean j = (out j - exactRow j)+(exactRow j - clean j) by ring]
    exact (abs_add_le _ _).trans (add_le_add (rounding j) (stability j))
  have hcarrier : 1/4 ≤ out (.inl carrier) := by
    have h := (abs_le.mp (hc (.inl carrier))).1
    change 1/2 ≤ clean (.inl carrier) at cleanCarrier
    linarith
  refine ⟨hcarrier, fun k => ?_⟩
  exact read_error hcarrier (add_nonneg hη hd) hR (hc (.inl (slots k))) (hc (.inl carrier))
    (shape k).2 (shape k).1

end Coconut.NoPEPostloadRoundedRun

namespace Coconut.NoPEPostloadRoundedRun

open NoPETargetWeightedCertificate CausalNetwork

/-- The first comparison may carry loader error. Later comparisons use
only pre-rounding cleanup of the immediately preceding row. -/
noncomputable def comparisonOutputError (B W H H₀ ε : ℝ) (a n I t : ℕ) : ℝ :=
  W * H * Budget.rowNoise a n (I+t) + Budget.firstRowNoise B (W*H₀) ε n t

theorem comparisonOutputError_nonneg {B W H H₀ ε : ℝ} (a n I t : ℕ)
    (hB : 0 < B) (hW : 0 ≤ W) (hH : 0 ≤ H) (hH₀ : 0 ≤ H₀) (hε : 0 ≤ ε) :
    0 ≤ comparisonOutputError B W H H₀ ε a n I t := by
  unfold comparisonOutputError Budget.firstRowNoise
  have h := Budget.dyadic_nonneg (Budget.rowBits a n (I+t))
  split <;> positivity

theorem scaled_row_noise {B W H H₀ ε R : ℝ} (a n I t : ℕ)
    (hW : 0 ≤ W) (hH : 0 ≤ H) (hR : 0 ≤ R) :
    4*(1+R)*(Budget.rowNoise a n (I+t+1) + comparisonOutputError B W H H₀ ε a n I t) ≤
      Budget.targetNoise B (4*(1+R)*(1+W*H)) (4*(1+R)*(W*H₀)) ε a n I t := by
  let current := Budget.rowNoise a n (I+t+1)
  let previous := Budget.rowNoise a n (I+t)
  have hn₁ : 0 ≤ current := Budget.dyadic_nonneg _
  have hn₂ : 0 ≤ previous := Budget.dyadic_nonneg _
  have hsum : current + W*H*previous ≤ (1+W*H)*(previous+current) := by
    nlinarith [mul_nonneg (mul_nonneg hW hH) hn₁]
  have hm : 0 ≤ 4*(1+R) := by positivity
  unfold comparisonOutputError Budget.targetNoise Budget.firstRowNoise
  change 4*(1+R)*(current + (W*H*previous + _)) ≤ _
  split_ifs <;>
    nlinarith only [mul_le_mul_of_nonneg_left hsum hm]

/-- Online consequence of the concrete row estimates. The row data are
actual outputs of `evalRow`, and the exact stability comparison uses
their old stored caches. Quantitative hypotheses here are local interfaces
for the selected circuit, the finite evaluator, and its cleanup proof. -/
theorem postload_rounded_run {p heads d r I q m : ℕ} {bs : Network p heads d r}
    (evalRow : RowUpdate bs) (handoff : FeedbackPrefix.State bs I)
    (M : Machine.Program q m) (c₀ : Machine.Config q m) (A : Finset (Fin q))
    (carrier acceptSlot : Fin p) (slots : Fin 2 → Fin p)
    (frame : (t : ℕ) → FeedbackPrefix.State bs (I+t) → Prop)
    (comparison : (t : ℕ) → FeedbackPrefix.State bs (I+t) → Phys p)
    (a n : ℕ) (ε g γ W H H₀ R : ℝ)
    (hε : 0 ≤ ε) (hg : 0 ≤ g) (hγ : 0 ≤ γ) (hcap : 8*ε+g ≤ γ)
    (hW : 0 ≤ W) (hH : 0 ≤ H) (hH₀ : 0 ≤ H₀) (hR : 0 ≤ R)
    (hI : n+2 ≤ I) (hlen : ∀ k, (stackWord c₀ k).length ≤ n)
    (startFrame : frame 0 handoff)
    (startCarrier : 1/4 ≤ handoff.hidden (.inl carrier))
    (startStacks : ∀ k, err (stackWord c₀ k) (stackRead carrier slots handoff.hidden k) ≤ 8*ε)
    (startGap :
      (c₀.state ∈ A → 1/8 ≤ handoff.hidden (.inl acceptSlot)) ∧
      (c₀.state ∉ A → handoff.hidden (.inl acceptSlot) ≤ 1/16))
    (charges : ∀ t L, n+2 ≤ I → L ≤ n+4+2*t →
      Stack.base m^L * Budget.targetNoise (Stack.base m)
        (4*(1+R)*(1+W*H)) (4*(1+R)*(W*H₀)) ε a n I t ≤ g*(1-1/2)*(1/2)^t)
    (rowFacts : ∀ t (s : FeedbackPrefix.State bs (I+t)), frame t s →
      (∀ k, err (stackWord (sourceRun M c₀ t) k) (stackRead carrier slots s.hidden k) ≤ γ) →
      let next := evalRow (I+t) s
      let selected := pass bs s.caches (comparison t s)
      let η := Budget.rowNoise a n (I+t+1)
      let perturb := comparisonOutputError (Stack.base m) W H H₀ ε a n I t
      frame (t+1) next ∧
      (referenceAccepts M c₀ A (t+1) → 1/8 ≤ next.hidden (.inl acceptSlot)) ∧
      (¬ referenceAccepts M c₀ A (t+1) → next.hidden (.inl acceptSlot) ≤ 1/16) ∧
      η+perturb ≤ 1/4 ∧
      (∀ j, |next.hidden j - (pass bs s.caches s.hidden).1 j| ≤ η) ∧
      (∀ j, |(pass bs s.caches s.hidden).1 j - selected.1 j| ≤ perturb) ∧
      1/2 ≤ selected.1 (.inl carrier) ∧
      (∀ k,
        let value := approxBranch (operations M (sourceRun M c₀ t) k)
          (stackWord (sourceRun M c₀ t) k) (stackRead carrier slots s.hidden k)
        |value| ≤ R ∧ selected.1 (.inl (slots k)) = selected.1 (.inl carrier) * value)) :
    ∀ t, let s := feedbackFrom evalRow handoff t
      frame t s ∧ 1/4 ≤ s.hidden (.inl carrier) ∧
      (∀ k, err (stackWord (sourceRun M c₀ t) k) (stackRead carrier slots s.hidden k) ≤
          8*ε + g*(1-(1/2:ℝ)^t) ∧
        |stackRead carrier slots s.hidden k - Stack.encode (stackWord (sourceRun M c₀ t) k)| ≤ γ) ∧
      (referenceAccepts M c₀ A t → 1/8 ≤ s.hidden (.inl acceptSlot)) ∧
      (¬ referenceAccepts M c₀ A t → s.hidden (.inl acceptSlot) ≤ 1/16) := by
  let B := Stack.base m
  let charge t := Budget.targetNoise B (4*(1+R)*(1+W*H)) (4*(1+R)*(W*H₀)) ε a n I t
  have localRow (t) (s : FeedbackPrefix.State bs (I+t)) (hf : frame t s)
      (hs : ∀ k, err (stackWord (sourceRun M c₀ t) k) (stackRead carrier slots s.hidden k) ≤ γ) :
      let next := evalRow (I+t) s
      frame (t+1) next ∧ 1/4 ≤ next.hidden (.inl carrier) ∧
      (referenceAccepts M c₀ A (t+1) → 1/8 ≤ next.hidden (.inl acceptSlot)) ∧
      (¬ referenceAccepts M c₀ A (t+1) → next.hidden (.inl acceptSlot) ≤ 1/16) ∧
      ∀ k, |stackRead carrier slots next.hidden k - approxBranch (operations M (sourceRun M c₀ t) k)
        (stackWord (sourceRun M c₀ t) k) (stackRead carrier slots s.hidden k)| ≤ charge t := by
    obtain ⟨hframe, ha, hna, hsmall, hround, hstable, hc, hshape⟩ := rowFacts t s hf hs
    have hp := comparisonOutputError_nonneg a n I t (Stack.base_pos m) hW hH hH₀ hε
    have hr := rounded_target_row evalRow s (comparison t s) M (sourceRun M c₀ t)
      carrier slots _ _ R (Budget.dyadic_nonneg _) hp hR hsmall hround hstable hc hshape
    exact ⟨hframe, hr.1, ha, hna, fun k =>
      (hr.2 k).trans (scaled_row_noise a n I t hW hH hR)⟩
  have hr := feedback_bootstrap evalRow handoff M c₀ carrier slots frame (fun t _ => charge t)
    (8*ε) g (1/2) γ hγ hg (by norm_num) hcap startFrame startStacks
    (fun t s hf hs => ⟨(localRow t s hf hs).1, (localRow t s hf hs).2.2.2.2⟩)
    (fun t k => charges t _ hI (by
      have h := source_stack_length M c₀ n hlen (t+1) k
      omega))
  intro t
  refine ⟨(hr t).1, ?_, (hr t).2, ?_⟩
  · cases t with
    | zero => exact startCarrier
    | succ t =>
      have hn (k : Fin 2) := ((hr t).2 k).1.trans
        (show 8*ε+g*(1-(1/2:ℝ)^t) ≤ γ from by
          nlinarith [mul_nonneg hg (pow_nonneg (by norm_num : 0 ≤ (1/2:ℝ)) t)])
      exact (localRow t _ (hr t).1 hn).2.1
  · cases t with
    | zero => exact startGap
    | succ t =>
      have hn (k : Fin 2) := ((hr t).2 k).1.trans
        (show 8*ε+g*(1-(1/2:ℝ)^t) ≤ γ from by
          nlinarith [mul_nonneg hg (pow_nonneg (by norm_num : 0 ≤ (1/2:ℝ)) t)])
      exact ⟨(localRow t _ (hr t).1 hn).2.2.1, (localRow t _ (hr t).1 hn).2.2.2.1⟩

end Coconut.NoPEPostloadRoundedRun

namespace Coconut.NoPEPostloadRoundedRun.Budget

/-- Fix one schedule before choosing the word or its target duration. The
handoff coefficient reserves half the margin for later geometric charges,
and gives the strict zero-step readout tolerance. -/
theorem uniform_model_parameters (m loaderBound : ℕ) (growth regular first γ ρ : ℝ)
    (hg : 0 ≤ growth) (hr : 0 ≤ regular) (hf : 0 ≤ first)
    (hγ : 0 < γ) (hρ : 0 < ρ) :
    ∃ a b : ℕ, 0 < a ∧ 0 < dyadic b ∧ 8*dyadic b+γ/2 ≤ γ ∧
      (∀ n, dyadic b/Stack.base m^(n+4) < 1/16) ∧
      (∀ n i, rowNoise a n i ≤ ρ) ∧
      (∀ n J, J ≤ n+2+loaderBound*(n+1)^9 →
        (J:ℝ)*growth^J*rowNoise a n 0 ≤ dyadic b/Stack.base m^(n+4)) ∧
      (∀ n I t L, n+2 ≤ I → L ≤ n+4+2*t →
        Stack.base m^L * targetNoise (Stack.base m) regular first (dyadic b) a n I t ≤
          (γ/2)*(1-1/2)*(1/2)^t) := by
  obtain ⟨a,b,ha,hb,hsmall,hη,hload,hstep⟩ :=
    uniform_precision m loaderBound growth regular first (γ/2) (min (γ/16) (1/32)) ρ
      hg hr hf (by positivity) (lt_min (by positivity) (by norm_num)) hρ
  have hB (n : ℕ) : 1 ≤ Stack.base m^(n+4) :=
    one_le_pow₀ (Stack.base_gt_one m).le
  refine ⟨a,b,ha,hb,by linarith [hsmall.trans (min_le_left _ _)], ?_, hη, hload, hstep⟩
  intro n
  exact ((div_le_self hb.le (hB n)).trans (hsmall.trans (min_le_right _ _))).trans_lt (by norm_num)

end Coconut.NoPEPostloadRoundedRun.Budget

namespace Coconut.NoPEPostloadRoundedRun.TargetRow

open FiniteCircuit MachineCircuit
open scoped BigOperators
set_option synthInstance.maxSize 1024

noncomputable section

/-- The unused portion between adjacent legal digit bands gives each
endpoint a buffer of one quarter of that band gap. -/
def buffer (m : ℕ) : ℝ := (1 - Stack.cap m) / 4

def margin (m : ℕ) : ℝ := buffer m / Stack.base m

def threshold (m k : ℕ) (s : ℝ) : ℝ :=
  clip ((Stack.base m * s - ((k : ℝ) - 1 + Stack.cap m + buffer m)) /
    (1 - Stack.cap m - 2 * buffer m))

theorem margin_pos (m : ℕ) : 0 < margin m := by
  unfold margin buffer
  exact div_pos (by linarith [Stack.cap_lt_half m]) (Stack.base_pos m)

theorem margin_le_quarter (m : ℕ) : margin m ≤ 1 / 4 := by
  rw [margin, div_le_iff₀ (Stack.base_pos m)]
  unfold buffer
  linarith [Stack.cap_nonneg m, Stack.base_gt_one m]

theorem threshold_correct {m k : ℕ} (xs : List (Fin m)) (s : ℝ)
    (h : |s - Stack.encode xs| ≤ margin m) :
    threshold m k s = if k ≤ Stack.top xs then 1 else 0 := by
  have hd : 0 < 1 - Stack.cap m - 2 * buffer m := by
    unfold buffer
    linarith [Stack.cap_lt_half m]
  have hb : |Stack.base m * s - Stack.base m * Stack.encode xs| ≤ buffer m := by
    rw [← mul_sub, abs_mul, abs_of_pos (Stack.base_pos m), mul_comm]
    exact (le_div_iff₀ (Stack.base_pos m)).mp h
  obtain ⟨hl, hu⟩ := abs_le.mp hb
  by_cases hs : k ≤ Stack.top xs
  · have ht : (k : ℝ) ≤ Stack.base m * Stack.encode xs := by
      cases xs with
      | nil =>
        have hz : k = 0 := Nat.eq_zero_of_le_zero hs
        simp [hz, Stack.encode]
      | cons x xs =>
        rw [Stack.encode_cons]
        have hx : (k : ℝ) ≤ Stack.digit x := by
          change k ≤ x.val + 1 at hs
          unfold Stack.digit
          exact_mod_cast hs
        linarith [(Stack.encode_bounds xs).1]
    rw [if_pos hs, threshold]
    apply clip_of_one_le
    rw [le_div_iff₀ hd]
    linarith
  · have ht : Stack.base m * Stack.encode xs ≤ (k : ℝ) - 1 + Stack.cap m := by
      cases xs with
      | nil =>
        have hk : 1 ≤ k := by simp [Stack.top] at hs; omega
        have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
        simp only [Stack.encode, mul_zero]
        linarith [Stack.cap_nonneg m]
      | cons x xs =>
        have hx : (x.val : ℝ) + 2 ≤ k := by
          have hx : x.val + 2 ≤ k := by simp [Stack.top] at hs; omega
          exact_mod_cast hx
        rw [Stack.encode_cons]
        unfold Stack.digit
        linarith [(Stack.encode_bounds xs).2]
    rw [if_neg hs, threshold]
    apply clip_of_nonpos
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le

def popValue {m : ℕ} (u : Fin (m + 1)) (s : ℝ) : ℝ :=
  if u.val = 0 then 0 else Stack.base m * s - u.val

theorem popValue_tag {m : ℕ} (xs : List (Fin m)) (s : ℝ) :
    popValue (Machine.tag xs) s = NoPETargetWeightedCertificate.approxOp .pop xs s := by
  cases xs with
  | nil => rfl
  | cons a as =>
    simp [popValue, Machine.tag, Stack.top, Stack.digit, NoPETargetWeightedCertificate.approxOp]

def selectedValue {q m : ℕ} (M : Machine.Program q m) (x : Machine.Encoded q)
    (b : Machine.Branch q m) : Machine.Encoded q :=
  match M.table b.1 (Machine.readTag M.blank b.2.2) with
  | none => ⟨Machine.oneHot b.1, x.left, x.right⟩
  | some r =>
    let l := popValue b.2.1 x.left
    let rr := popValue b.2.2 x.right
    match r.direction with
    | .right => ⟨Machine.oneHot r.next, (Stack.digit r.write + x.left) / Stack.base m, rr⟩
    | .left => ⟨Machine.oneHot r.next, l, (Stack.digit (Machine.readTag M.blank b.2.1) +
        (Stack.digit r.write + rr) / Stack.base m) / Stack.base m⟩
    | .stay => ⟨Machine.oneHot r.next, x.left, (Stack.digit r.write + rr) / Stack.base m⟩

theorem selected_control {q m : ℕ} (M : Machine.Program q m) (x : Machine.Encoded q)
    (b : Machine.Branch q m) :
    (selectedValue M x b).control = (Machine.candidate M x b).control := by
  unfold selectedValue Machine.candidate
  cases h : M.table b.1 (Machine.readTag M.blank b.2.2) with
  | none => rfl
  | some r => cases hd : r.direction <;> simp [hd]

theorem selected_control_step {q m : ℕ} (M : Machine.Program q m) (c : Machine.Config q m)
    (x : Machine.Encoded q) :
    (selectedValue M x (Machine.active c)).control = Machine.oneHot (Machine.step M c).state := by
  rw [selected_control,
    Machine.candidate_control_independent M (Machine.active c) x (Machine.encodeConfig c),
    Machine.candidate_active]
  rfl

open NoPETargetWeightedCertificate (runBranch approxBranch err)

theorem selected_stacks {q m : ℕ} (M : Machine.Program q m) (c : Machine.Config q m)
    (x : Machine.Encoded q) :
    (selectedValue M x (Machine.active c)).left = approxBranch (operations M c 0) c.left x.left ∧
    (selectedValue M x (Machine.active c)).right = approxBranch (operations M c 1) c.right x.right := by
  simp only [selectedValue, Machine.active, operations, Machine.readTag_tag]
  cases h : M.table c.state (c.right.headD M.blank) with
  | none => exact ⟨rfl,rfl⟩
  | some r =>
    cases hd : r.direction <;>
      simp [hd, approxBranch, NoPETargetWeightedCertificate.approxOp, popValue_tag]

theorem selected_weighted {q m : ℕ} (M : Machine.Program q m) (c : Machine.Config q m)
    (x : Machine.Encoded q) :
    err (Machine.step M c).left (selectedValue M x (Machine.active c)).left ≤ err c.left x.left ∧
    err (Machine.step M c).right (selectedValue M x (Machine.active c)).right ≤ err c.right x.right := by
  have hl : (Machine.step M c).left = runBranch (operations M c 0) c.left := by
    simpa [stackWord] using step_stack_ops M c 0
  have hr : (Machine.step M c).right = runBranch (operations M c 1) c.right := by
    simpa [stackWord] using step_stack_ops M c 1
  obtain ⟨hxl,hxr⟩ := selected_stacks M c x
  rw [hl, hr, hxl, hxr]
  exact ⟨NoPETargetWeightedCertificate.branch_weighted _ _ _,
    NoPETargetWeightedCertificate.branch_weighted _ _ _⟩

private def qBuffer (m : ℕ) : ℚ := (1 - qcap m) / 4

@[simp] private theorem qBuffer_cast (m : ℕ) : (qBuffer m : ℝ) = buffer m := by
  simp [qBuffer, buffer]

private def bufferedRow {q m : ℕ} (t : Threshold m) : Reg q m → ℚ :=
  (1 / (1 - qcap m - 2 * qBuffer m)) •
    (qbase m • basis (old (.inr t.1)) -
      ((t.2.val : ℚ) - 1 + qcap m + qBuffer m) • basis carrier)

private def bufferedThresholdLayer (q m : ℕ) : Layer (Reg q m) (Wire q m) :=
  { thresholdLayer q m with
    reluInput := fun w => match w with
      | .inl (t,a) => bufferedRow t - (a.val : ℚ) • basis carrier
      | _ => 0 }

private theorem bufferedRow_eval {q m : ℕ} (x : Machine.Encoded q) (T : Threshold m → ℝ)
    (F : Cells q m → ℝ) (N : Data q → ℝ) (t : Threshold m) :
    dot (bufferedRow t) (frame x T F N) =
      (Stack.base m * data x (.inr t.1) - ((t.2.val : ℝ) - 1 + Stack.cap m + buffer m)) /
        (1 - Stack.cap m - 2 * buffer m) := by
  simp [bufferedRow, div_eq_mul_inv, mul_comm]

private def expectedThresholds {q m : ℕ} (c : Machine.Config q m) : Threshold m → ℝ :=
  fun t => if t.2.val ≤ Stack.top (stackWord c t.1) then 1 else 0

private theorem bufferedThresholdLayer_eval {q m : ℕ} (c : Machine.Config q m) (x : Machine.Encoded q)
    (T : Threshold m → ℝ) (F : Cells q m → ℝ) (N : Data q → ℝ)
    (hl : |x.left - Stack.encode c.left| ≤ margin m)
    (hr : |x.right - Stack.encode c.right| ≤ margin m) :
    evalLayer (bufferedThresholdLayer q m) (frame x T F N) =
      frame x (expectedThresholds c) F N := by
  funext i
  rcases i with h | (d | (t | (f | n)))
  · simp [evalLayer, bufferedThresholdLayer, thresholdLayer, frame]
  · simp [evalLayer, bufferedThresholdLayer, thresholdLayer, frame]
  · change evalLayer _ _ (thresholdSlot t) = expectedThresholds c t
    have ht : |data x (.inr t.1) - Stack.encode (stackWord c t.1)| ≤ margin m := by
      by_cases h : t.1 = 0
      · simpa [data, stackWord, h] using hl
      · simpa [data, stackWord, h] using hr
    simpa [evalLayer, bufferedThresholdLayer, thresholdLayer, clip, bufferedRow_eval,
      thresholdSlot, threshold, expectedThresholds] using
      (threshold_correct (k := t.2.val) (stackWord c t.1) (data x (.inr t.1)) ht)
  · simp [evalLayer, bufferedThresholdLayer, thresholdLayer, frame]
  · simp [evalLayer, bufferedThresholdLayer, thresholdLayer, frame]

private theorem detectorRow_expected {q m : ℕ} (c : Machine.Config q m) (x : Machine.Encoded q)
    (F : Cells q m → ℝ) (N : Data q → ℝ) (s : Fin 2) (u : Fin (m + 1)) :
    dot (detectorRow s u) (frame x (expectedThresholds c) F N) =
      if u = Machine.tag (stackWord c s) then 1 else 0 := by
  by_cases h : u.val = 0
  · simp only [detectorRow, h, if_pos, dot_sub, dot_basis, frame_carrier,
      frame_threshold, expectedThresholds, Fin.ext_iff, Machine.tag]
    split_ifs <;> norm_num <;> omega
  · rw [detectorRow, if_neg h, dot_sub, dot_basis, dot_basis, frame_threshold, frame_threshold]
    have hueq : u = Machine.tag (stackWord c s) ↔ u.val = Stack.top (stackWord c s) :=
      Fin.ext_iff
    simp only [hueq]
    change (if u.val ≤ Stack.top (stackWord c s) then (1 : ℝ) else 0) -
      (if u.val + 1 ≤ Stack.top (stackWord c s) then (1 : ℝ) else 0) = _
    split_ifs <;> norm_num <;> omega

private def exactFlag {q m : ℕ} (c : Machine.Config q m) (b : Machine.Branch q m) : ℝ :=
  if b = Machine.active c then 1 else 0

private def withExactFlags {q m : ℕ} (c : Machine.Config q m) (F : Cells q m → ℝ) :
    Cells q m → ℝ :=
  fun f => if f.1 = 0 then exactFlag c f.2 else F f

private theorem flagRow_expected {q m : ℕ} (c : Machine.Config q m) (x : Machine.Encoded q)
    (F : Cells q m → ℝ) (N : Data q → ℝ) (b : Machine.Branch q m)
    (hc : x.control = Machine.oneHot c.state) :
    relu (dot (flagRow b) (frame x (expectedThresholds c) F N)) = exactFlag c b := by
  rcases b with ⟨a,u,v⟩
  simp only [flagRow, dot_add, dot_sub, dot_smul, dot_basis, frame_old, frame_carrier,
    detectorRow_expected, stackWord, data, Sum.elim_inl, hc, Machine.oneHot]
  simp only [one_ne_zero, if_false]
  by_cases ha : a = c.state <;> by_cases hu : u = Machine.tag c.left <;>
    by_cases hv : v = Machine.tag c.right
  all_goals norm_num [ha, hu, hv, exactFlag, Machine.active, Prod.mk.injEq, relu]

private theorem flagLayer_expected {q m : ℕ} (c : Machine.Config q m) (x : Machine.Encoded q)
    (F : Cells q m → ℝ) (N : Data q → ℝ) (hc : x.control = Machine.oneHot c.state) :
    evalLayer (flagLayer q m) (frame x (expectedThresholds c) F N) =
      frame x (expectedThresholds c) (withExactFlags c F) N := by
  funext i
  rcases i with h | (d | (t | (f | n)))
  · simp [evalLayer, flagLayer, frame]
  · simp [evalLayer, flagLayer, frame]
  · simp [evalLayer, flagLayer, frame]
  · change evalLayer _ _ (cell f) = withExactFlags c F f
    by_cases hf : f.1 = 0 <;>
      simp [evalLayer, flagLayer, withExactFlags, hf, flagRow_expected _ _ _ _ _ hc, cell]
    rfl
  · simp [evalLayer, flagLayer, frame]

private def popRow {q m : ℕ} (s : Fin 2) (u : Fin (m + 1)) : Reg q m → ℚ :=
  if u.val = 0 then 0 else qbase m • basis (old (.inr s)) - (u.val : ℚ) • basis carrier

@[simp] private theorem popRow_eval {q m : ℕ} (s : Fin 2) (u : Fin (m + 1))
    (x : Machine.Encoded q) (T : Threshold m → ℝ) (F : Cells q m → ℝ) (N : Data q → ℝ) :
    dot (popRow s u) (frame x T F N) = popValue u (data x (.inr s)) := by
  by_cases h : u.val = 0 <;> simp [popRow, popValue, h]

private def valueRows {q m : ℕ} (M : Machine.Program q m) (b : Machine.Branch q m) :
    (Reg q m → ℚ) × (Reg q m → ℚ) :=
  let l := basis (old (.inr 0)); let r := basis (old (.inr 1))
  match M.table b.1 (Machine.readTag M.blank b.2.2) with
  | none => (l,r)
  | some instr =>
    let pl := popRow 0 b.2.1
    let pr := popRow 1 b.2.2
    match instr.direction with
    | .right => (pushRow instr.write l, pr)
    | .left => (pl, pushRow (Machine.readTag M.blank b.2.1) (pushRow instr.write pr))
    | .stay => (l, pushRow instr.write pr)

private theorem valueRows_eval {q m : ℕ} (M : Machine.Program q m) (b : Machine.Branch q m)
    (x : Machine.Encoded q) (T : Threshold m → ℝ) (F : Cells q m → ℝ) (N : Data q → ℝ) :
    dot (valueRows M b).1 (frame x T F N) = (selectedValue M x b).left ∧
    dot (valueRows M b).2 (frame x T F N) = (selectedValue M x b).right := by
  unfold valueRows selectedValue
  cases h : M.table b.1 (Machine.readTag M.blank b.2.2) with
  | none => simp [data]
  | some r =>
    cases hd : r.direction <;> simp [hd, pushRow, data, div_eq_mul_inv, mul_comm] <;> ring

@[simp] private theorem leftRow_eval {q m : ℕ} (M : Machine.Program q m) (b : Machine.Branch q m)
    (x : Machine.Encoded q) (T : Threshold m → ℝ) (F : Cells q m → ℝ) (N : Data q → ℝ) :
    dot (valueRows M b).1 (frame x T F N) = (selectedValue M x b).left :=
  (valueRows_eval M b x T F N).1

@[simp] private theorem rightRow_eval {q m : ℕ} (M : Machine.Program q m) (b : Machine.Branch q m)
    (x : Machine.Encoded q) (T : Threshold m → ℝ) (F : Cells q m → ℝ) (N : Data q → ℝ) :
    dot (valueRows M b).2 (frame x T F N) = (selectedValue M x b).right :=
  (valueRows_eval M b x T F N).2

private theorem popValue_bound {m : ℕ} (u : Fin (m + 1)) {x : ℝ} (h : |x| ≤ 1) :
    |popValue u x| ≤ Stack.base m + (m : ℝ) := by
  have hu : (u.val : ℝ) ≤ m := by exact_mod_cast (Nat.le_of_lt_succ u.isLt)
  simp only [popValue]
  split_ifs
  · rw [abs_zero]
    exact add_nonneg (Stack.base_pos m).le (Nat.cast_nonneg _)
  · calc
      _ ≤ |Stack.base m * x| + |(u.val : ℝ)| := abs_sub _ _
      _ = Stack.base m * |x| + u.val := by
        have hu' : (0 : ℝ) ≤ (u.val : ℝ) := Nat.cast_nonneg _
        rw [abs_mul, abs_of_pos (Stack.base_pos m), abs_of_nonneg hu']
      _ ≤ Stack.base m + m := by
        have := mul_le_mul_of_nonneg_left h (Stack.base_pos m).le
        linarith

private theorem selectedValue_bounds {q m : ℕ} (M : Machine.Program q m)
    (b : Machine.Branch q m) (x : Machine.Encoded q) (hl : |x.left| ≤ 1) (hr : |x.right| ≤ 1) :
    |(selectedValue M x b).left| ≤ (Machine.radius m : ℝ) ∧
    |(selectedValue M x b).right| ≤ (Machine.radius m : ℝ) := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hb := Stack.base_pos m
  have hpl := popValue_bound b.2.1 hl
  have hpr := popValue_bound b.2.2 hr
  rw [Machine.radius_eq]
  unfold selectedValue
  cases h : M.table b.1 (Machine.readTag M.blank b.2.2) with
  | none => constructor <;> dsimp <;> linarith
  | some r =>
    have hp1 := Machine.push_bound r.write x.left
    have hp2 := Machine.push_bound r.write (popValue b.2.2 x.right)
    have hp3 := Machine.push_bound (Machine.readTag M.blank b.2.1)
      ((Stack.digit r.write + popValue b.2.2 x.right) / Stack.base m)
    cases hd : r.direction <;> simp only [hd] <;> constructor <;> linarith

private theorem near_stack_bound {m : ℕ} (w : List (Fin m)) (z : ℝ)
    (hz : |z - Stack.encode w| ≤ margin m) : |z| ≤ 1 := by
  have hb := abs_add_le (z - Stack.encode w) (Stack.encode w)
  rw [sub_add_cancel] at hb
  have hs := Stack.encode_bounds w
  rw [abs_of_nonneg hs.1] at hb
  linarith [margin_le_quarter m, Stack.cap_lt_half m]

theorem selected_box {q m : ℕ} (M : Machine.Program q m) (c : Machine.Config q m)
    (x : Machine.Encoded q) (b : Machine.Branch q m)
    (hl : |x.left - Stack.encode c.left| ≤ margin m)
    (hr : |x.right - Stack.encode c.right| ≤ margin m) :
    |(selectedValue M x b).left| ≤ (Machine.radius m : ℝ) ∧
    |(selectedValue M x b).right| ≤ (Machine.radius m : ℝ) :=
  selectedValue_bounds M b x (near_stack_bound _ _ hl) (near_stack_bound _ _ hr)

private def bufferedGateRow {q m : ℕ} (M : Machine.Program q m) (w : GateWire q m) :
    Reg q m → ℚ :=
  (if w.2.2 = 0 then (1 : ℚ) else -1) •
    (if w.1 = 0 then (valueRows M w.2.1).1 else (valueRows M w.2.1).2) +
    Machine.radius m • (basis (cell (0, w.2.1)) - basis carrier)

private def bufferedGateLayer {q m : ℕ} (M : Machine.Program q m) : Layer (Reg q m) (Wire q m) :=
  { gateLayer M with
    reluInput := fun w => match w with
      | .inr (.inr w) => bufferedGateRow M w
      | _ => 0 }

private def gatedCells {q m : ℕ} (M : Machine.Program q m) (c : Machine.Config q m)
    (x : Machine.Encoded q) : Cells q m → ℝ :=
  fun f => if f.1 = 0 then exactFlag c f.2 else if f.1 = 1 then
    gate (Machine.radius m) (selectedValue M x f.2).left (exactFlag c f.2)
  else gate (Machine.radius m) (selectedValue M x f.2).right (exactFlag c f.2)

private theorem eval_bufferedGateLayer {q m : ℕ} (M : Machine.Program q m) (c : Machine.Config q m)
    (x : Machine.Encoded q) (T : Threshold m → ℝ) (F : Cells q m → ℝ) (N : Data q → ℝ) :
    evalLayer (bufferedGateLayer M) (frame x T (withExactFlags c F) N) =
      frame x T (gatedCells M c x) N := by
  funext i
  rcases i with h | (d | (t | (f | n)))
  · simp [evalLayer, bufferedGateLayer, gateLayer, frame]
  · simp [evalLayer, bufferedGateLayer, gateLayer, frame]
  · simp [evalLayer, bufferedGateLayer, gateLayer, frame]
  · rcases f with ⟨k,b⟩
    change evalLayer _ _ (cell (k, b)) = gatedCells M c x (k, b)
    fin_cases k <;>
      simp [evalLayer, bufferedGateLayer, gateLayer, bufferedGateRow,
        gatedCells, gate, cell]
    all_goals simp [frame, withExactFlags]
  · simp [evalLayer, bufferedGateLayer, gateLayer, frame]

private theorem gatedCells_oneHot {q m : ℕ} (M : Machine.Program q m) (c : Machine.Config q m)
    (x : Machine.Encoded q) (k : Fin 3) (hl : |x.left| ≤ 1) (hr : |x.right| ≤ 1) :
    ∀ b, gatedCells M c x (k,b) =
      if b = Machine.active c then gatedCells M c x (k, Machine.active c) else 0 := by
  intro b
  by_cases h : b = Machine.active c
  · simp [h]
  · have hb := selectedValue_bounds M b x hl hr
    fin_cases k <;> simp [gatedCells, exactFlag, h, gate_zero hb.1, gate_zero hb.2]

private theorem eval_outputLayer {q m : ℕ} (M : Machine.Program q m) (c : Machine.Config q m)
    (x : Machine.Encoded q) (T : Threshold m → ℝ) (N : Data q → ℝ)
    (hl : |x.left| ≤ 1) (hr : |x.right| ≤ 1) :
    evalLayer (outputLayer M) (frame x T (gatedCells M c x) N) =
      frame x T (gatedCells M c x) (data (selectedValue M x (Machine.active c))) := by
  funext i
  rcases i with h | (d | (t | (f | n)))
  · simp [evalLayer, outputLayer, frame]
  · simp [evalLayer, outputLayer, frame]
  · simp [evalLayer, outputLayer, frame]
  · simp [evalLayer, outputLayer, frame]
  · rcases n with a | s
    · change evalLayer _ _ (next (.inl a)) = (selectedValue M x (Machine.active c)).control a
      simp [evalLayer, outputLayer, outputRow, next,
        gatedCells, exactFlag, selected_control, controlCoeff_eval M _ x]
    · change evalLayer _ _ (next (.inr s)) = data (selectedValue M x (Machine.active c)) (.inr s)
      have left : (∑ b, gate (Machine.radius m) (selectedValue M x b).left (exactFlag c b)) =
          (selectedValue M x (Machine.active c)).left := by
        rw [Finset.sum_eq_single (Machine.active c)]
        · simp [exactFlag, gate_one]
        · intro b _ hb
          simpa only [gatedCells, show (1 : Fin 3) ≠ 0 by decide, if_false, if_true,
            if_neg hb] using gatedCells_oneHot M c x 1 hl hr b
        · simp
      have right : (∑ b, gate (Machine.radius m) (selectedValue M x b).right (exactFlag c b)) =
          (selectedValue M x (Machine.active c)).right := by
        rw [Finset.sum_eq_single (Machine.active c)]
        · simp [exactFlag, gate_one]
        · intro b _ hb
          simpa only [gatedCells, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
            if_false, if_neg hb] using gatedCells_oneHot M c x 2 hl hr b
        · simp
      fin_cases s
      · simpa [evalLayer, outputLayer, outputRow, next, gatedCells, exactFlag, data] using left
      · simpa [evalLayer, outputLayer, outputRow, next, gatedCells, exactFlag, data] using right

private def bufferedLayers {q m : ℕ} (M : Machine.Program q m) : List (Layer (Reg q m) (Wire q m)) :=
  [bufferedThresholdLayer q m, flagLayer q m, bufferedGateLayer M, outputLayer M]

/-- Fixed rational target-stage rows with guarded digit bands and empty-stack reset.
The phase controller and the actual four-head loader network are separate. -/
def program {q m : ℕ} (M : Machine.Program q m) : Circuit.Program (width q m) (hidden q m) where
  layers := (bufferedLayers M).map (lower (regIndex q m) (wireIndex q m))
  commit := lowerCommit (regIndex q m) commit

theorem program_selected {q m : ℕ} (M : Machine.Program q m) (c : Machine.Config q m)
    (x : Machine.Encoded q) (T : Threshold m → ℝ) (F : Cells q m → ℝ) (N : Data q → ℝ)
    (hc : x.control = Machine.oneHot c.state)
    (hl : |x.left - Stack.encode c.left| ≤ margin m)
    (hr : |x.right - Stack.encode c.right| ≤ margin m) :
    Circuit.eval (program M) (FiniteCircuit.encode (regIndex q m) (frame x T F N)) =
      pack (selectedValue M x (Machine.active c)) := by
  simp only [Circuit.eval, program, lower_run, bufferedLayers, FiniteCircuit.run]
  rw [bufferedThresholdLayer_eval c x T F N hl hr, flagLayer_expected c x F N hc,
    eval_bufferedGateLayer, eval_outputLayer M c x _ _ (near_stack_bound _ _ hl)
      (near_stack_bound _ _ hr), lower_commit]
  apply congrArg (FiniteCircuit.encode (regIndex q m))
  funext i
  rcases i with h | (d | (t | (f | n))) <;> rfl

/-- Physical execution of the corrected target tail on a clean paired
comparison vector. The five computation blocks use zero attention output. -/
theorem execute_selected {t q m : ℕ} (M : Machine.Program q m) (c : Machine.Config q m)
    (x : Machine.Encoded q) (eps K : ℚ) (heps : 0 < eps) (hK : 0 < K) (past : Fin 5 → Cache t 1)
    {a : ℝ} (ha : 0 < a) (hc : x.control = Machine.oneHot c.state)
    (hl : |x.left - Stack.encode c.left| ≤ margin m)
    (hr : |x.right - Stack.encode c.right| ≤ margin m) :
    ∃ a' : ℝ, 0 < a' ∧
      (Circuit.execute eps K (program M) past (a • pair (pack (m := m) x))).1 =
        a' • pair (pack (m := m) (selectedValue M x (Machine.active c))) := by
  refine ⟨Groups.runScale eps K (Circuit.compile (program M)) a (pack (m := m) x),
    Groups.runScale_pos eps K heps hK _ ha _, ?_⟩
  erw [Circuit.execute_correct (by dsimp [width]; omega) eps K heps hK (program M) past ha]
  exact congrArg (fun v : Vec (width q m) =>
    Groups.runScale eps K (Circuit.compile (program M)) a (pack (m := m) x) • pair v)
    (program_selected M c x 0 0 0 hc hl hr)

/-- The ordinary paired FFN subtracts the old positive half and uses the
opposite correction on the negative half. Its residual therefore retains
the actual incoming pair discrepancy. -/
theorem standard_residual_pair_sum {p r : ℕ} (K : ℚ) (A : Matrix (Fin p) (Fin p) ℚ)
    (C : Matrix (Fin r) (Fin p) ℚ) (D : Matrix (Fin p) (Fin r) ℚ)
    (x : Phys p) (i : Fin p) :
    (x + ffn K A C D x) (.inl i) + (x + ffn K A C D x) (.inr i) =
      x (.inl i) + x (.inr i) := by
  have h : ffn K A C D x (.inr i) = -ffn K A C D x (.inl i) := by
    simp [ffn, qmul, secondWeights, neg_mul, Finset.sum_neg_distrib]
  simp only [Pi.add_apply, h]
  ring

end

end Coconut.NoPEPostloadRoundedRun.TargetRow

namespace Coconut.NoPEPostloadRoundedRun.NativeTarget

open CausalNetwork NoPETargetWeightedCertificate
open F4FixedFeedbackSchedule

abbrev Layout (q m p : ℕ) := Fin (MachineCircuit.width q m) ↪ Fin p

def carrier {q m p : ℕ} (place : Layout q m p) : Fin p :=
  place (MachineCircuit.regIndex q m MachineCircuit.carrier)

def stackSlot {q m p : ℕ} (place : Layout q m p) (k : Fin 2) : Fin p :=
  place (MachineCircuit.regIndex q m (MachineCircuit.old (.inr k)))

def controlSlot {q m p : ℕ} (place : Layout q m p) (k : Fin q) : Fin p :=
  place (MachineCircuit.regIndex q m (MachineCircuit.old (.inl k)))

def groups {q m p : ℕ} (place : Layout q m p) (M : Machine.Program q m) :
    List (Groups.Group p (MachineCircuit.hidden q m)) :=
  extendGroups place (Function.Embedding.refl _) (Circuit.compile (TargetRow.program M))

/-- The fixed buffered target groups mounted behind the two native reading
layers. The embedding leaves other coordinates unchanged in the tail. -/
def network {q m p : ℕ} (L : SampleSlots.Layout p) (place : Layout q m p)
    (M : Machine.Program q m) (hp : 0 < p) (eps K scalar : ℚ) (heps : 0 < eps) :
    Network p 2 p (MachineCircuit.hidden q m) :=
  NativeReaders.calculation L hp eps K scalar heps
    (fun _ => BootNetwork.zeroHead L.base) (groups place M)

private theorem groups_selected {q m p : ℕ} (M : Machine.Program q m) (c : Machine.Config q m)
    (place : Layout q m p) (v : Vec p) (x : Machine.Encoded q)
    (entry : (fun j => v (place j)) = MachineCircuit.pack (m := m) x)
    (control : x.control = Machine.oneHot c.state)
    (left : |x.left - Stack.encode c.left| ≤ TargetRow.margin m)
    (right : |x.right - Stack.encode c.right| ≤ TargetRow.margin m) :
    (fun j => Groups.run (groups place M) v (place j)) =
      MachineCircuit.pack (m := m) (TargetRow.selectedValue M x (Machine.active c)) := by
  rw [groups, extendGroups_reads, entry, Circuit.compile_eval]
  exact TargetRow.program_selected M c x 0 0 0 control left right

noncomputable def comparisonScale {q m p : ℕ} (place : Layout q m p) (M : Machine.Program q m)
    (eps K : ℚ) (a : ℝ) (v : Vec p) : ℝ :=
  Groups.runScale eps K (groups place M)
    (BosProtocol.gainScale eps K (BosProtocol.gainScale eps K a v) v) v

/-- On the paired comparison hidden, with the old caches left fixed, the
physical target row returns its actual scale, the selected stacks, and
the new one-hot control in the embedded target slots. -/
theorem exact_selected_row {q m p i : ℕ} (L : SampleSlots.Layout p) (place : Layout q m p)
    (M : Machine.Program q m) (c : Machine.Config q m) (hp : 0 < p)
    (eps K scalar : ℚ) (heps : 0 < eps) (hk : 0 < K)
    (past : Caches (network L place M hp eps K scalar heps) i)
    (histories : past.1 1 = past.1 0 ∧ past.2.1 1 = past.2.1 0)
    (v : Vec p) (x : Machine.Encoded q) {a : ℝ} (ha : 0 < a)
    (ready : Initialization.Ready L.base.base v) (quiet : v (SampleSlots.reg L 9) = 0)
    (entry : (fun j => v (place j)) = MachineCircuit.pack (m := m) x)
    (control : x.control = Machine.oneHot c.state)
    (left : |x.left - Stack.encode c.left| ≤ TargetRow.margin m)
    (right : |x.right - Stack.encode c.right| ≤ TargetRow.margin m) :
    let out := (pass (network L place M hp eps K scalar heps) past (a • pair v)).1
    let gain := comparisonScale place M eps K a v
    let raw k := MachineCircuit.data x (.inr k)
    0 < gain ∧ out (.inl (carrier place)) = gain ∧
      (∀ k, out (.inl (stackSlot place k)) =
        gain * approxBranch (operations M c k) (stackWord c k) (raw k)) ∧
      (∀ k, out (.inl (controlSlot place k)) = gain * Machine.oneHot (Machine.step M c).state k) := by
  intro out gain raw
  have hg : 0 < gain := Groups.runScale_pos eps K heps hk _
    (BosProtocol.gainScale_pos heps hk (BosProtocol.gainScale_pos heps hk ha v) v) v
  have h := NativeReaders.calculation_pass L hp eps K scalar heps hk
    (fun _ => BootNetwork.zeroHead L.base) (groups place M) past histories v ready quiet ha
  have he := groups_selected M c place v x entry control left right
  have atPort (slot : Fin (MachineCircuit.width q m)) :
      out (.inl (place slot)) =
        gain * MachineCircuit.pack (m := m) (TargetRow.selectedValue M x (Machine.active c)) slot := by
    exact (congrFun h (.inl (place slot))).trans (by
      rw [Pi.smul_apply, smul_eq_mul, pair_inl, congrFun he slot]
      rfl)
  refine ⟨hg, ?_, ?_, ?_⟩
  · simpa only [carrier, MachineCircuit.pack_carrier, mul_one] using
      atPort (MachineCircuit.regIndex q m MachineCircuit.carrier)
  · intro k
    have hp := atPort (MachineCircuit.regIndex q m (MachineCircuit.old (.inr k)))
    have hs := TargetRow.selected_stacks M c x
    fin_cases k
    · simpa [stackSlot, stackWord, raw, MachineCircuit.pack_old, MachineCircuit.data, hs.1] using hp
    · simpa [stackSlot, stackWord, raw, MachineCircuit.pack_old, MachineCircuit.data, hs.2] using hp
  · intro k
    simpa only [controlSlot, MachineCircuit.pack_old, MachineCircuit.data, Sum.elim_inl,
      TargetRow.selected_control_step] using
      atPort (MachineCircuit.regIndex q m (MachineCircuit.old (.inl k)))

/-- Derived local hnoise for the mounted target circuit. The clean stack
equations are supplied by the verified rational gates, with no branch label
supplied. The finite evaluator's accuracy and the exact sensitivity on the
same old histories remain numerical interfaces. -/
theorem rounded_selected_row {q m p i : ℕ} (L : SampleSlots.Layout p) (place : Layout q m p)
    (M : Machine.Program q m) (c : Machine.Config q m) (hp : 0 < p)
    (eps K scalar : ℚ) (heps : 0 < eps) (hk : 0 < K)
    (finiteRow : RowUpdate (network L place M hp eps K scalar heps))
    (s : FeedbackPrefix.State (network L place M hp eps K scalar heps) i)
    (histories : s.caches.1 1 = s.caches.1 0 ∧ s.caches.2.1 1 = s.caches.2.1 0)
    (v : Vec p) {a : ℝ} (ha : 0 < a)
    (ready : Initialization.Ready L.base.base v) (quiet : v (SampleSlots.reg L 9) = 0)
    (entry :
      let read := stackRead (carrier place) (stackSlot place) s.hidden
      (fun j => v (place j)) = MachineCircuit.pack (m := m) ⟨Machine.oneHot c.state, read 0, read 1⟩)
    (near : ∀ k, |stackRead (carrier place) (stackSlot place) s.hidden k -
      Stack.encode (stackWord c k)| ≤ TargetRow.margin m)
    (gain : 1/2 ≤ comparisonScale place M eps K a v)
    (η perturb : ℝ) (hη : 0 ≤ η) (hd : 0 ≤ perturb) (small : η+perturb ≤ 1/4)
    (rounding : ∀ j, |(finiteRow i s).hidden j -
      (pass (network L place M hp eps K scalar heps) s.caches s.hidden).1 j| ≤ η)
    (stability : ∀ j,
      |(pass (network L place M hp eps K scalar heps) s.caches s.hidden).1 j -
        (pass (network L place M hp eps K scalar heps) s.caches (a • pair v)).1 j| ≤ perturb) :
    let out := (finiteRow i s).hidden
    1/4 ≤ out (.inl (carrier place)) ∧ ∀ k,
      |stackRead (carrier place) (stackSlot place) out k -
        approxBranch (operations M c k) (stackWord c k)
          (stackRead (carrier place) (stackSlot place) s.hidden k)| ≤
        4*(1+(Machine.radius m : ℝ))*(η+perturb) := by
  let read := stackRead (carrier place) (stackSlot place) s.hidden
  let x : Machine.Encoded q := ⟨Machine.oneHot c.state, read 0, read 1⟩
  have hx : ∀ k, MachineCircuit.data x (.inr k) = read k := by
    intro k
    fin_cases k <;> simp [x, MachineCircuit.data]
  have hl : |x.left - Stack.encode c.left| ≤ TargetRow.margin m := by
    simpa [x, read, stackWord] using near 0
  have hr : |x.right - Stack.encode c.right| ≤ TargetRow.margin m := by
    simpa [x, read, stackWord] using near 1
  obtain ⟨_, hcarrier, hstacks, _⟩ :=
    exact_selected_row L place M c hp eps K scalar heps hk s.caches histories
      v x ha ready quiet entry rfl hl hr
  apply rounded_target_row finiteRow s (a • pair v) M c (carrier place) (stackSlot place)
    η perturb (Machine.radius m : ℝ) hη hd (by
      rw [Machine.radius_eq]
      linarith [Stack.base_pos m, Nat.cast_nonneg (α := ℝ) m])
    small rounding stability (hcarrier.symm ▸ gain)
  obtain ⟨hbL, hbR⟩ := TargetRow.selected_box M c x (Machine.active c) hl hr
  obtain ⟨heL, heR⟩ := TargetRow.selected_stacks M c x
  intro k
  have h := hstacks k
  dsimp only at h
  rw [hx, ← hcarrier] at h
  refine ⟨?_, h⟩
  fin_cases k
  · change |approxBranch (operations M c 0) c.left x.left| ≤ _
    exact heL ▸ hbL
  · change |approxBranch (operations M c 1) c.right x.right| ≤ _
    exact heR ▸ hbR

/-- The mounted buffered circuit supplies the local stack-noise premise
for Appendix K's joint bootstrap. Comparison, frame cleanup and evaluator
accuracy are required on the reachable neighborhood of the actual run. -/
theorem online_from_handoff {q m p I : ℕ} (L : SampleSlots.Layout p) (place : Layout q m p)
    (M : Machine.Program q m) (c₀ : Machine.Config q m) (hp : 0 < p)
    (eps K scalar : ℚ) (heps : 0 < eps) (hk : 0 < K)
    (runRow : RowUpdate (network L place M hp eps K scalar heps))
    (initial : FeedbackPrefix.State (network L place M hp eps K scalar heps) I)
    (frame : (t : ℕ) → FeedbackPrefix.State (network L place M hp eps K scalar heps) (I+t) → Prop)
    (A : Finset (Fin q)) (acceptSlot : Fin p)
    (a n : ℕ) (ε g γ W H H₀ : ℝ)
    (hε : 0 ≤ ε) (hg : 0 ≤ g) (hγ : 0 ≤ γ) (hcap : 8*ε+g ≤ γ) (hmargin : γ ≤ TargetRow.margin m)
    (hW : 0 ≤ W) (hH : 0 ≤ H) (hH₀ : 0 ≤ H₀)
    (start : frame 0 initial)
    (hinit : ∀ k, err (stackWord c₀ k) (stackRead (carrier place) (stackSlot place) initial.hidden k) ≤ 8*ε)
    (hI : n+2 ≤ I) (hlen : ∀ k, (stackWord c₀ k).length ≤ n)
    (charges : ∀ t length, n+2 ≤ I → length ≤ n+4+2*t →
      Stack.base m^length * Budget.targetNoise (Stack.base m)
        (4*(1+(Machine.radius m : ℝ))*(1+W*H)) (4*(1+(Machine.radius m : ℝ))*(W*H₀))
          ε a n I t ≤ g*(1-1/2)*(1/2)^t)
    (gapAtFrame : ∀ t s, frame t s →
      (referenceAccepts M c₀ A t → 1/8 ≤ s.hidden (.inl acceptSlot)) ∧
      (¬ referenceAccepts M c₀ A t → s.hidden (.inl acceptSlot) ≤ 1/16))
    (localRow : ∀ t, let s := feedbackFrom runRow initial t
      frame t s →
      (∀ k, err (stackWord (sourceRun M c₀ t) k)
        (stackRead (carrier place) (stackSlot place) s.hidden k) ≤ γ) →
      let next := runRow (I+t) s
      let η := Budget.rowNoise a n (I+t+1)
      let perturb := comparisonOutputError (Stack.base m) W H H₀ ε a n I t
      frame (t+1) next ∧
      (s.caches.1 1 = s.caches.1 0 ∧ s.caches.2.1 1 = s.caches.2.1 0) ∧
      η+perturb ≤ 1/4 ∧
      (∀ j, |next.hidden j - (pass (network L place M hp eps K scalar heps) s.caches s.hidden).1 j| ≤ η) ∧
      ∃ (v : Vec p) (b : ℝ), 0 < b ∧ Initialization.Ready L.base.base v ∧
        v (SampleSlots.reg L 9) = 0 ∧
        (let z := stackRead (carrier place) (stackSlot place) s.hidden
         (fun j => v (place j)) =
           MachineCircuit.pack (m := m) ⟨Machine.oneHot (sourceRun M c₀ t).state, z 0, z 1⟩) ∧
        1/2 ≤ comparisonScale place M eps K b v ∧
        ∀ j, |(pass (network L place M hp eps K scalar heps) s.caches s.hidden).1 j -
          (pass (network L place M hp eps K scalar heps) s.caches (b • pair v)).1 j| ≤ perturb) :
    (∀ t, let s := feedbackFrom runRow initial t
      frame t s ∧ ∀ k,
        err (stackWord (sourceRun M c₀ t) k) (stackRead (carrier place) (stackSlot place) s.hidden k) ≤
          8*ε+g*(1-(1/2:ℝ)^t) ∧
        |stackRead (carrier place) (stackSlot place) s.hidden k - Stack.encode (stackWord (sourceRun M c₀ t) k)| ≤ γ) ∧
    (∀ t, (3/32:ℝ) ≤ (feedbackFrom runRow initial t).hidden (.inl acceptSlot) ↔
      referenceAccepts M c₀ A t) := by
  let word t := stackWord (sourceRun M c₀ t)
  let read t := stackRead (carrier place) (stackSlot place) (feedbackFrom runRow initial t).hidden
  have hR : 0 ≤ (Machine.radius m : ℝ) := by
    rw [Machine.radius_eq]
    linarith [Stack.base_pos m, Nat.cast_nonneg (α := ℝ) m]
  let charge t := Budget.targetNoise (Stack.base m)
    (4*(1+(Machine.radius m : ℝ))*(1+W*H)) (4*(1+(Machine.radius m : ℝ))*(W*H₀)) ε a n I t
  have step t (hf : frame t (feedbackFrom runRow initial t))
      (hs : ∀ k, err (word t k) (read t k) ≤ γ) :
      frame (t+1) (feedbackFrom runRow initial (t+1)) ∧ ∀ k,
        |read (t+1) k - approxBranch (operations M (sourceRun M c₀ t) k) (word t k) (read t k)| ≤ charge t := by
    obtain ⟨hnext, hhist, hsmall, hround, v, b, hb, hready, hquiet, hentry, hgain, hstable⟩ :=
      localRow t hf hs
    have hnear k := ((absolute_le_weighted (word t k) (read t k)).trans (hs k)).trans hmargin
    have hn := rounded_selected_row L place M (sourceRun M c₀ t) hp eps K scalar heps hk runRow
      (feedbackFrom runRow initial t) hhist v hb hready hquiet hentry hnear hgain _ _
      (Budget.dyadic_nonneg _)
      (comparisonOutputError_nonneg a n I t (Stack.base_pos m) hW hH hH₀ hε)
      hsmall hround hstable
    exact ⟨hnext, fun k => (hn.2 k).trans (scaled_row_noise a n I t hW hH hR)⟩
  have h := framed_online word read (fun t => operations M (sourceRun M c₀ t)) (fun t _ => charge t)
    (fun t => frame t (feedbackFrom runRow initial t)) (8*ε) g (1/2) γ hγ hg (by norm_num)
    hcap start hinit (fun t => step_stack_ops M (sourceRun M c₀ t)) step
    (fun t k => charges t _ hI (by
      have hr := source_stack_length M c₀ n hlen (t+1) k
      change (word (t+1) k).length ≤ _
      dsimp only [word]
      omega))
  refine ⟨h, ?_⟩
  intro t
  obtain ⟨hyes, hno⟩ := gapAtFrame t _ (h t).1
  exact threshold_iff (by norm_num) (by norm_num) hyes hno

end Coconut.NoPEPostloadRoundedRun.NativeTarget

namespace Coconut.NoPEPostloadRoundedRun.Cleanup

open FiniteCircuit
open scoped BigOperators
noncomputable section

abbrev Coord (p : ℕ) := Fin p ⊕ Fin p

private def channels (p r : ℕ) :
    Hidden p (r + (p+p) + (p+p)) ≃ Hidden p r ⊕ (Coord p ⊕ Coord p) :=
  let first : Fin (r+(p+p)) ≃ Fin r ⊕ Coord p :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm)
  let extra : Fin (r+(p+p)+(p+p)) ≃ Fin r ⊕ (Coord p ⊕ Coord p) :=
    (finSumFinEquiv.symm.trans (Equiv.sumCongr first finSumFinEquiv.symm)).trans
      (Equiv.sumAssoc _ _ _)
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.sumCongr (Equiv.refl _) extra).trans
    (Equiv.sumAssoc _ _ _).symm)).trans (Equiv.sumAssoc _ _ _).symm

private def w1 {p H d r : ℕ} (B : AttentionBlock.Parameters p H d r) :
    Matrix (Hidden p (r + (p+p) + (p+p))) (Coord p) ℚ := fun i =>
  match channels p r i with
  | .inl j => B.W1 j
  | .inr (.inl j) => basis j
  | .inr (.inr j) => -basis j

private def bias1 {p H d r : ℕ} (B : AttentionBlock.Parameters p H d r)
    (i : Hidden p (r + (p+p) + (p+p))) : ℚ :=
  match channels p r i with
  | .inl j => B.b1 j
  | .inr _ => 0

private def w2 {p H d r : ℕ} (B : AttentionBlock.Parameters p H d r) (P : Matrix (Coord p) (Coord p) ℚ) :
    Matrix (Coord p) (Hidden p (r + (p+p) + (p+p))) ℚ := fun i j =>
  match channels p r j with
  | .inl k => ∑ l, P i l * B.W2 l k
  | .inr (.inl k) => P i k - basis i k
  | .inr (.inr k) => -(P i k - basis i k)

/-- Fuse a rational map of the full residual into the physical FFN.
The added ReLU channels represent each signed incoming coordinate and
implement the correction needed despite the residual connection. -/
def fuse {p H d r : ℕ} (B : AttentionBlock.Parameters p H d r)
    (P : Matrix (Coord p) (Coord p) ℚ) :
    AttentionBlock.Parameters p H d (r + (p+p) + (p+p)) where
  physical_pos := B.physical_pos
  head_count_pos := B.head_count_pos
  eps := B.eps
  eps_pos := B.eps_pos
  heads := B.heads
  WO := B.WO
  bO := B.bO
  W1 := w1 B
  b1 := bias1 B
  W2 := w2 B P
  b2 i := ∑ j, P i j * B.b2 j

private theorem reindexed_activation {p H d r : ℕ} (B : AttentionBlock.Parameters p H d r)
    (x : Phys p) (k : Hidden p r ⊕ (Coord p ⊕ Coord p)) :
    relu (qmul (w1 B) x ((channels p r).symm k) + (bias1 B ((channels p r).symm k) : ℝ)) =
      match k with
      | .inl j => relu (qmul B.W1 x j + (B.b1 j : ℝ))
      | .inr (.inl j) => relu (x j)
      | .inr (.inr j) => relu (-x j) := by
  rcases k with j | (j | j)
  · simp [qmul, w1, bias1]
  · change relu (dot (w1 B ((channels p r).symm (.inr (.inl j)))) x + _) = _
    simp [w1, bias1]
  · change relu (dot (w1 B ((channels p r).symm (.inr (.inr j)))) x + _) = _
    simp [w1, bias1]

theorem fuse_residual {p H d r : ℕ} (B : AttentionBlock.Parameters p H d r)
    (P : Matrix (Coord p) (Coord p) ℚ) (x : Phys p) :
    x + AttentionBlock.feedForward (fuse B P) x =
      qmul P (x + AttentionBlock.feedForward B x) := by
  funext i
  let z j := relu (qmul B.W1 x j + (B.b1 j : ℝ))
  have weights :
      (∑ j, ((w2 B P i j : ℚ) : ℝ) *
        relu (qmul (w1 B) x j + (bias1 B j : ℝ))) =
      (∑ k, ((∑ l, P i l * B.W2 l k : ℚ) : ℝ) * z k) +
      ((∑ j, ((P i j - basis i j : ℚ) : ℝ) * relu (x j)) +
        ∑ j, (↑(-(P i j - basis i j) : ℚ) : ℝ) * relu (-x j)) := by
    rw [← Equiv.sum_comp (channels p r).symm]
    simp only [Fintype.sum_sum_type, reindexed_activation, w2, Equiv.apply_symm_apply, z]
  have oldColumns :
      (∑ k, ((∑ l, P i l * B.W2 l k : ℚ) : ℝ) * z k) =
        ∑ l, (P i l : ℝ) * (∑ k, (B.W2 l k : ℝ) * z k) := by
    push_cast
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have added :
      (∑ j, ((P i j - basis i j : ℚ) : ℝ) * relu (x j)) +
        (∑ j, (↑(-(P i j - basis i j) : ℚ) : ℝ) * relu (-x j)) =
        qmul P x i - x i := by
    have eq (j : Coord p) :
        ((P i j - basis i j : ℚ) : ℝ) * relu (x j) +
        (↑(-(P i j - basis i j) : ℚ) : ℝ) * relu (-x j) =
        ((P i j - basis i j : ℚ) : ℝ) * x j := by
      rw [Rat.cast_neg, neg_mul, ← sub_eq_add_neg, ← mul_sub, relu_sub_neg]
    rw [← Finset.sum_add_distrib]
    simp only [eq]
    simp only [Rat.cast_sub, sub_mul, Finset.sum_sub_distrib]
    change qmul P x i - dot (basis i) x = _
    rw [dot_basis]
  change x i + ((∑ j, ((w2 B P i j : ℚ) : ℝ) * relu (qmul (w1 B) x j + (bias1 B j : ℝ))) +
      ((∑ j, P i j * B.b2 j : ℚ) : ℝ)) = _
  rw [weights, oldColumns, added, qmul_add]
  have hb :
      qmul P (AttentionBlock.feedForward B x) i =
        (∑ l, (P i l : ℝ) * (∑ k, (B.W2 l k : ℝ) * z k)) +
          ((∑ l, P i l * B.b2 l : ℚ) : ℝ) := by
    simp [qmul, AttentionBlock.feedForward, z, mul_add, Finset.sum_add_distrib]
  simp only [Pi.add_apply, hb]
  ring

/-- Physical map that reads only the positive half and returns a centered
pair. A can preserve data, clear scratch, or form a designated readout. -/
def pairMap {p : ℕ} (A : Matrix (Fin p) (Fin p) ℚ) : Matrix (Coord p) (Coord p) ℚ :=
  fun i j => Sum.elim (fun k => Sum.elim (A k) (fun _ => 0) j)
    (fun k => Sum.elim (fun l => -A k l) (fun _ => 0) j) i

theorem pairMap_eval {p : ℕ} (A : Matrix (Fin p) (Fin p) ℚ) (x : Phys p) :
    qmul (pairMap A) x = pair (qmul A (fun i => x (.inl i))) := by
  funext i
  cases i <;> simp [pairMap, qmul, Fintype.sum_sum_type, neg_mul, Finset.sum_neg_distrib]

theorem exact_pair_residual {p H d r : ℕ} (B : AttentionBlock.Parameters p H d r)
    (A : Matrix (Fin p) (Fin p) ℚ) (x : Phys p) :
    x + AttentionBlock.feedForward (fuse B (pairMap A)) x =
      pair (qmul A (fun i => (x + AttentionBlock.feedForward B x) (.inl i))) := by
  rw [fuse_residual, pairMap_eval]

/-- For a normally evaluated reader row the fused layer uses the same
attention input, K/V projections, and birth position. -/
theorem paired_layer_step {p H d r t : ℕ} (B : AttentionBlock.Parameters p H d r)
    (A : Matrix (Fin p) (Fin p) ℚ) (past : AttentionBlock.History H t d) (x : Phys p) :
    let hidden := layerNorm B.eps (x + AttentionBlock.mix B
      (fun h => attention (B.heads h) (past h) x))
    AttentionBlock.step (fuse B (pairMap A)) past x =
      (layerNorm B.eps (pair (qmul A (fun i => (hidden + AttentionBlock.feedForward B hidden) (.inl i)))),
        AttentionBlock.write B past x) := by
  intro hidden
  apply Prod.ext
  · change layerNorm B.eps (hidden + AttentionBlock.feedForward (fuse B (pairMap A)) hidden) = _
    rw [exact_pair_residual]
  · rfl

/-- The positive residual can contain exact one-hot control after its
plateau. The fixed final map reads its accepting sum and keeps only named
state coordinates. -/
def targetMap {p q : ℕ} (acceptSlot : Fin p) (ctrl : Fin q → Fin p)
    (accepting : Finset (Fin q)) (kept : Finset (Fin p)) : Matrix (Fin p) (Fin p) ℚ :=
  fun i => if i = acceptSlot then ∑ j ∈ accepting, basis (ctrl j)
    else if i ∈ kept then basis i else 0

theorem targetMap_accept {p q : ℕ} (acceptSlot : Fin p) (ctrl : Fin q → Fin p)
    (accepting : Finset (Fin q)) (kept : Finset (Fin p)) (u : Vec p) (j : Fin q) (a : ℝ)
    (h : ∀ k, u (ctrl k) = if k = j then a else 0) :
    qmul (targetMap acceptSlot ctrl accepting kept) u acceptSlot = if j ∈ accepting then a else 0 := by
  change dot (targetMap acceptSlot ctrl accepting kept acceptSlot) u = _
  have hs : dot (∑ k ∈ accepting, basis (ctrl k)) u = ∑ k ∈ accepting, u (ctrl k) := by
    calc
      _ = ∑ k ∈ accepting, dot (basis (ctrl k)) u := by
        simp only [dot, Finset.sum_apply, Rat.cast_sum, Finset.sum_mul]
        exact Finset.sum_comm
      _ = _ := by simp
  simp [targetMap, hs, h]

theorem targetMap_kept {p q : ℕ} (acceptSlot : Fin p) (ctrl : Fin q → Fin p)
    (accepting : Finset (Fin q)) (kept : Finset (Fin p)) (u : Vec p) (i : Fin p)
    (hne : i ≠ acceptSlot) (hi : i ∈ kept) :
    qmul (targetMap acceptSlot ctrl accepting kept) u i = u i := by
  change dot (targetMap acceptSlot ctrl accepting kept i) u = _
  simp [targetMap, hne, hi]

theorem targetMap_clear {p q : ℕ} (acceptSlot : Fin p) (ctrl : Fin q → Fin p)
    (accepting : Finset (Fin q)) (kept : Finset (Fin p)) (u : Vec p) (i : Fin p)
    (hne : i ≠ acceptSlot) (hi : i ∉ kept) :
    qmul (targetMap acceptSlot ctrl accepting kept) u i = 0 := by
  change dot (targetMap acceptSlot ctrl accepting kept i) u = _
  simp [targetMap, hne, hi]

/-- Paired residuals divided by the same positive approximation to the
normalization divisor and floored on a common dyadic grid. -/
def floorGrid (bits : ℕ) (x : ℝ) : ℝ :=
  (⌊(2:ℝ)^bits*x⌋ : ℤ) / (2:ℝ)^bits

theorem floorGrid_pair_sum (bits : ℕ) (x : ℝ) :
    |floorGrid bits x + floorGrid bits (-x)| ≤ 1/(2:ℝ)^bits := by
  let z := (2:ℝ)^bits*x
  have hz : (⌊z⌋ : ℝ) + ⌊-z⌋ ≤ 0 := by linarith [Int.floor_le z, Int.floor_le (-z)]
  have hl : -2 < (⌊z⌋ : ℝ) + ⌊-z⌋ := by
    linarith [Int.lt_floor_add_one z, Int.lt_floor_add_one (-z)]
  have hz' : ⌊z⌋ + ⌊-z⌋ ≤ (0 : ℤ) := by exact_mod_cast hz
  have hl' : (-2 : ℤ) < ⌊z⌋ + ⌊-z⌋ := by exact_mod_cast hl
  have hlow : (-1 : ℤ) ≤ ⌊z⌋ + ⌊-z⌋ := by omega
  have hlow' : (-1 : ℝ) ≤ (⌊z⌋ : ℝ) + ⌊-z⌋ := by exact_mod_cast hlow
  unfold floorGrid
  rw [mul_neg, ← add_div, abs_div, abs_of_pos (by positivity : 0 < (2:ℝ)^bits)]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨hlow', by linarith⟩) (by positivity)

theorem floorGrid_record {p : ℕ} (bits : ℕ) (v : Vec p) (divisor : ℝ) :
    let y i := floorGrid bits (pair v i / divisor)
    let c := pair (fun i => y (.inl i))
    ∀ i, |y i - c i| ≤ 1/(2:ℝ)^bits := by
  intro y c i
  cases i with
  | inl i => simp [c]
  | inr i =>
    change |floorGrid bits (-v i/divisor) - (-floorGrid bits (v i/divisor))| ≤ _
    rw [neg_div, sub_neg_eq_add, add_comm]
    exact floorGrid_pair_sum bits (v i/divisor)

theorem floorGrid_accept {p : ℕ} (bits : ℕ) (v : Vec p) (divisor : ℝ)
    (h acc : Fin p) (accepted : Prop) [Decidable accepted]
    (hbit : v acc = if accepted then v h else 0) :
    floorGrid bits (v acc/divisor) =
      if accepted then floorGrid bits (v h/divisor) else 0 := by
  by_cases hb : accepted <;> simp [hbit, hb, floorGrid]

/-- Given the actual plateau values in the positive residual, the fused
matrix and one shared divisor commit the exact stored Boolean and zeros.
The pairing error of the complete stored vector is at most one grid unit. -/
theorem fused_commit_store {p H d r q : ℕ} (B : AttentionBlock.Parameters p H d r)
    (acceptSlot carrier : Fin p) (ctrl : Fin q → Fin p)
    (accepting : Finset (Fin q)) (kept : Finset (Fin p)) (j : Fin q)
    (hca : carrier ≠ acceptSlot) (hkeep : carrier ∈ kept)
    (x : Phys p) (bits : ℕ) (divisor : ℝ)
    (plateau : ∀ k, let u := x + AttentionBlock.feedForward B x
      u (.inl (ctrl k)) = if k = j then u (.inl carrier) else 0) :
    let P := pairMap (targetMap acceptSlot ctrl accepting kept)
    let residual := x + AttentionBlock.feedForward (fuse B P) x
    let stored i := floorGrid bits (residual i / divisor)
    stored (.inl acceptSlot) = (if j ∈ accepting then stored (.inl carrier) else 0) ∧
      (∀ i, i ≠ acceptSlot → i ∉ kept → stored (.inl i) = 0 ∧ stored (.inr i) = 0) ∧
      (∀ i, |stored i - pair (fun v => stored (.inl v)) i| ≤ 1/(2:ℝ)^bits) := by
  intro P residual stored
  let u i := (x + AttentionBlock.feedForward B x) (.inl i)
  let v := qmul (targetMap acceptSlot ctrl accepting kept) u
  have hres : residual = pair v :=
    exact_pair_residual B (targetMap acceptSlot ctrl accepting kept) x
  have hv : v carrier = u carrier := targetMap_kept acceptSlot ctrl accepting kept u carrier hca hkeep
  have hb : v acceptSlot = if j ∈ accepting then v carrier else 0 := by
    exact (targetMap_accept acceptSlot ctrl accepting kept u j (u carrier) plateau).trans
      (congrArg (fun z => if j ∈ accepting then z else 0) hv.symm)
  refine ⟨?_, ?_, ?_⟩
  · change floorGrid bits (residual (.inl acceptSlot) / divisor) =
      if j ∈ accepting then floorGrid bits (residual (.inl carrier) / divisor) else 0
    rw [hres, pair_inl, pair_inl]
    exact floorGrid_accept bits v divisor carrier acceptSlot (j ∈ accepting) hb
  · intro i hne hin
    have hv : v i = 0 := targetMap_clear acceptSlot ctrl accepting kept u i hne hin
    change floorGrid bits (residual (.inl i) / divisor) = 0 ∧
      floorGrid bits (residual (.inr i) / divisor) = 0
    simp [hres, hv, floorGrid]
  · intro i
    have heq (k : Coord p) : stored k = floorGrid bits (pair v k / divisor) := by
      change floorGrid bits (residual k / divisor) = _
      rw [hres]
    simpa only [heq] using floorGrid_record bits v divisor i

end
end Coconut.NoPEPostloadRoundedRun.Cleanup

namespace Coconut.NoPEPostloadRoundedRun.A7Platform

open scoped BigOperators

noncomputable section

/-- The carrier-relative control correction of §A.7, p.43. -/
def R (h x : ℝ) : ℝ := relu (2*x-h/2) - relu (2*x-3*h/2)

/-- The control-sum gate of §A.7, p.43. The second input is the sum of
the proposed controls, prior to applying `R`. -/
def D (y T : ℝ) : ℝ := relu (y-8*T) - relu (-y-8*T)

theorem R_zero {h x : ℝ} (hh : 0 ≤ h) (hx : x ≤ h/4) :
    R h x = 0 := by
  unfold R
  rw [relu_of_nonpos (by linarith), relu_of_nonpos (by linarith)]
  ring

theorem R_zero_of_nonneg {h : ℝ} (hh : 0 ≤ h) : R h 0 = 0 :=
  R_zero hh (by positivity)

theorem R_one {h x : ℝ} (hh : 0 ≤ h) (hx : 3*h/4 ≤ x) :
    R h x = h := by
  unfold R
  rw [relu_of_nonneg (by linarith), relu_of_nonneg (by linarith)]
  ring

theorem D_loading (y : ℝ) : D y 0 = y := by
  simpa only [D, mul_zero, sub_zero] using relu_sub_neg y

theorem D_target {h y T : ℝ} (hh : 0 < h) (hT : h/2 < T)
    (hy : |y| < 2*h) : D y T = 0 := by
  obtain ⟨hl, hu⟩ := abs_lt.mp hy
  unfold D
  rw [relu_of_nonpos (by linarith), relu_of_nonpos (by linarith)]
  ring

def control {q : ℕ} (h : ℝ) (state j : Fin q) : ℝ :=
  if j = state then h else 0

theorem R_one_hot {q : ℕ} {h : ℝ} (hh : 0 < h) (state : Fin q)
    (χ : Fin q → ℝ) (near : ∀ j, |χ j - control h state j| ≤ h/8) :
    ∀ j, R h (χ j) = control h state j := by
  intro j
  obtain ⟨hl, hu⟩ := abs_le.mp (near j)
  by_cases hj : j = state
  · simp only [control, if_pos hj] at hl ⊢
    exact R_one hh.le (by linarith)
  · simp only [control, if_neg hj] at hu ⊢
    exact R_zero hh.le (by linarith)

theorem accept_sum {q : ℕ} {h : ℝ} (state : Fin q) (χ : Fin q → ℝ)
    (accepting : Finset (Fin q)) (platform : ∀ j, R h (χ j) = control h state j) :
    (∑ j ∈ accepting, R h (χ j)) = if state ∈ accepting then h else 0 := by
  simp [platform, control]

private theorem shift_carrier {x h c e b : ℝ} (hb : b = 0 ∨ b = 1)
    (hc : |h-c| ≤ e) (hx : |x-b*c| ≤ e) (he : 0 ≤ e) :
    |x-b*h| ≤ 2*e := by
  rcases hb with rfl | rfl
  · simp only [zero_mul, sub_zero] at hx ⊢
    linarith
  · simp only [one_mul] at hx ⊢
    rw [show x-h = (x-c)-(h-c) by ring]
    linarith [(abs_sub (x-c) (h-c)).trans (add_le_add hx hc)]

/-- Uniform coordinate closeness to an exact reference carrier and one-hot
control guarantees both the coordinate platforms and the uncorrected control
sum condition. The reference carrier is positive and the actual carrier is
read from the same proposed commit as the controls. -/
theorem target_control_neighborhood {q : ℕ} {c h e : ℝ} (state : Fin q)
    (χ : Fin q → ℝ) (hc : 0 < c) (he : 0 ≤ e)
    (small : e*((q:ℝ)+1) ≤ c/32)
    (carrierClose : |h-c| ≤ e)
    (controlClose : ∀ j, |χ j-control c state j| ≤ e) :
    0 < h ∧ h/2 < ∑ j, χ j ∧ ∀ j, |χ j-control h state j| ≤ h/8 := by
  obtain ⟨hcL,hcU⟩ := abs_le.mp carrierClose
  have hqe : 0 ≤ (q:ℝ)*e := mul_nonneg (Nat.cast_nonneg q) he
  have heSmall : e ≤ c/32 := by nlinarith only [small,hqe]
  have hh : 0 < h := by linarith
  refine ⟨hh, ?_, ?_⟩
  · have hs : (∑ j : Fin q, (control c state j-e)) ≤ ∑ j, χ j := by
      apply Finset.sum_le_sum
      intro j _
      linarith [(abs_le.mp (controlClose j)).1]
    simp [Finset.sum_sub_distrib, control] at hs
    linarith only [hs, small, hcU, hc, he]
  · intro j
    by_cases hj : j=state
    · have hjc : |χ j-1*c| ≤ e := by simpa [control, hj] using controlClose j
      have hr := shift_carrier (x:=χ j) (b:=1) (Or.inr rfl) carrierClose hjc he
      simp only [control, if_pos hj, one_mul] at hr ⊢
      linarith
    · have hz := controlClose j
      simp only [control, if_neg hj] at hz ⊢
      linarith [hz]

/-- The full cleanup preconditions in A.7 follow from one coordinatewise
error bound around the legal commit. The fixed bits include the NoPE
initialization flag, with value one, and the cleared work fields, with zero. -/
theorem target_platform {q : ℕ} {ι : Type*} {c h e : ℝ} (state : Fin q)
    (χ : Fin q → ℝ) (accepting : Finset (Fin q)) (w b : ι → ℝ)
    (hc : 0 < c) (he : 0 ≤ e) (small : e*((q:ℝ)+1) ≤ c/32)
    (carrierClose : |h-c| ≤ e)
    (controlClose : ∀ j, |χ j-control c state j| ≤ e)
    (bits : ∀ j, b j = 0 ∨ b j = 1) (workClose : ∀ j, |w j-b j*c| ≤ e) :
    let T := ∑ j, χ j
    0 < h ∧ h/2 < T ∧
      (∀ j, R h (χ j) = control h state j) ∧
      (∑ j ∈ accepting, R h (χ j)) = (if state ∈ accepting then h else 0) ∧
      (∀ j, b j*h + D (w j-b j*h) T = b j*h) := by
  intro T
  obtain ⟨hh,hT,hn⟩ := target_control_neighborhood state χ hc he small carrierClose controlClose
  have platform := R_one_hot hh state χ hn
  refine ⟨hh,hT,platform,accept_sum state χ accepting platform,fun j => ?_⟩
  have bound := shift_carrier (bits j) carrierClose (workClose j) he
  have hqe : 0 ≤ (q:ℝ)*e := mul_nonneg (Nat.cast_nonneg q) he
  have heSmall : e ≤ c/32 := by nlinarith only [small,hqe]
  have hl := (abs_le.mp carrierClose).1
  have hj : |w j-b j*h| < 2*h := by linarith
  rw [D_target hh hT hj, add_zero]

end
end Coconut.NoPEPostloadRoundedRun.A7Platform

namespace Coconut.NoPEPostloadRoundedRun.A7Half

open scoped BigOperators

noncomputable section

/-- The physical half-difference in A.7, formed before the last normalization. -/
def half {p : ℕ} (z : Phys p) (i : Fin p) : ℝ :=
  (z (.inl i) - z (.inr i)) / 2

/-- The fixed rational matrix (U_{\pm}=[I,-I]/2) of A.7. -/
def halfMatrix (p : ℕ) : Matrix (Fin p) (Fin p ⊕ Fin p) ℚ :=
  fun i j => Sum.elim (fun k => if k = i then 1/2 else 0)
    (fun k => if k = i then -1/2 else 0) j

theorem halfMatrix_eval {p : ℕ} (z : Phys p) : qmul (halfMatrix p) z = half z := by
  classical
  funext i
  simp only [qmul, halfMatrix, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  simp only [apply_ite (fun v : ℚ => (v : ℝ)), Rat.cast_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  push_cast
  unfold half
  ring

@[simp] theorem half_pair {p : ℕ} (v : Vec p) : half (pair v) = v := by
  funext i
  simp only [half, pair_inl, pair_inr]
  ring

theorem half_smul {p : ℕ} (a : ℝ) (z : Phys p) : half (a • z) = a • half z := by
  funext i
  simp only [half, Pi.smul_apply, smul_eq_mul]
  ring

theorem half_pair_smul {p : ℕ} (a : ℝ) (v : Vec p) : half (a • pair v) = a • v := by
  rw [half_smul, half_pair]

theorem half_of_coordinate_error {p : ℕ} (z : Phys p) (v : Vec p) (e : ℝ)
    (herr : ∀ i, |z i - pair v i| ≤ e) (i : Fin p) :
    |half z i - v i| ≤ e := by
  have hp := herr (.inl i)
  have hm := herr (.inr i)
  simp only [pair_inl] at hp
  simp only [pair_inr] at hm
  have h := abs_sub (z (.inl i) - v i) (z (.inr i) - -v i)
  rw [show half z i - v i = ((z (.inl i) - v i) - (z (.inr i) - -v i)) / 2 by
    unfold half; ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by norm_num)]
  exact h.trans (by linarith)

theorem half_positive_error {p : ℕ} (y : Phys p) (j : Fin p) :
    |half y j - y (.inl j)| = |y (.inl j) + y (.inr j)| / 2 := by
  rw [show half y j - y (.inl j) = -(y (.inl j) + y (.inr j)) / 2 by
    unfold half; ring, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem half_pair_error {p : ℕ} (y : Phys p) (η : ℝ)
    (hsum : ∀ j, |y (.inl j) + y (.inr j)| ≤ η) (i : Fin p ⊕ Fin p) :
    |pair (half y) i - y i| ≤ η/2 := by
  rcases i with j | j
  · rw [pair_inl, half_positive_error]
    exact div_le_div_of_nonneg_right (hsum j) (by norm_num)
  · rw [pair_inr, show -half y j - y (.inr j) = half y j - y (.inl j) by unfold half; ring,
      half_positive_error]
    exact div_le_div_of_nonneg_right (hsum j) (by norm_num)

/-- If the two signs are written on the same floor grid after one common
divisor, their pair sum is at most one persistent grid unit. -/
theorem floor_pair_sum {p : ℕ} (bits : ℕ) (v : Vec p) (divisor : ℝ) (j : Fin p) :
    let y i := Cleanup.floorGrid bits (pair v i / divisor)
    |y (.inl j) + y (.inr j)| ≤ 1/(2:ℝ)^bits := by
  dsimp only [pair_inl, pair_inr]
  rw [neg_div]
  exact Cleanup.floorGrid_pair_sum bits (v j / divisor)

/-- The half-difference used by the FFN and the stored positive coordinate
used by K differ by at most half a grid unit. -/
theorem floor_half_error {p : ℕ} (bits : ℕ) (v : Vec p) (divisor : ℝ) (j : Fin p) :
    let y i := Cleanup.floorGrid bits (pair v i / divisor)
    |half y j - y (.inl j)| ≤ (1/(2:ℝ)^bits)/2 := by
  intro y
  rw [half_positive_error]
  exact div_le_div_of_nonneg_right (floor_pair_sum bits v divisor j) (by norm_num)

theorem half_carrier_lower {p : ℕ} (y : Phys p) (h : Fin p) (η : ℝ)
    (hc : 1/4 ≤ y (.inl h)) (hη : η ≤ 1/4)
    (hsum : |y (.inl h) + y (.inr h)| ≤ η) :
    1/8 ≤ half y h := by
  have hcarrier := div_le_div_of_nonneg_right hsum (by norm_num : (0 : ℝ) ≤ 2)
  rw [← half_positive_error] at hcarrier
  linarith only [(abs_le.mp hcarrier).1, hc, hη]

/-- Row-local comparison of the stack ratio read in K with the half-difference
ratio entering the physical FFN. Both carrier bounds come from the same
stored row. -/
theorem half_ratio_error {p : ℕ} (y : Phys p) (h j : Fin p) (η R : ℝ)
    (hη : 0 ≤ η) (hη' : η ≤ 1/4) (hR : 0 ≤ R) (hc : 1/4 ≤ y (.inl h))
    (hsum : ∀ k, |y (.inl k) + y (.inr k)| ≤ η)
    (hread : |y (.inl j) / y (.inl h)| ≤ R) :
    |half y j / half y h - y (.inl j) / y (.inl h)| ≤ 4*(1+R)*η := by
  have hhalf := half_carrier_lower y h η hc hη' (hsum h)
  have hcarrier : 1/4 ≤ 2*half y h := by linarith only [hhalf]
  have hcoord (k : Fin p) : |2*half y k - 2*y (.inl k)| ≤ η := by
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), half_positive_error]
    linarith only [hsum k]
  have hy : y (.inl h) ≠ 0 := by linarith only [hc]
  have hexact : 2*y (.inl j) = (2*y (.inl h)) * (y (.inl j) / y (.inl h)) := by
    field_simp [hy]
  have hb := read_error hcarrier hη hR (hcoord j) (hcoord h) hexact hread
  rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)] at hb
  exact hb

/-- The grid estimate suffices to compare the two ratio conventions on a
single persisted row. -/
theorem floor_half_ratio_error {p : ℕ} (bits : ℕ) (v : Vec p) (divisor : ℝ)
    (h j : Fin p) (R : ℝ) (hR : 0 ≤ R) (hbits : 1/(2:ℝ)^bits ≤ 1/4) :
    let y k := Cleanup.floorGrid bits (pair v k / divisor)
    1/4 ≤ y (.inl h) → |y (.inl j) / y (.inl h)| ≤ R →
    |half y j / half y h - y (.inl j) / y (.inl h)| ≤
      4*(1+R)*(1/(2:ℝ)^bits) := by
  intro y hc hread
  exact half_ratio_error y h j _ R (by positivity) hbits hR hc
    (floor_pair_sum bits v divisor) hread

end
end Coconut.NoPEPostloadRoundedRun.A7Half

namespace Coconut.NoPEPostloadRoundedRun.A7

open FiniteCircuit
open scoped BigOperators
noncomputable section

abbrev Coord (p : ℕ) := Fin p ⊕ Fin p

/-- Row composition with the physical projection U± in Appendix A.7,
p. 44, “Pairing the final residual on every input”. -/
def pullHalf {p : ℕ} (a : Fin p → ℚ) : Coord p → ℚ :=
  Sum.elim (fun i => a i / 2) (fun i => -(a i / 2))

theorem pullHalf_eval {p : ℕ} (a : Fin p → ℚ) (z : Phys p) :
    dot (pullHalf a) z = dot a (A7Half.half z) := by
  simp only [dot, pullHalf, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat, A7Half.half, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

private def physicalNeurons (p r : ℕ) :
    Hidden p ((p+p)+r) ≃ Coord p ⊕ (Coord p ⊕ Fin r) :=
  (Equiv.sumAssoc (Fin p) (Fin p) (Fin ((p+p)+r))).symm.trans
    (Equiv.sumCongr (Equiv.refl _) (finSumFinEquiv.symm.trans
      (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _))))

private def pairedRows {p u : ℕ} (K : ℚ) (A : Matrix (Fin p) (Fin u) ℚ) :
    Matrix (Coord p) (Fin u) ℚ :=
  Sum.elim (fun i => K • A i) (fun i => (-K) • A i)

private def w1 {p r : ℕ} (g : Groups.Group p r) :
    Matrix (Hidden p ((p+p)+r)) (Coord p) ℚ := fun i =>
  match physicalNeurons p r i with
  | .inl j => basis j
  | .inr (.inl j) => -basis j
  | .inr (.inr j) => pullHalf (g.C j)

private def w2 {p r : ℕ} (K : ℚ) (g : Groups.Group p r) :
    Matrix (Coord p) (Hidden p ((p+p)+r)) ℚ := fun i j =>
  let L := pullHalf (pairedRows K g.A i) - basis i
  match physicalNeurons p r j with
  | .inl k => L k
  | .inr (.inl k) => -L k
  | .inr (.inr k) => pairedRows K g.D i k

/-- Appendix A.7's zero-bias terminal FFN. The attention parameters of the
template supply the real first sublayer and its K/V write. The width is
4p+r for an r-neuron half-vector map. -/
def terminal {p H d r old : ℕ} (B : AttentionBlock.Parameters p H d old)
    (K : ℚ) (g : Groups.Group p r) : AttentionBlock.Parameters p H d ((p+p)+r) where
  physical_pos := B.physical_pos
  head_count_pos := B.head_count_pos
  eps := B.eps
  eps_pos := B.eps_pos
  heads := B.heads
  WO := B.WO
  bO := B.bO
  W1 := w1 g
  b1 := 0
  W2 := w2 K g
  b2 := 0

private theorem reluW1 {p r : ℕ} (g : Groups.Group p r) (z : Phys p)
    (j : Coord p ⊕ (Coord p ⊕ Fin r)) :
    relu (qmul (w1 g) z ((physicalNeurons p r).symm j)) =
    match j with
    | .inl k => relu (z k)
    | .inr (.inl k) => relu (-z k)
      | .inr (.inr k) => relu (dot (g.C k) (A7Half.half z)) := by
  change relu (dot (w1 g ((physicalNeurons p r).symm j)) z) = _
  rcases j with k | (k | k) <;> simp [w1, pullHalf_eval]

/-- Exact residual equality of the matrices printed on p. 44. The result
is paired even when the two input halves were rounded separately. -/
theorem terminal_residual {p H d r old : ℕ} (B : AttentionBlock.Parameters p H d old)
    (K : ℚ) (g : Groups.Group p r) (z : Phys p) :
    z + AttentionBlock.feedForward (terminal B K g) z =
      (K : ℝ) • pair (Groups.eval g (A7Half.half z)) := by
  funext i
  let L := pullHalf (pairedRows K g.A i) - basis i
  let a := A7Half.half z
  let c j := relu (dot (g.C j) a)
  have hsum :
      (∑ j, (w2 K g i j : ℝ) * relu (qmul (w1 g) z j)) =
        (∑ j, (L j : ℝ) * relu (z j)) + (∑ j, ((-L j : ℚ) : ℝ) * relu (-z j)) +
          ∑ j, (pairedRows K g.D i j : ℝ) * c j := by
    rw [← (physicalNeurons p r).symm.sum_comp]
    simp only [Fintype.sum_sum_type, reluW1, w2, Equiv.apply_symm_apply, L, a, c]
    ring
  have hlin :
      (∑ j, (L j : ℝ) * relu (z j)) + (∑ j, ((-L j : ℚ) : ℝ) * relu (-z j)) = dot L z := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [Rat.cast_neg, neg_mul, ← sub_eq_add_neg, ← mul_sub, relu_sub_neg]
  have hff :
      z i + AttentionBlock.feedForward (terminal B K g) z i =
        dot (pairedRows K g.A i) a + dot (pairedRows K g.D i) c := by
    simp only [AttentionBlock.feedForward, terminal, Pi.add_apply, Pi.zero_apply, Rat.cast_zero,
      add_zero, qmul]
    change z i + (∑ j, (w2 K g i j : ℝ) * relu (qmul (w1 g) z j)) = _
    rw [hsum, hlin, show dot L z = dot (pairedRows K g.A i) a - z i by
      simp [L, a, pullHalf_eval]]
    change z i + (dot (pairedRows K g.A i) a - z i + dot (pairedRows K g.D i) c) = _
    ring
  rw [Pi.add_apply, hff]
  rcases i with j | j
  · simp only [pairedRows, Sum.elim_inl, dot_smul, Pi.smul_apply, smul_eq_mul, pair_inl]
    change _ = (K : ℝ) * (dot (g.A j) a + dot (g.D j) c)
    ring
  · simp only [pairedRows, Sum.elim_inr, dot_smul, Pi.smul_apply, smul_eq_mul, pair_inr, Rat.cast_neg]
    change _ = (K : ℝ) * -(dot (g.A j) a + dot (g.D j) c)
    ring

/-- Same attention sublayer and actual historical write, ending in the
paired formula, with no equality assumed between the input halves. -/
theorem terminal_step {p H d r old t : ℕ} (B : AttentionBlock.Parameters p H d old)
    (K : ℚ) (g : Groups.Group p r) (hist : AttentionBlock.History H t d) (x : Phys p) :
    let z := layerNorm B.eps (x + AttentionBlock.mix B
      (fun h => attention (B.heads h) (hist h) x))
    AttentionBlock.step (terminal B K g) hist x =
      (layerNorm B.eps ((K : ℝ) • pair (Groups.eval g (A7Half.half z))),
        AttentionBlock.write B hist x) := by
  intro z
  apply Prod.ext
  · change layerNorm B.eps (z + AttentionBlock.feedForward (terminal B K g) z) = _
    rw [terminal_residual]
  · rfl

end
end Coconut.NoPEPostloadRoundedRun.A7

namespace Coconut.NoPEPostloadRoundedRun.A7

open FiniteCircuit A7Platform
open scoped BigOperators
noncomputable section

inductive Slot (q s : ℕ) where
  | carrier | left | right | control (j : Fin q) | accept | other (j : Fin s)
  deriving DecidableEq, Fintype

/-- Every half-coordinate has one role. The retained NoPE initialization
flag is one of the other coordinates. -/
structure Layout (p q s : ℕ) where
  slot : Slot q s ≃ Fin p
  initFlag : Fin s

def fixedBit {p q s : ℕ} (L : Layout p q s) (j : Fin s) : ℚ :=
  if j = L.initFlag then 1 else 0

abbrev Key (q s : ℕ) := (Fin q ⊕ Fin s) × Bool
abbrev Gates (q s : ℕ) := Fintype.card (Key q s)

private def gateIndex (q s : ℕ) : Key q s ≃ Fin (Gates q s) := Fintype.equivFin _

private def totalRow {p q s : ℕ} (L : Layout p q s) : Fin p → ℚ :=
  ∑ k : Fin q, basis (L.slot (.control k))

private def linearRow {p q s : ℕ} (L : Layout p q s) : Slot q s → Fin p → ℚ
  | .carrier => basis (L.slot .carrier)
  | .left => basis (L.slot .left)
  | .right => basis (L.slot .right)
  | .other j => fixedBit L j • basis (L.slot .carrier)
  | .control _ | .accept => 0

private def features {p q s : ℕ} (L : Layout p q s) : Key q s → Fin p → ℚ
  | (.inl j, false) =>
    (2 : ℚ) • basis (L.slot (.control j)) - (1/2 : ℚ) • basis (L.slot .carrier)
  | (.inl j, true) =>
    (2 : ℚ) • basis (L.slot (.control j)) - (3/2 : ℚ) • basis (L.slot .carrier)
  | (.inr j, false) =>
    (basis (L.slot (.other j)) - fixedBit L j • basis (L.slot .carrier)) - (8 : ℚ) • totalRow L
  | (.inr j, true) =>
    -(basis (L.slot (.other j)) - fixedBit L j • basis (L.slot .carrier)) - (8 : ℚ) • totalRow L

private def contrast {q s : ℕ} (j : Fin q ⊕ Fin s) : Key q s → ℚ :=
  basis (j, false) - basis (j, true)

private def combine {q s : ℕ} (A : Finset (Fin q)) : Slot q s → Key q s → ℚ
  | .control j => contrast (.inl j)
  | .accept => ∑ j : Fin q, if j ∈ A then contrast (.inl j) else 0
  | .other j => contrast (.inr j)
  | .carrier | .left | .right => 0

/-- The paper's homogeneous map H as A w + D_* ReLU(C w) with
carrier-relative platforms and the uncorrected control sum T. -/
def cleanup {p q s : ℕ} (L : Layout p q s) (A : Finset (Fin q)) : Groups.Group p (Gates q s) where
  A i := linearRow L (L.slot.symm i)
  C j := features L ((gateIndex q s).symm j)
  D i j := combine A (L.slot.symm i) ((gateIndex q s).symm j)

def controlSum {p q s : ℕ} (L : Layout p q s) (w : Vec p) : ℝ :=
  ∑ j : Fin q, w (L.slot (.control j))

def halfOutput {p q s : ℕ} (L : Layout p q s) (A : Finset (Fin q)) (w : Vec p) :
    Slot q s → ℝ
  | .carrier => w (L.slot .carrier)
  | .left => w (L.slot .left)
  | .right => w (L.slot .right)
  | .control j => R (w (L.slot .carrier)) (w (L.slot (.control j)))
  | .accept => ∑ j ∈ A, R (w (L.slot .carrier)) (w (L.slot (.control j)))
  | .other j => (fixedBit L j : ℝ) * w (L.slot .carrier) +
    D (w (L.slot (.other j)) - (fixedBit L j : ℝ) * w (L.slot .carrier)) (controlSum L w)

private theorem activated_difference {p q s : ℕ} (L : Layout p q s) (w : Vec p)
    (k : Fin q ⊕ Fin s) :
    dot (contrast k) (fun j => relu (dot (features L j) w)) =
      match k with
      | .inl j => R (w (L.slot .carrier)) (w (L.slot (.control j)))
      | .inr j => D (w (L.slot (.other j)) - (fixedBit L j : ℝ) * w (L.slot .carrier))
          (controlSum L w) := by
  rcases k with j | j
  · simp [contrast, features, R, mul_div_assoc]
    congr 1 <;> congr 1 <;> ring
  · simp [contrast, features, D, totalRow, controlSum]

theorem cleanup_eval {p q s : ℕ} (L : Layout p q s) (A : Finset (Fin q)) (w : Vec p)
    (k : Slot q s) : Groups.eval (cleanup L A) w (L.slot k) = halfOutput L A w k := by
  change dot ((cleanup L A).A (L.slot k)) w +
      dot ((cleanup L A).D (L.slot k)) (fun j => relu (dot ((cleanup L A).C j) w)) = _
  simp only [cleanup, Equiv.symm_apply_apply]
  rw [dot_reindex (gateIndex q s) (combine A k) (fun j => relu (dot (features L j) w))]
  cases k with
  | accept =>
    simp only [linearRow, dot_zero, zero_add, combine, dot_sum, halfOutput]
    have h (j : Fin q) :
        dot (if j ∈ A then contrast (.inl j) else 0) (fun k => relu (dot (features L k) w)) =
          if j ∈ A then R (w (L.slot .carrier)) (w (L.slot (.control j))) else 0 := by
      by_cases hj : j ∈ A <;> simp [hj, activated_difference]
    simp only [h]
    rw [← Finset.sum_filter]
    simp
  | carrier | left | right | control _ | other _ =>
    simp [linearRow, combine, halfOutput, activated_difference]

/-- On a reference loading commit the same H is the identity. This covers
zero carrier and arbitrary loader fields, including the initialization bit. -/
theorem cleanup_loading {p q s : ℕ} (L : Layout p q s) (A : Finset (Fin q)) (w : Vec p)
    (hc : 0 ≤ w (L.slot .carrier))
    (hcontrol : ∀ j, w (L.slot (.control j)) = 0) (haccept : w (L.slot .accept) = 0) :
    Groups.eval (cleanup L A) w = w := by
  funext i
  obtain ⟨k, rfl⟩ := L.slot.surjective i
  rw [cleanup_eval]
  have hz : controlSum L w = 0 := by simp [controlSum, hcontrol]
  cases k <;> simp [halfOutput, hcontrol, haccept, hz, R_zero_of_nonneg hc, D_loading]

/-- The target template with the actual carrier and the two actual stack
coordinates, fixing the flags and all cleared coordinates. -/
def targetValues {p q s : ℕ} (L : Layout p q s) (A : Finset (Fin q))
    (state : Fin q) (h left right : ℝ) : Vec p := fun i =>
  match L.slot.symm i with
  | .carrier => h
  | .left => left
  | .right => right
  | .control j => control h state j
  | .accept => if state ∈ A then h else 0
  | .other j => (fixedBit L j : ℝ) * h

/-- The target hypotheses as stated on p. 44, before choosing a
coordinate neighborhood sufficient to establish them. -/
theorem cleanup_target_plateaus {p q s : ℕ} (L : Layout p q s) (A : Finset (Fin q))
    (next : Fin q) (w : Vec p)
    (hh : 0 < w (L.slot .carrier))
    (hT : w (L.slot .carrier)/2 < controlSum L w)
    (hcontrol : ∀ j, |w (L.slot (.control j)) -
      control (w (L.slot .carrier)) next j| ≤ w (L.slot .carrier)/8)
    (hwork : ∀ j, |w (L.slot (.other j))-(fixedBit L j : ℝ)*w (L.slot .carrier)| <
      2*w (L.slot .carrier)) :
    Groups.eval (cleanup L A) w = targetValues L A next (w (L.slot .carrier))
      (w (L.slot .left)) (w (L.slot .right)) := by
  have hχ := R_one_hot hh next (fun j => w (L.slot (.control j))) hcontrol
  have hD (j) := D_target hh hT (hwork j)
  funext i
  obtain ⟨j,rfl⟩ := L.slot.surjective i
  rw [cleanup_eval]
  cases j <;> simp [halfOutput, targetValues, hχ, hD, A7Platform.control]

/-- A strict target neighborhood of the proposed commit suffices. No exact
one-hot equality is assumed for the incoming proposed control. -/
theorem cleanup_target {p q s : ℕ} (L : Layout p q s) (A : Finset (Fin q))
    (next : Fin q) (w : Vec p) {c e : ℝ}
    (hc : 0 < c) (he : 0 ≤ e) (small : e*((q:ℝ)+1) ≤ c/32)
    (hcarrier : |w (L.slot .carrier)-c| ≤ e)
    (hcontrol : ∀ j, |w (L.slot (.control j))-control c next j| ≤ e)
    (hwork : ∀ j, |w (L.slot (.other j))-(fixedBit L j : ℝ)*c| ≤ e) :
    0 < w (L.slot .carrier) ∧
    Groups.eval (cleanup L A) w = targetValues L A next (w (L.slot .carrier))
      (w (L.slot .left)) (w (L.slot .right)) := by
  obtain ⟨hh, _, hχ, hA, hD⟩ := target_platform next (fun j => w (L.slot (.control j))) A
    (fun j => w (L.slot (.other j))) (fun j => (fixedBit L j : ℝ))
    hc he small hcarrier hcontrol (fun j => by by_cases h : j = L.initFlag <;>
      simp [fixedBit, h]) hwork
  refine ⟨hh, ?_⟩
  funext i
  obtain ⟨k,rfl⟩ := L.slot.surjective i
  rw [cleanup_eval]
  cases k <;> simp [halfOutput, targetValues, controlSum, hχ, hD, A7Platform.control]

end
end Coconut.NoPEPostloadRoundedRun.A7

namespace Coconut.NoPEPostloadRoundedRun.A7

open A7Platform
open scoped BigOperators
noncomputable section

private def compose {p j : ℕ} (X : Matrix (Fin j) (Fin p) ℚ)
    (Y : Matrix (Fin p) (Fin p) ℚ) : Matrix (Fin j) (Fin p) ℚ :=
  fun i k => ∑ h, X i h * Y h k

private theorem compose_eval {p j : ℕ} (X : Matrix (Fin j) (Fin p) ℚ)
    (Y : Matrix (Fin p) (Fin p) ℚ) (v : Vec p) :
    qmul (compose X Y) v = qmul X (qmul Y v) := by
  funext i
  simp only [qmul, compose, Rat.cast_sum, Rat.cast_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Compose the source's fixed linear simultaneous commit with the
paper's H before constructing the single terminal FFN. -/
def withCommit {p r : ℕ} (g : Groups.Group p r) (J : Matrix (Fin p) (Fin p) ℚ) :
    Groups.Group p r :=
  ⟨compose g.A J, compose g.C J, g.D⟩

theorem withCommit_eval {p r : ℕ} (g : Groups.Group p r) (J : Matrix (Fin p) (Fin p) ℚ)
    (v : Vec p) : Groups.eval (withCommit g J) v = Groups.eval g (qmul J v) := by
  simp [Groups.eval, source, withCommit, compose_eval]

def proposed {p : ℕ} (J : Matrix (Fin p) (Fin p) ℚ) (z : Phys p) : Vec p :=
  qmul J (A7Half.half z)

/-- Transport an I.2/J.6 bound at the last FFN input into the coordinate
margin of H, using the actual linear commit weights. -/
theorem proposed_error {p : ℕ} (J : Matrix (Fin p) (Fin p) ℚ) (z : Phys p) (v : Vec p)
    (δ : ℝ) (hd : 0 ≤ δ) (close : ∀ i, |z i - pair v i| ≤ δ) (i : Fin p) :
    |proposed J z i - qmul J v i| ≤ (GroupBudget.matrixBudget J : ℝ) * δ := by
  have hx : ScaleBounds.Bounded δ (A7Half.half z - v) :=
    fun j => A7Half.half_of_coordinate_error z v δ close j
  have hlinear : qmul J (A7Half.half z - v) = qmul J (A7Half.half z) - qmul J v := by
    funext j
    simp [qmul, mul_sub, Finset.sum_sub_distrib]
  have h := GroupBudget.matrix_bound J hd (A7Half.half z - v) hx i
  simpa only [hlinear, Pi.sub_apply, proposed] using h

/-- At a reference loading commit the fixed physical FFN returns
K P_mat w before final normalization, preserving the proposed loading
fields rather than clearing them. Its tested phase is χ=ACCEPT=0. -/
theorem terminal_loading {p q s H d old : ℕ} (L : Layout p q s) (A : Finset (Fin q))
    (B : AttentionBlock.Parameters p H d old) (K : ℚ) (J : Matrix (Fin p) (Fin p) ℚ) (z : Phys p)
    (hc : 0 ≤ proposed J z (L.slot .carrier))
    (hχ : ∀ j, proposed J z (L.slot (.control j)) = 0)
    (ha : proposed J z (L.slot .accept) = 0) :
    z + AttentionBlock.feedForward (terminal B K (withCommit (cleanup L A) J)) z =
      (K : ℝ) • pair (proposed J z) := by
  rw [terminal_residual, withCommit_eval, ← proposed, cleanup_loading L A _ hc hχ ha]

/-- The same matrices in target mode. Norm-to-coordinate input estimates
determine the platform neighborhood of the proposed commit. -/
theorem terminal_target {p q s H d old : ℕ} (L : Layout p q s) (A : Finset (Fin q))
    (B : AttentionBlock.Parameters p H d old) (K : ℚ) (J : Matrix (Fin p) (Fin p) ℚ)
    (z : Phys p) (reference : Vec p) (next : Fin q) {c δ : ℝ}
    (hc : 0 < c) (hd : 0 ≤ δ) (hz : ∀ i, |z i - pair reference i| ≤ δ)
    (small : (GroupBudget.matrixBudget J : ℝ)*δ*((q:ℝ)+1) ≤ c/32)
    (hrefCarrier : qmul J reference (L.slot .carrier) = c)
    (hrefControl : ∀ j, qmul J reference (L.slot (.control j)) = control c next j)
    (hrefWork : ∀ j, qmul J reference (L.slot (.other j)) = (fixedBit L j : ℝ)*c) :
    let w := proposed J z
    let v := targetValues L A next (w (L.slot .carrier)) (w (L.slot .left)) (w (L.slot .right))
    0 < w (L.slot .carrier) ∧
      z + AttentionBlock.feedForward (terminal B K (withCommit (cleanup L A) J)) z =
        (K : ℝ) • pair v := by
  intro w v
  have hM : 0 ≤ (GroupBudget.matrixBudget J : ℝ) := by
    exact_mod_cast GroupBudget.matrixBudget_nonneg J
  obtain ⟨hh, hv⟩ := cleanup_target L A next w hc (mul_nonneg hM hd) small
    (by simpa only [hrefCarrier] using proposed_error J z reference δ hd hz (L.slot .carrier))
    (fun j => by simpa only [hrefControl] using proposed_error J z reference δ hd hz (L.slot (.control j)))
    (fun j => by simpa only [hrefWork] using proposed_error J z reference δ hd hz (L.slot (.other j)))
  refine ⟨hh, ?_⟩
  rw [terminal_residual, withCommit_eval]
  exact congrArg (fun v => (K : ℝ) • pair v) hv

/-- Positive-half storage in the target phase. The reconstructed comparison
retains the very same stored carrier and stack coordinates, with the
prescribed state, initialization flag and work fields. -/
theorem store_target {p q s : ℕ} (L : Layout p q s) (A : Finset (Fin q))
    (next : Fin q) (h left right gain div : ℝ) (bits : ℕ) :
    let v := targetValues L A next h left right
    let y i := Cleanup.floorGrid bits (((gain • pair v) i) / div)
    let reconstructed := targetValues L A next
      (y (.inl (L.slot .carrier))) (y (.inl (L.slot .left))) (y (.inl (L.slot .right)))
    (∀ j, y (.inl j) = reconstructed j) ∧
      (∀ i, |y i - pair reconstructed i| ≤ 1/(2:ℝ)^bits) := by
  intro v y reconstructed
  have pos : ∀ j, y (.inl j) = reconstructed j := by
    intro j
    obtain ⟨k,rfl⟩ := L.slot.surjective j
    cases k with
    | carrier | left | right => simp [reconstructed, targetValues]
    | control j =>
      by_cases hj : j = next <;> simp [v, y, reconstructed, targetValues, A7Platform.control, hj, Cleanup.floorGrid]
    | accept =>
      by_cases hj : next ∈ A <;> simp [v, y, reconstructed, targetValues, hj, Cleanup.floorGrid]
    | other j =>
      by_cases hj : j = L.initFlag <;> simp [v, y, reconstructed, targetValues, fixedBit, hj, Cleanup.floorGrid]
  refine ⟨pos, fun i => ?_⟩
  have heq : (fun j => y (.inl j)) = reconstructed := funext pos
  rw [← heq]
  exact (show |y i - pair (fun j => y (.inl j)) i| ≤ _ by
    simpa only [y, ← pair_smul] using Cleanup.floorGrid_record bits (gain • v) div i)

/-- Convert the stored coordinate result into the Euclidean comparison
error r used at the next invocation of the local row lemma in K. The
positive half already matches, so only p squares contribute. -/
theorem stored_comparison_norm {p : ℕ} (y : Phys p) (v : Vec p) (e : ℝ)
    (he : 0 ≤ e) (hp : ∀ i, y (.inl i) = v i)
    (hcoord : ∀ i, |y i - pair v i| ≤ e) :
    Real.sqrt (∑ i, (y i - pair v i)^2) ≤ Real.sqrt (p : ℝ)*e := by
  have hsum : (∑ i, (y i - pair v i)^2) ≤ (p:ℝ)*e^2 := by
    rw [Fintype.sum_sum_type]
    simp only [pair_inl, hp, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0),
      Finset.sum_const_zero, zero_add]
    calc
      _ ≤ ∑ i : Fin p, e^2 := by
        apply Finset.sum_le_sum
        intro i _
        have h := pow_le_pow_left₀ (abs_nonneg (y (.inr i)-pair v (.inr i))) (hcoord (.inr i)) 2
        simpa only [sq_abs] using h
      _ = _ := by simp
  calc
    _ ≤ Real.sqrt ((p:ℝ)*e^2) := Real.sqrt_le_sqrt hsum
    _ = _ := by rw [Real.sqrt_mul (Nat.cast_nonneg p), Real.sqrt_sq he]

/-- Stored numeric-frame consequence used at the next target row in K.
The controls become exact at the actual carrier before the common-divisor
write. The error bound concerns the complete stored record, not the two
stack errors accumulated by the machine. -/
theorem terminal_target_store {p q s H d old : ℕ} (L : Layout p q s) (A : Finset (Fin q))
    (B : AttentionBlock.Parameters p H d old) (K : ℚ) (J : Matrix (Fin p) (Fin p) ℚ)
    (z : Phys p) (reference : Vec p) (next : Fin q) {c δ : ℝ}
    (hc : 0 < c) (hd : 0 ≤ δ) (hz : ∀ i, |z i - pair reference i| ≤ δ)
    (small : (GroupBudget.matrixBudget J : ℝ)*δ*((q:ℝ)+1) ≤ c/32)
    (hrefCarrier : qmul J reference (L.slot .carrier) = c)
    (hrefControl : ∀ j, qmul J reference (L.slot (.control j)) = control c next j)
    (hrefWork : ∀ j, qmul J reference (L.slot (.other j)) = (fixedBit L j : ℝ)*c)
    (bits : ℕ) (div : ℝ) :
    let r := z + AttentionBlock.feedForward (terminal B K (withCommit (cleanup L A) J)) z
    let y i := Cleanup.floorGrid bits (r i / div)
    let reconstructed := targetValues L A next
      (y (.inl (L.slot .carrier))) (y (.inl (L.slot .left))) (y (.inl (L.slot .right)))
    (∀ j, y (.inl j) = reconstructed j) ∧
      (∀ i, |y i - pair reconstructed i| ≤ 1/(2:ℝ)^bits) ∧
      Real.sqrt (∑ i, (y i - pair reconstructed i)^2) ≤
        Real.sqrt (p : ℝ)*(1/(2:ℝ)^bits) := by
  have eq := (terminal_target L A B K J z reference next hc hd hz small
    hrefCarrier hrefControl hrefWork).2
  dsimp only at eq ⊢
  rw [eq]
  obtain ⟨hpos, hdist⟩ := store_target L A next (proposed J z (L.slot .carrier))
    (proposed J z (L.slot .left)) (proposed J z (L.slot .right)) K div bits
  exact ⟨hpos, hdist, stored_comparison_norm _ _ _ (by positivity) hpos hdist⟩

/-- K's next-row comparison bound from the actual last-FFN input estimate.
In J.5 the persistent grid has q_i+c_store bits. Neither a second
normalization nor a fresh stack value enters the reconstructed frame. -/
theorem localRow_next_comparison {p q s H d old : ℕ} (L : Layout p q s) (A : Finset (Fin q))
    (B : AttentionBlock.Parameters p H d old) (K : ℚ) (J : Matrix (Fin p) (Fin p) ℚ)
    (z : Phys p) (reference : Vec p) (next : Fin q)
    (a n i cStore : ℕ) (divisor : ℝ) {c C₂ r : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C₂) (hr : 0 ≤ r)
    (inputError : ∀ j, |z j - pair reference j| ≤ C₂*(r+Budget.rowNoise a n i))
    (small : (GroupBudget.matrixBudget J : ℝ)*(C₂*(r+Budget.rowNoise a n i))*((q:ℝ)+1) ≤ c/32)
    (hrefCarrier : qmul J reference (L.slot .carrier) = c)
    (hrefControl : ∀ j, qmul J reference (L.slot (.control j)) = control c next j)
    (hrefWork : ∀ j, qmul J reference (L.slot (.other j)) = (fixedBit L j : ℝ)*c) :
    let rphys := z + AttentionBlock.feedForward (terminal B K (withCommit (cleanup L A) J)) z
    let y j := Cleanup.floorGrid (Budget.rowBits a n i+cStore) (rphys j/divisor)
    let v := targetValues L A next
      (y (.inl (L.slot .carrier))) (y (.inl (L.slot .left))) (y (.inl (L.slot .right)))
    (∀ j, y (.inl j) = v j) ∧
      y (.inl (L.slot .accept)) = (if next ∈ A then y (.inl (L.slot .carrier)) else 0) ∧
      Real.sqrt (∑ j, (y j - pair v j)^2) ≤ Real.sqrt (p : ℝ)*Budget.rowNoise a n i := by
  intro rphys y v
  have hδ : 0 ≤ C₂*(r+Budget.rowNoise a n i) :=
    mul_nonneg hC (add_nonneg hr (Budget.dyadic_nonneg _))
  obtain ⟨hpos, _, hnorm⟩ := terminal_target_store L A B K J z reference next hc hδ
    inputError small hrefCarrier hrefControl hrefWork (Budget.rowBits a n i+cStore) divisor
  have hround : 1/(2:ℝ)^(Budget.rowBits a n i+cStore) ≤ Budget.rowNoise a n i := by
    rw [← one_pow (Budget.rowBits a n i+cStore), ← div_pow]
    exact Budget.dyadic_antitone (Nat.le_add_right _ _)
  refine ⟨hpos, ?_, hnorm.trans (mul_le_mul_of_nonneg_left hround (Real.sqrt_nonneg _))⟩
  have haccept : v (L.slot .accept) = (if next ∈ A then y (.inl (L.slot .carrier)) else 0) := by
    simp only [v, targetValues, Equiv.symm_apply_apply]
  exact (hpos (L.slot .accept)).trans haccept

end
end Coconut.NoPEPostloadRoundedRun.A7

namespace Coconut.NoPEPostloadRoundedRun.A7

/-! F.9 (pp. 107–108) clears every loading PC. In K the handoff record
may have numerical error; exact zero in the stored PC is not required.
The two-coordinate test below separates an active PC from a handoff even
if the observer knows neither of the exact stacks. -/

noncomputable section

/-- Read the initialization flag, cleared loading fields, control and
acceptance from the *stored* output in the K handoff neighborhood. -/
theorem handoff_readout {p q s : ℕ} (L : Layout p q s) (A : Finset (Fin q))
    (state : Fin q) (left right : ℝ) (y : Phys p) {b e : ℝ}
    (hb : 1/2 ≤ b) (he : e < 1/16)
    (near : ∀ i, |y i - (b • pair (targetValues L A state 1 left right)) i| ≤ e) :
    1/4 ≤ y (.inl (L.slot .carrier)) ∧
    (∀ j, j ≠ L.initFlag → |y (.inl (L.slot (.other j)))| < 1/16) ∧
    1/8 ≤ y (.inl (L.slot (.other L.initFlag))) ∧
    (∀ j, (1/8 ≤ y (.inl (L.slot (.control j))) ↔ j = state)) ∧
    (state ∉ A → y (.inl (L.slot .accept)) < 1/16) ∧
    (state ∈ A → 1/8 ≤ y (.inl (L.slot .accept))) := by
  let v := targetValues L A state 1 left right
  have high (i : Fin p) (hi : v i = 1) : 1/8 ≤ y (.inl i) := by
    have h := near (.inl i)
    change |y (.inl i) - b * v i| ≤ e at h
    rw [hi, mul_one] at h
    linarith only [hb, he, (abs_le.mp h).1]
  have low (i : Fin p) (hi : v i = 0) : |y (.inl i)| < 1/16 := by
    have h := near (.inl i)
    change |y (.inl i) - b * v i| ≤ e at h
    rw [hi, mul_zero, sub_zero] at h
    exact h.trans_lt he
  refine ⟨Entry.carrier_lower _ v y hb (by linarith only [he])
    (by simp [v, targetValues]) near, ?_, high _ (by simp [v, targetValues, fixedBit]),
    ?_, Entry.acceptance_initial _ v y A state hb he ?_ (near _)⟩
  · intro j hj
    exact low _ (by simp [v, targetValues, fixedBit, hj])
  · intro j
    by_cases hj : j = state
    · exact iff_of_true (high _ (by simp [v, targetValues, A7Platform.control, hj])) hj
    · have h := low (L.slot (.control j))
        (by simp [v, targetValues, A7Platform.control, hj])
      exact iff_of_false (by linarith only [(abs_lt.mp h).2]) hj
  · simp [v, targetValues, DecodedMachineHandoff.accepted]

/-- The exact loading row has PC/carrier = 1. Even two independent
coordinate perturbations smaller than 1/16 cannot make it look cleared
while keeping the stored carrier at least 1/4. -/
theorem active_pc_separation {p : ℕ} (h pc : Fin p) (x : Phys p)
    (active : x (.inl pc) / x (.inl h) = 1) :
    x (.inl pc) = x (.inl h) ∧ x (.inl h) ≠ 0 ∧
    ∀ y : Phys p, (∀ i, |y i - x i| < 1/16) →
      1/4 ≤ y (.inl h) → 1/8 < y (.inl pc) := by
  have hn : x (.inl h) ≠ 0 := by
    intro hz
    simp [hz] at active
  have same := (div_eq_one_iff_eq hn).mp active
  refine ⟨same, hn, ?_⟩
  intro y hy hb
  have hp := (abs_lt.mp (hy (.inl pc))).1
  rw [same] at hp
  linarith only [hb, hp, (abs_lt.mp (hy (.inl h))).2]

/-- Disjoint neighborhoods, with only the two relevant wiring equalities.
No assertion about a subsequent row follows from this exclusion. -/
theorem active_pc_not_handoff {p q s : ℕ} (h pc : Fin p) (x : Phys p)
    (active : x (.inl pc) / x (.inl h) = 1)
    (L : Layout p q s) (A : Finset (Fin q)) (state : Fin q)
    (j : Fin s) (hj : j ≠ L.initFlag)
    (carrier : L.slot .carrier = h) (loading : L.slot (.other j) = pc)
    (left right : ℝ) (y : Phys p) {b e : ℝ} (hb : 1/2 ≤ b) (he : e < 1/16)
    (near : ∀ i, |y i - x i| < 1/16) :
    ¬ ∀ i, |y i - (b • pair (targetValues L A state 1 left right)) i| ≤ e := by
  intro target
  have read := handoff_readout L A state left right y hb he target
  have low := read.2.1 j hj
  rw [loading] at low
  have high := (active_pc_separation h pc x active).2.2 y near (carrier ▸ read.1)
  linarith only [high, (abs_lt.mp low).2]

end
end Coconut.NoPEPostloadRoundedRun.A7

namespace Coconut.NoPEPostloadRoundedRun.Reached

open ReturnSlots F4SameRunHornerInit F4SameRunRecordConsumer
open F4FixedFeedbackSchedule
open DivisionConsumer (h)

noncomputable section

/-- Both actual reader histories, and the live loader control at the
adjacent ISSUE and SAVE outputs of the two-symbol run. The inequalities
quantify over all allowed perturbations of these outputs. In particular
neither output supplies F.9, regardless of the two stack values. -/
theorem issue_save_boundary {p : ℕ} (L : ReturnSlots.Layout p) (room : NativeReturnGate.Room L)
    (words : Bool ↪ Fin (nl L).digitalCount) (eps c R : ℚ) (he : 0 < eps)
    (hc : -1 ≤ (c:ℝ) ∧ (c:ℝ) ≤ 1) (hR : NativeReturnGate.firstCycleRadius L room words eps ≤ R)
    (seed : Phys p) (word : Fin 2 → Bool) :
    let K := FixedTransport.gain L eps
    let gs := NativeReturnGate.groups L room words eps R
    let atRet := recordStep p + (1 + TwoDigitLoad.budget p + 1) + NativeFixed.ticks p
    let issueAt := atRet + 1 + ((F5Actual.digits p eps K).length + 2)
    let atRow := FixedTransport.state L eps c he gs seed word
    ∀ (k : ℕ) (pc : Fin 15), (k = issueAt ∧ pc = 5) ∨ (k = issueAt+1 ∧ pc = 6) →
      let row := atRow k
      let i := PrepareSlots.pc (pl L) pc
      row.caches.1 1 = row.caches.1 0 ∧ row.caches.2.1 1 = row.caches.2.1 0 ∧
      row.hidden (.inl i) / row.hidden (.inl (h L)) = 1 ∧
      ∀ y : Phys p, (∀ j, |y j - row.hidden j| < 1/16) →
        1/4 ≤ y (.inl (h L)) → 1/8 < y (.inl i) := by
  intro K gs atRet issueAt atRow k pc choice row i
  have heads := NativeReaders.reached_reader_heads (sl L) eps K c he
    (FixedTransport.tail L eps he gs) seed (FixedTransport.prompt L word) k
  refine ⟨heads.1, heads.2, ?_⟩
  have active : row.hidden (.inl i) / row.hidden (.inl (h L)) = 1 := by
    have rows := NativeReturnGate.raw_issue_to_second_save L room words eps c R he hc hR seed word
    change normalized L (atRow k).hidden (PrepareSlots.pc (pl L) pc) = 1
    rcases choice with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact rows.1
    · exact rows.2.1
  exact ⟨active, (A7.active_pc_separation (h L) i row.hidden active).2.2⟩

end
end Coconut.NoPEPostloadRoundedRun.Reached
