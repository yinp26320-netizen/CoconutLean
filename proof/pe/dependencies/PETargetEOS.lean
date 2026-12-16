import PETargetTail
import PETargetDetect
import PETargetSelect
import PETargetCommit

/-! The three A.7 target dependency groups on the actual EOS INIT row.
The layout hypotheses connect physical slot allocations across groups. -/
namespace CoconutDecember.PETargetEOS

open Matrix A7 PECleanup PEEOSPhase PETargetGroup PETargetTail I4 I10
open scoped BigOperators
variable {p m s n L : ℕ}

structure Wiring (l : Layout p) (m s : ℕ) where
  detector : PETargetDetect.DetectorSlots p m
  selector : PETargetSelect.Slots p s
  rules : Fin s → PETargetCommit.Rule p
  blank : ℕ
  leftDigit : Fin s → Fin (m+1)
  rightDigit : Fin s → Fin (m+1)
  carrier_eq : detector.carrier = l.carrier
  left_eq : detector.stack 0 = l.leftStack
  right_eq : detector.stack 1 = l.rightStack
  control_mem : ∀ i, selector.control i ∈ l.controls
  control_eq : ∀ i, (rules i).oldControl = selector.control i
  selected_eq : ∀ i, (rules i).selector = selector.out i
  leftTop_eq : ∀ i, selector.leftTop i = detector.out (0, leftDigit i)
  rightTop_eq : ∀ i, selector.rightTop i = detector.out (1, rightDigit i)
  ruleLeft_eq : ∀ i, (rules i).leftTop = (leftDigit i).val
  ruleRight_eq : ∀ i, (rules i).rightTop = (rightDigit i).val
  detFrame : ∀ i, PETargetCommit.persistent l i ∨ i = l.run →
    i ∉ PETargetDetect.outputSlots detector
  selFrame : ∀ i, PETargetCommit.persistent l i → ∀ j, i ≠ selector.out j

def Wiring.detect {l : Layout p} (w : Wiring l m s) : Circuit p (PETargetDetect.featureCount m) :=
  ⟨PETargetDetect.detectorA w.detector, PETargetDetect.detectorC w.detector,
    PETargetDetect.detectorD w.detector⟩

def Wiring.select {l : Layout p} (w : Wiring l m s) : Circuit p s :=
  ⟨PETargetSelect.selectAQ w.selector, PETargetSelect.selectCQ l w.selector,
    PETargetSelect.selectDQ w.selector⟩

def Wiring.commit {l : Layout p} (w : Wiring l m s) (init : Fin p) : Circuit p (s*5) :=
  let B : ℚ := PETargetDetect.stackBase m
  ⟨PETargetCommit.commitA l init,
    PETargetCommit.commitC l B (PETargetCommit.gateBound l B w.blank w.rules) w.blank w.rules,
    PETargetCommit.commitD l w.rules⟩

theorem phaseState_abs_le_one (l : Layout p) (q phase : Fin p) (S : ℝ)
    (hS : |S| ≤ 1) (hd : Function.Injective (PEEOSScaleBudget.initSlots l q phase))
    (i : Fin p) : |phaseState l q phase S i| ≤ 1 := by
  let f := PEEOSScaleBudget.initSlots l q phase
  let c : Fin 5 → ℝ := ![1,1,1,(if q ∈ l.accepting then 1 else 0),S]
  have hc (j : Fin 5) : |c j| ≤ 1 := by
    fin_cases j <;> simp [c, hS]
    split_ifs <;> norm_num
  have hvec : phaseState l q phase S i = ∑ j, c j * unit (f j) i := by
    simp [phaseState, PEEOSReferenceLoad.initialState, PEEOSReferenceLoad.initTag,
      f, PEEOSScaleBudget.initSlots, c, Fin.sum_univ_succ]
    ring
  rw [hvec]
  by_cases hx : ∃ j, f j = i
  · obtain ⟨j, rfl⟩ := hx
    rw [Finset.sum_eq_single j]
    · simpa only [unit, if_true, mul_one] using hc j
    · intro k _ hk
      have hne : f j ≠ f k := fun he => hk (hd he.symm)
      simp [unit, hne]
    · simp
  · have hz : (∑ j, c j * unit (f j) i) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      have hne : i ≠ f j := fun he => hx ⟨j, he.symm⟩
      simp [unit, hne]
    rw [hz, abs_zero]
    exact zero_le_one

private theorem initStackFields {l : Layout p} {init q : Fin p} (ok : PhaseLayout l init)
    (hq : q ∈ l.controls) (S : ℝ) :
    let x := phaseState l q init S
    x l.carrier = 1 ∧ x l.leftStack = 0 ∧ x l.rightStack = S := by
  have he := phaseCommit_init ok hq S
  have hy := runState_fields ok hq S
  have hd (i j : Fin 6) (hne : i ≠ j) : fixedSlots l init i ≠ fixedSlots l init j :=
    fun h => hne (ok.fixedDistinct h)
  have hc : l.carrier ≠ init := hd 0 4 (by decide)
  have hcr : l.carrier ≠ l.run := hd 0 5 (by decide)
  have hl : l.leftStack ≠ init := hd 1 4 (by decide)
  have hlr : l.leftStack ≠ l.run := hd 1 5 (by decide)
  have hr : l.rightStack ≠ init := hd 2 4 (by decide)
  have hrr : l.rightStack ≠ l.run := hd 2 5 (by decide)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [phaseCommit, if_neg hc, if_neg hcr, hy.1] using congrFun he l.carrier
  · simpa only [phaseCommit, if_neg hl, if_neg hlr, hy.2.1] using congrFun he l.leftStack
  · simpa only [phaseCommit, if_neg hr, if_neg hrr, hy.2.2.1] using congrFun he l.rightStack

theorem detect_eq {l : Layout p} (w : Wiring l m s) (v : V p) :
    w.detect.logical v = PETargetDetect.detectorQ w.detector v :=
  PETargetDetect.detectorLogical_eq w.detector v

theorem detect_frame {l : Layout p} (w : Wiring l m s) (v : V p)
    (i : Fin p) (hi : PETargetCommit.persistent l i ∨ i = l.run) :
    w.detect.logical v i = v i := by
  rw [detect_eq]
  exact PETargetDetect.detectorQ_preserves w.detector v i (w.detFrame i hi)

theorem select_eq {l : Layout p} (w : Wiring l m s) (v : V p) :
    w.select.logical v = PETargetSelect.logical l w.selector v :=
  (PETargetSelect.logical_eq_shared l w.selector v).symm

theorem commit_eq {l : Layout p} (w : Wiring l m s) (init : Fin p) (v : V p) :
    (w.commit init).logical v = PETargetCommit.logical l init (PETargetDetect.stackBase m)
      (PETargetCommit.gateBound l (PETargetDetect.stackBase m) w.blank w.rules) w.blank w.rules v := rfl

private theorem detector_coordinate {l : Layout p} (w : Wiring l m s)
    {init q : Fin p} (ok : PhaseLayout l init) (hq : q ∈ l.controls)
    (hm : 2 ≤ m) (input : Fin n → Bool) (side : Fin 2) (d : Fin (m+1)) :
    let S := PEGeometricReference.stackEncoding (PETargetDetect.stackBase m) input
    let v := phaseState l q init S
    let out := w.detect.logical v
    out (w.detector.out (side,d)) =
      if d = (if side = 0 then 0 else PETargetDetect.wordTop m hm input) then 1 else 0 := by
  dsimp only
  let S := PEGeometricReference.stackEncoding (PETargetDetect.stackBase m) input
  obtain ⟨hc,hl,hr⟩ := initStackFields ok hq S
  have he := PETargetDetect.eos_detector_exact m hm input d 1 zero_lt_one
  have hd : w.detect.logical (phaseState l q init S) =
      PETargetDetect.detectorQ w.detector (phaseState l q init S) :=
    PETargetDetect.detectorLogical_eq w.detector _
  rw [show PEGeometricReference.stackEncoding (PETargetDetect.stackBase m) input = S from rfl, hd]
  rw [PETargetDetect.detectorQ_slot, w.carrier_eq, hc]
  fin_cases side
  · change PETargetDetect.indicator m d 1 (phaseState l q init S (w.detector.stack 0)) = _
    rw [w.left_eq, hl]
    exact he.1
  · change PETargetDetect.indicator m d 1 (phaseState l q init S (w.detector.stack 1)) = _
    rw [w.right_eq, hr]
    change _ = if d = (if (1 : Fin 2) = 0 then 0 else PETargetDetect.wordTop m hm input) then 1 else 0
    rw [if_neg (show (1 : Fin 2) ≠ 0 by decide)]
    simpa only [one_mul] using he.2

theorem logical_eos {l : Layout p} (w : Wiring l m s) {init q : Fin p}
    (ok : PhaseLayout l init) (hq : q ∈ l.controls) (hm : 2 ≤ m)
    (input : Fin n → Bool)
    (hInit : Function.Injective (PEEOSScaleBudget.initSlots l q init))
    (hRun : Function.Injective (PEEOSScaleBudget.initSlots l q l.run)) :
    let S := PEGeometricReference.stackEncoding (PETargetDetect.stackBase m) input
    let v₀ := phaseState l q init S
    let v₁ := w.detect.logical v₀
    let v₂ := w.select.logical v₁
    let v₃ := (w.commit init).logical v₂
    v₃ = phaseState l q l.run S ∧
      (∀ i, |v₀ i| ≤ 1) ∧ (∀ i, |v₁ i| ≤ 1) ∧
      (∀ i, |v₂ i| ≤ 1) ∧ (∀ i, |v₃ i| ≤ 1) := by
  let S := PEGeometricReference.stackEncoding (PETargetDetect.stackBase m) input
  let v₀ := phaseState l q init S
  let v₁ := w.detect.logical v₀
  let v₂ := w.select.logical v₁
  let v₃ := (w.commit init).logical v₂
  have hb : (3:ℝ) ≤ PETargetDetect.stackBase m := by
    unfold PETargetDetect.stackBase
    have : (2:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  obtain ⟨hS0,hS1⟩ := PEEOSScaleBudget.stackEncoding_bounds (PETargetDetect.stackBase m) hb input
  have hS : |S| ≤ 1 := by simpa only [S, abs_of_nonneg hS0] using hS1
  have h₀ : ∀ i, |v₀ i| ≤ 1 := phaseState_abs_le_one l q init S hS hInit
  have ht (side : Fin 2) (d : Fin (m+1)) : |v₁ (w.detector.out (side,d))| ≤ 1 := by
    have h := detector_coordinate w ok hq hm input side d
    change v₁ (w.detector.out (side,d)) = _ at h
    rw [h]
    split_ifs <;> norm_num
  have h₁ (i : Fin p) : |v₁ i| ≤ 1 := by
    by_cases h : i ∈ PETargetDetect.outputSlots w.detector
    · obtain ⟨⟨side,d⟩, _, he⟩ := Finset.mem_image.mp h
      simpa only [← he] using ht side d
    · change |w.detect.logical v₀ i| ≤ 1
      rw [detect_eq, PETargetDetect.detectorQ_preserves w.detector v₀ i h]
      exact h₀ i
  have hframe (j : Fin p) (hj : j = l.carrier ∨ j = l.run ∨ j ∈ l.controls) :
      v₁ j = ((1 : ℝ) • v₀) j := by
    simp only [one_smul]
    apply detect_frame w v₀
    rcases hj with hc | hr | hctl
    · exact Or.inl (Or.inl (Or.inl hc))
    · exact Or.inr hr
    · exact Or.inl (Or.inr (Or.inr hctl))
  have hs (i : Fin s) : v₂ (w.selector.out i) = 0 := by
    change w.select.logical v₁ (w.selector.out i) = 0
    rw [select_eq]
    exact PETargetSelect.loaded_init_selectors_zero w.selector ok hq S 1 zero_le_one v₁
      hframe w.control_mem (fun k => (le_abs_self _).trans (h₁ (w.selector.leftTop k)))
      (fun k => (le_abs_self _).trans (h₁ (w.selector.rightTop k))) i
  have h₂ (i : Fin p) : |v₂ i| ≤ 1 := by
    by_cases h : ∃ j, i = w.selector.out j
    · obtain ⟨j,rfl⟩ := h
      simp [hs j]
    · change |w.select.logical v₁ i| ≤ 1
      rw [select_eq, PETargetSelect.logical_preserve l w.selector v₁ i (fun j he => h ⟨j,he⟩)]
      exact h₁ i
  have he : v₃ = phaseState l q l.run S := by
    change (w.commit init).logical v₂ = _
    rw [commit_eq]
    apply PETargetCommit.logical_eos l init q _ w.blank w.rules v₂ S ok hq _ _ hS
    · intro j hj
      change w.select.logical v₁ j = _
      rw [select_eq, PETargetSelect.logical_preserve l w.selector v₁ j (w.selFrame j hj)]
      exact detect_frame w v₀ j (Or.inl hj)
    · intro i
      rw [w.selected_eq]
      exact hs i
  refine ⟨he, h₀, h₁, h₂, ?_⟩
  change ∀ i, |v₃ i| ≤ 1
  rw [he]
  exact phaseState_abs_le_one l q l.run S hS hRun

def eosCleanupInput {l : Layout p} (hp : 5 ≤ p) (w : Wiring l m s)
    (plan : PEGeometricPrefix.Plan p L) (input : Fin n → Bool) (init q : Fin p)
    (Cpe eps : ℚ) (j₁ j₂ j₃ last : Fin L) : Fin (p+p) → ℚ :=
  let B : ℚ := PETargetDetect.stackBase m
  let K : ℚ := PEEOSScaleBudget.fixedGain p eps B
  let read := (PEGeometricOnline.eosOnline hp plan input B Cpe l q init eps K).2
  cleanupInputQ w.detect w.select (w.commit init) K eps plan.a n plan.dmax
    (plan.C (n+2)) (plan.M (n+2)) j₁ j₂ j₃ last read

def eosCleanupGain {l : Layout p} (hp : 5 ≤ p) (w : Wiring l m s)
    (plan : PEGeometricPrefix.Plan p L) (init q : Fin p) (eps : ℚ) : ℚ :=
  let K : ℚ := PEEOSScaleBudget.fixedGain p eps (PETargetDetect.stackBase m)
  cleanupInputGain w.detect w.select (w.commit init) K eps
    (PEFirstBlockError.concreteErrorGain hp plan.r eps K plan.m l q init)

def eosPrecision {l : Layout p} (hp : 5 ≤ p) (w : Wiring l m s)
    (plan : PEGeometricPrefix.Plan p L) (init q : Fin p) (eps : ℚ) : ℕ :=
  let B : ℚ := PETargetDetect.stackBase m
  let K : ℚ := PEEOSScaleBudget.fixedGain p eps B
  eosSchedule p l.controls.card B K eps (eosCleanupGain hp w plan init q eps)

theorem eosPrecision_suffices {l : Layout p} (hp : 5 ≤ p) (w : Wiring l m s)
    (plan : PEGeometricPrefix.Plan p L) (init q : Fin p) (eps : ℚ) (n : ℕ) (last : Fin L)
    (heps : 0 < eps) (hC : 1 ≤ plan.C (n+2)) (hM : ∀ j, 1 ≤ plan.M (n+2) j)
    (ha : plan.a = eosPrecision hp w plan init q eps) :
    let B : ℚ := PETargetDetect.stackBase m
    let K : ℚ := PEEOSScaleBudget.fixedGain p eps B
    let δ := (eosCleanupGain hp w plan init q eps : ℝ) * dyadicUnit plan.a n
    let τ := (J5.peBudget (J5.rowPrecision plan.a 2 n (n+2)) (plan.C (n+2)) (plan.M (n+2) last) : ℝ)
    let η := τ + Real.sqrt (p+p : ℕ) * (|(K : ℝ)| * δ) / Real.sqrt eps
    δ ≤ (PEEOSMargins.handoffTarget eps l.controls.card : ℝ) ∧
      η ≤ (PEEOSMargins.handoffTarget eps l.controls.card : ℝ) / (B : ℝ)^(n+4) ∧ η ≤ 1/4 := by
  let B : ℚ := PETargetDetect.stackBase m
  let K : ℚ := PEEOSScaleBudget.fixedGain p eps B
  have hB : 1 ≤ B := by
    unfold B PETargetDetect.stackBase
    have h : (0:ℚ) ≤ m := Nat.cast_nonneg _
    linarith
  have hs := eosSchedule_margins (show 0 < p by omega) l.controls.card B K eps
    (eosCleanupGain hp w plan init q eps) n plan.dmax (plan.C (n+2)) (plan.M (n+2)) last hB heps hC hM
  dsimp only
  rw [ha]
  exact hs

private theorem cleanupCarrier_margin [NeZero p] (v : V p) (carrier : Fin p)
    (eps K κ : ℝ) (he : 0 < eps) (hK : 0 < K) (hκ : 0 < κ) (hk2 : κ⁻¹^2 ≤ 2)
    (hv : halfMoment v ≤ 1) (hone : v carrier = 1) (hg : 4*eps ≤ K^2) (hge : 4*eps^2 ≤ K^2) :
    let γ := scale eps 1 κ (halfMoment v)
    let ref := γ • v
    1/2 ≤ scale eps 1 K (halfMoment ref) * ref carrier := by
  let μ := halfMoment v
  let γ := scale eps 1 κ μ
  let ref := γ • v
  let out := scale eps 1 (scale eps K κ μ) μ
  have hμ : 0 ≤ μ := by unfold μ halfMoment; positivity
  have hpos (g x : ℝ) (hg' : 0 < g) (hx : 0 < x) : 0 < scale eps g x μ := by
    unfold scale
    positivity
  have hout : 0 < out := hpos 1 _ zero_lt_one (hpos K _ hK hκ)
  have hout2 : out⁻¹^2 ≤ 2 :=
    (PEEOSScaleBudget.pureCompute_margin v v eps K κ he hK hκ hv hv hg hge hk2).2
  have hmoment : halfMoment ref = γ^2 * μ := by
    unfold ref μ halfMoment
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    ring
  have hgamma : scale eps K κ μ = K*γ := by unfold γ scale; ring
  have hh : ref carrier = γ := by simp only [ref, Pi.smul_apply, smul_eq_mul, hone, mul_one]
  have eq : scale eps 1 K (halfMoment ref) * ref carrier = out := by
    rw [hmoment, hh]
    unfold out
    rw [hgamma]
    simp only [scale, one_mul, show K^2 * (γ^2 * μ) = (K*γ)^2 * μ by ring]
    ring
  change 1/2 ≤ scale eps 1 K (halfMoment ref) * ref carrier
  rw [eq]
  exact (one_div_le_one_div_of_le (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 2))
    ((Real.sqrt_le_left (by norm_num : (0:ℝ) ≤ 2)).2 (by norm_num))).trans
    (PEEOSScaleBudget.carrier_lower_of_inverseSquare out hout hout2)

/-- Compose the actual online first block, the three actual target
groups and the cleanup entrance LayerNorm, with one fixed error gain. -/
theorem eosCleanupInput_certified {l : Layout p} (hp : 5 ≤ p) (w : Wiring l m s)
    (plan : PEGeometricPrefix.Plan p L) (input : Fin n → Bool) {init q : Fin p}
    (Cpe eps : ℚ) (j₁ j₂ j₃ last : Fin L)
    (ok : PhaseLayout l init) (hq : q ∈ l.controls) (hm : 2 ≤ m) (halphabet : plan.m = (m : ℚ))
    (hCpe : 1 ≤ Cpe) (hr : 0 < plan.r) (hSq : p = plan.r^2) (heps : 0 < eps)
    (hmax : p+p ≤ plan.dmax) (hC : 1 ≤ plan.C (n+2))
    (hM : ∀ j, 1 ≤ plan.M (n+2) j) (hR : 0 ≤ plan.radius (n+2))
    (hInit : Function.Injective (PEEOSScaleBudget.initSlots l q init))
    (hRun : Function.Injective (PEEOSScaleBudget.initSlots l q l.run)) :
    let S := PEGeometricReference.stackEncoding (PETargetDetect.stackBase m) input
    let v := phaseState l q l.run S
    let z := eosCleanupInput hp w plan input init q Cpe eps j₁ j₂ j₃ last
    let K : ℚ := PEEOSScaleBudget.fixedGain p eps (PETargetDetect.stackBase m)
    ∃ γ : ℝ, let ref := γ • v
      PEEOSMargins.Reference l q ref ∧ 1/(2+2*(eps:ℝ)) ≤ ref l.carrier ∧
      1/2 ≤ scale eps 1 (K : ℝ) (halfMoment ref) * ref l.carrier ∧
      ∀ i, |(z i : ℝ) - pair ref i| ≤ (eosCleanupGain hp w plan init q eps : ℝ) * dyadicUnit plan.a n := by
  have : NeZero p := ⟨by omega⟩
  have : NeZero (p+p) := ⟨by omega⟩
  let B : ℚ := PETargetDetect.stackBase m
  let K : ℚ := PEEOSScaleBudget.fixedGain p eps B
  let S := PEGeometricReference.stackEncoding (PETargetDetect.stackBase m) input
  let v := phaseState l q l.run S
  let v₀ := phaseState l q init S
  let g₁ := w.detect
  let g₂ := w.select
  let g₃ := w.commit init
  have hBR : (B : ℝ) = PETargetDetect.stackBase m := by simp [B, PETargetDetect.stackBase]
  have hBQ : 3 ≤ B := by
    unfold B PETargetDetect.stackBase
    have h : (2:ℚ) ≤ m := by exact_mod_cast hm
    linarith
  have hmQ : 2 ≤ plan.m := by rw [halphabet]; exact_mod_cast hm
  have hK : 0 < K := by
    dsimp only [K]
    exact_mod_cast PEEOSScaleBudget.fixedGain_pos p eps B
  have he : 0 < (eps : ℝ) := by exact_mod_cast heps
  obtain ⟨κ,hκ,hκ₂,hRead⟩ := PEEOSScaleBudget.eosOnline_fixedGain_loading hp plan input B Cpe l q init eps
    hBQ hCpe hr hSq hmQ heps hmax hC hM hR hInit
  rw [hBR] at hRead
  have hRead' : dist (realVector (PEGeometricOnline.eosOnline hp plan input B Cpe l q init eps K).2)
      (WithLp.toLp 2 (κ • pair v₀)) ≤
      (PEFirstBlockError.concreteErrorGain hp plan.r eps K plan.m l q init : ℝ) * dyadicUnit plan.a n := hRead
  obtain ⟨hL,h₀,h₁,h₂,h₃⟩ := logical_eos w ok hq hm input hInit hRun
  obtain ⟨hg,hge⟩ := PEEOSScaleBudget.fixedGain_pure_conditions p eps B heps
  obtain ⟨κ', hp', hb', hy⟩ := layers_on_pair g₁ g₂ g₃ K eps v₀ κ heps hK hκ hκ₂
    (halfMoment_le_one _ h₀) (halfMoment_le_one _ h₁) (halfMoment_le_one _ h₂)
    (halfMoment_le_one _ h₃) (by exact_mod_cast hg) (by exact_mod_cast hge)
  change g₃.logical (g₂.logical (g₁.logical v₀)) = v at hL
  rw [hL] at hy
  have hv : halfMoment v ≤ 1 := by
    rw [← hL]
    exact halfMoment_le_one _ h₃
  let γ := scale eps 1 κ' (halfMoment v)
  have hln : PldrLlm.lnEps (eps : ℝ) (fun _ => 1) (fun _ => 0) (κ' • pair v) =
      γ • pair v := paired_layerNorm v eps 1 κ'
  have hshape := PEEOSMargins.reference_after_layerNorm l q v eps κ'
    (runState_reference ok hq S) (runState_fields ok hq S).1 he hp' hb' hv
  dsimp only at hshape
  rw [hln, halfDiff_scaled_pair] at hshape
  have hErr := cleanupInput_error g₁ g₂ g₃ K eps _ plan.a n plan.dmax (plan.C (n+2))
    (plan.M (n+2)) j₁ j₂ j₃ last _ _ hmax heps hC hM hRead'
  rw [hy] at hErr
  have hpair : pair (γ • v) = γ • pair v := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [pair, Fin.append_left, Fin.append_right, Pi.smul_apply, smul_eq_mul, mul_neg]
  have hn : exactNormalize eps (WithLp.toLp 2 (κ' • pair v)) =
      (WithLp.toLp 2 (pair (γ • v)) : EuclideanSpace ℝ (Fin (p+p))) := by
    rw [hpair]
    exact congrArg (WithLp.toLp 2) hln
  rw [hn] at hErr
  have hk : 0 < (K:ℝ) := by exact_mod_cast hK
  have hmarg := cleanupCarrier_margin v l.carrier eps K κ' he hk hp' hb' hv
    (runState_fields ok hq S).1 (by exact_mod_cast hg) (by exact_mod_cast hge)
  refine ⟨γ, hshape.1, hshape.2, hmarg, ?_⟩
  intro i
  exact (PiLp.dist_apply_le _ _ i).trans hErr

/-- The concrete online EOS write and first generated read. Precision
is explicit: the computed entrance error and computed final tolerance
must fit their existing A.7 and K margins. -/
theorem eos_handoff_certified {l : Layout p} (hp : 5 ≤ p) (w : Wiring l m s)
    (plan : PEGeometricPrefix.Plan p L) (input : Fin n → Bool) {init q : Fin p}
    (Cpe eps : ℚ) (j₁ j₂ j₃ last : Fin L)
    (ok : PhaseLayout l init) (hq : q ∈ l.controls) (hm : 2 ≤ m) (halphabet : plan.m = (m : ℚ))
    (hCpe : 1 ≤ Cpe) (hr : 0 < plan.r) (hSq : p = plan.r^2) (heps : 0 < eps)
    (hmax : p+p ≤ plan.dmax) (hC : 1 ≤ plan.C (n+2))
    (hM : ∀ j, 1 ≤ plan.M (n+2) j) (hR : 0 ≤ plan.radius (n+2))
    (hInit : Function.Injective (PEEOSScaleBudget.initSlots l q init))
    (hRun : Function.Injective (PEEOSScaleBudget.initSlots l q l.run))
    (hLayout : ∀ i, kept l i ∨ i = l.accept ∨ i ∈ l.controls ∨ i = l.run → 5 ≤ i.val) :
    let B : ℚ := PETargetDetect.stackBase m
    let K : ℚ := PEEOSScaleBudget.fixedGain p eps B
    let S := PEGeometricReference.stackEncoding (PETargetDetect.stackBase m) input
    let z := eosCleanupInput hp w plan input init q Cpe eps j₁ j₂ j₃ last
    let δ := (eosCleanupGain hp w plan init q eps : ℝ) * dyadicUnit plan.a n
    let τ := (J5.peBudget (J5.rowPrecision plan.a 2 n (n+2)) (plan.C (n+2)) (plan.M (n+2) last) : ℝ)
    let η := τ + Real.sqrt (p+p : ℕ) * (|(K : ℝ)| * δ) / Real.sqrt eps
    let y := PEEOSHandoff.eosWrite l K eps z plan.a n plan.dmax plan.C plan.M last
    let res := PEGeometricOnline.feedbackOnline plan input B Cpe l eps K z last
    δ ≤ (PEEOSMargins.handoffTarget eps l.controls.card : ℝ) → η ≤ 1/4 →
    (∀ k : Fin p, k.val < 5 → y (Fin.castAdd p k) = 0 ∧ y (Fin.natAdd p k) = 0) ∧
    (1/4 ≤ (y (Fin.castAdd p l.carrier) : ℝ) ∧
      |(y (Fin.castAdd p l.leftStack) : ℝ) / (y (Fin.castAdd p l.carrier) : ℝ)| ≤ 8*η ∧
      |(y (Fin.castAdd p l.rightStack) : ℝ) / (y (Fin.castAdd p l.carrier) : ℝ) - S| ≤ 8*η) ∧
    (PEObservation.readout l y = if q ∈ l.accepting then y (Fin.castAdd p l.carrier) else 0) ∧
    (∀ k : Fin (n+2), res.1 k.castSucc =
      PEGeometricPrefix.promptCache (PEGeometricOnline.withOnlineOffset plan B Cpe n) input k) ∧
    (∀ i, (res.1 (Fin.last (n+2))).value i = 0) ∧ PEGeometricNumeric.Good plan.hp res.2 := by
  have : NeZero p := ⟨by omega⟩
  dsimp only
  intro hδ hη
  let B : ℚ := PETargetDetect.stackBase m
  let K : ℚ := PEEOSScaleBudget.fixedGain p eps B
  let S := PEGeometricReference.stackEncoding (PETargetDetect.stackBase m) input
  let z := eosCleanupInput hp w plan input init q Cpe eps j₁ j₂ j₃ last
  let δ := (eosCleanupGain hp w plan init q eps : ℝ) * dyadicUnit plan.a n
  obtain ⟨γ, href, hlow, hout, herr⟩ := eosCleanupInput_certified hp w plan input Cpe eps j₁ j₂ j₃ last
    ok hq hm halphabet hCpe hr hSq heps hmax hC hM hR hInit hRun
  let v := phaseState l q l.run S
  let ref := γ • v
  have ht := PEEOSMargins.handoffTarget_bounds eps l.controls.card (ref l.carrier) heps hlow
  have ha : ¬ kept l l.accept := by
    have hd (i : Fin 6) (hne : (3 : Fin 6) ≠ i) : l.accept ≠ fixedSlots l init i :=
      fun h => hne (ok.fixedDistinct h)
    have h0 : l.accept ≠ l.carrier := hd 0 (by decide)
    have h1 : l.accept ≠ l.leftStack := hd 1 (by decide)
    have h2 : l.accept ≠ l.rightStack := hd 2 (by decide)
    simp [kept, h0, h1, h2]
  obtain ⟨hc,hl,hs,hacc⟩ := runState_fields ok hq S
  have hleft : ref l.leftStack = ref l.carrier * 0 := by
    simp only [ref, v, Pi.smul_apply, smul_eq_mul, hl, mul_zero]
  have hright : ref l.rightStack = ref l.carrier * S := by
    simp only [ref, v, Pi.smul_apply, smul_eq_mul, hs, hc, mul_one]
  have haref : ref l.accept = if q ∈ l.accepting then ref l.carrier else 0 := by
    simp only [ref, v, Pi.smul_apply, smul_eq_mul, hacc, hc, mul_one]
    split_ifs <;> simp
  have hB : (3:ℝ) ≤ PETargetDetect.stackBase m := by
    unfold PETargetDetect.stackBase
    have h : (2:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  obtain ⟨hS0,hS1⟩ := PEEOSScaleBudget.stackEncoding_bounds (PETargetDetect.stackBase m) hB input
  have hS : |S| ≤ 1 := by simpa only [S, abs_of_nonneg hS0] using hS1
  obtain ⟨hz, hratios, hAccept⟩ := PEEOSFinalWriteError.eosWrite_handoff_from_entrance l q K eps z
    plan.a n plan.dmax plan.C plan.M last ref δ 0 S hmax heps (zero_lt_one.trans_le hC)
    (fun i => zero_lt_one.trans_le (hM i)) href ha haref hLayout hleft hright (by norm_num) hS
    (hδ.trans ht.2.2) herr hout hη
  have hmQ : 2 ≤ plan.m := by rw [halphabet]; exact_mod_cast hm
  have hFeedback := PEGeometricOnline.feedbackOnline_clean plan input B Cpe l eps K z last hmQ hz
  exact ⟨hz, by simpa only [sub_zero, PEFirstFeedback.positive, K, z, δ, S, B] using hratios,
    hAccept, hFeedback⟩

#print axioms phaseState_abs_le_one
#print axioms logical_eos
#print axioms eosPrecision_suffices
#print axioms eosCleanupInput_certified
#print axioms eos_handoff_certified

end CoconutDecember.PETargetEOS
