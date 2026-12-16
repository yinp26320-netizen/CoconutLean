import PEB4StandardEOSHandoff
import PEB4ComputablePrecision
import PEObservation

/-! The standard compact PE network with a fixed positive rational
LayerNorm stabilizer. The gain, all five layers and the embedding table
are fixed before the input and its feedback horizon. -/

namespace CoconutDecember.PET1RationalEps

open I4 I10 J5 PldrLlm PEFixedMachine PEFixedRuleKeys PEJ5KVOnline PEJ5KVRow
open PEJ6OnlineTrajectoryError PEJ6StandardOnlineTrajectory PEJ6CertifiedPositionWindow
open PEJ6QuadraticWindowGain PEBirthRange PEB4CompactRuleWiring PEB4StandardEOSHandoff
open A7 PECleanup PEEOSPhase PETargetGroup PETargetTail PETargetEOS PEEOSReferenceLoad PEGeometricNumeric
open scoped BigOperators InnerProductSpace

variable {q m n : Nat}

abbrev halfWidth (q m : Nat) := width q m

private theorem width_ge (q m : Nat) : 5 ≤ halfWidth q m :=
  PEB4FiniteLayout.width_five q m (ruleCount q m)

private abbrev radical (q m : Nat) := PEB4FiniteLayout.root q m (ruleCount q m)
private abbrev init (q m : Nat) := PEB4CompactEOSDriver.initSlot q m
private abbrev control (program : PEFixedMachine.Program q m) :=
  PEB4CompactEOSDriver.initialControl program

abbrev gain (q m : Nat) (eps : ℚ) : ℚ :=
  PEEOSScaleBudget.fixedGain (halfWidth q m) eps (PEFixedBudgets.base m)

/-- The load coefficient is the alphabet size m, and all five layers use
the same fixed gain selected for eps. -/
def weights (program : PEFixedMachine.Program q m) (eps : ℚ) :
    Fin 5 → LayerWeights (halfWidth q m + halfWidth q m) :=
  ![PEFirstLayerWeights.weights (width_ge q m) (radical q m) (gain q m eps) (m : ℚ)
      (PEGeometricLoadQ.initTagQ (layout program) (control program).val (init q m))
      (PEGeometricLoadQ.unitQ (layout program).rightStack),
    (wiring program).detect.layer (gain q m eps),
    (wiring program).select.layer (gain q m eps),
    ((wiring program).commit (init q m)).layer (gain q m eps),
    (PEFixedBudgets.cleanupCircuit (layout program)).layer (gain q m eps)]

theorem weights_one (program : PEFixedMachine.Program q m) :
    weights program 1 = PEB4StandardEOSHandoff.compactWeights program := by
  funext j
  fin_cases j <;> rfl

def standardModel (program : PEFixedMachine.Program q m) (eps : ℚ) (a : Nat)
    (word : Fin n → Bool) : StandardModel (weights program eps) 4 where
  embedding := (compactStandardModel program a word).embedding
  rows := (compactStandardModel program a word).rows
  bias j := LayerBiases.zero (weights program eps j)
  eps := eps
  a := a
  k0 := 2
  len := n
  dmax := halfWidth q m + halfWidth q m

/-- The input stream and the schedule coefficient may vary. The embedding
table and each layer's biases are the same at every input and horizon. -/
theorem standardModel_fixed_parameters (program : PEFixedMachine.Program q m)
    (eps : ℚ) (a a' : Nat) (word : Fin n → Bool) {n' : Nat} (word' : Fin n' → Bool) :
    (standardModel program eps a word).eps = eps ∧
    (standardModel program eps a word).embedding = (standardModel program eps a' word').embedding ∧
    (standardModel program eps a word).bias = (standardModel program eps a' word').bias :=
  ⟨rfl, rfl, rfl⟩

noncomputable def standardEvaluator (program : PEFixedMachine.Program q m) (eps : ℚ)
    (a : Nat) (word : Fin n → Bool) : PEJ6OnlineTrajectoryError.Program (weights program eps) :=
  standardProgram (standardModel program eps a word) (compactBase m) (PEFixedBudgets.base_gt_one m)

def run (program : PEFixedMachine.Program q m) (eps : ℚ) (a : Nat) (word : Fin n → Bool) (t : Nat) :=
  runStandardOnline (standardModel program eps a word) (compactBase m) (PEFixedBudgets.base_gt_one m) t

theorem mode_prompt (program : PEFixedMachine.Program q m) (eps : ℚ) (a : Nat)
    (word : Fin n → Bool) (i : Fin (n+2)) :
    standardMode (standardModel program eps a word) i.val =
      .raw (PEGeometricPrefix.rawEmbedding (Nat.le_trans (by decide : 3 ≤ 5) (width_ge q m)) (m : ℚ)
        (PEGeometricReference.prompt word i)) :=
  compactMode_prompt program a word i

theorem mode_feedback (program : PEFixedMachine.Program q m) (eps : ℚ) (a : Nat)
    (word : Fin n → Bool) {i : Nat} (hi : n+2 ≤ i) :
    standardMode (standardModel program eps a word) i = .feedback :=
  compactMode_feedback program a word hi

private theorem first_raw (program : PEFixedMachine.Program q m) (eps : ℚ) (a : Nat)
    (word : Fin n → Bool) : ∃ tok, (standardModel program eps a word).rows 0 = some tok := by
  cases hh : (standardModel program eps a word).rows 0 with
  | some x => exact ⟨x, rfl⟩
  | none =>
    have h := mode_prompt program eps a word ⟨0, by omega⟩
    simp only [standardMode, hh] at h
    contradiction


theorem head_dimensions (program : PEFixedMachine.Program q m) (eps : ℚ) (j : Fin 5)
    (h : Fin (weights program eps j).headCount) :
    ((weights program eps j).heads h).qkDim = halfWidth q m ∧
      ((weights program eps j).heads h).valueDim = halfWidth q m := by
  fin_cases j
  · fin_cases h <;> exact ⟨rfl, rfl⟩
  all_goals exact ⟨rfl, rfl⟩

private theorem run_has_hidden (program : PEFixedMachine.Program q m) (eps : ℚ)
    (a : Nat) (word : Fin n → Bool) (t : Nat) :
    ∃ out y, run program eps a word (t+1) = some out ∧ out.hidden = some y := by
  let model := standardModel program eps a word
  let p := standardEvaluator program eps a word
  let inputs := fun k => numericInput (p.mode k) (p.offset k)
  obtain ⟨tok, ht⟩ := first_raw program eps a word
  change model.rows 0 = some tok at ht
  have hraw : inputs 0 = .raw (fun k => model.embedding tok k + p.offset 0) := by
    change numericInput (standardMode model 0) (p.offset 0) = _
    simp only [standardMode, ht, numericInput]
  exact runOnline_has_hidden (weights program eps) p.radii p.bias p.eps p.pe p.a p.k0
    p.len p.dmax inputs hraw t

/-- EOS and the first generated row are successful prefixes of the same
execution. The next call takes the actual whole EOS hidden as feedback and
keeps every earlier layer/head record on its birth grid. -/
theorem run_through_firstFeedback
    (program : PEFixedMachine.Program q m) (eps : ℚ) (a : Nat) (word : Fin n → Bool) :
    let p := standardEvaluator program eps a word
    ∃ (eos : State (weights program eps) (n+2))
      (next : State (weights program eps) (n+3)) (hidden : Fin (halfWidth q m + halfWidth q m) → ℚ),
      run program eps a word (n+2) = some eos ∧
      run program eps a word (n+3) = some next ∧
      eos.hidden = some hidden ∧
      PEJ5KVOnline.step (p.radii (n+2)) p.bias p.eps p.pe p.a p.k0 p.len p.dmax eos
        (.feedback (p.offset (n+2))) = some next ∧
      (Input.feedback (p.offset (n+2))).prepare eos.hidden =
        some (fun c => hidden c + p.offset (n+2)) ∧
      (∀ j h (i : Fin (n+2)), next.cache j h i.castSucc = eos.cache j h i ∧
        next.birth j h i.castSucc = eos.birth j h i) ∧ OnBirthGrid next := by
  let p := standardEvaluator program eps a word
  let inputs := fun k => numericInput (p.mode k) (p.offset k)
  obtain ⟨eos, hidden, heos, hhidden⟩ := run_has_hidden program eps a word (n+1)
  obtain ⟨next, _, hnext, _⟩ := run_has_hidden program eps a word (n+2)
  have he : runOnline (weights program eps) p.radii p.bias p.eps p.pe p.a p.k0 p.len p.dmax
      inputs (n+2) = some eos := heos
  have hn : runOnline (weights program eps) p.radii p.bias p.eps p.pe p.a p.k0 p.len p.dmax
      inputs (n+3) = some next := hnext
  have hs : PEJ5KVOnline.step (p.radii (n+2)) p.bias p.eps p.pe p.a p.k0 p.len p.dmax eos
      (inputs (n+2)) = some next := by
    change (runOnline (weights program eps) p.radii p.bias p.eps p.pe p.a p.k0 p.len p.dmax
      inputs (n+2)).bind (fun old => PEJ5KVOnline.step (p.radii (n+2)) p.bias p.eps p.pe p.a p.k0
        p.len p.dmax old (inputs (n+2))) = some next at hn
    simpa only [he, Option.bind_some] using hn
  have hi : inputs (n+2) = .feedback (p.offset (n+2)) := by
    change numericInput (standardMode (standardModel program eps a word) (n+2)) _ = _
    rw [mode_feedback program eps a word le_rfl]
    rfl
  rw [hi] at hs
  have hgrid := runOnline_onGrid (weights program eps) p.radii p.bias p.eps p.pe p.a p.k0 p.len
    p.dmax inputs (n+2) he
  have spec := step_cache_spec (p.radii (n+2)) p.bias p.eps p.pe p.a p.k0 p.len p.dmax hgrid hs
  exact ⟨eos, next, hidden, heos, hnext, hhidden, hs, by simp [Input.prepare, hhidden],
    spec.1, spec.2.2⟩

private def primaryHead (program : PEFixedMachine.Program q m) (eps : ℚ) :
    Fin (weights program eps 0).headCount :=
  ⟨0, by change 0 < 2; decide⟩


theorem idealInput_prompt (program : PEFixedMachine.Program q m) (eps : ℚ) (a : Nat)
    (word : Fin n → Bool) (i : Fin (n+2))
    (old : Option (RealVector (halfWidth q m + halfWidth q m))) :
    let p := standardEvaluator program eps a word
    idealInput (p.mode i.val) (p.exactOffset i.val) old =
      some (promptExactInput (q := q) (m := m) word i) :=
  compact_idealInput_prompt program a word i old


/-- These are the records appended in the independent ideal execution.
Every old prompt record still has its original position. -/
theorem ideal_cache_prompt (program : PEFixedMachine.Program q m) (eps : ℚ) (a : Nat)
    (word : Fin n → Bool) {t : Nat} (ht : t ≤ n+2)
    {out : RealState (weights program eps) t}
    (hrun : idealRun (standardEvaluator program eps a word) t = some out) (i : Fin t) :
    out.cache 0 (primaryHead program eps) i =
      realProjectKV (PEGeometricNumeric.weights (Nat.le_trans (by decide : 3 ≤ 5) (width_ge q m)) (radical q m))
        (promptExactInput (q := q) (m := m) word (i.castLE ht)) := by
  let p := standardEvaluator program eps a word
  induction t with
  | zero => exact Fin.elim0 i
  | succ t ih =>
    change ((idealRun p t).bind (idealStep p)) = some out at hrun
    cases hprev : idealRun p t with
    | none => simp [hprev] at hrun
    | some prev =>
      have hs : idealStep p prev = some out := by
        simpa only [hprev, Option.bind_some] using hrun
      let atPrompt := (Fin.last t).castLE ht
      have hprep := idealInput_prompt program eps a word atPrompt prev.hidden
      unfold idealStep at hs
      change (idealInput (p.mode atPrompt.val) (p.exactOffset atPrompt.val) prev.hidden).bind
        (fun x => some _) = some out at hs
      rw [show idealInput (p.mode atPrompt.val) (p.exactOffset atPrompt.val) prev.hidden =
        some (promptExactInput (q := q) (m := m) word atPrompt) from hprep] at hs
      simp only [Option.bind_some, Option.some.injEq] at hs
      let fresh : RealKV ((weights program eps 0).heads (primaryHead program eps)).qkDim
          ((weights program eps 0).heads (primaryHead program eps)).valueDim :=
        realProjectKV (PEGeometricNumeric.weights (Nat.le_trans (by decide : 3 ≤ 5) (width_ge q m)) (radical q m))
          (promptExactInput (q := q) (m := m) word atPrompt)
      have hc : out.cache 0 (primaryHead program eps) =
          Fin.snoc (prev.cache 0 (primaryHead program eps)) fresh := by
        rw [← hs]
        exact congrFun (realPrefix_cache (weights program eps) p.bias p.eps prev.cache
          (promptExactInput (q := q) (m := m) word atPrompt) 5 le_rfl 0) (primaryHead program eps)
      rw [hc]
      refine Fin.lastCases ?_ (fun k => ?_) i
      · rw [Fin.snoc_last]
      · rw [Fin.snoc_castSucc]
        exact ih (Nat.le_of_succ_le ht) hprev k


open PEGeometricLoadQ

private theorem firstLayer_eos {p : Nat} (hp : 5 ≤ p) (r : Nat)
    (hr : 0 < r) (hsquare : p = r^2) (l : Layout p) (q0 init : Fin p) (eps K m : ℚ)
    (B : ℝ) (word : Fin n → Bool)
    (past : RealLayerCache (PEFirstLayerWeights.weights hp r K m (initTagQ l q0 init)
      (unitQ l.rightStack)) (n+1))
    (hcache : past (show Fin _ from (0 : Fin 2)) = fun k : Fin (n+1) =>
      canonicalKV (by omega : 3 ≤ p) r m B k.val
      (PEGeometricReference.prompt word k.castSucc)) :
    let obs := PEGeometricReference.observations m B word
    realLayerHidden (PEFirstLayerWeights.weights hp r K m (initTagQ l q0 init) (unitQ l.rightStack))
      (LayerBiases.zero _) eps past
      (WithLp.toLp 2 (PEGeometricReference.physicalInput (by omega : 3 ≤ p) m B (n+1) .eos)) =
    WithLp.toLp 2 (readBlock hp l q0 init eps K m (PEGeometricReference.offset B (n+1)) obs.1 obs.2) := by
  let W := PEFirstLayerWeights.weights hp r K m (initTagQ l q0 init) (unitQ l.rightStack)
  let x := WithLp.toLp 2 (PEGeometricReference.physicalInput (by omega : 3 ≤ p) m B (n+1) .eos)
  let obs := PEGeometricReference.observations m B word
  let out (h : Fin 2) : RealVector (PEFirstLayerWeights.heads hp r h).valueDim :=
    realHead (PEFirstLayerWeights.heads hp r h) (past h) x
  have lane (i : Fin p) : out 0 i =
      if i = digitLane (by omega : 3 ≤ p) then obs.1 else
      if i = bosLane (by omega : 3 ≤ p) then obs.2 else 0 := by
    change realHead (PEGeometricNumeric.weights (by omega : 3 ≤ p) r) (past (0 : Fin 2)) x i = _
    rw [hcache]
    exact realHead_eos_lanes _ r hr hsquare m B word i
  have sep : digitLane (by omega : 3 ≤ p) ≠ bosLane (by omega : 3 ≤ p) := by
    intro h
    have hv := congrArg Fin.val h
    simp [digitLane, bosLane] at hv
  have hn : out 0 (digitLane (by omega : 3 ≤ p)) = obs.1 := by
    have h := lane (digitLane (by omega : 3 ≤ p))
    simp only [if_true] at h
    exact h
  have hb : out 0 (bosLane (by omega : 3 ≤ p)) = obs.2 := by
    have h := lane (bosLane (by omega : 3 ≤ p))
    simp only [if_neg (Ne.symm sep), if_true] at h
    exact h
  have hres : x + WithLp.toLp 2 (pair (PEBirthRange.observations (obsNSlot hp) (obsBSlot hp)
      obs.1 obs.2)) = WithLp.toLp 2
      (fun i => pair (eosHalf hp obs.1 obs.2) i + PEGeometricReference.offset B (n+1)) := by
    ext i
    let obsHalf := PEBirthRange.observations (obsNSlot hp) (obsBSlot hp) obs.1 obs.2
    have hh : PEGeometricReference.rawHalf (by omega : 3 ≤ p) m .eos + obsHalf =
        eosHalf hp obs.1 obs.2 := rfl
    change (pair (PEGeometricReference.rawHalf (by omega : 3 ≤ p) m .eos) i +
      PEGeometricReference.offset B (n+1)) + pair obsHalf i =
      pair (eosHalf hp obs.1 obs.2) i + PEGeometricReference.offset B (n+1)
    rw [← hh]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [pair, Fin.append_left, Fin.append_right, Pi.add_apply] <;> ring
  dsimp only
  change exactLayerTail W (LayerBiases.zero _) eps
    (x + affineProjection W.WO 0 (concatHeads W.valueDims (fun h => WithLp.ofLp (out h)))) = _
  rw [firstWO_observations hp r K m (initTagQ l q0 init) (unitQ l.rightStack) out, hn, hb, hres,
    exactLayerTail, PEFirstLayerWeights.exactFfnResidual_eq, initTagQ_cast, unitQ_cast]
  rfl


private theorem compactBase_real (m : Nat) : (compactBase m : ℝ) = PETargetDetect.stackBase m := by
  simp [compactBase, PEFixedBudgets.base, PETargetDetect.stackBase]

private theorem ideal_firstLayer (program : PEFixedMachine.Program q m) (eps : ℚ) (a : Nat)
    (word : Fin n → Bool) {prev : RealState (weights program eps) (n+1)}
    (hprev : idealRun (standardEvaluator program eps a word) (n+1) = some prev) :
    let obs := PEGeometricReference.observations m (PETargetDetect.stackBase m) word
    realLayerHidden (weights program eps 0) (LayerBiases.zero _) eps (prev.cache 0)
      (promptExactInput (q := q) (m := m) word (Fin.last (n+1))) =
      WithLp.toLp 2 (readBlock (width_ge q m) (layout program) (PEB4CompactEOSDriver.initialControl program).val
        (PEB4CompactEOSDriver.initSlot q m) eps (gain q m eps)
        m (PEGeometricReference.offset (PETargetDetect.stackBase m) (n+1)) obs.1 obs.2) := by
  have hrad : 0 < radical q m := by unfold radical PEB4FiniteLayout.root; omega
  have hsq : halfWidth q m = radical q m ^ 2 := rfl
  have hc : prev.cache 0 (primaryHead program eps) = fun k =>
      canonicalKV (p := halfWidth q m) (Nat.le_trans (by decide : 3 ≤ 5) (width_ge q m))
        (radical q m) m (PETargetDetect.stackBase m)
        k.val (PEGeometricReference.prompt word k.castSucc) := by
    funext k
    have h := ideal_cache_prompt program eps a word (by omega : n+1 ≤ n+2) hprev k
    change prev.cache 0 (primaryHead program eps) k =
      realProjectKV _ (WithLp.toLp 2 (PEGeometricReference.physicalInput _ m (compactBase m : ℝ)
        k.val (PEGeometricReference.prompt word k.castSucc))) at h
    rw [compactBase_real] at h
    exact h
  have hx : promptExactInput (q := q) (m := m) word (Fin.last (n+1)) = WithLp.toLp 2
      (PEGeometricReference.physicalInput (Nat.le_trans (by decide : 3 ≤ 5) (width_ge q m)) m
        (PETargetDetect.stackBase m) (n+1) .eos) := by
    unfold promptExactInput
    rw [PEGeometricEOSRun.last_is_eos, compactBase_real, Fin.val_last]
  dsimp only
  rw [hx]
  have hm' := firstLayer_eos (width_ge q m) (radical q m) hrad hsq (layout program)
    (PEB4CompactEOSDriver.initialControl program).val (PEB4CompactEOSDriver.initSlot q m)
    eps (gain q m eps) (m : ℚ) (PETargetDetect.stackBase m) word (prev.cache 0)
    (by
      simp only [Rat.cast_natCast]
      exact hc)
  simp only [Rat.cast_natCast] at hm'
  exact hm'

private abbrev compactPhase (program : PEFixedMachine.Program q m) :
    PhaseLayout (layout program) (PEB4CompactEOSDriver.initSlot q m) :=
  PEB4FiniteLayout.phaseLayout (Equiv.refl (Fin q)) program.accepting

private theorem tail_zeroWO (program : PEFixedMachine.Program q m) (eps : ℚ) (j : Fin 4) :
    (weights program eps j.succ).WO = 0 := by
  fin_cases j <;> rfl

set_option maxHeartbeats 3000000 in
/-- The independent ideal execution reaches the canonical initial RUN configuration. -/
theorem ideal_eos_reference (program : PEFixedMachine.Program q m) (eps : ℚ) (heps : 0 < eps) (a : Nat)
    (word : Fin n → Bool) (hm : 2 ≤ m)
    {out : RealState (weights program eps) (n+2)}
    (hrun : idealRun (standardEvaluator program eps a word) (n+2) = some out) :
    ∃ gain : ℝ, 1/2 ≤ gain ∧
      out.hidden = some (WithLp.toLp 2 (gain • pair (phaseState (layout program)
        (PEB4CompactEOSDriver.initialControl program).val (layout program).run
        (PEGeometricReference.stackEncoding (PETargetDetect.stackBase m) word)))) := by
  let p := standardEvaluator program eps a word
  change (idealRun p (n+1)).bind (idealStep p) = some out at hrun
  cases hprev : idealRun p (n+1) with
  | none => simp [hprev] at hrun
  | some prev =>
    have hs : idealStep p prev = some out := by simpa only [hprev, Option.bind_some] using hrun
    let x := promptExactInput (q := q) (m := m) word (Fin.last (n+1))
    have hx : idealInput (p.mode (n+1)) (p.exactOffset (n+1)) prev.hidden = some x :=
      idealInput_prompt program eps a word (Fin.last (n+1)) prev.hidden
    unfold idealStep at hs
    change (idealInput (p.mode (n+1)) (p.exactOffset (n+1)) prev.hidden).bind _ = _ at hs
    rw [hx] at hs
    simp only [Option.bind_some] at hs
    change some _ = some out at hs
    have hs' := Option.some.inj hs
    have hout : out.hidden = some ((realPrefix (weights program eps) p.bias p.eps prev.cache x
        5 le_rfl).hidden) := by rw [← hs']; rfl
    rw [hout]
    let y (j : Fin 5) (v : RealVector (halfWidth q m + halfWidth q m)) :=
      realLayerHidden (weights program eps j) (LayerBiases.zero _) eps (prev.cache j) v
    have hprefix : (realPrefix (weights program eps) p.bias p.eps prev.cache x 5 le_rfl).hidden =
        y 4 (y 3 (y 2 (y 1 (y 0 x)))) := by
      dsimp only [realPrefix, y]
      rfl
    rw [hprefix]
    have hy (j : Fin 4) (v : RealVector (halfWidth q m + halfWidth q m)) :
        y j.succ v = exactLayerTail (weights program eps j.succ) (LayerBiases.zero _) eps v :=
      realLayerHidden_zeroWO _ _ _ _ (tail_zeroWO program eps j)
    rw [show (4 : Fin 5) = (3 : Fin 4).succ from rfl, hy,
      show (3 : Fin 5) = (2 : Fin 4).succ from rfl, hy,
      show (2 : Fin 5) = (1 : Fin 4).succ from rfl, hy,
      show (1 : Fin 5) = (0 : Fin 4).succ from rfl, hy]
    rw [show y 0 x = _ from ideal_firstLayer program eps a word hprev]
    let control := PEB4CompactEOSDriver.initialControl program
    obtain ⟨hInit, hRun⟩ := PERunEOSBase.eos_required_slots (compactPhase program) control.property
    obtain ⟨gain, hg, hf⟩ := exact_tail_from_readBlock (width_ge q m) (wiring program) (compactPhase program)
      control.property hm word hInit hRun eps heps
    simp only [PETargetTail.layers] at hf
    refine ⟨gain, hg, ?_⟩
    rw [Option.some.injEq]
    exact hf

/-- A finite rational computation on the network and its input radius.
The extra guard also protects the length-weighted input stack at EOS. -/
def eosPrecisionFloor {d L : ℕ} (net : Fin L → LayerWeights d)
    (eps : ℚ) (baseline : Fin L → ℚ) (m : ℕ) : ℕ :=
  max 2 ⌈windowCoefficient net eps baseline⌉₊ + 6 + stackRadiusGuard m

/-- The J.6 EOS trajectory bound for an arbitrary fixed rational network,
stabilizer, and baseline. -/
noncomputable def eosError {d L : ℕ} (net : Fin L → LayerWeights d)
    (eps : ℚ) (baseline : Fin L → ℚ) (n a : ℕ) : ℝ :=
  ((n+2 : ℕ) : ℝ) * (windowGain net eps baseline (n+2) : ℝ)^(n+2) *
    (rowUnit (rowPrecision a 2 n 1) : ℝ)

theorem eosError_le {d L : ℕ} (net : Fin L → LayerWeights d)
    (eps : ℚ) (baseline : Fin L → ℚ) (m n a : ℕ)
    (ha : eosPrecisionFloor net eps baseline m ≤ a) :
    let E := eosError net eps baseline n a
    E ≤ 1/8 ∧ (PETargetDetect.stackBase m : ℝ)^n * E ≤ PERunStep.stackRadius m / 16 := by
  let C := max 2 ⌈windowCoefficient net eps baseline⌉₊
  let K := windowGain net eps baseline (n+2)
  let s := stackRadiusGuard m
  let B := (PETargetDetect.stackBase m : ℝ)
  let E := eosError net eps baseline n a
  have herr : E ≤ 1/(8*2^(s*(n+1))) :=
    quadratic_gain_eos_precision C K n a s ha
      (windowGain_le_quadratic net eps baseline (n+2))
  have ht : (1 : ℝ) ≤ (2 : ℝ)^(s*(n+1)) := one_le_pow₀ (by norm_num)
  have hB : 0 ≤ B := (PETargetDetect.stackBase_pos m).le
  have hbase : B ≤ (2 : ℝ)^s := (stackRadiusGuard_spec m).2
  have hE : 0 ≤ E := by unfold E eosError rowUnit; positivity
  have hw : (2 : ℝ)^s * B^n ≤ 2^(s*(n+1)) := calc
    (2 : ℝ)^s * B^n ≤ 2^s * (2^s)^n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB hbase _) (by positivity)
    _ = 2^(s*(n+1)) := by rw [← pow_mul, ← pow_add, Nat.mul_succ, Nat.add_comm (s*n) s]
  have hmul : E * (8*2^(s*(n+1))) ≤ 1 := (le_div_iff₀ (by positivity)).mp herr
  have hweighted : 8*E*B^n ≤ 1/(2 : ℝ)^s := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      8*E*B^n*2^s = E * (8*(2^s*B^n)) := by ring
      _ ≤ E * (8*2^(s*(n+1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (by norm_num)) hE
      _ ≤ 1 := hmul
  exact ⟨herr.trans (one_div_le_one_div_of_le (by norm_num) (by linarith)),
    by linarith only [hweighted.trans (stackRadiusGuard_spec m).1]⟩


open PEEOSMargins PEFirstFeedback PERunInductionStep PERunWeighted PERunPrecision PERunStack

/-- Baseline computed once from the actual fixed layers and embedding table. -/
def budgetBaseline (program : PEFixedMachine.Program q m) (eps : ℚ) : Fin 5 → ℚ :=
  standardBaseline (standardModel program eps 0 (Fin.elim0 : Fin 0 → Bool)) (compactBase m)

theorem baseline_fixed (program : PEFixedMachine.Program q m) (eps : ℚ)
    (a : Nat) (word : Fin n → Bool) :
    standardBaseline (standardModel program eps a word) (compactBase m) = budgetBaseline program eps :=
  rfl

def precisionFloor (program : PEFixedMachine.Program q m) (eps : ℚ) : Nat :=
  eosPrecisionFloor (weights program eps) eps (budgetBaseline program eps) m

theorem precisionFloor_pos (program : PEFixedMachine.Program q m) (eps : ℚ) :
    0 < precisionFloor program eps := by
  unfold precisionFloor eosPrecisionFloor
  omega

noncomputable def referenceEOSError (program : PEFixedMachine.Program q m) (eps : ℚ)
    (a : Nat) (_word : Fin n → Bool) : ℝ :=
  eosError (weights program eps) eps (budgetBaseline program eps) n a

/-- Robust EOS observables from the actual standard execution, with its
pointwise KV error and a first feedback call on the same stored hidden. -/
theorem eos_run_margins (program : PEFixedMachine.Program q m) (eps : ℚ) (heps : 0 < eps) (a : Nat)
    (word : Fin n → Bool) (hm : 2 ≤ m) (ha : precisionFloor program eps ≤ a) :
    let p := standardEvaluator program eps a word
    let S := PEGeometricReference.stackEncoding (PETargetDetect.stackBase m) word
    let control := PEB4CompactEOSDriver.initialControl program
    let E := referenceEOSError program eps a word
    ∃ (eos : State (weights program eps) (n+2)) (next : State (weights program eps) (n+3))
      (ideal : RealState (weights program eps) (n+2)) (x : Fin (halfWidth q m + halfWidth q m) → ℚ),
      run program eps a word (n+2) = some eos ∧
      run program eps a word (n+3) = some next ∧
      idealRun p (n+2) = some ideal ∧ RecordClose E eos ideal ∧
      eos.hidden = some x ∧ RobustEOS (layout program) control.val S E x ∧
      maxError ([] : Stack m) (inputStack hm word) (ratio (layout program) x (layout program).leftStack)
        (ratio (layout program) x (layout program).rightStack) ≤ PERunStep.stackRadius m / 2 ∧
      PEJ5KVOnline.step (p.radii (n+2)) p.bias p.eps p.pe p.a p.k0 p.len p.dmax eos
        (.feedback (p.offset (n+2))) = some next ∧
      (Input.feedback (p.offset (n+2))).prepare eos.hidden = some (fun c => x c + p.offset (n+2)) ∧
      (∀ j h (i : Fin (n+2)), next.cache j h i.castSucc = eos.cache j h i ∧
        next.birth j h i.castSucc = eos.birth j h i) ∧ OnBirthGrid next := by
  let model := standardModel program eps a word
  let E := referenceEOSError program eps a word
  obtain ⟨small, hstack⟩ := eosError_le (weights program eps) eps (budgetBaseline program eps) m n a ha
  have hpos : 0 < precisionFloor program eps := precisionFloor_pos program eps
  have apos : 0 < a := hpos.trans_le ha
  have hwidth := width_ge q m
  have : NeZero (halfWidth q m + halfWidth q m) := ⟨by omega⟩
  obtain ⟨eos, next, x, heos, hnext, hx, hstep, hprepare, hcache, hgrid⟩ :=
    run_through_firstFeedback program eps a word
  obtain ⟨num, ideal, hn, hi, hc⟩ :=
    runStandardOnline_trajectory_error model (compactBase m) (PEFixedBudgets.base_gt_one m)
      (n+2) (first_raw program eps a word) (by decide) apos heps
      le_rfl (fun j h => by rw [(head_dimensions program eps j h).1]; omega)
      (fun j h => by rw [(head_dimensions program eps j h).1]; exact Nat.le_add_right _ _)
      (fun j h => by rw [(head_dimensions program eps j h).2]; exact Nat.le_add_right _ _)
      (n+2) le_rfl
  have hsame : num = eos := Option.some.inj (hn.symm.trans heos)
  subst num
  obtain ⟨gain, hg, hideal⟩ := ideal_eos_reference program eps heps a word hm hi
  have err := hc.1
  rw [hx, hideal] at err
  have obs := robustEOS_of_dist _ (compactPhase program)
    (PEB4CompactEOSDriver.initialControl program).property _ gain E
    (stackEncoding_abs_le_one hm word) hg small x err
  exact ⟨eos, next, ideal, x, heos, hnext, hi, hc, hx, obs, obs.weighted_stacks hm word hstack,
    hstep, hprepare, hcache, hgrid⟩



set_option maxHeartbeats 2200000 in
/-- The arithmetic charge of an actual standard feedback row against an
exact evaluation on that same prepared input and the same frozen cache.
Positional approximation is budgeted separately by J.6. -/
theorem run_arithmetic_rounding (program : PEFixedMachine.Program q m) (eps : ℚ)
    (heps : 0 < eps) (a : Nat) (ha : 0 < a) (word : Fin n → Bool) (i : Nat) :
    let p := standardEvaluator program eps a word
    ∃ (old : State (weights program eps) i) (next : State (weights program eps) (i+1))
      (x y : Fin (halfWidth q m + halfWidth q m) → ℚ),
      run program eps a word i = some old ∧ run program eps a word (i+1) = some next ∧
      (numericInput (p.mode i) (p.offset i)).prepare old.hidden = some x ∧ next.hidden = some y ∧
      dist (realVector y) (exactPrefix (weights program eps) p.bias p.eps old.cache
        (realVector x) 5 le_rfl) ≤ (rowUnit (rowPrecision a 2 n (i+1)) : ℝ) / 2 := by
  let model := standardModel program eps a word
  let p := standardEvaluator program eps a word
  let net := weights program eps
  let inputs := fun j => numericInput (p.mode j) (p.offset j)
  have hwidth := width_ge q m
  have : NeZero (halfWidth q m + halfWidth q m) := ⟨by omega⟩
  have hq j h : 0 < ((net j).heads h).qkDim := by rw [(head_dimensions program eps j h).1]; omega
  have hqm j h : ((net j).heads h).qkDim ≤ model.dmax := by
    rw [(head_dimensions program eps j h).1]
    exact Nat.le_add_right _ _
  have hvm j h : ((net j).heads h).valueDim ≤ model.dmax := by
    rw [(head_dimensions program eps j h).2]
    exact Nat.le_add_right _ _
  obtain ⟨old, ideal, hold, hideal, hclose⟩ :=
    runStandardOnline_trajectory_error model (compactBase m) (PEFixedBudgets.base_gt_one m)
      i (first_raw program eps a word) (by decide) ha heps le_rfl hq hqm hvm i le_rfl
  obtain ⟨next, _, hnext, _⟩ := run_has_hidden program eps a word i
  have hRunNext : runOnline net p.radii p.bias p.eps p.pe p.a p.k0 p.len p.dmax inputs (i+1) =
      some next := hnext
  obtain ⟨prev, x, hp, hx⟩ := PEJ5KVSavedError.runOnline_birth_input_exists
    net p.radii p.bias p.eps p.pe p.a p.k0 p.len p.dmax inputs (Nat.lt_succ_self i) hRunNext
  have hRunOld : runOnline net p.radii p.bias p.eps p.pe p.a p.k0 p.len p.dmax inputs i = some old :=
    hold
  have hp' : prev = old := Option.some.inj (hp.symm.trans hRunOld)
  subst prev
  obtain ⟨yIdeal, hyIdeal, _⟩ := prepare_inputs_close (p.mode i) (p.offset i) (p.exactOffset i)
    _ old.hidden ideal.hidden (by unfold rowUnit; positivity) hclose.1 hx
  have hrad := standard_ranges model (compactBase m) (PEFixedBudgets.base_gt_one m)
    (by decide) ha heps le_rfl hqm hvm (i+1)
    i (Nat.lt_succ_self i) old ideal x yIdeal hold hideal hx hyIdeal
  have hR (j : Fin 5) : 0 ≤ p.radii i j := by
    exact_mod_cast (norm_nonneg _).trans (hrad.localExact j)
  have hgrid := runOnline_onGrid net p.radii p.bias p.eps p.pe p.a p.k0 p.len p.dmax inputs i hRunOld
  let out := referencePrefix net (p.radii i) p.bias p.eps p.pe p.a p.k0 p.len p.dmax old.cache x 5 le_rfl
  have hrow : runRow net (p.radii i) p.bias p.eps p.pe p.a p.k0 p.len p.dmax
      old.cache old.birth x = some out :=
    runRow_eq_reference net (p.radii i) p.bias p.eps p.pe p.a p.k0 p.len p.dmax old.cache old.birth x hgrid
  have hs : PEJ5KVOnline.step (p.radii i) p.bias p.eps p.pe p.a p.k0 p.len p.dmax old
      (inputs i) = some next := by
    change ((runOnline net p.radii p.bias p.eps p.pe p.a p.k0 p.len p.dmax inputs i).bind
      (fun s => PEJ5KVOnline.step (p.radii i) p.bias p.eps p.pe p.a p.k0 p.len p.dmax s (inputs i))) =
      some next at hRunNext
    simpa only [hRunOld, Option.bind_some] using hRunNext
  unfold PEJ5KVOnline.step at hs
  simp only [hx, bind, Option.bind_some, pure] at hs
  have hrow' : runRow (weights program eps) (p.radii i) p.bias p.eps p.pe p.a p.k0 p.len p.dmax
      old.cache old.birth x = some out := hrow
  rw [hrow'] at hs
  simp only [Option.bind_some, Option.some.injEq] at hs
  have hNextHidden : next.hidden = some out.hidden := by rw [← hs]; rfl
  have err := runRow_record_error net (p.radii i) p.bias p.eps p.pe p.a p.k0 p.len p.dmax
    old.cache old.birth x hgrid heps hR le_rfl hq hqm hvm
    hrad.numeric hrad.localExact hrad.key hrad.value hrow
  exact ⟨old, next, x, out.hidden, hold, hnext, hx, hNextHidden, err.1⟩

/-- The same rational row schedule also pays the common-mode offset error. -/
theorem position_halfBudget (program : PEFixedMachine.Program q m) (eps : ℚ)
    (a : Nat) (word : Fin n → Bool) (i : Nat) :
    let p := standardEvaluator program eps a word
    (windowGain (weights program eps) eps (budgetBaseline program eps) (i+1) : ℝ) *
      positionError p i ≤ (rowUnit (rowPrecision a 2 n (i+1)) : ℝ) / 2 :=
  standard_position_halfBudget (standardModel program eps a word) (compactBase m)
    (PEFixedBudgets.base_gt_one m) i


/-- A standard rounded row can be decoded once the exact local row has
the logical paired shape. This theorem also applies to nonempty left stacks.
The simulator proves the logical row; the bound here accounts for the
arithmetic perturbation and produces the fixed 1/4 readout threshold. -/
theorem rounded_pair_readout {p : Nat} (l : Layout p) (v : V p)
    (k η : ℝ) (x : Fin (p+p) → ℚ) (hk : 1/2 ≤ k) (hη : η ≤ 1/8)
    (hc : v l.carrier = 1) (hl : |v l.leftStack| ≤ 1) (hr : |v l.rightStack| ≤ 1)
    (hclose : dist (realVector x) (WithLp.toLp 2 (k • pair v)) ≤ η) :
    1/4 ≤ x (Fin.castAdd p l.carrier) ∧
      |ratio l x l.leftStack - v l.leftStack| ≤ 8*η ∧
      |ratio l x l.rightStack - v l.rightStack| ≤ 8*η ∧
      ∀ (j : Fin p) (b : Bool), v j = (if b then 1 else 0) →
        (1/4 ≤ x (Fin.castAdd p j) ↔ b = true) := by
  have hcoord (j : Fin p) : |(x (Fin.castAdd p j) : ℝ) - k * v j| ≤ η := by
    have hp := (PiLp.dist_apply_le (realVector x)
      (WithLp.toLp 2 (k • pair v) : EuclideanSpace ℝ (Fin (p+p))) (Fin.castAdd p j)).trans hclose
    simpa only [Real.dist_eq, realVector, PiLp.toLp_apply, Pi.smul_apply, smul_eq_mul,
      pair, Fin.append_left] using hp
  obtain ⟨hcarrier, hleft, hright⟩ := output_handoff l (asReal x) k (v l.leftStack) (v l.rightStack) η
    hk (by linarith) hl hr (by simpa only [positive, hc, mul_one] using hcoord l.carrier)
    (by simpa only [positive] using hcoord l.leftStack)
    (by simpa only [positive] using hcoord l.rightStack)
  have quarter : ((1/4 : ℚ) : ℝ) = 1/4 := by norm_num
  change (1/4 : ℝ) ≤ (x (Fin.castAdd p l.carrier) : ℝ) at hcarrier
  refine ⟨(Rat.cast_le (K := ℝ)).mp (by simpa only [quarter] using hcarrier), ?_, ?_, ?_⟩
  · simpa only [ratio] using hleft
  · simpa only [ratio] using hright
  · intro j b hb
    have ht := hcoord j
    rw [hb] at ht
    cases b
    · simp only [Bool.false_eq_true, if_false, mul_zero, sub_zero] at ht
      have hsmall : (x (Fin.castAdd p j) : ℝ) < 1/4 := by linarith [(abs_le.mp ht).2]
      have hlt : x (Fin.castAdd p j) < 1/4 :=
        (Rat.cast_lt (K := ℝ)).mp (by simpa only [quarter] using hsmall)
      exact ⟨fun h => (hlt.not_ge h).elim, fun h => by cases h⟩
    · simp only [if_true, mul_one] at ht
      have hlarge : (1/4 : ℝ) ≤ (x (Fin.castAdd p j) : ℝ) := by linarith [(abs_le.mp ht).1]
      exact ⟨fun _ => rfl, fun _ =>
        (Rat.cast_le (K := ℝ)).mp (by simpa only [quarter] using hlarge)⟩

/-- Both local charges of the standard evaluator fit the same grid unit;
propagation of an old record error is a separate term. -/
theorem standard_localCharge_le (program : PEFixedMachine.Program q m) (eps : ℚ)
    (a : Nat) (word : Fin n → Bool) (i : Nat) :
    let p := standardEvaluator program eps a word
    localCharge p (windowGain (weights program eps) eps (budgetBaseline program eps) (i+1) : ℝ) i ≤
      (rowUnit (rowPrecision a 2 n (i+1)) : ℝ) := by
  apply localCharge_le_rowUnit
  exact position_halfBudget program eps a word i

-- Two concrete fixed gains, on a compact one-state binary layout.
#guard gain 1 2 1 = 34
#guard gain 1 2 (3/2) = 63


/-- The standard physical grid always allows a fixed coefficient to make the
per-position roundoff unit at most a specified positive rational tolerance. -/
def rowMarginFloor (tol : ℚ) : ℕ := guardBits (1 / tol)

theorem dyadic_mul_le_of_guard {N tol : ℝ} {a : ℕ} (htol : 0 < tol)
    (h : N / tol ≤ (2 : ℝ)^a) : N * (1 / (2 : ℝ)^a) ≤ tol := by
  rw [mul_one_div, div_le_iff₀ (by positivity)]
  simpa only [mul_comm tol] using (div_le_iff₀ htol).mp h

theorem rowErrorUnit_le_margin (tol : ℚ) (htol : 0 < tol) (a n i : ℕ)
    (ha : rowMarginFloor tol ≤ a) : rowErrorUnit a n i ≤ (tol : ℝ) := by
  have hp : (1 : ℝ) / (tol : ℝ) ≤ (2 : ℝ)^a := by
    exact_mod_cast (guardBits_le_iff _ _).mp ha
  have hpos : (0 : ℝ) < (tol : ℝ) := by exact_mod_cast htol
  have h := dyadic_mul_le_of_guard hpos hp
  rw [one_mul] at h
  exact (rowErrorUnit_le a a n i le_rfl).trans h

/-- A rational guard making the K.2 weighted sum of adjacent grid units
small when the row error carries the fixed nonnegative envelope `C`. -/
def weightedPrecisionFloor (B C tol : ℚ) : ℕ :=
  guardBits (max (2*B^2) (4*C*B^4/tol))

theorem weightedRowUnits_sum_le (B C tol : ℚ) (hB : 1 ≤ B) (hC : 0 ≤ C)
    (htol : 0 < tol) (a n I t : ℕ) (ha : weightedPrecisionFloor B C tol ≤ a)
    (hI : n+2 ≤ I) :
    (C : ℝ) * (∑ j ∈ Finset.range t, (B : ℝ)^(n+2*j+4) *
      (rowErrorUnit a n (I+j) + rowErrorUnit a n (I+j+1))) ≤ (tol : ℝ) := by
  let u : ℝ := 1 / (2 : ℝ)^a
  have hBR : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hCR : (0 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
  have htolR : (0 : ℝ) < (tol : ℝ) := by exact_mod_cast htol
  have hpow := (guardBits_le_iff _ _).mp ha
  have hBpow : 2*(B:ℝ)^2 ≤ (2 : ℝ)^a := by
    exact_mod_cast (le_max_left _ _).trans hpow
  have hCpow : 4*(C:ℝ)*(B:ℝ)^4/(tol:ℝ) ≤ (2 : ℝ)^a := by
    exact_mod_cast (le_max_right _ _).trans hpow
  have hdecay : (B:ℝ)^2*u ≤ 1/2 := by
    dsimp only [u]
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith only [hBpow]
  have hu0 : 0 ≤ u := by unfold u; positivity
  have hu1 : u ≤ 1 := by
    unfold u
    exact (div_le_self zero_le_one (one_le_pow₀ (by norm_num))).trans_eq rfl
  have hu4 : u^4 ≤ u := by
    simpa only [pow_one] using pow_le_pow_of_le_one hu0 hu1 (show 1 ≤ (4 : ℕ) by decide)
  have hsum := weighted_dyadic_sum_le (B:ℝ) hBR a n I t hI hdecay
  calc
    _ ≤ (C:ℝ) * (4*(B:ℝ)^4*u^4) := mul_le_mul_of_nonneg_left hsum hCR
    _ = (4*(C:ℝ)*(B:ℝ)^4)*u^4 := by ring
    _ ≤ (4*(C:ℝ)*(B:ℝ)^4)*u := mul_le_mul_of_nonneg_left hu4 (by positivity)
    _ ≤ _ := dyadic_mul_le_of_guard htolR hCpow


/-- One coefficient controls the EOS margin, the per-row threshold
margin, and the accumulated decoded-stack charge. The factor eight
is the ratio error conversion in `rounded_pair_readout`. -/
def computedPrecision (program : PEFixedMachine.Program q m) (eps : ℚ) : Nat :=
  max (precisionFloor program eps)
    (max (rowMarginFloor (1/8))
      (weightedPrecisionFloor (PEFixedBudgets.base m) 8 (PEB4ComputablePrecision.radiusQ m / 4)))

theorem computedPrecision_sound (program : PEFixedMachine.Program q m) (eps : ℚ)
    (a : Nat) (word : Fin n → Bool) (ha : computedPrecision program eps ≤ a) :
    let E := referenceEOSError program eps a word
    precisionFloor program eps ≤ a ∧ E ≤ 1/8 ∧
      (PETargetDetect.stackBase m : ℝ)^n * E ≤ PERunStep.stackRadius m / 16 ∧
      (∀ i : Nat, (rowUnit (rowPrecision a 2 n i) : ℝ) ≤ 1/8) ∧
      ∀ (I t : Nat), n+2 ≤ I →
        (∑ j ∈ Finset.range t, 8 * (PETargetDetect.stackBase m : ℝ)^(n+2*j+4) *
          (rowUnit (rowPrecision a 2 n (I+j+1)) : ℝ)) ≤ PERunStep.stackRadius m / 4 := by
  dsimp only
  have hEOS : precisionFloor program eps ≤ a := (le_max_left _ _).trans ha
  obtain ⟨hE, hStack⟩ := eosError_le (weights program eps) eps (budgetBaseline program eps) m n a hEOS
  have hRun : max (rowMarginFloor (1/8))
      (weightedPrecisionFloor (PEFixedBudgets.base m) 8 (PEB4ComputablePrecision.radiusQ m / 4)) ≤ a :=
    (le_max_right _ _).trans ha
  refine ⟨hEOS, hE, hStack, ?_, ?_⟩
  · intro i
    have h := rowErrorUnit_le_margin (1/8) (by norm_num) a n i ((le_max_left _ _).trans hRun)
    simpa only [rowErrorUnit, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h
  · intro I t hI
    let B := PEFixedBudgets.base m
    let R := PEB4ComputablePrecision.radiusQ m
    have hB : 1 ≤ B := (PEFixedBudgets.base_gt_one m).le
    have hBR : (B : ℝ) = PETargetDetect.stackBase m := compactBase_real m
    have hB0 : 0 ≤ (B : ℝ) := by exact_mod_cast (zero_le_one.trans hB)
    have htol : 0 < R / 4 := div_pos (PEB4ComputablePrecision.radiusQ_pos m) (by norm_num)
    have hsum := weightedRowUnits_sum_le B 8 (R/4) hB (by norm_num) htol a n I t
      ((le_max_right _ _).trans hRun) hI
    simp only [Rat.cast_ofNat, Rat.cast_div, R, PEB4ComputablePrecision.cast_radiusQ,
      Finset.mul_sum] at hsum
    apply le_trans _ hsum
    apply Finset.sum_le_sum
    intro j _
    rw [← hBR]
    change 8 * (B : ℝ)^(n+2*j+4) * PERunPrecision.rowErrorUnit a n (I+j+1) ≤ _
    rw [mul_assoc 8]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (PERunPrecision.rowErrorUnit_nonneg ..))
        (pow_nonneg hB0 _)) (by norm_num)


/-- Transfer the main induction's exact local paired result to the
actual next RUN row. The premise describes this row on its saved KV and
prepared input; the proof below pays the arithmetic error from the
computed grid, and returns the fixed thresholds and stack-ratio bounds. -/
theorem run_margins (program : PEFixedMachine.Program q m) (eps : ℚ) (heps : 0 < eps)
    (a : Nat) (ha : computedPrecision program eps ≤ a) (word : Fin n → Bool)
    (i : Nat) (hi : n+2 ≤ i) (v : V (halfWidth q m))
    (hc : v (layout program).carrier = 1)
    (hl : |v (layout program).leftStack| ≤ 1) (hr : |v (layout program).rightStack| ≤ 1)
    (href : let p := standardEvaluator program eps a word
      ∀ (old : State (weights program eps) i) (x : Fin (halfWidth q m + halfWidth q m) → ℚ),
        run program eps a word i = some old →
        (Input.feedback (p.offset i)).prepare old.hidden = some x →
        ∃ k : ℝ, 1/2 ≤ k ∧
          exactPrefix (weights program eps) p.bias p.eps old.cache (realVector x) 5 le_rfl =
            WithLp.toLp 2 (k • pair v)) :
    let η := (rowUnit (rowPrecision a 2 n (i+1)) : ℝ) / 2
    let l := layout program
    ∃ (next : State (weights program eps) (i+1)) (y : Fin (halfWidth q m + halfWidth q m) → ℚ),
      run program eps a word (i+1) = some next ∧ next.hidden = some y ∧
      1/4 ≤ y (Fin.castAdd (halfWidth q m) l.carrier) ∧
      |ratio l y l.leftStack - v l.leftStack| ≤ 8*η ∧
      |ratio l y l.rightStack - v l.rightStack| ≤ 8*η ∧
      ∀ (j : Fin (halfWidth q m)) (b : Bool), v j = (if b then 1 else 0) →
        (1/4 ≤ y (Fin.castAdd (halfWidth q m) j) ↔ b = true) := by
  let p := standardEvaluator program eps a word
  obtain ⟨hEOS, _, _, hu, _⟩ := computedPrecision_sound program eps a word ha
  have apos := (precisionFloor_pos program eps).trans_le hEOS
  obtain ⟨old, next, x, y, hold, hnext, hx, hy, hround⟩ :=
    run_arithmetic_rounding program eps heps a apos word i
  have hm : p.mode i = .feedback := mode_feedback program eps a word hi
  have hp : (Input.feedback (p.offset i)).prepare old.hidden = some x := by
    change (numericInput (p.mode i) (p.offset i)).prepare old.hidden = some x at hx
    rwa [hm] at hx
  obtain ⟨k, hk, hreal⟩ := href old x hold hp
  rw [hreal] at hround
  have hη : (rowUnit (rowPrecision a 2 n (i+1)) : ℝ) / 2 ≤ 1/8 := by linarith [hu (i+1)]
  exact ⟨next, y, hnext, hy, rounded_pair_readout _ v k _ y hk hη hc hl hr hround⟩


end CoconutDecember.PET1RationalEps

namespace CoconutDecember.PET1RationalEps.Scale

open A7 I4 PECleanup PEEOSMargins

/-- The gain depends only on the fixed half-width, stabilizer, and
geometric base. Both loading and simulation use this integer as a rational
weight multiplier. -/
def fixedGainQ (p : ℕ) (eps B : ℚ) : ℚ :=
  PEEOSScaleBudget.fixedGain p eps B

theorem fixedGainQ_pos (p : ℕ) (eps B : ℚ) : 0 < fixedGainQ p eps B := by
  unfold fixedGainQ
  exact_mod_cast PEEOSScaleBudget.fixedGain_pos p eps B

theorem fixedGainQ_one (p m : ℕ) :
    fixedGainQ p 1 (PEFixedBudgets.base m) = PEFixedBudgets.modelGain p m := rfl

/-- The four rational inequalities in (B.28). -/
theorem b28Conditions (p : ℕ) (eps B : ℚ) :
    eps * (3/(p : ℚ) + eps) / ((B-1)/B)^2 ≤ (fixedGainQ p eps B)^2 ∧
    4 * eps ≤ (fixedGainQ p eps B)^2 ∧
    4 * eps * (2/(p : ℚ) + eps) ≤ (fixedGainQ p eps B)^2 ∧
    eps * (2 + 16 * (1+eps)) ≤ (fixedGainQ p eps B)^2 := by
  simpa only [PEEOSScaleBudget.gainThresholdSq, max_le_iff, fixedGainQ] using
    PEEOSScaleBudget.fixedGain_B28 p eps B

theorem fixedGainQ_load (p : ℕ) (eps B : ℚ) (hB : 1 < B) :
    (eps : ℝ) * (3/(p : ℝ) + eps) ≤
      (fixedGainQ p eps B : ℝ)^2 * (((B : ℝ)-1)/B)^2 := by
  simpa only [fixedGainQ, Rat.cast_natCast] using
    PEEOSScaleBudget.fixedGain_loading_condition p eps B hB

theorem fixedGainQ_pure (p : ℕ) (eps B : ℚ) (heps : 0 < eps) :
    4*(eps : ℝ) ≤ (fixedGainQ p eps B : ℝ)^2 ∧
      4*(eps : ℝ)^2 ≤ (fixedGainQ p eps B : ℝ)^2 := by
  simpa only [fixedGainQ, Rat.cast_natCast] using
    PEEOSScaleBudget.fixedGain_pure_conditions p eps B heps

theorem fixedGainQ_cleanup (p : ℕ) (eps B : ℚ) :
    (eps : ℝ) * (2 + 16 * (1+(eps : ℝ))) ≤ (fixedGainQ p eps B : ℝ)^2 := by
  exact_mod_cast (b28Conditions p eps B).2.2.2

/-- Bound the B.27 read-block recurrence, including its real attention
moment. Neither the gain nor the upper bound depends on a row position. -/
theorem fixedGainQ_read_margin (p : ℕ) (eps B : ℚ) (heps : 0 < eps)
    (stateMoment attentionMoment eta : ℝ)
    (hs : stateMoment ≤ 1) (ha : attentionMoment ≤ 2/(p : ℝ))
    (hη : 0 ≤ eta) (hη₂ : eta ≤ 2) :
    let K := (fixedGainQ p eps B : ℝ)
    let e := (eps : ℝ)
    let next := stateMoment + e/K^2 * (stateMoment + (attentionMoment+e)*eta)
    next ≤ 5/4 + eta/4 ∧ next ≤ 2 := by
  dsimp only
  let e := (eps : ℝ)
  let K := (fixedGainQ p eps B : ℝ)
  have he : 0 < e := by dsimp only [e]; exact_mod_cast heps
  have hK : 0 < K := by dsimp only [K]; exact_mod_cast fixedGainQ_pos p eps B
  have hG : 4*e ≤ K^2 := by dsimp only [e, K]; exact_mod_cast (b28Conditions p eps B).2.1
  have hGa : 4*e*(2/(p : ℝ)+e) ≤ K^2 := by
    have h := (Rat.cast_le (K := ℝ)).2 (b28Conditions p eps B).2.2.1
    push_cast at h
    exact h
  have hF : e/K^2 ≤ 1/4 := (div_le_iff₀ (sq_pos_of_pos hK)).2 (by linarith)
  have hA : e/K^2 * (attentionMoment+e) ≤ 1/4 := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (sq_pos_of_pos hK)).2
    have hmul := mul_le_mul_of_nonneg_left (add_le_add_right ha e) he.le
    linarith only [hmul, hGa]
  have hS := mul_le_mul_of_nonneg_left hs (show 0 ≤ e/K^2 by positivity)
  have hEta := mul_le_mul_of_nonneg_right hA hη
  have hnext : stateMoment + e/K^2 * (stateMoment + (attentionMoment+e)*eta) ≤
      5/4 + eta/4 := by
    rw [mul_add, ← mul_assoc]
    linarith only [hs, hS, hF, hEta]
  exact ⟨hnext, hnext.trans (by linarith only [hη₂])⟩

/-- The exact A.7 output carrier for the same gain as the EOS load. -/
theorem fixedGainQ_cleanup_scale {p : ℕ} (v : V p) (carrier : Fin p)
    (eps B : ℚ) (γ : ℝ) (heps : 0 < eps) (hγ : 0 < γ)
    (hγ₂ : γ⁻¹^2 ≤ halfMoment v + 3*(eps : ℝ))
    (hv : halfMoment v ≤ 1) (hone : v carrier = 1) :
    let ref := γ • v
    let κ := scale eps 1 (fixedGainQ p eps B) (halfMoment ref) * ref carrier
    0 < κ ∧ κ⁻¹^2 < 2 ∧ 1/2 ≤ κ := by
  exact PERunWriteScale.cleanupScale_margin v carrier eps (fixedGainQ p eps B) γ
    (by exact_mod_cast heps) (by exact_mod_cast fixedGainQ_pos p eps B) hγ hγ₂ hv hone
    (fixedGainQ_cleanup p eps B)

#guard fixedGainQ 16 1 8 = 34
#guard fixedGainQ 16 (1/2) 8 = 13


open PEFirstFeedback (positive)
open PERunFeedback (runWrite StoredFields)
open PERunPrecision (cleanupEta)

/-- In the final exact normalization, the same gain gives a paired
successor with a positive carrier of at least one half. -/
theorem fixedGainQ_exact_cleanup_output {p : ℕ} [NeZero p] (v : V p)
    (carrier : Fin p) (eps B : ℚ) (γ : ℝ) (heps : 0 < eps) (hγ : 0 < γ)
    (hγ₂ : γ⁻¹^2 ≤ halfMoment v + 3*(eps : ℝ))
    (hv : halfMoment v ≤ 1) (hone : v carrier = 1) :
    let K := (fixedGainQ p eps B : ℝ)
    let ref := γ • v
    let κ := scale eps 1 K (halfMoment ref) * ref carrier
    1/2 ≤ κ ∧
      exactNormalize eps (WithLp.toLp 2 (K • pair ref)) = WithLp.toLp 2 (κ • pair v) := by
  exact ⟨(fixedGainQ_cleanup_scale v carrier eps B γ heps hγ hγ₂ hv hone).2.2,
    PERunWriteScale.exactCleanupOutput v carrier eps (fixedGainQ p eps B) γ hone⟩

/-- A physical entrance error guarantees the plateau conditions for the
computed J.4 rational denominator and acceptance readout. -/
theorem fixedGainQ_cleanup_readout {p : ℕ} (l : Layout p) (q : Fin p)
    (eps B lower upper tolerance : ℚ) (z : Fin (p+p) → ℚ) (steps bits : ℕ)
    (ref : V p) (δ : ℝ) (href : Reference l q ref) (ha : ¬ kept l l.accept)
    (hδ : δ ≤ ref l.carrier / (32*((l.controls.card : ℝ)+1)))
    (herr : ∀ j, |(z j : ℝ) - pair ref j| ≤ δ)
    (hLower : 0 < lower) (hOrdered : lower ≤ upper) (hlo : lower^2 ≤ eps)
    (hhi : J4.radicand eps (PECleanupQ.residualQ l (fixedGainQ p eps B) z) ≤ upper^2)
    (hTol : 0 ≤ tolerance) (hSteps : (upper-lower)/2^steps ≤ tolerance) :
    let y := PECleanupQ.cleanupNormalize l (fixedGainQ p eps B) eps lower upper tolerance z steps bits
    PEObservation.readout l y = if q ∈ l.accepting then y (Fin.castAdd p l.carrier) else 0 := by
  let K := fixedGainQ p eps B
  have hb := J4.sharedDenominator_spec eps (PECleanupQ.residualQ l K z) lower upper tolerance
    steps hLower hOrdered hlo hhi hTol hSteps
  have hLowerReal : (0 : ℝ) < lower := by exact_mod_cast hLower
  have hp := plateaus_of_physical_error l q (fun j => (z j : ℝ)) ref δ href herr hδ
  exact PEObservation.cleanupNormalize_readout l K eps lower upper tolerance z steps bits q ha
    (hLowerReal.trans_le (hb.1.trans hb.2.1)) hp.positive hp.control

/-- Specialize the implemented K.1 write at the same gain and stabilizer
as loading. The caller supplies the last-FFN entrance error and the
allocated write budget for the actual row. -/
theorem fixedGainQ_runWrite_handoff {p L : ℕ} [NeZero p]
    (l : Layout p) (q : Fin p) (eps B : ℚ) (heps : 0 < eps)
    (z : Fin (p+p) → ℚ) (a n i dmax : ℕ) (C : ℕ → ℚ) (M : ℕ → Fin L → ℚ)
    (last : Fin L) (v : V p) (γ δ left right : ℝ)
    (hmax : p+p ≤ dmax) (hC : 0 < C i) (hM : ∀ k, 0 < M i k)
    (hγ : 0 < γ) (hγ₂ : γ⁻¹^2 ≤ halfMoment v + 3*(eps : ℝ))
    (hv : halfMoment v ≤ 1) (hone : v l.carrier = 1)
    (href : Reference l q (γ • v)) (ha : ¬ kept l l.accept)
    (hc : ∀ k ∈ l.controls, ¬ kept l k ∧ k ≠ l.accept)
    (hlayout : ∀ k, kept l k ∨ k = l.accept ∨ k ∈ l.controls ∨ k = l.run → 5 ≤ k.val)
    (haRef : (γ • v) l.accept = if q ∈ l.accepting then (γ • v) l.carrier else 0)
    (hleft : (γ • v) l.leftStack = (γ • v) l.carrier * left)
    (hright : (γ • v) l.rightStack = (γ • v) l.carrier * right)
    (hl : |left| ≤ 1) (hr : |right| ≤ 1)
    (hδ : δ ≤ (γ • v) l.carrier / (32 * ((l.controls.card : ℝ)+1)))
    (herr : ∀ k, |(z k : ℝ) - pair (γ • v) k| ≤ δ)
    (hη : cleanupEta p a n i (C i) (M i last) (fixedGainQ p eps B) eps δ ≤ 1/4) :
    let K := fixedGainQ p eps B
    let y := runWrite l K eps z a n i dmax C M last
    let yr : V (p+p) := fun j => (y j : ℝ)
    let η := cleanupEta p a n i (C i) (M i last) K eps δ
    StoredFields l q yr ∧
      1/4 ≤ positive yr l.carrier ∧
      |positive yr l.leftStack / positive yr l.carrier - left| ≤ 8*η ∧
      |positive yr l.rightStack / positive yr l.carrier - right| ≤ 8*η ∧
      ((1/4 : ℚ) ≤ PEObservation.readout l y ↔ q ∈ l.accepting) ∧
      ∀ k : Fin p, k.val < 5 → y (Fin.castAdd p k) = 0 ∧ y (Fin.natAdd p k) = 0 := by
  let K := fixedGainQ p eps B
  let y := runWrite l K eps z a n i dmax C M last
  let yr : V (p+p) := fun j => (y j : ℝ)
  have hκ := (fixedGainQ_cleanup_scale v l.carrier eps B γ heps hγ hγ₂ hv hone).2.2
  obtain ⟨fields, zeros⟩ := PERunFeedback.runWrite_fields l q K eps z a n i dmax C M
    last (γ • v) δ href ha hc hlayout hδ herr
  obtain ⟨hcarrier, hL, hR⟩ := PERunFeedback.runWrite_ratios l q K eps z a n i dmax C M
    last (γ • v) δ left right hmax heps hC hM href ha haRef hleft hright hl hr hδ herr hκ hη
  have hcarrierQ : (1/4 : ℚ) ≤ y (Fin.castAdd p l.carrier) := by
    change (1/4 : ℝ) ≤ (y (Fin.castAdd p l.carrier) : ℝ) at hcarrier
    apply (Rat.cast_le (K := ℝ)).mp
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hcarrier
  have hread : PEObservation.readout l y =
      if q ∈ l.accepting then y (Fin.castAdd p l.carrier) else 0 := by
    by_cases hq : q ∈ l.accepting
    · rw [if_pos hq]
      have hr := fields.accept
      rw [if_pos hq] at hr
      change (PEObservation.readout l y : ℝ) = (y (Fin.castAdd p l.carrier) : ℝ) at hr
      exact_mod_cast hr
    · rw [if_neg hq]
      have hr := fields.accept
      rw [if_neg hq] at hr
      change (PEObservation.readout l y : ℝ) = 0 at hr
      exact_mod_cast hr
  exact ⟨fields, hcarrier, hL, hR,
    PEObservation.reachesThreshold_iff l y q (1/4) (by norm_num) hcarrierQ hread, zeros⟩



private def testLayout : Layout 16 where
  carrier := 5
  leftStack := 6
  rightStack := 7
  accept := 11
  run := 10
  controls := {8, 9}
  accepting := {8}
  accepting_sub := by simp

private def testWrite (eps : ℚ) (q : Fin 16) : Fin 32 → ℚ :=
  let half : Fin 16 → ℚ := fun i => if i = 5 ∨ i = q ∨ i = 10 then 1 else 0
  let physical := Fin.append half (fun i => -half i)
  runWrite testLayout (fixedGainQ 16 eps 8) eps physical 2 0 2 32
    (fun _ => 1) (fun _ (_ : Fin 1) => 1) 0

#guard (1/4 : ℚ) ≤ PEObservation.readout testLayout (testWrite 1 8)
#guard (1/4 : ℚ) ≤ PEObservation.readout testLayout (testWrite (1/2) 8)
#guard PEObservation.readout testLayout (testWrite (1/2) 9) = 0

end CoconutDecember.PET1RationalEps.Scale

namespace CoconutDecember.PET1RationalEps.Scale

open A7 I4 I10 J5 PECleanup
open PERunFeedback (runWrite)

/-- The rational FFN of the assigned A.7 layer equals the rational
cleanup residual, via the already proved real matrix identity. -/
theorem standardCleanupResidual {p : ℕ} (l : Layout p) (K : ℚ) (z : Fin (p+p) → ℚ) :
    ffnResidual ((PEFixedBudgets.cleanupCircuit l).layer K) (LayerBiases.zero _) z =
      PECleanupQ.residualQ l K z := by
  have h : realVector (ffnResidual ((PEFixedBudgets.cleanupCircuit l).layer K)
      (LayerBiases.zero _) z) = realVector (PECleanupQ.residualQ l K z) := by
    rw [realVector_ffnResidual, PEFixedBudgets.cleanupLayer_residual]
    change WithLp.toLp 2 (PECleanup.residual l (K : ℝ) (fun j => (z j : ℝ))) =
      WithLp.toLp 2 (fun j => (PECleanupQ.residualQ l K z j : ℝ))
    rw [PECleanupQ.residualQ_cast]
  funext j
  have hj : (ffnResidual ((PEFixedBudgets.cleanupCircuit l).layer K)
      (LayerBiases.zero _) z j : ℝ) = (PECleanupQ.residualQ l K z j : ℝ) :=
    congrArg (fun u : EuclideanSpace ℝ (Fin (p+p)) => u j) h
  exact_mod_cast hj

/-- The actual rational last layer and the K.1 write share this normalized
last-FFN entrance. Compute it using the network's own C and M at this row,
on its J.5 working grid. -/
def standardCleanupEntrance {p L : ℕ} (net : Fin L → LayerWeights (p+p))
    (R : Fin L → ℚ) (j : Fin L) (eps : ℚ)
    (a n i dmax : ℕ) (x : Fin (p+p) → ℚ) : Fin (p+p) → ℚ :=
  let C := modelEvalConstant net eps R
  let M := modelFactors net eps R
  let plan := headWritePlan true (rowPrecision a 2 n i) dmax C M j
  normalizeWithPlan plan false eps x

/-- The hidden value of the actual standard layer, including the
normalization and persistent floor, is the existing rational K.1 write.
This identifies the same matrices, plan, and input row. -/
theorem standardRationalCleanup_hidden {p L t : ℕ}
    (l : Layout p) (eps B : ℚ) (net : Fin L → LayerWeights (p+p))
    (R : Fin L → ℚ) (j : Fin L) (a n dmax : ℕ)
    (past : LayerCache (net j) t) (x : Fin (p+p) → ℚ) (hj : j.val+1 = L)
    (hW : net j = (PEFixedBudgets.cleanupCircuit l).layer (fixedGainQ p eps B)) :
    (rationalLayer net R j (LayerBiases.zero _) eps true a 2 n dmax past x).2 =
      runWrite l (fixedGainQ p eps B) eps
        (standardCleanupEntrance net R j eps a n (t+1) dmax x) a n (t+1) dmax
        (fun _ => modelEvalConstant net eps R) (fun _ => modelFactors net eps R) j := by
  have hWO : (net j).WO = 0 := by rw [hW]; rfl
  rw [PETargetGroup.rationalLayer_zeroWO net R j eps a 2 n dmax past x hWO]
  simp only [hj, decide_true, rationalLayerTail]
  let z := standardCleanupEntrance net R j eps a n (t+1) dmax x
  have hF : ffnResidual (net j) (LayerBiases.zero _) z =
      PECleanupQ.residualQ l (fixedGainQ p eps B) z := by
    rw [hW]
    exact standardCleanupResidual l (fixedGainQ p eps B) z
  change normalizeWithPlan _ true eps (ffnResidual (net j) (LayerBiases.zero _) z) = _
  rw [hF]
  rfl

/-- Use the same stored, on-grid history in the executable J.5 layer.
The heads' cache output is untouched by the equality for its cleanup. -/
theorem standardExecCleanup_layer {p L t : ℕ}
    (l : Layout p) (eps B : ℚ) (net : Fin L → LayerWeights (p+p))
    (R : Fin L → ℚ) (j : Fin L) (a n dmax : ℕ)
    (past : LayerCache (net j) t) (birth : Fin (net j).headCount → Fin t → ℕ)
    (x : Fin (p+p) → ℚ) (hj : j.val+1 = L)
    (hW : net j = (PEFixedBudgets.cleanupCircuit l).layer (fixedGainQ p eps B))
    (hgrid : ∀ h i, PEJ3ScoreBits.OnKVGrid (birth h i) (past h i)) :
    PEJ3KVLayer.runLayer net R j (LayerBiases.zero _) eps true a 2 n dmax past birth x = some
      ((rationalLayer net R j (LayerBiases.zero _) eps true a 2 n dmax past x).1,
       runWrite l (fixedGainQ p eps B) eps
         (standardCleanupEntrance net R j eps a n (t+1) dmax x) a n (t+1) dmax
         (fun _ => modelEvalConstant net eps R) (fun _ => modelFactors net eps R) j) := by
  rw [PEJ3KVLayer.runLayer_eq_rationalLayer net R j _ eps true a 2 n dmax past birth x hgrid]
  exact congrArg some (Prod.ext rfl (standardRationalCleanup_hidden l eps B net R j
    a n dmax past x hj hW))

/-- At any actual five-layer PE row, use its first four executable-layer
values to locate the same last-FFN input. No separate reconstructed row
or externally specified precision budget is used. -/
theorem standardExecCleanup_row_hidden {p t : ℕ}
    (l : Layout p) (eps B : ℚ) (net : Fin 5 → LayerWeights (p+p))
    (R : Fin 5 → ℚ) (a n dmax : ℕ) (past : PEJ5KVRow.RowCache net t)
    (birth : PEJ5KVRow.Births net t) (x : Fin (p+p) → ℚ)
    (hW : net (Fin.last 4) = (PEFixedBudgets.cleanupCircuit l).layer (fixedGainQ p eps B))
    (hgrid : ∀ j h i, PEJ3ScoreBits.OnKVGrid (birth j h i) (past j h i)) :
    let bias : (j : Fin 5) → LayerBiases (net j) := fun _ => LayerBiases.zero _
    let last := Fin.last 4
    let before := (PEJ5KVRow.referencePrefix net R bias eps true a 2 n dmax past x 4 (by decide)).hidden
    let z := standardCleanupEntrance net R last eps a n (t+1) dmax before
    (PEJ5KVRow.runRow net R bias eps true a 2 n dmax past birth x).map (fun out => out.hidden) =
      some (runWrite l (fixedGainQ p eps B) eps z a n (t+1) dmax
        (fun _ => modelEvalConstant net eps R) (fun _ => modelFactors net eps R) last) := by
  dsimp only
  rw [PEJ5KVRow.runRow_eq_reference net R _ eps true a 2 n dmax past birth x hgrid]
  let before := (PEJ5KVRow.referencePrefix net R (fun _ => LayerBiases.zero _) eps true
    a 2 n dmax past x 4 (by decide)).hidden
  let j := Fin.last 4
  change some (rationalLayer net R j (LayerBiases.zero _) eps true
    a 2 n dmax (past j) before).2 = _
  rw [standardRationalCleanup_hidden l eps B net R j a n dmax (past j) before rfl hW]

end CoconutDecember.PET1RationalEps.Scale

namespace CoconutDecember.PET1RationalEps

open I4 I10 J5 PECleanup PEEOSPhase PEJ5KVRow PEJ6StandardOnlineTrajectory
open PERunFeedback (runWrite)

variable {q m n : Nat}

set_option maxHeartbeats 1200000 in
/-- The K.1 write is the hidden output of the concrete standard row. Its
entrance, normalization plan and precision factors are the ones actually
computed by the shared five-layer evaluator at that position. -/
theorem compact_cleanup_row (program : PEFixedMachine.Program q m) (eps : ℚ) (a : Nat)
    (word : Fin n → Bool) (i : Nat) (old : PEJ5KVOnline.State (weights program eps) i)
    (x : Fin (halfWidth q m + halfWidth q m) → ℚ)
    (hOld : run program eps a word i = some old) :
    let p := standardEvaluator program eps a word
    let net := weights program eps
    let j := Fin.last 4
    let R := p.radii i
    let before := (referencePrefix net R p.bias eps true a 2 n p.dmax old.cache x 4 (by decide)).hidden
    let z := Scale.standardCleanupEntrance net R j eps a n (i+1) p.dmax before
    (runRow net R p.bias eps true a 2 n p.dmax old.cache old.birth x).map (fun out => out.hidden) =
      some (runWrite (PEB4CompactRuleWiring.layout program) (gain q m eps) eps z a n (i+1) p.dmax
        (fun _ => modelEvalConstant net eps R) (fun _ => modelFactors net eps R) j) := by
  let p := standardEvaluator program eps a word
  have hgrid := PEJ5KVOnline.runOnline_onGrid (weights program eps) p.radii p.bias p.eps p.pe
    p.a p.k0 p.len p.dmax (fun j => PEJ6OnlineTrajectoryError.numericInput (p.mode j) (p.offset j)) i hOld
  exact Scale.standardExecCleanup_row_hidden (PEB4CompactRuleWiring.layout program) eps
    (PEB4StandardEOSHandoff.compactBase m) (weights program eps) (p.radii i) a n p.dmax old.cache
    old.birth x rfl hgrid

end CoconutDecember.PET1RationalEps
