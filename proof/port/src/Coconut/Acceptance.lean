import Coconut.TapeMachine

/-! Absorbing acceptance and an actual rational affine output row on the physical
hidden vector. The output is observational and never changes the feedback. -/
namespace Coconut.Acceptance

open scoped BigOperators
open MachineCircuit FiniteCircuit ScaleBounds

/-- Stop on entering an accepting state, without changing the alphabet or states. -/
def absorb {q m : ℕ} (M : TapeMachine.Program q m) (A : Finset (Fin q)) : TapeMachine.Program q m :=
  ⟨M.blank, fun a d => if a ∈ A then none else M.delta a d⟩

theorem absorb_accept {q m : ℕ} (M : TapeMachine.Program q m) (A : Finset (Fin q))
    (c : TapeMachine.Config q m) (hc : c.state ∈ A) : TapeMachine.step (absorb M A) c = c := by
  simp [TapeMachine.step, absorb, hc]

theorem absorb_nonaccept {q m : ℕ} (M : TapeMachine.Program q m) (A : Finset (Fin q))
    (c : TapeMachine.Config q m) (hc : c.state ∉ A) : TapeMachine.step (absorb M A) c = TapeMachine.step M c := by
  simp [TapeMachine.step, absorb, hc]

theorem run_add {q m : ℕ} (M : TapeMachine.Program q m) (c : TapeMachine.Config q m) (n k : ℕ) :
    TapeMachine.run M c (n + k) = TapeMachine.run M (TapeMachine.run M c n) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change TapeMachine.step M (TapeMachine.run M c (n + k)) =
      TapeMachine.step M (TapeMachine.run M (TapeMachine.run M c n) k)
    rw [ih]

theorem run_accept_constant {q m : ℕ} (M : TapeMachine.Program q m) (A : Finset (Fin q))
    (c : TapeMachine.Config q m) (hc : c.state ∈ A) (n : ℕ) : TapeMachine.run (absorb M A) c n = c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [TapeMachine.run, ih, absorb_accept M A c hc]

theorem accept_persistent {q m : ℕ} (M : TapeMachine.Program q m) (A : Finset (Fin q))
    (c : TapeMachine.Config q m) (n k : ℕ) (hn : (TapeMachine.run (absorb M A) c n).state ∈ A) :
    TapeMachine.run (absorb M A) c (n + k) = TapeMachine.run (absorb M A) c n := by
  rw [run_add, run_accept_constant M A _ hn]

/-- Before the first accepting state the transition table is unchanged. -/
theorem run_before_accept {q m : ℕ} (M : TapeMachine.Program q m) (A : Finset (Fin q))
    (c : TapeMachine.Config q m) (n : ℕ)
    (hn : ∀ j < n, (TapeMachine.run M c j).state ∉ A) :
    TapeMachine.run (absorb M A) c n = TapeMachine.run M c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [TapeMachine.run, ih (fun j hj => hn j (Nat.lt_trans hj (Nat.lt_succ_self n)))]
    exact absorb_nonaccept M A _ (hn n (Nat.lt_succ_self n))

/-- Every accepting run of the modified machine came from an original accepting
configuration, although it may have stopped earlier. -/
theorem absorb_accept_origin {q m : ℕ} (M : TapeMachine.Program q m) (A : Finset (Fin q))
    (c : TapeMachine.Config q m) (n : ℕ) :
    (TapeMachine.run (absorb M A) c n = TapeMachine.run M c n) ∨
      (∃ j ≤ n, (TapeMachine.run M c j).state ∈ A ∧
        TapeMachine.run (absorb M A) c n = TapeMachine.run M c j) := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rcases ih with heq | ⟨j, hj, ha, heq⟩
    · by_cases ha : (TapeMachine.run M c n).state ∈ A
      · right
        refine ⟨n, Nat.le_succ n, ha, ?_⟩
        rw [TapeMachine.run, heq, absorb_accept M A _ ha]
      · left
        rw [TapeMachine.run, heq, absorb_nonaccept M A _ ha]
        rfl
    · right
      refine ⟨j, Nat.le_trans hj (Nat.le_succ n), ha, ?_⟩
      rw [TapeMachine.run, heq, absorb_accept M A _ ha]

/-- Reachability of acceptance is preserved by making all accepting states halt. -/
theorem reaches_accept_iff {q m : ℕ} (M : TapeMachine.Program q m) (A : Finset (Fin q))
    (c : TapeMachine.Config q m) :
    (∃ n, (TapeMachine.run (absorb M A) c n).state ∈ A) ↔
      ∃ n, (TapeMachine.run M c n).state ∈ A := by
  constructor
  · rintro ⟨n, hn⟩
    rcases absorb_accept_origin M A c n with heq | ⟨j, _, hj, _⟩
    · exact ⟨n, heq ▸ hn⟩
    · exact ⟨j, hj⟩
  · intro h
    have hn : (TapeMachine.run M c (Nat.find h)).state ∈ A := Nat.find_spec h
    refine ⟨Nat.find h, ?_⟩
    rw [run_before_accept M A c (Nat.find h) (fun j hj => Nat.find_min h hj)]
    exact hn

/-- The positive half of a state slot is an ordinary physical coordinate. -/
def stateIndex (q m : ℕ) (a : Fin q) : Fin (width q m) ⊕ Fin (width q m) :=
  .inl (regIndex q m (old (.inl a)))

def carrierIndex (q m : ℕ) : Fin (width q m) ⊕ Fin (width q m) :=
  .inl (regIndex q m carrier)

/-- This finite row has rational entries and depends only on the fixed machine
layout and accepting set, not on an input, execution length, or scale. -/
def row {q m : ℕ} (A : Finset (Fin q)) : (Fin (width q m) ⊕ Fin (width q m)) → ℚ :=
  (∑ a : Fin q, (if a ∈ A then (1 : ℚ) else 0) • basis (stateIndex q m a)) -
    (1 / 2 : ℚ) • basis (carrierIndex q m)

def outputWeights {q m : ℕ} (A : Finset (Fin q)) : Fin 1 → (Fin (width q m) ⊕ Fin (width q m)) → ℚ :=
  fun _ => row A

def outputBias : Fin 1 → ℚ := fun _ => 0

noncomputable def score {q m : ℕ} (A : Finset (Fin q)) (x : Phys (width q m)) : ℝ :=
  qmul (outputWeights A) x 0 + (outputBias 0 : ℝ)

theorem score_dot {q m : ℕ} (A : Finset (Fin q)) (x : Phys (width q m)) : score (m := m) A x = dot (row A) x := by
  simp [score, qmul, outputWeights, outputBias, dot]

theorem score_pair {q m : ℕ} (A : Finset (Fin q)) (c : Machine.Config q m) (s : ℝ) :
    score (m := m) A (s • pair (pack (Machine.encodeConfig c))) = if c.state ∈ A then s / 2 else -(s / 2) := by
  rw [score_dot]
  simp only [row, dot_sub, dot_sum, dot_smul, dot_basis, stateIndex, carrierIndex,
    Pi.smul_apply, smul_eq_mul, pair_inl, pack_old, pack_carrier]
  simp only [data, Machine.encodeConfig, Machine.oneHot, Sum.elim_inl]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases hc : c.state ∈ A <;> simp [hc] <;> ring

/-- A fixed positive rational margin; equivalent to 1/(4*(5*m+3)). -/
def margin (m : ℕ) : ℚ := (1 / (2 * Machine.radius m)) / 2

theorem margin_cast (m : ℕ) : (margin m : ℝ) = (1 / (2 * (Machine.radius m : ℝ))) / 2 := by
  simp [margin]

theorem margin_pos (m : ℕ) : 0 < margin m := by
  have hr : (0 : ℚ) < Machine.radius m := by unfold Machine.radius; positivity
  exact div_pos (div_pos (by norm_num) (mul_pos (by norm_num) hr)) (by norm_num)

/-- The actual compiled cached trajectory has this gap at every pass boundary,
including the initially loaded state. No inverse scale is applied by the output. -/
theorem trajectory_gap {q m t : ℕ} (M : Machine.Program q m) (A : Finset (Fin q))
    (c : Machine.Config q m) {eps : ℚ} (heps : 0 < eps) (initial : CachedExecution.State q m t)
    {s : ℝ} (hs : Invariant (width q m) (Machine.radius m) s)
    (hinit : initial.hidden = s • pair (pack (Machine.encodeConfig c))) (n : ℕ) :
    ((MachineScale.configurations M c n).state ∈ A → (margin m : ℝ) ≤
      score (m := m) A (CachedExecution.trajectory M eps initial n).hidden) ∧
    ((MachineScale.configurations M c n).state ∉ A →
      score (m := m) A (CachedExecution.trajectory M eps initial n).hidden ≤ -(margin m : ℝ)) := by
  obtain ⟨a, _, hl, _, hh⟩ := CachedExecution.simulation M c heps initial hs hinit n
  rw [hh, score_pair, margin_cast]
  constructor
  · intro ha
    rw [if_pos ha]
    linarith
  · intro ha
    rw [if_neg ha]
    linarith

/-- Independent integer-tape acceptance, observed by one fixed rational row on
an actual hidden vector after each five-block machine pass. -/
theorem tape_trajectory_gap {q m t : ℕ} (M : TapeMachine.Program q m) (A : Finset (Fin q))
    (c : Machine.Config q m) (h : ℤ) {eps : ℚ} (heps : 0 < eps)
    (initial : CachedExecution.State q m t) {s : ℝ}
    (hs : Invariant (width q m) (Machine.radius m) s)
    (hinit : initial.hidden = s • pair (pack (Machine.encodeConfig c))) (n : ℕ) :
    ((TapeMachine.run M (TapeMachine.decode M.blank h c) n).state ∈ A → (margin m : ℝ) ≤
      score (m := m) A (CachedExecution.trajectory (TapeMachine.compile M) eps initial n).hidden) ∧
    ((TapeMachine.run M (TapeMachine.decode M.blank h c) n).state ∉ A →
      score (m := m) A (CachedExecution.trajectory (TapeMachine.compile M) eps initial n).hidden ≤ -(margin m : ℝ)) := by
  rw [TapeMachine.run_decode]
  exact trajectory_gap (TapeMachine.compile M) A c heps initial hs hinit n

/-- Nonnegative affine output is exactly independent tape acceptance. -/
theorem tape_accept_iff {q m t : ℕ} (M : TapeMachine.Program q m) (A : Finset (Fin q))
    (c : Machine.Config q m) (h : ℤ) {eps : ℚ} (heps : 0 < eps)
    (initial : CachedExecution.State q m t) {s : ℝ}
    (hs : Invariant (width q m) (Machine.radius m) s)
    (hinit : initial.hidden = s • pair (pack (Machine.encodeConfig c))) (n : ℕ) :
    0 ≤ score (m := m) A (CachedExecution.trajectory (TapeMachine.compile M) eps initial n).hidden ↔
      (TapeMachine.run M (TapeMachine.decode M.blank h c) n).state ∈ A := by
  have hg := tape_trajectory_gap M A c h heps initial hs hinit n
  have hp : (0 : ℝ) < margin m := by exact_mod_cast margin_pos m
  constructor
  · intro ho
    by_contra hn
    have := hg.2 hn
    linarith
  · intro ha
    exact le_trans (le_of_lt hp) (hg.1 ha)

/-- Any independent finite-window tape may be loaded once. The runtime does not
receive the logical tape, window, head, or scale as state fields. -/
theorem window_accept_iff {q m t : ℕ} (M : TapeMachine.Program q m) (A : Finset (Fin q))
    (c : TapeMachine.Config q m) (N : ℕ) (hc : TapeMachine.Window M.blank c N)
    {eps : ℚ} (heps : 0 < eps) (initial : CachedExecution.State q m t) {s : ℝ}
    (hs : Invariant (width q m) (Machine.radius m) s)
    (hinit : initial.hidden = s • pair (pack (Machine.encodeConfig (TapeMachine.encodeWindow c N)))) (n : ℕ) :
    0 ≤ score (m := m) A (CachedExecution.trajectory (TapeMachine.compile M) eps initial n).hidden ↔
      (TapeMachine.run M c n).state ∈ A := by
  simpa only [TapeMachine.decode_encodeWindow M.blank c N hc] using
    tape_accept_iff M A (TapeMachine.encodeWindow c N) c.head heps initial hs hinit n

/-- Usual finite input-word initial tape, still with an explicit loaded-hidden
premise. Empty input is included, and the head starts at integer zero. -/
theorem word_accept_iff {q m t : ℕ} (M : TapeMachine.Program q m) (A : Finset (Fin q))
    (start : Fin q) (input : List (Fin m)) {eps : ℚ} (heps : 0 < eps)
    (initial : CachedExecution.State q m t) {s : ℝ}
    (hs : Invariant (width q m) (Machine.radius m) s)
    (hinit : initial.hidden = s • pair (pack (Machine.encodeConfig ⟨start, [], input⟩))) (n : ℕ) :
    0 ≤ score (m := m) A (CachedExecution.trajectory (TapeMachine.compile M) eps initial n).hidden ↔
      (TapeMachine.run M (TapeMachine.initial M.blank start input) n).state ∈ A := by
  rw [TapeMachine.initial_decode]
  exact tape_accept_iff M A ⟨start, [], input⟩ 0 heps initial hs hinit n

/-- Making acceptance absorbing preserves the recognized language of the
independent tape machine, as observed by the actual compiled affine row. -/
theorem loaded_reaches_iff {q m t : ℕ} (M : TapeMachine.Program q m) (A : Finset (Fin q))
    (c : TapeMachine.Config q m) (N : ℕ) (hc : TapeMachine.Window M.blank c N)
    {eps : ℚ} (heps : 0 < eps) (initial : CachedExecution.State q m t) {s : ℝ}
    (hs : Invariant (width q m) (Machine.radius m) s)
    (hinit : initial.hidden = s • pair (pack (Machine.encodeConfig (TapeMachine.encodeWindow c N)))) :
    (∃ n, 0 ≤ score (m := m) A
      (CachedExecution.trajectory (TapeMachine.compile (absorb M A)) eps initial n).hidden) ↔
      ∃ n, (TapeMachine.run M c n).state ∈ A := by
  rw [← reaches_accept_iff M A c]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, (window_accept_iff (absorb M A) A c N hc heps initial hs hinit n).mp hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, (window_accept_iff (absorb M A) A c N hc heps initial hs hinit n).mpr hn⟩

/-- After acceptance every later physical pass retains the same positive margin;
physical normalization may still change the common scale. -/
theorem accepting_tail_gap {q m t : ℕ} (M : TapeMachine.Program q m) (A : Finset (Fin q))
    (c : Machine.Config q m) (h : ℤ) {eps : ℚ} (heps : 0 < eps)
    (initial : CachedExecution.State q m t) {s : ℝ}
    (hs : Invariant (width q m) (Machine.radius m) s)
    (hinit : initial.hidden = s • pair (pack (Machine.encodeConfig c))) (n k : ℕ)
    (hn : (TapeMachine.run (absorb M A) (TapeMachine.decode M.blank h c) n).state ∈ A) :
    (margin m : ℝ) ≤ score (m := m) A
      (CachedExecution.trajectory (TapeMachine.compile (absorb M A)) eps initial (n + k)).hidden := by
  apply (tape_trajectory_gap (absorb M A) A c h heps initial hs hinit (n + k)).1
  change (TapeMachine.run (absorb M A) (TapeMachine.decode M.blank h c) (n + k)).state ∈ A
  rw [accept_persistent M A _ n k hn]
  exact hn

/-- The machine and accepting set fix all dimensions. Absorption adds no states
or letters; one tape transition uses one pass of five standard blocks. -/
theorem compiled_shape {q m : ℕ} (M : TapeMachine.Program q m) (A : Finset (Fin q)) (eps : ℚ) :
    (Circuit.compileWeights (gain eps) (machineProgram (TapeMachine.compile (absorb M A)))).length = 5 ∧
    Fintype.card (Fin (width q m) ⊕ Fin (width q m)) = 2 * width q m ∧
    Fintype.card (Hidden (width q m) (hidden q m)) = 2 * width q m + hidden q m :=
  MachineCircuit.compiled_shape (TapeMachine.compile (absorb M A)) (gain eps)

end Coconut.Acceptance
