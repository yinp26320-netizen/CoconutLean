import Coconut.MachineScale

/-! Cross-position execution of the actual fixed five-block machine program.
Runtime state contains only the full hidden vector and one growing birth-KV
cache per layer. Configuration and common scale occur solely in correctness proofs. -/
namespace Coconut.CachedExecution

open MachineCircuit MachineScale ScaleBounds

def emptyEntry {t d : ℕ} : Cache t d := fun _ => ⟨0, 0⟩

def cacheAt {t d : ℕ} (cs : List (Cache t d)) (n : ℕ) : Cache t d := cs.getD n emptyEntry

/-- In these standard computation blocks the full first-LN residual is x.
Attention itself still uses the inclusive birth-KV semantics. -/
theorem first_residual {t p d : ℕ} (head : Head p d) (past : Cache t d) (x : Phys p) :
    x + qmul (0 : Matrix (Fin p ⊕ Fin p) (Fin d) ℚ) (attention head past x) = x := by
  funext i
  simp [qmul]

theorem run_cache_old {t p r d : ℕ} (eps K : ℚ) (heads : ℕ → Head p d) (past : ℕ → Cache t d)
    (gs : List (Groups.Group p r)) (offset : ℕ) (x : Phys p) (n : ℕ) (hn : n < gs.length) (j : Fin t) :
    cacheAt (Groups.runStandard eps K heads past gs offset x).2 n j.castSucc = past (offset + n) j := by
  induction gs generalizing offset x n with
  | nil => simp at hn
  | cons g gs ih =>
    cases n with
    | zero => simp [Groups.runStandard, cacheAt, standardBlock_cache_old]
    | succ n =>
      have h := ih (offset + 1) (standardBlock eps K (heads offset) 0 g.A g.C g.D (past offset) x).1 n
        (Nat.lt_of_succ_lt_succ hn)
      simpa [Groups.runStandard, cacheAt, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

theorem run_cache_current {t p r d : ℕ} (eps K : ℚ) (heads : ℕ → Head p d) (past : ℕ → Cache t d)
    (gs : List (Groups.Group p r)) (offset : ℕ) (x : Phys p) (n : ℕ) (hn : n < gs.length) :
    cacheAt (Groups.runStandard eps K heads past gs offset x).2 n (Fin.last t) =
      bornKV (heads (offset + n)) (Groups.runBlocks eps K (gs.take n) x) := by
  induction gs generalizing offset x n with
  | nil => simp at hn
  | cons g gs ih =>
    cases n with
    | zero => simp [Groups.runStandard, cacheAt, Groups.runBlocks, standardBlock_cache_current]
    | succ n =>
      have h := ih (offset + 1) (standardBlock eps K (heads offset) 0 g.A g.C g.D (past offset) x).1 n
        (Nat.lt_of_succ_lt_succ hn)
      simpa [Groups.runStandard, cacheAt, Groups.runBlocks, standardBlock_zero_projection,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

structure State (q m t : ℕ) where
  hidden : Phys (width q m)
  caches : Fin 5 → Cache t 1

/-- List.getD is used only at valid indices: execute_cache_count proves there
are exactly five caches. No entry is reset, regenerated from the latest hidden,
or supplied by a separate source-machine computation. -/
noncomputable def advance {q m t : ℕ} (M : Machine.Program q m) (eps : ℚ) (s : State q m t) : State q m (t + 1) :=
  let result := Circuit.execute eps (gain eps) (machineProgram M) s.caches s.hidden
  ⟨feedback result.1, fun i => cacheAt result.2 i.val⟩

theorem advance_index_valid {q m t : ℕ} (M : Machine.Program q m) (eps : ℚ) (s : State q m t) (i : Fin 5) :
    i.val < (Circuit.execute eps (gain eps) (machineProgram M) s.caches s.hidden).2.length := by
  erw [Circuit.execute_cache_count]
  exact i.isLt

theorem layer_slot {q m : ℕ} (M : Machine.Program q m) (i : Fin 5) :
    Circuit.layerSlot (machineProgram M) i.val = i := by
  apply Fin.ext
  exact Circuit.layerSlot_val _ _ i.isLt

theorem advance_old {q m t : ℕ} (M : Machine.Program q m) (eps : ℚ) (s : State q m t)
    (i : Fin 5) (j : Fin t) : (advance M eps s).caches i j.castSucc = s.caches i j := by
  have h := run_cache_old eps (gain eps) (fun _ => Circuit.computationHead (width q m))
    (fun n => s.caches (Circuit.layerSlot (machineProgram M) n)) (groups M) 0 s.hidden i.val
    (by rw [groups_length]; exact i.isLt) j
  simpa [advance, Circuit.execute, groups, layer_slot] using h

theorem advance_current {q m t : ℕ} (M : Machine.Program q m) (eps : ℚ) (s : State q m t)
    (i : Fin 5) : (advance M eps s).caches i (Fin.last t) =
      bornKV (Circuit.computationHead (width q m))
        (Groups.runBlocks eps (gain eps) ((groups M).take i.val) s.hidden) := by
  exact run_cache_current eps (gain eps) (fun _ => Circuit.computationHead (width q m))
    (fun n => s.caches (Circuit.layerSlot (machineProgram M) n)) (groups M) 0 s.hidden i.val
    (by rw [groups_length]; exact i.isLt)

/-- Each position receives the preceding position's entire final hidden vector.
The cache type grows by one at every position, for all five layers. -/
noncomputable def trajectory {q m t : ℕ} (M : Machine.Program q m) (eps : ℚ) (initial : State q m t) :
    (n : ℕ) → State q m (t + n)
  | 0 => initial
  | n + 1 => advance M eps (trajectory M eps initial n)

theorem trajectory_prefix {q m t : ℕ} (M : Machine.Program q m) (eps : ℚ) (initial : State q m t)
    (n : ℕ) (i : Fin 5) (j : Fin t) :
    (trajectory M eps initial n).caches i (j.castAdd n) = initial.caches i j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (advance M eps (trajectory M eps initial n)).caches i (j.castAdd (n + 1)) = _
    have heq : j.castAdd (n + 1) = (j.castAdd n).castSucc := by apply Fin.ext; rfl
    rw [heq, advance_old, ih]

theorem trajectory_birth {q m t : ℕ} (M : Machine.Program q m) (eps : ℚ) (initial : State q m t)
    (n : ℕ) (i : Fin 5) :
    (trajectory M eps initial (n + 1)).caches i (Fin.last (t + n)) =
      bornKV (Circuit.computationHead (width q m))
        (Groups.runBlocks eps (gain eps) ((groups M).take i.val) (trajectory M eps initial n).hidden) :=
  advance_current M eps (trajectory M eps initial n) i

theorem trajectory_frozen {q m t : ℕ} (M : Machine.Program q m) (eps : ℚ) (initial : State q m t)
    (n k : ℕ) (i : Fin 5) (j : Fin (t + n)) :
    (trajectory M eps initial (n + k)).caches i (Fin.cast (Nat.add_assoc t n k) (j.castAdd k)) =
      (trajectory M eps initial n).caches i j := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (advance M eps (trajectory M eps initial (n + k))).caches i
      (Fin.cast (Nat.add_assoc t n (k + 1)) (j.castAdd (k + 1))) = _
    have heq : Fin.cast (Nat.add_assoc t n (k + 1)) (j.castAdd (k + 1)) =
        (Fin.cast (Nat.add_assoc t n k) (j.castAdd k)).castSucc := by apply Fin.ext; rfl
    rw [heq, advance_old, ih]

theorem birth_frozen {q m t : ℕ} (M : Machine.Program q m) (eps : ℚ) (initial : State q m t)
    (n k : ℕ) (i : Fin 5) :
    (trajectory M eps initial ((n + 1) + k)).caches i
      (Fin.cast (Nat.add_assoc t (n + 1) k) ((Fin.last (t + n)).castAdd k)) =
      bornKV (Circuit.computationHead (width q m))
        (Groups.runBlocks eps (gain eps) ((groups M).take i.val) (trajectory M eps initial n).hidden) := by
  rw [trajectory_frozen, trajectory_birth]

theorem trajectory_hidden {q m t : ℕ} (M : Machine.Program q m) (c : Machine.Config q m)
    {eps : ℚ} (heps : 0 < eps) (initial : State q m t) {s : ℝ}
    (hs : Invariant (width q m) (Machine.radius m) s)
    (hinit : initial.hidden = s • pair (pack (Machine.encodeConfig c))) (n : ℕ) :
    (trajectory M eps initial n).hidden =
      scales M eps c s n • pair (pack (Machine.encodeConfig (configurations M c n))) := by
  induction n with
  | zero => exact hinit
  | succ n ih =>
    change (Circuit.execute eps (gain eps) (machineProgram M) (trajectory M eps initial n).caches
      (trajectory M eps initial n).hidden).1 = _
    erw [ih, Circuit.execute_correct (by dsimp [width]; omega) eps (gain eps) heps (gain_pos heps)
      _ _ (scales_invariant M c heps hs n).1, machineProgram_correct]
    rfl

/-- Arbitrarily many actual cached positions simulate the list machine from an
explicitly loaded legal configuration. The uniform interval includes position zero. -/
theorem simulation {q m t : ℕ} (M : Machine.Program q m) (c : Machine.Config q m)
    {eps : ℚ} (heps : 0 < eps) (initial : State q m t) {s : ℝ}
    (hs : Invariant (width q m) (Machine.radius m) s)
    (hinit : initial.hidden = s • pair (pack (Machine.encodeConfig c))) (n : ℕ) :
    ∃ a : ℝ, 0 < a ∧ 1 / (2 * (Machine.radius m : ℝ)) ≤ a ∧ a ≤ (width q m : ℝ) ∧
      (trajectory M eps initial n).hidden = a • pair (pack (Machine.encodeConfig (configurations M c n))) := by
  refine ⟨scales M eps c s n, (scales_invariant M c heps hs n).1,
    (scales_interval M c heps hs n).2.1, (scales_interval M c heps hs n).2.2, ?_⟩
  exact trajectory_hidden M c heps initial hs hinit n

theorem unit_simulation {q m t : ℕ} (M : Machine.Program q m) (c : Machine.Config q m)
    {eps : ℚ} (heps : 0 < eps) (initial : State q m t)
    (hinit : initial.hidden = pair (pack (Machine.encodeConfig c))) (n : ℕ) :
    ∃ a : ℝ, 0 < a ∧ 1 / (2 * (Machine.radius m : ℝ)) ≤ a ∧ a ≤ (width q m : ℝ) ∧
      (trajectory M eps initial n).hidden = a • pair (pack (Machine.encodeConfig (configurations M c n))) := by
  apply simulation M c heps initial
    (initial_invariant (by dsimp [width]; omega) (MachineBounds.radius_ge_one m))
  simpa using hinit

theorem internal_hidden {q m t : ℕ} (M : Machine.Program q m) (c : Machine.Config q m)
    {eps : ℚ} (heps : 0 < eps) (initial : State q m t) {s : ℝ}
    (hs : Invariant (width q m) (Machine.radius m) s)
    (hinit : initial.hidden = s • pair (pack (Machine.encodeConfig c))) (n k : ℕ) :
    Groups.runBlocks eps (gain eps) ((groups M).take k) (trajectory M eps initial n).hidden =
      Groups.runScale eps (gain eps) ((groups M).take k) (scales M eps c s n)
        (pack (Machine.encodeConfig (configurations M c n))) •
      pair (Groups.run ((groups M).take k) (pack (Machine.encodeConfig (configurations M c n)))) := by
  rw [trajectory_hidden M c heps initial hs hinit n]
  exact Groups.runBlocks_pair (by dsimp [width]; omega) eps (gain eps) heps (gain_pos heps)
    _ (scales_invariant M c heps hs n).1 _

theorem internal_interval {q m t : ℕ} (M : Machine.Program q m) (c : Machine.Config q m)
    {eps : ℚ} (heps : 0 < eps) (initial : State q m t) {s : ℝ}
    (hs : Invariant (width q m) (Machine.radius m) s)
    (hinit : initial.hidden = s • pair (pack (Machine.encodeConfig c))) (n k : ℕ) :
    ∃ a : ℝ, 0 < a ∧ 1 / (2 * (Machine.radius m : ℝ)) ≤ a ∧ a ≤ (width q m : ℝ) ∧
      Groups.runBlocks eps (gain eps) ((groups M).take k) (trajectory M eps initial n).hidden =
        a • pair (Groups.run ((groups M).take k) (pack (Machine.encodeConfig (configurations M c n)))) := by
  have hs' := scales_invariant M c heps hs n
  have hb := prefix_interval M (configurations M c n) heps hs' k
  refine ⟨_, (prefix_invariant M (configurations M c n) heps hs' k).1, hb.2.1, hb.2.2, ?_⟩
  exact internal_hidden M c heps initial hs hinit n k

/-- Norm budgets on the actual physical residuals in the cached execution. -/
theorem actual_residual_budgets {q m t : ℕ} (M : Machine.Program q m) (c : Machine.Config q m)
    {eps : ℚ} (heps : 0 < eps) (initial : State q m t) {s : ℝ}
    (hs : Invariant (width q m) (Machine.radius m) s)
    (hinit : initial.hidden = s • pair (pack (Machine.encodeConfig c)))
    (n k : ℕ) (hk : k < (groups M).length) :
    let x := Groups.runBlocks eps (gain eps) ((groups M).take k) (trajectory M eps initial n).hidden
    let g := (groups M)[k]
    (∑ i, x i ^ 2) ≤ (2 * width q m : ℝ) * ((width q m : ℝ) * (Machine.radius m : ℝ)) ^ 2 ∧
    (let y := layerNorm eps x
      ∑ i, (y + ffn (gain eps) g.A g.C g.D y) i ^ 2) ≤
      (2 * width q m : ℝ) * ((width q m : ℝ) * (gain eps : ℝ) * (Machine.radius m : ℝ)) ^ 2 := by
  dsimp only
  rw [internal_hidden M c heps initial hs hinit n k]
  exact residual_budgets M (configurations M c n) heps (scales_invariant M c heps hs n) k hk

theorem actual_first_LN {q m t : ℕ} (M : Machine.Program q m) (c : Machine.Config q m)
    {eps : ℚ} (heps : 0 < eps) (initial : State q m t) {s : ℝ}
    (hs : Invariant (width q m) (Machine.radius m) s)
    (hinit : initial.hidden = s • pair (pack (Machine.encodeConfig c))) (n k : ℕ) :
    ∃ a : ℝ, 0 < a ∧
      1 / (1 + (1 + 4 * (eps : ℝ)) * (Machine.radius m : ℝ) ^ 2) ≤ a ∧ a ≤ (width q m : ℝ) ∧
      layerNorm eps (Groups.runBlocks eps (gain eps) ((groups M).take k) (trajectory M eps initial n).hidden) =
        a • pair (Groups.run ((groups M).take k) (pack (Machine.encodeConfig (configurations M c n)))) := by
  have hs' := scales_invariant M c heps hs n
  have hb := first_LN_interval M (configurations M c n) heps hs' k
  refine ⟨_, scale_pos heps (prefix_invariant M (configurations M c n) heps hs' k).1 _,
    hb.2.1, hb.2.2, ?_⟩
  rw [internal_hidden M c heps initial hs hinit n k]
  exact layerNorm_pair (by dsimp [width]; omega) eps _ _

end Coconut.CachedExecution
