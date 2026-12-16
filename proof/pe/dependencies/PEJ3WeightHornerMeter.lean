import PEJ3Horner

/-! A sequential integer evaluator for the J.2 Taylor numerator. It
generates the shared coefficient table by descending multiplication,
skips unwanted high coefficients, and visits the retained coefficients
in Horner order. Counters count source-level cells and integer arithmetic
calls. A separate bit-cost argument is needed for machine time. -/
namespace CoconutDecember.PEJ3WeightHornerMeter

open PEJ3Horner PEJ3TaylorBits

/-- Starting from a known coefficient, emit the strictly lower coefficients.
Each recursive step performs two integer multiplications and emits one
cell. The initial coefficient is held by the caller. -/
def generateBelow (D : ℕ) : ℤ → ℕ → List ℤ × ℕ
  | _, 0 => ([], 0)
  | c, k+1 =>
    let next := (D : ℤ) * (k+1 : ℕ) * c
    let rest := generateBelow D next k
    (next :: rest.1, rest.2+1)

private def chain (D : ℕ) (c : ℤ) (k : ℕ) : List ℤ :=
  c :: (generateBelow D c k).1

/-- Coefficients c_M,...,c_0, beginning at c_M=1. -/
def table (D M : ℕ) : List ℤ := chain D 1 M

theorem generate_below_counts (D : ℕ) (c : ℤ) (k : ℕ) :
    (generateBelow D c k).1.length = k ∧ (generateBelow D c k).2 = k := by
  induction k generalizing c with
  | zero => simp [generateBelow]
  | succ k ih =>
      have h := ih ((D : ℤ) * (k+1 : ℕ) * c)
      constructor <;> simp only [generateBelow, List.length_cons, h.1, h.2]

theorem table_length (D M : ℕ) : (table D M).length = M+1 := by
  simp only [table, chain, List.length_cons, (generate_below_counts D 1 M).1]

/-- Return a suffix together with the number of discarded cells. -/
def seek (fuel : ℕ) (coefficients : List ℤ) : List ℤ × ℕ :=
  match fuel, coefficients with
  | 0, cs => (cs, 0)
  | _+1, [] => ([], 0)
  | k+1, _ :: cs => let found := seek k cs; (found.1, found.2+1)

theorem seek_value (fuel : ℕ) (coefficients : List ℤ) :
    (seek fuel coefficients).1 = coefficients.drop fuel := by
  induction fuel generalizing coefficients with
  | zero => simp [seek]
  | succ k ih =>
      cases coefficients with
      | nil => simp [seek]
      | cons c cs => exact ih cs

theorem seek_count (fuel : ℕ) (coefficients : List ℤ) (hf : fuel ≤ coefficients.length) :
    (seek fuel coefficients).2 = fuel := by
  induction fuel generalizing coefficients with
  | zero => simp [seek]
  | succ k ih =>
      cases coefficients with
      | nil => simp at hf
      | cons c cs =>
        simp only [seek, ih cs (by simpa only [List.length_cons, Nat.succ_le_succ_iff] using hf)]

/-- Each visited coefficient takes one integer multiplication and one
integer addition. The seed coefficient is passed separately. -/
def scanFrom (a : ℤ) : ℤ → List ℤ → ℤ × ℕ
  | acc, [] => (acc, 0)
  | acc, c :: cs =>
    let next := scanFrom a (a*acc+c) cs
    (next.1, next.2+1)

theorem scan_count (a acc : ℤ) (coefficients : List ℤ) :
    (scanFrom a acc coefficients).2 = coefficients.length := by
  induction coefficients generalizing acc with
  | nil => rfl
  | cons c cs ih => simp only [scanFrom, ih, List.length_cons]

/-- Consume the table from its head. Skipped cells and the Horner step
count both exclude the one retained cell used to initialize the accumulator. -/
def fromTable (a : ℤ) (skip : ℕ) (coefficients : List ℤ) : ℤ × (ℕ × ℕ) :=
  let found := seek skip coefficients
  match found.1 with
  | [] => (0, found.2, 0)
  | c :: cs => let out := scanFrom a c cs; (out.1, found.2, out.2)

private theorem seed_descend (D k t : ℕ) :
    seed D (k+1) (t+1) = (D : ℤ) * (k+1 : ℕ) * seed D k t := by
  induction t with
  | zero => simp [seed]
  | succ t ih =>
      have h : k+1-(t+1) = k-t := by omega
      rw [seed, ih, h, show seed D k (t+1) = (D:ℤ) * (k-t:ℕ) * seed D k t from rfl]
      ring

private theorem drop_chain (D k : ℕ) (c : ℤ) (skip : ℕ) (hs : skip ≤ k) :
    (chain D c k).drop skip = chain D (seed D k skip * c) (k-skip) := by
  induction skip generalizing k c with
  | zero => simp [seed]
  | succ t ih =>
      cases k with
      | zero => omega
      | succ k =>
          let next := (D : ℤ) * (k+1 : ℕ) * c
          simp only [chain, List.drop_succ_cons, generateBelow, Nat.succ_sub_succ_eq_sub]
          change (chain D next k).drop t = chain D (seed D (k+1) (t+1)*c) (k-t)
          rw [ih k next (by omega), seed_descend]
          congr 1
          dsimp only [next]
          ring

/-- A coefficient at an absolute table offset is the prior descending
seed at that offset. The implementation itself traverses the list. -/
theorem table_entry (D M i : ℕ) (hi : i ≤ M) :
    (table D M)[i]? = some (seed D M i) := by
  rw [← List.head?_drop, table, drop_chain D M 1 i hi, mul_one]
  rfl

private theorem final_seed (D M : ℕ) :
    seed D M M = (commonDen D M : ℤ) := by
  induction M with
  | zero => simp [seed, commonDen]
  | succ M ih =>
      rw [seed_descend, ih]
      simp only [commonDen, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_pow]
      ring

theorem table_last (D M : ℕ) :
    (table D M).getLast? = some (commonDen D M : ℤ) := by
  rw [List.getLast?_eq_getElem?, table_length, Nat.add_sub_cancel,
    table_entry D M M le_rfl, final_seed]

private theorem seed_nonneg (D M t : ℕ) : 0 ≤ seed D M t := by
  induction t with
  | zero => simp [seed]
  | succ t ih =>
      rw [seed]
      exact mul_nonneg (by positivity) ih

private theorem seed_monotone {D M t u : ℕ} (hD : 0 < D) (htu : t ≤ u) (hu : u ≤ M) :
    seed D M t ≤ seed D M u := by
  induction u, htu using Nat.le_induction with
  | base => exact le_rfl
  | succ u _ ih =>
      have hD' : (1 : ℤ) ≤ D := by exact_mod_cast hD
      have hu' : (1 : ℤ) ≤ (M-u : ℕ) := by
        exact_mod_cast (show 1 ≤ M-u by omega)
      have hu₀ : u ≤ M := by omega
      refine (ih hu₀).trans ?_
      rw [seed]
      exact le_mul_of_one_le_left (seed_nonneg D M u)
        (one_le_mul_of_one_le_of_one_le hD' hu')

/-- Coefficients fit the existing common-denominator width bound. -/
theorem table_word_bound {D M : ℕ} (hD : 0 < D) {c : ℤ} (hc : c ∈ table D M) :
    0 ≤ c ∧ c.natAbs ≤ commonDen D M := by
  obtain ⟨i, hi, hc⟩ := List.mem_iff_getElem.mp hc
  have hi' : i ≤ M := by rw [table_length] at hi; omega
  have h := table_entry D M i hi'
  rw [List.getElem?_eq_getElem hi, hc] at h
  obtain rfl : c = seed D M i := Option.some.inj h
  have h0 := seed_nonneg D M i
  have hden := seed_monotone hD hi' le_rfl
  rw [final_seed, ← Int.natAbs_of_nonneg h0] at hden
  exact ⟨h0, by exact_mod_cast hden⟩

theorem table_word_width {D L M : ℕ} (hD : 0 < D) (hbits : D ≤ 2^L)
    {c : ℤ} (hc : c ∈ table D M) : c.natAbs ≤ 2^denominatorBits L M :=
  (table_word_bound hD hc).2.trans (commonDen_width hbits M)

private theorem scan_suffix (a : ℤ) (D M m s k : ℕ) (hs : s+k=m) :
    (scanFrom a (steps a D M m s).2 (generateBelow D (steps a D M m s).1 k).1).1 =
      numerator a D M m := by
  induction k generalizing s with
  | zero =>
      have h : s = m := by omega
      subst s
      rfl
  | succ k ih =>
      have hsub : m-s = k+1 := by omega
      let state := steps a D M m s
      let c := (D : ℤ) * (k+1 : ℕ) * state.1
      have hstate : steps a D M m (s+1) = (c, a*state.2+c) := by
        simp only [steps, hsub, c, state]
      change (scanFrom a (a*state.2+c) (generateBelow D c k).1).1 = _
      simpa only [hstate] using ih (s+1) (by omega)

theorem fromTable_eq (a : ℤ) (D M m : ℕ) (hm : m ≤ M) :
    (fromTable a (M-m) (table D M)).1 = numerator a D M m := by
  unfold fromTable table
  dsimp only
  rw [seek_value, drop_chain D M 1 (M-m) (by omega), mul_one,
    show M-(M-m) = m by omega]
  exact scan_suffix a D M m 0 m (Nat.zero_add m)

theorem fromTable_counts (a : ℤ) (D M m : ℕ) (hm : m ≤ M) :
    (fromTable a (M-m) (table D M)).2 = (M-m,m) := by
  have hs : M-m ≤ (table D M).length := by rw [table_length]; omega
  unfold fromTable
  dsimp only
  rw [seek_value, seek_count _ _ hs]
  unfold table
  rw [drop_chain D M 1 (M-m) (by omega), show M-(M-m) = m by omega]
  simp only [chain, scan_count, (generate_below_counts _ _ _).1]

structure Counts where
  coefficientSteps : ℕ
  skipped : ℕ
  hornerSteps : ℕ
  deriving DecidableEq, Repr

def meteredNumerator (a : ℤ) (D M m : ℕ) : ℤ × Counts :=
  let generated := generateBelow D 1 M
  let out := fromTable a (M-m) (1 :: generated.1)
  (out.1, ⟨generated.2, out.2.1, out.2.2⟩)

theorem meteredNumerator_eq (a : ℤ) (D M m : ℕ) (hm : m ≤ M) :
    (meteredNumerator a D M m).1 = numerator a D M m :=
  fromTable_eq a D M m hm

theorem meteredNumerator_counts (a : ℤ) (D M m : ℕ) (hm : m ≤ M) :
    (meteredNumerator a D M m).2 = ⟨M,M-m,m⟩ := by
  change Counts.mk (generateBelow D 1 M).2 (fromTable a (M-m) (table D M)).2.1
    (fromTable a (M-m) (table D M)).2.2 = _
  rw [(generate_below_counts _ _ _).2, fromTable_counts a D M m hm]

/-- In the nonempty table case, generation and evaluation each account
for one extra initial cell, in addition to their counted recurrence steps. -/
def Counts.cells (counts : Counts) : ℕ :=
  (counts.coefficientSteps+1) + counts.skipped + (counts.hornerSteps+1)

def Counts.intMul (counts : Counts) : ℕ := 2*counts.coefficientSteps + counts.hornerSteps

def Counts.intAdd (counts : Counts) : ℕ := counts.hornerSteps

theorem meteredNumerator_primitive_counts (a : ℤ) (D M m : ℕ) (hm : m ≤ M) :
    let counts := (meteredNumerator a D M m).2
    counts.cells = 2*M+2 ∧ counts.intMul = 2*M+m ∧ counts.intAdd = m := by
  dsimp only
  rw [meteredNumerator_counts a D M m hm]
  refine ⟨?_, rfl, rfl⟩
  simp only [Counts.cells]
  omega

/-- Explicit meter-counter increments, excluding the natural subtraction
used once to calculate the initial skip. -/
def Counts.counterAdds (counts : Counts) : ℕ :=
  counts.coefficientSteps + counts.skipped + counts.hornerSteps

theorem meteredNumerator_counterAdds (a : ℤ) (D M m : ℕ) (hm : m ≤ M) :
    (meteredNumerator a D M m).2.counterAdds = 2*M := by
  rw [meteredNumerator_counts a D M m hm]
  simp only [Counts.counterAdds]
  omega

private def sample := meteredNumerator (-1) 2 3 2
#guard table 2 3 = [1,6,24,48]
#guard sample.1 = 30 ∧ sample.2 = ⟨3,1,2⟩

#print axioms generate_below_counts
#print axioms table_length
#print axioms seek_value
#print axioms seek_count
#print axioms scan_count
#print axioms table_entry
#print axioms table_last
#print axioms table_word_bound
#print axioms table_word_width
#print axioms fromTable_eq
#print axioms fromTable_counts
#print axioms meteredNumerator_eq
#print axioms meteredNumerator_counts
#print axioms meteredNumerator_primitive_counts
#print axioms meteredNumerator_counterAdds

end CoconutDecember.PEJ3WeightHornerMeter
