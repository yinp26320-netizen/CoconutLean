import PEGeometricNumeric
import PEGeometricPrefix
import PEJ3ScaleBits
import PEJ3Size
import PEFixedBudgets

/-! Exact arithmetic certificates for the geometric first head of J.3.
Cache keys use the grids of their own births. Raising the denominators
to one dyadic grid here gives an integer representation of the existing
rational computation without rewriting the cache. -/
namespace CoconutDecember.PEJ3ScoreBits

open scoped BigOperators
open I4 I10 J3 PEGeometricNumeric

def liftKey (s j : ℕ) (a : ℤ) : ℤ := a * (2 : ℤ)^(s-j)

def dotNum {N : ℕ} (r s : ℕ) (birth : Fin N → ℕ) (num : Fin N → ℤ)
    (j : Fin N) : ℤ := (r : ℤ) * liftKey s (birth j) (num j)

theorem liftKey_eq (s g : ℕ) (a : ℤ) (hg : g ≤ s) :
    (liftKey s g a : ℚ) / (2 : ℚ)^s = (a : ℚ) / (2 : ℚ)^g := by
  simp only [liftKey, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  have hpow : (2 : ℚ)^s = (2 : ℚ)^(s-g) * 2^g := by
    rw [← pow_add, Nat.sub_add_cancel hg]
  rw [hpow]
  field_simp

theorem liftKey_abs_le (s g e : ℕ) (a : ℤ) (hg : g ≤ s)
    (ha : |(a : ℚ)| ≤ (2 : ℚ)^(g+e)) :
    |(liftKey s g a : ℚ)| ≤ (2 : ℚ)^(s+e) := by
  simp only [liftKey, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, abs_mul, abs_pow,
    abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 2)]
  calc
    _ ≤ (2 : ℚ)^(g+e) * 2^(s-g) := mul_le_mul_of_nonneg_right ha (by positivity)
    _ = _ := by rw [← pow_add]; congr 1; omega

/-- There is only one nonzero query lane on the physical read path. -/
theorem rationalDot_geometry {p : ℕ} (hp : 3 ≤ p) (r : ℕ) (y : Fin (p+p) → ℚ)
    (c : ℚ) (key : Fin p → ℚ) :
    rationalDot (projectQuery (weights hp r) (shifted y c)) key = (r : ℚ) * key (digitLane hp) := by
  have hq : (projectQuery (weights hp r) (shifted y c) : Fin p → ℚ) =
      fun i => if i = digitLane hp then (r : ℚ) else 0 :=
    funext (projectQuery_const hp r y c)
  change rationalDot (k := p) (projectQuery (weights hp r) (shifted y c)) key = _
  rw [hq]
  simp [rationalDot, ite_mul]

theorem geometric_dot_eq {p N : ℕ} (hp : 3 ≤ p) (r s : ℕ) (y : Fin (p+p) → ℚ)
    (c : ℚ) (cache : Fin N → KV p p) (birth : Fin N → ℕ) (num : Fin N → ℤ)
    (hg : ∀ j, birth j ≤ s)
    (hk : ∀ j, (cache j).key (digitLane hp) = (num j : ℚ) / (2 : ℚ)^(birth j))
    (j : Fin N) :
    rationalDot (projectQuery (weights hp r) (shifted y c)) (cache j).key =
      (dotNum r s birth num j : ℚ) / (2 : ℚ)^s := by
  rw [rationalDot_geometry, hk, ← liftKey_eq s (birth j) (num j) (hg j)]
  simp only [dotNum, Int.cast_mul, Int.cast_natCast, mul_div_assoc]

theorem dotNum_abs_le {N : ℕ} (r s e : ℕ) (birth : Fin N → ℕ) (num : Fin N → ℤ)
    (hg : ∀ j, birth j ≤ s) (hk : ∀ j, |(num j : ℚ)| ≤ (2 : ℚ)^(birth j+e))
    (j : Fin N) :
    |(dotNum r s birth num j : ℚ)| ≤ (r : ℚ) * 2^(s+e) := by
  simp only [dotNum, Int.cast_mul, Int.cast_natCast, abs_mul, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left (liftKey_abs_le s (birth j) e (num j) (hg j) (hk j)) (by positivity)

/-- Both the executed sum of absolute dots and each finite partial sum
have a common dyadic denominator with an explicit numerator bound. -/
theorem geometric_dotBound_prefix {p N : ℕ} (hp : 3 ≤ p) (r s e : ℕ)
    (y : Fin (p+p) → ℚ) (c : ℚ) (cache : Fin N → KV p p)
    (birth : Fin N → ℕ) (num : Fin N → ℤ) (hg : ∀ j, birth j ≤ s)
    (hk : ∀ j, (cache j).key (digitLane hp) = (num j : ℚ) / (2 : ℚ)^(birth j))
    (ha : ∀ j, |(num j : ℚ)| ≤ (2 : ℚ)^(birth j+e)) (js : Finset (Fin N)) :
    let total := ∑ j ∈ js, |dotNum r s birth num j|
    (∑ j ∈ js, |rationalDot (projectQuery (weights hp r) (shifted y c)) (cache j).key|) =
      (total : ℚ) / (2 : ℚ)^s ∧
    (total : ℚ) ≤ (js.card : ℚ) * ((r : ℚ) * 2^(s+e)) := by
  simp only [Int.cast_sum, Int.cast_abs]
  constructor
  · rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    rw [geometric_dot_eq hp r s y c cache birth num hg hk, abs_div, abs_of_pos (show 0 < (2:ℚ)^s by positivity)]
  · calc
      _ ≤ ∑ _j ∈ js, (r : ℚ) * 2^(s+e) :=
        Finset.sum_le_sum (fun j _ => dotNum_abs_le r s e birth num hg ha j)
      _ = _ := by simp [nsmul_eq_mul]


abbrev actualQuery {p : ℕ} (hp : 3 ≤ p) (r : ℕ) (y : Fin (p+p) → ℚ) (c : ℚ) :
    Fin p → ℚ := projectQuery (weights hp r) (shifted y c)

abbrev actualScores {p N : ℕ} (hp : 3 ≤ p) (r : ℕ) (y : Fin (p+p) → ℚ) (c τ V : ℚ)
    (cache : Fin N → KV p p) : Fin N → ℚ :=
  headRationalScores τ V (actualQuery hp r y c) cache

/-- Factoring the single executed score scale gives a common denominator
for every source score and every max-subtracted score. -/
theorem geometric_shift_with_scale {p N : ℕ} (hp : 3 ≤ p) (r s e : ℕ)
    (y : Fin (p+p) → ℚ) (c τ V : ℚ) (cache : Fin (N+1) → KV p p)
    (birth : Fin (N+1) → ℕ) (num : Fin (N+1) → ℤ) (hg : ∀ j, birth j ≤ s)
    (hk : ∀ j, (cache j).key (digitLane hp) = (num j : ℚ) / (2 : ℚ)^(birth j))
    (ha : ∀ j, |(num j : ℚ)| ≤ (2 : ℚ)^(birth j+e))
    (g u : ℕ) (hu : 0 < u)
    (hscale : headScale p (scoreTolerance τ V) (dotBound (actualQuery hp r y c) cache) =
      (g:ℚ) / (u:ℚ)) :
    let scores := actualScores hp r y c τ V cache
    let den := u * 2^s
    (∀ j, scores j = ((g:ℤ) * dotNum r s birth num j : ℤ) / (den:ℚ)) ∧
    ∃ z : Fin (N+1) → ℤ,
      (∀ j, shiftScores scores j = (z j : ℚ)/(den:ℚ)) ∧
      (∀ j, z j ≤ 0) ∧
      (∃ j, z j = 0) ∧
      (∀ j, |(z j:ℚ)| ≤ 2 * (g:ℚ) * ((r:ℚ) * 2^(s+e))) := by
  let scores := actualScores hp r y c τ V cache
  let den := u * 2^s
  let numer := fun j => (g:ℤ) * dotNum r s birth num j
  have hden : 0 < (den:ℚ) := by unfold den; positivity
  have hscore (j : Fin (N+1)) : scores j = (numer j : ℚ) / (den:ℚ) := by
    change headScale p (scoreTolerance τ V) (dotBound (actualQuery hp r y c) cache) *
      rationalDot (actualQuery hp r y c) (cache j).key = _
    rw [hscale]
    have hd := geometric_dot_eq hp r s y c cache birth num hg hk j
    change rationalDot (actualQuery hp r y c) (cache j).key = _ at hd
    rw [hd]
    simp only [numer, den, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [div_mul_div_comm]
  obtain ⟨jmax, hzero⟩ := shiftScores_exists_zero scores
  have hmax : maxScore scores = scores jmax := (sub_eq_zero.mp hzero).symm
  let z : Fin (N+1) → ℤ := fun j => numer j - numer jmax
  have hshift (j : Fin (N+1)) : shiftScores scores j = (z j:ℚ) / (den:ℚ) := by
    unfold shiftScores
    rw [hmax, hscore, hscore, ← sub_div]
    simp only [z, Int.cast_sub]
  refine ⟨hscore, z, hshift, ?_, ⟨jmax, sub_self _⟩, ?_⟩
  · intro j
    have h := shiftScores_nonpos scores j
    rw [hshift] at h
    have hz : (z j : ℚ) ≤ 0 := by
      simpa only [zero_mul] using (div_le_iff₀ hden).mp h
    exact_mod_cast hz
  · intro j
    have hn (k : Fin (N+1)) : |(numer k:ℚ)| ≤ (g:ℚ) * ((r:ℚ)*2^(s+e)) := by
      simp only [numer, Int.cast_mul, Int.cast_natCast, abs_mul, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left (dotNum_abs_le r s e birth num hg ha k) (by positivity)
    change |((numer j - numer jmax : ℤ) : ℚ)| ≤ _
    rw [Int.cast_sub]
    calc
      _ ≤ |(numer j:ℚ)| + |(numer jmax:ℚ)| := abs_sub _ _
      _ ≤ _ := (add_le_add (hn j) (hn jmax)).trans_eq (by ring)

/-- Apply the checked bisection representation to the geometric head's
actual shared scale. All source denominators share one dyadic key grid
and one positive reciprocal endpoint. -/
theorem geometric_shifted_scores {p N : ℕ} (hp : 3 ≤ p) (r s e : ℕ)
    (y : Fin (p+p) → ℚ) (c τ V : ℚ) (cache : Fin (N+1) → KV p p)
    (birth : Fin (N+1) → ℕ) (num : Fin (N+1) → ℤ) (hg : ∀ j, birth j ≤ s)
    (hk : ∀ j, (cache j).key (digitLane hp) = (num j : ℚ) / (2 : ℚ)^(birth j))
    (ha : ∀ j, |(num j : ℚ)| ≤ (2 : ℚ)^(birth j+e)) :
    let D₀ := dotBound (actualQuery hp r y c) cache
    let fuel := PEJ3ScaleBits.scaleFuel p (scoreTolerance τ V) D₀
    let scores := actualScores hp r y c τ V cache
    ∃ u : ℕ, 0 < u ∧ u ≤ (p+1)*2^fuel ∧
      let den := u * 2^s
      (∀ j, scores j = (((2^fuel : ℕ) : ℤ) * dotNum r s birth num j : ℤ) / (den:ℚ)) ∧
      ∃ z : Fin (N+1) → ℤ,
        (∀ j, shiftScores scores j = (z j : ℚ)/(den:ℚ)) ∧
        (∀ j, z j ≤ 0) ∧ (∃ j, z j = 0) ∧
        (∀ j, |(z j:ℚ)| ≤ (r:ℚ) * 2^(fuel+s+e+1)) := by
  dsimp only
  let D₀ := dotBound (actualQuery hp r y c) cache
  let fuel := PEJ3ScaleBits.scaleFuel p (scoreTolerance τ V) D₀
  obtain ⟨u, hu, hupper, hscale⟩ := PEJ3ScaleBits.headScale_rep p (scoreTolerance τ V) D₀
  obtain ⟨hraw, z, hz, hnonpos, hzero, hbound⟩ :=
    geometric_shift_with_scale hp r s e y c τ V cache birth num hg hk ha (2^fuel) u hu hscale
  refine ⟨u, hu, hupper, hraw, z, hz, hnonpos, hzero, fun j => (hbound j).trans_eq ?_⟩
  push_cast
  simp only [pow_succ, pow_add]
  ring

/-- The actual birth grid anchors all stored coordinates of a record. -/
def OnKVGrid {k v : ℕ} (s : ℕ) (record : KV k v) : Prop :=
  (∀ j, ∃ a : ℤ, record.key j = (a : ℚ)/(2:ℚ)^s) ∧
    (∀ j, ∃ a : ℤ, record.value j = (a : ℚ)/(2:ℚ)^s)

theorem roundKV_onGrid {k v : ℕ} (s : ℕ) (fresh : KV k v) :
    OnKVGrid s (roundKV s fresh) :=
  ⟨fun j => ⟨⌊(2:ℚ)^s * fresh.key j⌋, rfl⟩,
    fun j => ⟨⌊(2:ℚ)^s * fresh.value j⌋, rfl⟩⟩

theorem promptCache_onGrid {p L n : ℕ} (plan : PEGeometricPrefix.Plan p L)
    (input : Fin n → Bool) (j : Fin (n+2)) :
    OnKVGrid (PEGeometricPrefix.birthGrid plan n j.val) (PEGeometricPrefix.promptCache plan input j) := by
  rw [PEGeometricPrefix.promptCache_birth]
  exact roundKV_onGrid _ _

/-- The inclusive geometric head writes its current KV on its own grid;
all old KV retain their own grid witnesses. -/
theorem firstHead_onGrid {p N L : ℕ} (hp : 3 ≤ p) (r : ℕ) (R : ℚ)
    (y : Fin (p+p) → ℚ) (c : ℚ) (a len dmax : ℕ)
    (C : ℕ → ℚ) (M : ℕ → Fin L → ℚ) (j : Fin L)
    (past : Fin N → KV p p) (birth : Fin N → ℕ)
    (hold : ∀ k, OnKVGrid (birth k) (past k)) :
    let bits := PEOnlineCleanup.rowGrid a 2 len (N+1) dmax C M
    let result := firstHead hp r R y c a len dmax C M j past
    ∀ k, OnKVGrid (Fin.snoc (α := fun _ => ℕ) birth bits k) (result.1 k) := by
  dsimp only
  intro k
  refine Fin.lastCases ?_ (fun i => ?_) k
  · rw [Fin.snoc_last, firstHead_current]
    exact roundKV_onGrid _ _
  · rw [Fin.snoc_castSucc, firstHead_old]
    exact hold i

/-- An ordinary magnitude bound and a birth-grid certificate give a
numerator bound on that same grid. -/
theorem gridNumerator_bound {x : ℚ} {a : ℤ} {s e : ℕ}
    (h : x = (a:ℚ)/(2:ℚ)^s) (hx : |x| ≤ (2:ℚ)^e) :
    |(a : ℚ)| ≤ (2:ℚ)^(s+e) := by
  rw [h, abs_div, abs_of_pos (show 0 < (2:ℚ)^s by positivity),
    div_le_iff₀ (show 0 < (2:ℚ)^s by positivity)] at hx
  rw [pow_add, mul_comm ((2:ℚ)^s)]
  exact hx

private theorem abs_to_natBound {a : ℤ} {k : ℕ}
    (ha : |(a:ℚ)| ≤ (2:ℚ)^k) : a.natAbs ≤ 2^k := by
  have hc : (a.natAbs:ℚ) = |(a:ℚ)| := by
    calc
      (a.natAbs:ℚ) = ((a.natAbs:ℤ):ℚ) := rfl
      _ = ((|a| : ℤ):ℚ) := congrArg (fun z : ℤ => (z:ℚ)) (Int.natCast_natAbs a)
      _ = |(a:ℚ)| := by push_cast; rfl
  exact_mod_cast hc.trans_le ha

private theorem fixed_gain_mul_pow {r rBits k : ℕ} (hr : r ≤ 2^rBits) :
    (r:ℚ) * (2:ℚ)^k ≤ (2:ℚ)^(rBits+k) := by
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (by positivity)

/-- Canonical dot and absolute-dot accumulator bounds on the actual
geometric head's expressions. The set size allowance controls every
prefix of the executed finite sum. -/
theorem geometric_dot_fits {p N : ℕ} (hp : 3 ≤ p) (r s e rBits jBits : ℕ)
    (y : Fin (p+p) → ℚ) (c : ℚ) (cache : Fin N → KV p p)
    (birth : Fin N → ℕ) (num : Fin N → ℤ) (hg : ∀ j, birth j ≤ s)
    (hk : ∀ j, (cache j).key (digitLane hp) = (num j : ℚ) / (2 : ℚ)^(birth j))
    (ha : ∀ j, |(num j : ℚ)| ≤ (2 : ℚ)^(birth j+e))
    (hr : r ≤ 2^rBits) (hN : N ≤ 2^jBits) :
    (∀ j, PEJ3Size.Fits (s+e+rBits) (rationalDot (actualQuery hp r y c) (cache j).key)) ∧
    (∀ js : Finset (Fin N), PEJ3Size.Fits (s+e+rBits+jBits)
      (∑ j ∈ js, |rationalDot (actualQuery hp r y c) (cache j).key|)) := by
  constructor
  · intro j
    have hn := dotNum_abs_le r s e birth num hg ha j
    have hb := hn.trans (fixed_gain_mul_pow (k := s+e) hr)
    rw [show rBits+(s+e) = s+e+rBits by omega] at hb
    apply PEJ3Size.fits_of_fraction (d := 2^s) (a := dotNum r s birth num j)
    · change rationalDot (projectQuery (weights hp r) (shifted y c)) (cache j).key = _
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using geometric_dot_eq hp r s y c cache birth num hg hk j
    · positivity
    · exact abs_to_natBound hb
    · exact Nat.pow_le_pow_right (by decide) (by omega)
  · intro js
    let total := ∑ j ∈ js, |dotNum r s birth num j|
    obtain ⟨hsum, hbound⟩ := geometric_dotBound_prefix hp r s e y c cache birth num hg hk ha js
    have htotal : 0 ≤ total := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    have htotalQ : 0 ≤ (total:ℚ) := by exact_mod_cast htotal
    have hcard : js.card ≤ N := (Finset.card_le_univ js).trans_eq (Fintype.card_fin N)
    have hcardQ : (js.card:ℚ) ≤ (2:ℚ)^jBits := by exact_mod_cast hcard.trans hN
    have hbound' : |(total:ℚ)| ≤ (2:ℚ)^(s+e+rBits+jBits) := by
      rw [abs_of_nonneg htotalQ]
      calc
        _ ≤ (js.card:ℚ) * ((r:ℚ)*2^(s+e)) := hbound
        _ ≤ (2:ℚ)^jBits * (2:ℚ)^(rBits+(s+e)) :=
          mul_le_mul hcardQ (fixed_gain_mul_pow (k := s+e) hr) (by positivity) (by positivity)
        _ = _ := by rw [← pow_add]; congr 1; omega
    apply PEJ3Size.fits_of_fraction (d := 2^s) (a := total)
    · change (∑ j ∈ js, |rationalDot (projectQuery (weights hp r) (shifted y c)) (cache j).key|) = _
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hsum
    · positivity
    · exact abs_to_natBound hbound'
    · exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem geometric_den_le {u p pBits fuel s extra : ℕ}
    (hu : u ≤ (p+1)*2^fuel) (hp : p+1 ≤ 2^pBits) :
    u*2^s ≤ 2^(fuel+s+max pBits extra) := by
  calc
    _ ≤ ((p+1)*2^fuel)*2^s := Nat.mul_le_mul_right _ hu
    _ ≤ (2^pBits*2^fuel)*2^s := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hp)
    _ = 2^(pBits+fuel+s) := by rw [pow_add, pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

private theorem geometric_shift_num_le {z : ℤ} {r rBits pBits fuel s e : ℕ}
    (hz : |(z:ℚ)| ≤ (r:ℚ)*2^(fuel+s+e+1)) (hr : r ≤ 2^rBits) :
    z.natAbs ≤ 2^(fuel+s+max pBits (e+rBits+1)) := by
  apply abs_to_natBound
  calc
    _ ≤ (r:ℚ)*2^(fuel+s+e+1) := hz
    _ ≤ _ := (fixed_gain_mul_pow hr).trans (pow_le_pow_right₀ (by norm_num) (by omega))

/-- Canonical rational width on both sides of the actual max subtraction. -/
theorem geometric_scores_fits {p N : ℕ} (hp : 3 ≤ p) (r s e rBits pBits : ℕ)
    (y : Fin (p+p) → ℚ) (c τ V : ℚ) (cache : Fin (N+1) → KV p p)
    (birth : Fin (N+1) → ℕ) (num : Fin (N+1) → ℤ) (hg : ∀ j, birth j ≤ s)
    (hk : ∀ j, (cache j).key (digitLane hp) = (num j : ℚ) / (2 : ℚ)^(birth j))
    (ha : ∀ j, |(num j : ℚ)| ≤ (2 : ℚ)^(birth j+e))
    (hr : r ≤ 2^rBits) (hpc : p+1 ≤ 2^pBits) :
    let D₀ := dotBound (actualQuery hp r y c) cache
    let fuel := PEJ3ScaleBits.scaleFuel p (scoreTolerance τ V) D₀
    let bits := fuel+s+max pBits (e+rBits+1)
    let scores := actualScores hp r y c τ V cache
    (∀ j, PEJ3Size.Fits bits (scores j)) ∧
    (∀ j, PEJ3Size.Fits bits (shiftScores scores j)) := by
  dsimp only
  let D₀ := dotBound (actualQuery hp r y c) cache
  let fuel := PEJ3ScaleBits.scaleFuel p (scoreTolerance τ V) D₀
  let bits := fuel+s+max pBits (e+rBits+1)
  obtain ⟨u, hu, huBound, hscores, z, hz, _, _, hzBound⟩ :=
    geometric_shifted_scores hp r s e y c τ V cache birth num hg hk ha
  have hden0 : 0 < u*2^s := by positivity
  have hdenB : u*2^s ≤ 2^bits := geometric_den_le huBound hpc
  constructor
  · intro j
    apply PEJ3Size.fits_of_fraction (hscores j) hden0 _ hdenB
    apply abs_to_natBound
    change |((((2^fuel:ℕ):ℤ) * dotNum r s birth num j : ℤ):ℚ)| ≤ (2:ℚ)^bits
    have hcast : (((2^fuel:ℕ):ℤ):ℚ) = (2:ℚ)^fuel := by norm_cast
    rw [Int.cast_mul, hcast, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2:ℚ)^fuel)]
    have hmul := fixed_gain_mul_pow (k := s+e) hr
    calc
      _ ≤ (2:ℚ)^fuel * ((r:ℚ) * 2^(s+e)) :=
        mul_le_mul_of_nonneg_left (dotNum_abs_le r s e birth num hg ha j) (by positivity)
      _ ≤ (2:ℚ)^fuel * (2:ℚ)^(rBits+(s+e)) := mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = (2:ℚ)^(fuel+(rBits+(s+e))) := (pow_add _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (show fuel+(rBits+(s+e)) ≤ bits by dsimp [bits]; omega)
  · intro j
    exact PEJ3Size.fits_of_fraction (hz j) hden0 (geometric_shift_num_le (hzBound j) hr) hdenB

/-- A single denominator of the bounded width suffices for the whole
shifted score row, including the maximizing term at exactly zero. -/
theorem geometric_common_grid {p N : ℕ} (hp : 3 ≤ p) (r s e rBits pBits : ℕ)
    (y : Fin (p+p) → ℚ) (c τ V : ℚ) (cache : Fin (N+1) → KV p p)
    (birth : Fin (N+1) → ℕ) (num : Fin (N+1) → ℤ) (hg : ∀ j, birth j ≤ s)
    (hk : ∀ j, (cache j).key (digitLane hp) = (num j : ℚ) / (2 : ℚ)^(birth j))
    (ha : ∀ j, |(num j : ℚ)| ≤ (2 : ℚ)^(birth j+e))
    (hr : r ≤ 2^rBits) (hpc : p+1 ≤ 2^pBits) :
    let D₀ := dotBound (actualQuery hp r y c) cache
    let fuel := PEJ3ScaleBits.scaleFuel p (scoreTolerance τ V) D₀
    let bits := fuel+s+max pBits (e+rBits+1)
    let scores := actualScores hp r y c τ V cache
    ∃ (D : ℕ) (z : Fin (N+1) → ℤ), 0 < D ∧ D ≤ 2^bits ∧
      (∀ j, shiftScores scores j = (z j:ℚ)/(D:ℚ)) ∧ ∀ j, (z j).natAbs ≤ 2^bits := by
  dsimp only
  obtain ⟨u, hu, huBound, _, z, hz, _, _, hzBound⟩ :=
    geometric_shifted_scores hp r s e y c τ V cache birth num hg hk ha
  refine ⟨u*2^s, z, by positivity, geometric_den_le huBound hpc, hz, ?_⟩
  exact fun j => geometric_shift_num_le (hzBound j) hr

/-- The exact sum of all old and current absolute dots contributes only
the key magnitude, query width and number-of-sources guards to the
shared reciprocal bisection budget. -/
theorem geometric_dotBound_guard {p N : ℕ} (hp : 3 ≤ p) (r e rBits jBits : ℕ)
    (y : Fin (p+p) → ℚ) (c : ℚ) (cache : Fin N → KV p p)
    (hk : ∀ j, |(cache j).key (digitLane hp)| ≤ (2 : ℚ)^e)
    (hr : r ≤ 2^rBits) (hN : N ≤ 2^jBits) :
    J5.guardBits (max 1 (dotBound (actualQuery hp r y c) cache)) ≤ e+rBits+jBits := by
  apply (J5.guardBits_le_iff _ _).2
  refine max_le (one_le_pow₀ (by norm_num)) ?_
  have hd : ∀ j, |rationalDot (actualQuery hp r y c) (cache j).key| ≤
      (2 : ℚ)^(rBits+e) := by
    intro j
    change |rationalDot (projectQuery (weights hp r) (shifted y c)) (cache j).key| ≤ _
    rw [rationalDot_geometry, abs_mul, Nat.abs_cast]
    exact (mul_le_mul_of_nonneg_left (hk j) (by positivity)).trans (fixed_gain_mul_pow hr)
  have hNq : (N:ℚ) ≤ (2:ℚ)^jBits := by exact_mod_cast hN
  unfold dotBound
  calc
    _ ≤ ∑ _j : Fin N, (2:ℚ)^(rBits+e) := Finset.sum_le_sum (fun j _ => hd j)
    _ = (N:ℚ) * (2:ℚ)^(rBits+e) := by simp [nsmul_eq_mul]
    _ ≤ (2:ℚ)^jBits * (2:ℚ)^(rBits+e) := mul_le_mul_of_nonneg_right hNq (by positivity)
    _ = _ := by rw [← pow_add]; congr 1; omega

private theorem coordinate_abs_le {d : ℕ} (x : Fin d → ℚ) (R : ℚ)
    (hx : ‖realVector x‖ ≤ (R:ℝ)) (j : Fin d) : |x j| ≤ R := by
  have h := (PiLp.norm_apply_le (realVector x) j).trans hx
  change ‖(x j:ℝ)‖ ≤ (R:ℝ) at h
  rw [Real.norm_eq_abs] at h
  exact_mod_cast h

theorem projected_key_abs_le {p : ℕ} (hp : 3 ≤ p) (r : ℕ) (x : Fin (p+p) → ℚ)
    (c R : ℚ) (hR : 0 ≤ R) (hx : ‖realVector (shifted x c)‖ ≤ (R:ℝ)) (j : Fin p) :
    |(projectKV (weights hp r) (shifted x c)).key j| ≤ R := by
  rw [projectKey_mean]
  split_ifs
  · have hd : 0 < ((p+p:ℕ):ℚ) := by exact_mod_cast (show 0 < p+p by omega)
    rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]
    calc
      _ ≤ ∑ k, |shifted x c k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin (p+p), R := Finset.sum_le_sum fun k _ => coordinate_abs_le _ _ hx k
      _ = _ := by simp [nsmul_eq_mul, mul_comm]
  · simpa only [abs_zero] using hR

private theorem rounded_abs_le (s : ℕ) (x : ℚ) : |J1.roundDown s x| ≤ |x|+1 := by
  obtain ⟨hdown, herr⟩ := J1.roundDown_error s x
  have hunit : 1 / (2:ℚ)^s ≤ 1 := (div_le_iff₀ (by positivity)).2
    (by simpa only [one_mul] using (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2) : 1 ≤ (2:ℚ)^s))
  have hdiff : |J1.roundDown s x - x| ≤ 1 := by
    rw [abs_sub_comm, abs_of_nonneg hdown]
    exact herr.le.trans hunit
  calc
    _ ≤ |J1.roundDown s x - x| + |x| := by
      simpa only [sub_add_cancel] using abs_add_le (J1.roundDown s x - x) x
    _ ≤ _ := by linarith only [hdiff]

/-- The actual just-written key of the inclusive head is bounded by the
fixed model's J.11-shifted radius plus one unit for the floor write. -/
theorem firstHead_current_key_radius {p N L : ℕ} (hp : 3 ≤ p) (m r a n dmax : ℕ)
    (x : Fin (p+p) → ℚ) (C : ℕ → ℚ) (M : ℕ → Fin L → ℚ) (layer : Fin L)
    (past : Fin N → KV p p) (hx : ‖realVector x‖ ≤ (normalizedRadius (p+p):ℝ))
    (j : Fin p) :
    let c := PEGeometricOnline.onlineOffset (PEFixedBudgets.base m) 1 a n N
    let R := PEFixedBudgets.firstRadius p m (N+1)
    |((firstHead hp r R x c a n dmax C M layer past).1 (Fin.last N)).key j| ≤ R+1 := by
  dsimp only
  rw [firstHead_current]
  change |J1.roundDown _ ((projectKV (weights hp r) (shifted x _)).key j)| ≤ _
  apply (rounded_abs_le _ _).trans
  exact add_le_add (projected_key_abs_le hp r x _ _
    (PEFixedBudgets.firstRadius_nonneg p m (N+1))
    (PEFixedBudgets.shifted_norm_le_firstRadius m a n N (N+1) (by omega) x hx) j) le_rfl

/-- The certified actual cache value norm guarantees each coordinate
fits the common value magnitude one used in the J.3 prefix bounds. -/
theorem cache_value_abs_le_one {p N : ℕ} (hp : 3 ≤ p) (cache : Fin N → KV p p)
    (h : PERunCachedWrite.Valid hp cache) (j : Fin N) (k : Fin p) :
    |(cache j).value k| ≤ 1 := coordinate_abs_le _ _ (by simpa only [Rat.cast_one] using (h j).2) k

theorem firstRadius_guard {p m i : ℕ} :
    let g := J5.guardBits (PEFixedBudgets.firstRadius p m 1+1)
    PEFixedBudgets.firstRadius p m i+1 ≤ (2:ℚ)^(g + Nat.clog 2 (i+1)) := by
  dsimp only
  let R := PEFixedBudgets.firstRadius p m 1+1
  have hi : 0 ≤ (i:ℚ) := Nat.cast_nonneg _
  have hd : 0 ≤ ((p+p:ℕ):ℚ) := Nat.cast_nonneg _
  have hB : 0 ≤ PEFixedBudgets.base m := zero_le_one.trans (PEFixedBudgets.base_gt_one m).le
  have haux : 0 ≤ normalizedRadius (p+p)+((p+p:ℕ):ℚ)+1 := by
    unfold normalizedRadius
    positivity
  have hlin : PEFixedBudgets.firstRadius p m i+1 ≤ R*((i:ℚ)+1) := by
    unfold R PEFixedBudgets.firstRadius
    simp only [Nat.cast_one, one_mul]
    nlinarith only [mul_nonneg hi haux, mul_nonneg hd hB]
  have hg := J5.guardBits_spec R
  have hj : (i:ℚ)+1 ≤ (2:ℚ)^(Nat.clog 2 (i+1)) := by
    exact_mod_cast Nat.le_pow_clog (show 1 < (2:ℕ) by decide) (i+1)
  exact hlin.trans ((mul_le_mul hg hj (by positivity) (by positivity)).trans_eq (by rw [pow_add]))

#print axioms liftKey_eq
#print axioms liftKey_abs_le
#print axioms rationalDot_geometry
#print axioms geometric_dot_eq
#print axioms dotNum_abs_le
#print axioms geometric_dotBound_prefix
#print axioms geometric_shift_with_scale
#print axioms geometric_shifted_scores
#print axioms roundKV_onGrid
#print axioms promptCache_onGrid
#print axioms firstHead_onGrid
#print axioms gridNumerator_bound
#print axioms geometric_dot_fits
#print axioms geometric_scores_fits
#print axioms geometric_common_grid
#print axioms geometric_dotBound_guard
#print axioms projected_key_abs_le
#print axioms firstHead_current_key_radius
#print axioms cache_value_abs_le_one
#print axioms firstRadius_guard

end CoconutDecember.PEJ3ScoreBits
