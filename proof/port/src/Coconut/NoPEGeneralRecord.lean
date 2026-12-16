import Coconut.NoPERawRecordError

/-! # NoPE full record for any reached graph (H.2, I.4, J.5, K)

The precision coefficient, word and persistent guard may vary. We read a single
path from the given graph, compare all its stored history with the independent
real reference and retain the very same last normalization call. The constant
multiplies both incoming error and fresh noise (the per-coordinate Run contract).
No identification of two evaluators or their temporary grids is used. -/

namespace Coconut.NoPEGeneralRecord

open T7FirstLower T7FirstLower.Reached T7FirstLower.Reached.Fixed
open NoPEPrefixToK NoPERawRecordError

noncomputable section

section RunPath

variable {ι : Type} [Fintype ι]

/-- Keep the blocks from the given graph. The existential lets us eliminate
the graph certificate in Prop even though the path itself carries data. -/
private theorem graph_path {a N g : ℕ} {B : Layer ι} (pre : List (Layer ι))
    {x z : ℕ → ι → ℚ} (h : Graph a N g (pre ++ [B]) x z) :
    ∃ p : NoPEPrefixToK.Path a N g B pre x, p.lastBlock.output = z := by
  induction pre generalizing x with
  | nil =>
    change Graph a N g [B] x z at h
    cases h with
    | cons c tail =>
      cases tail
      exact ⟨.last c, rfl⟩
  | cons A bs ih =>
    change Graph a N g (A :: (bs ++ [B])) x z at h
    cases h with
    | cons c tail =>
      obtain ⟨p, hp⟩ := ih (x := c.output) tail
      exact ⟨.push c p, hp⟩

/-- The requested path starts at this run's input and ends at its stored output. -/
theorem run_path {T : Alphabet ι} {pre : List (Layer ι)}
    {B : Layer ι} {a g : ℕ} {raw : List Bool} (r : Run T (pre ++ [B]) a g raw) :
    ∃ p : NoPEPrefixToK.Path a (raw.length+2) g B pre r.input,
      p.lastBlock.output = r.output :=
  graph_path pre r.graph

/-- A single bound for every prompt length, guard and positive precision
coefficient. From the first feedback row on, use the preceding stored output. -/
theorem run_bound [Nonempty ι] (T : Alphabet ι) (pre : List (Layer ι)) (B : Layer ι) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ {a g : ℕ} {raw : List Bool}
      (r : Run T (pre ++ [B]) a g raw), 0 < a → ∀ j, Bounded (liftVec (r.input j)) R := by
  obtain ⟨K, hK, prompt⟩ := Tokens.prompt_bound T.tokens
  obtain ⟨M, _, step⟩ := layers_bounded (pre ++ [B])
  refine ⟨max K M, hK.trans (le_max_left _ _), ?_⟩
  intro a g raw r ha j
  change Bounded (r.stored.input j) (max K M)
  have first (t : ℕ) (ht : t ≤ raw.length + 1) :
      Bounded (r.stored.input t) (max K M) := by
    rw [r.stored.prompt t ht]
    exact fun k => (prompt raw t k).trans (le_max_left _ _)
  induction j with
  | zero => exact first 0 (Nat.zero_le _)
  | succ j prev =>
    by_cases hj : raw.length + 1 ≤ j
    · rw [r.stored.feedback j hj]
      exact step ha r.stored.layers j _ (le_max_right _ _) prev
    · exact first (j+1) (by omega)

/-- Expose the last normalization's allocated precision together with the
upper endpoint used for every coordinate of this very row. -/
theorem run_last_grid {T : Alphabet ι} {pre : List (Layer ι)}
    {B : Layer ι} {a g : ℕ} {raw : List Bool} (r : Run T (pre ++ [B]) a g raw)
    (p : NoPEPrefixToK.Path a (raw.length+2) g B pre r.input)
    (hout : p.lastBlock.output = r.output) (j : ℕ) :
    ∃ c : NormCall (residual₂ B (p.lastBlock.mid j)) B.eps (rowError a (raw.length+2) j),
      c.bits = a * ((raw.length+2)^8 + (j+1)) + g ∧ r.output j = c.result ∧
      ∀ k, r.output j k = grid a (raw.length+2) g j
        (center (residual₂ B (p.lastBlock.mid j)) k / c.root.top) := by
  obtain ⟨c, hc, alloc⟩ := p.lastBlock.second j
  have bits : c.bits = a * ((raw.length+2)^8 + (j+1)) + g := alloc _ rfl
  have actual : r.output j = c.result := (congrFun hout j).symm.trans hc
  refine ⟨c, bits, actual, fun k => ?_⟩
  rw [actual, NormCall.result, grid, bits]

end RunPath

section History

/-- Fix the current input and vary only the old KV. The two reads append
the same current entry. Only the right history needs a range certificate.
The gain is uniform in the number of old rows and includes empty layers. -/
theorem history_gain {ι : Type} [Fintype ι] [Nonempty ι] (R : ℚ) (hR : 1 ≤ R) (B : Layer ι) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {i : ℕ} (p q : Hist i B) (y : ι → ℝ) (E : ℝ),
      Bounded y R → admissible (B := B) R q → histErr (B := B) p q ≤ E →
      ∀ j, Near (exactRead (B.heads j) (p j) y) (exactRead (B.heads j) (q j) y) (C*E) := by
  let G := fun j : Fin B.H => (Budget.G R (B.heads j) : ℝ)
  have hG (j) : 0 ≤ G j := Rat.cast_nonneg.mpr (G_nonneg R (B.heads j))
  refine ⟨max 1 (∑ j, G j), le_max_left _ _, ?_⟩
  intro i p q y E hy hq herr j
  obtain ⟨hE,hold⟩ := (histErr_le (B := B) (i := i) p q E).mp herr
  have right := valid_write (B := B) (i := i) (p := q) hq hy
  have hR₀ : (0 : ℝ) ≤ R := Rat.cast_nonneg.mpr (zero_le_one.trans hR)
  let h := B.heads j
  have bounds (t : Fin (i+1)) :
      Bounded (write B q y j t).key ((Budget.amp h.WK : ℝ)*R + (Budget.bias h.bK : ℝ)) ∧
      Bounded (write B q y j t).value ((Budget.amp h.WV : ℝ)*R + (Budget.bias h.bV : ℝ)) := by
    obtain ⟨z,hz,eq⟩ := right j t
    rw [eq]
    exact ⟨aff_bound h.WK h.bK hR₀ hz, aff_bound h.WV h.bV hR₀ hz⟩
  have pair (t : Fin (i+1)) :
      Near (write B p y j t).key (write B q y j t).key E ∧
      Near (write B p y j t).value (write B q y j t).value E := by
    refine Fin.lastCases ?_ (fun k => ?_) t
    · simp only [write, appendKV_current]
      exact ⟨fun _ => by simpa using hE, fun _ => by simpa using hE⟩
    · simp only [write, appendKV_old]
      exact hold j k
  have hr := read_gain R hR h y y (write B p y j) (write B q y j) 0 E le_rfl hE hy
    (fun _ => by simp) (fun t => (bounds t).1) (fun t => (bounds t).2)
    (fun t => by simpa only [mul_zero, zero_add] using (pair t).1)
    (fun t => by simpa only [mul_zero, zero_add] using (pair t).2)
  rw [mul_zero, zero_add] at hr
  have cap : G j ≤ max 1 (∑ k, G k) :=
    (Finset.single_le_sum (f := G) (fun k _ => hG k) (Finset.mem_univ j)).trans (le_max_right _ _)
  exact hr.mono (mul_le_mul_of_nonneg_right cap hE)

end History

section CacheWrite

/-- An arbitrary later prefix retains both the entry and its original
rounding grid. The grid index is the birth row, independent of the read. -/
theorem oldKV_prefix {ι : Type} [Fintype ι] {B : Layer ι}
    {a N g i n : ℕ} {last : Bool} {x : ℕ → ι → ℚ}
    (c : Block a N g B last x) (h : i ≤ n) (j : Fin B.H) (t : Fin i) :
    oldKV c n j (Fin.castLE h t) = oldKV c i j t ∧
      oldKV c n j (Fin.castLE h t) =
        birthKV a N g t.val (B.heads j) (liftVec (x t.val)) :=
  ⟨rfl,oldKV_grid c j t⟩

private theorem written_coord {ι κ : Type} [Fintype ι] [Fintype κ]
    (M : Matrix κ ι ℚ) (b : κ → ℚ) {z : κ → ℝ} {u v : ι → ℝ} {δ E A : ℝ}
    (hE : 0 ≤ E) (hδ : δ ≤ E) (hu : Near u v E)
    (hM : (Budget.amp M : ℝ) ≤ A)
    (hz : Near z (qmul M u + fun k => (b k : ℝ)) δ) :
    Near z (qmul M v + fun k => (b k : ℝ)) ((1+A)*E) := by
  intro k
  rw [add_mul,one_mul]
  refine (abs_sub_le _ ((qmul M u + fun j => (b j : ℝ)) k) _).trans
    (add_le_add ((hz k).trans hδ) ?_)
  simp only [Pi.add_apply,add_sub_add_right_eq_sub]
  exact (h2mul_change M hE hu k).trans (mul_le_mul_of_nonneg_right hM hE)

/-- Only the new entry pays for the current affine projection and rounding.
The old cache is compared at its existing error, including the empty case. -/
theorem write_gain_max {ι : Type} [Fintype ι] (B : Layer ι) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {a N g : ℕ} {last : Bool} {x : ℕ → ι → ℚ}
      (c : Block a N g B last x) (i : ℕ) (p : Hist i B) (y : ι → ℝ) (E : ℝ),
      rowError a N i ≤ E → Near (liftVec (x i)) y E →
      histErr (oldKV c (i+1)) (write B p y) ≤ max (histErr (oldKV c i) p) (C*E) := by
  let W := fun j : Fin B.H =>
    max (Budget.amp (B.heads j).WK : ℝ) (Budget.amp (B.heads j).WV : ℝ)
  obtain ⟨D,hD⟩ := (Set.finite_range W).bddAbove
  let A := max 0 D
  have hA (j : Fin B.H) : W j ≤ A :=
    (hD (Set.mem_range_self j)).trans (le_max_right _ _)
  refine ⟨1+A,le_add_of_nonneg_right (le_max_left _ _),?_⟩
  intro a N g last x c i p y E hδ hx
  have hE : 0 ≤ E := le_trans (by unfold rowError; positivity) hδ
  have old := (histErr_le (oldKV c i) p _).mp le_rfl
  refine (histErr_le _ _ _).mpr ⟨old.1.trans (le_max_left _ _),?_⟩
  intro j t
  refine Fin.lastCases ?_ (fun k => ?_) t
  · rw [write,appendKV_current]
    have key := written_coord (B.heads j).WK (B.heads j).bK hE hδ hx
      ((le_max_left _ _).trans (hA j)) ((toHeadTrace (c.heads j)).key_error i)
    have val := written_coord (B.heads j).WV (B.heads j).bV hE hδ hx
      ((le_max_right _ _).trans (hA j)) ((toHeadTrace (c.heads j)).value_error i)
    exact ⟨key.mono (le_max_right _ _),val.mono (le_max_right _ _)⟩
  · rw [oldKV_kept,write,appendKV_old]
    exact ⟨(old.2 j k).1.mono (le_max_left _ _),(old.2 j k).2.mono (le_max_left _ _)⟩

theorem write_gain {ι : Type} [Fintype ι] (B : Layer ι) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {a N g : ℕ} {last : Bool} {x : ℕ → ι → ℚ}
      (c : Block a N g B last x) (i : ℕ) (p : Hist i B) (y : ι → ℝ) (E : ℝ),
      rowError a N i ≤ E → Near (liftVec (x i)) y E → histErr (oldKV c i) p ≤ E →
      histErr (oldKV c (i+1)) (write B p y) ≤ C*E := by
  obtain ⟨C,hC,run⟩ := write_gain_max B
  refine ⟨C,hC,?_⟩
  intro a N g last x c i p y E hδ hx hp
  have hE := ((histErr_le _ _ _).mp hp).1
  exact (run c i p y E hδ hx).trans
    (max_le (hp.trans (le_mul_of_one_le_left hE hC)) le_rfl)

end CacheWrite

section Stack

variable {ι : Type} [Fintype ι] [Nonempty ι]

/-- One layer, with the current head output compared via the *same*
old numerical cache first. Only the second comparison changes history.
The actual inputs may use a larger enclosure than the exact ones. -/
theorem layer_gain {W : ℚ} (hw : dim ι ≤ W) {R : ℝ} (hr : (W:ℝ) ≤ R)
    (B : Layer ι) :
    ∃ C M : ℝ, 1 ≤ C ∧ R ≤ M ∧
    ∀ {a N g : ℕ} {last : Bool} {x : ℕ → ι → ℚ} (c : Block a N g B last x)
      (i : ℕ) (p : Hist i B) (y : ι → ℝ) (E : ℝ),
      (∀ j, Bounded (liftVec (x j)) R) → Bounded y W →
      admissible (B := B) (i := i) W p → rowError a N i ≤ E →
      Near (liftVec (x i)) y E → histErr (B := B) (i := i) (oldKV c i) p ≤ E →
      let s := fun j => exactRead (B.heads j) (p j) y
      (∀ j, Bounded (liftVec (c.output j)) M) ∧
      histErr (B := B) (i := i+1) (oldKV c (i+1)) (write B p y) ≤ C*E ∧
      Near (liftVec (c.output i)) (outFormula B y s) (C*E) ∧
      Near (liftVec (c.mid i)) (midFormula B y s) (C*E) := by
  have hW : 1 ≤ W := (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hw
  have hR : 1 ≤ R := le_trans (by exact_mod_cast hW : (1:ℝ) ≤ W) hr
  obtain ⟨H,hH,read⟩ := heads_gain B hR
  obtain ⟨K,hK,past⟩ := history_gain W hW B
  obtain ⟨F,_,finish⟩ := finish_gain B
  obtain ⟨A,hA,save⟩ := write_gain B
  obtain ⟨M,_,bound,_⟩ := rounded_finish_estimate B
  refine ⟨max A (F*(H+K)),max R M,hA.trans (le_max_left _ _),le_max_left _ _,?_⟩
  intro a N g last x c i p y E hx hy hp hη hxy herr s
  have hn : 0 ≤ rowError a N i := by unfold rowError; positivity
  have he := hn.trans hη
  have ky := past (oldKV c i) p y E hy hp herr
  have ry : Bounded y R := fun k => (hy k).trans hr
  have num := (read c i hx).1 y E hη ry hxy
  have hsum : 1 ≤ H+K := hH.trans (le_add_of_nonneg_right (by linarith))
  have up := le_mul_of_one_le_left he hsum
  have all : ∀ j, Near ((toHeadTrace (c.heads j)).output i) (s j) ((H+K)*E) := by
    intro j k
    rw [add_mul]
    exact (abs_sub_le _ (reads c i y j k) _).trans (add_le_add (num j k) (ky j k))
  obtain ⟨mid,out⟩ := finish _ _ _ _ _ _ _ (c.finish i) hn (hη.trans up) (hxy.mono up) all
  have up' : F*((H+K)*E) ≤ max A (F*(H+K))*E := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) he
  exact ⟨fun j k => (bound _ _ _ _ (c.finish j) (Fixed.error_unit _ _ _) k).trans
    (le_max_right _ _), (save c i p y E hη hxy herr).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) he), out.mono up',mid.mono up'⟩

/-- Traverse the fixed list once. An error passed to a later layer
bounds both its incoming vector and its own retained history. -/
theorem stack_gain {W : ℚ} (hw : dim ι ≤ W) (pre : List (Layer ι)) (B : Layer ι)
    {R : ℝ} (hr : (W:ℝ) ≤ R) :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ {a N g : ℕ} {x : ℕ → ι → ℚ} (π : Path a N g B pre x)
      (i : ℕ) (p : Bank i B pre) (y : ι → ℝ) (E : ℝ),
      (∀ j, Bounded (liftVec (x j)) R) → Bounded y W →
      valid W i B pre p → rowError a N i ≤ E →
      Near (liftVec (x i)) y E → bankErr i B pre (slots π i) p ≤ E →
      let u := exactStep i B pre p y
      bankErr (i+1) B pre (slots π (i+1)) u.kv ≤ C*E ∧
      Near (liftVec (π.lastBlock.output i)) u.hidden (C*E) ∧
      Near (liftVec (π.lastBlock.mid i)) u.mid (C*E) := by
  induction pre generalizing R with
  | nil =>
    obtain ⟨C,_,hc,_,step⟩ := layer_gain hw hr B
    refine ⟨C,hc,?_⟩
    intro a N g x π i p y E hx hy hp hη hxy he
    cases π with
    | last c => exact (step c i p y E hx hy hp hη hxy he).2
  | cons A rest ih =>
    obtain ⟨C,M,hc,hm,step⟩ := layer_gain hw hr A
    obtain ⟨D,hd,next⟩ := ih (hr.trans hm)
    refine ⟨D*C,one_le_mul_of_one_le_of_one_le hd hc,?_⟩
    intro a N g x π i p y E hx hy hp hη hxy he
    cases π with
    | push c tail =>
      rw [bankErr,slots,max_le_iff] at he
      rw [valid] at hp
      obtain ⟨hb,hk,ho,_⟩ := step c i p.1 y E hx hy hp.1 hη hxy he.1
      have hn : 0 ≤ E := (show 0 ≤ rowError a N i by unfold rowError; positivity).trans hη
      have up := le_mul_of_one_le_left hn hc
      have up' := le_mul_of_one_le_left (hn.trans up) hd
      let vs := fun j => exactRead (A.heads j) (p.1 j) y
      obtain ⟨ht,out,mid⟩ := next tail i p.2 (outFormula A y vs) (C*E) hb
        (real_output hw A y vs) hp.2 (hη.trans up) ho (he.2.trans up)
      dsimp only
      rw [mul_assoc]
      exact ⟨max_le (hk.trans up') ht,out,mid⟩

end Stack

section Record

variable {ι : Type} [Fintype ι]

variable {T : Alphabet ι} {pre : List (Layer ι)} {B : Layer ι}
  {a g : ℕ} {raw : List Bool}

def stored (r : Run T (pre ++ [B]) a g raw) : ℕ → ι → ℝ
  | 0 => 0
  | i+1 => liftVec (r.output i)

/-- The actual absolute-row distance: the last hidden vector and *all*
retained keys and values. At zero there is no previous output. -/
def distance (r : Run T (pre ++ [B]) a g raw)
    (π : NoPEPrefixToK.Path a (raw.length+2) g B pre r.input) (i : ℕ) : ℝ :=
  let u := reference T pre B raw i
  max (vecErr (stored r i) u.hidden) (bankErr i B pre (slots π i) u.kv)

theorem coordinates (r : Run T (pre ++ [B]) a g raw)
    (π : NoPEPrefixToK.Path a (raw.length+2) g B pre r.input) (i : ℕ) :
    let u := reference T pre B raw i
    let E := distance r π i
    0 ≤ E ∧ Near (stored r i) u.hidden E ∧ bankNear i B E pre (slots π i) u.kv := by
  have h : distance r π i ≤ distance r π i := le_rfl
  change max _ _ ≤ distance r π i at h
  obtain ⟨v,k⟩ := max_le_iff.mp h
  obtain ⟨p,hv⟩ := (vecErr_le _ _ _).mp v
  exact ⟨p,hv,((bankErr_le _ _ _ _ _ _).mp k).2⟩

theorem distance_zero (r : Run T (pre ++ [B]) a g raw)
    (π : NoPEPrefixToK.Path a (raw.length+2) g B pre r.input) :
    distance r π 0 = 0 := by
  refine le_antisymm ?_ (coordinates r π 0).1
  unfold distance
  refine max_le ((vecErr_le _ _ _).mpr ⟨le_rfl,fun k => ?_⟩) (bankErr_zero _ _ _ _).le
  change |(0:ℝ)-0| ≤ 0
  norm_num

/-- Before feedback the prompts agree exactly. Thereafter use only
the preceding stored vector of this run. -/
theorem row_input (r : Run T (pre ++ [B]) a g raw)
    (π : NoPEPrefixToK.Path a (raw.length+2) g B pre r.input) (i : ℕ) :
    Near (liftVec (r.input i)) (rowInput T raw i (reference T pre B raw i).hidden)
      (distance r π i) := by
  have h := coordinates r π i
  unfold rowInput
  split
  · rename_i hi
    rw [r.prompt i hi]
    exact fun _ => by simpa using h.1
  · rename_i hi
    cases i with
    | zero => omega
    | succ j =>
      rw [r.feedback j (by omega)]
      exact h.2.1

variable [Nonempty ι]

/-- Strong form retaining the explicit full distance for every path
projecting to this input and output. The gain is fixed independently of
the guard, precision, word, history length and actual choice of trace. -/
theorem full_record (T : Alphabet ι) (pre : List (Layer ι)) (B : Layer ι) :
    ∃ R Λ : ℝ, 1 ≤ R ∧ 1 ≤ Λ ∧
    ∀ {a g : ℕ} {raw : List Bool} (r : Run T (pre ++ [B]) a g raw), 0 < a →
      (∀ j, Bounded (liftVec (r.input j)) R) ∧
      ∀ π : NoPEPrefixToK.Path a (raw.length+2) g B pre r.input,
      π.lastBlock.output = r.output → ∀ j,
        let u := reference T pre B raw (j+1)
        let δ := Λ * (distance r π j + rowError a (raw.length+2) j)
        distance r π (j+1) ≤ δ ∧
        Near (liftVec (π.lastBlock.mid j)) u.mid δ := by
  obtain ⟨M,hm,range⟩ := run_bound T pre B
  let R := max M (radiusQ T : ℝ)
  obtain ⟨Λ,hΛ,step⟩ := stack_gain (radiusQ_large T) pre B
    (show (radiusQ T : ℝ) ≤ R from le_max_right _ _)
  refine ⟨R,Λ,hm.trans (le_max_left _ _),hΛ,?_⟩
  intro a g raw r ha
  have hx : ∀ j, Bounded (liftVec (r.input j)) R :=
    fun j k => (range r ha j k).trans (le_max_left _ _)
  refine ⟨hx,?_⟩
  intro π hout i
  let u := reference T pre B raw i
  let y := rowInput T raw i u.hidden
  let η := rowError a (raw.length+2) i
  let E := distance r π i
  have hw := reference_valid T pre B raw i
  have hy : Bounded y (radiusQ T) := by
    unfold y rowInput
    split
    · intro k
      unfold liftVec
      exact_mod_cast prompt_le T raw i k
    · exact hw.2
  have hE : 0 ≤ E := (coordinates r π i).1
  have hη : 0 ≤ η := by unfold η rowError; positivity
  have hbank : bankErr i B pre (slots π i) u.kv ≤ E := le_max_right _ _
  have inc : E ≤ E+η := le_add_of_nonneg_right hη
  obtain ⟨hk,ho,hmid⟩ := step π i u.kv y (E+η) hx hy hw.1
    (le_add_of_nonneg_left hE) ((row_input r π i).mono inc) (hbank.trans inc)
  rw [hout] at ho
  refine ⟨max_le ((vecErr_le _ _ _).mpr ⟨?_,ho⟩) hk,hmid⟩
  exact mul_nonneg (zero_le_one.trans hΛ) (add_nonneg hE hη)

/-- Handoff for K. The hidden vector at row j is the output at j,
whereas the matching reference record already contains j+1 rows.
The witness E below is the actual distance r π. -/
theorem record_and_mid (T : Alphabet ι) (pre : List (Layer ι)) (B : Layer ι) :
    ∃ R Λ : ℝ, 1 ≤ R ∧ 1 ≤ Λ ∧
    ∀ {a g : ℕ} {raw : List Bool} (r : Run T (pre ++ [B]) a g raw), 0 < a →
    ∃ π : NoPEPrefixToK.Path a (raw.length+2) g B pre r.input,
      π.lastBlock.output = r.output ∧
      (∀ j, Bounded (liftVec (r.input j)) R) ∧
      ∃ E : ℕ → ℝ, E 0 = 0 ∧ ∀ j,
        E (j+1) ≤ Λ * (E j + rowError a (raw.length+2) j) ∧
        Near (liftVec (r.output j)) (reference T pre B raw (j+1)).hidden (E (j+1)) ∧
        Near (liftVec (π.lastBlock.mid j)) (reference T pre B raw (j+1)).mid
          (Λ * (E j + rowError a (raw.length+2) j)) := by
  obtain ⟨R,Λ,hR,hΛ,all⟩ := full_record T pre B
  refine ⟨R,Λ,hR,hΛ,?_⟩
  intro a g raw r ha
  obtain ⟨π,out⟩ := run_path r
  obtain ⟨bound,step⟩ := all r ha
  refine ⟨π,out,bound,distance r π,distance_zero r π,?_⟩
  intro j
  exact ⟨(step π out j).1,(coordinates r π (j+1)).2.1,(step π out j).2⟩

end Record

end

end Coconut.NoPEGeneralRecord
