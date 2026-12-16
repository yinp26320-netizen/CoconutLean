import Coconut.T7FirstLower

/-! # NoPE prefix through the first LN of the last block (Appendix K)

At absolute row i+1, the i old KV entries of every head remain exactly as
written. Each exact comparison appends the projection of its own current
layer input. Neither comparison advances a second numerical trajectory.

The first bound controls the intermediate operand of the terminal FFN,
so it uses the fixed multiplier of p.141. The unit-coefficient statement
on p.125 is about the returned record.

Use `prefix_to_K` for the two bounds, `path` for the actual blocks,
`Path.before_eq` for the one-based history projection, and `block_gain`
for the two local estimates before their fixed-depth composition. -/
namespace Coconut.NoPEPrefixToK
open T7FirstLower T7FirstLower.Reached
noncomputable section

variable {ι : Type} [Fintype ι] {d i a N g : ℕ}

/-- The old entries are the actual frozen ones. No current entry is
included in this cache. -/
def past {h : AffineHead ι d} {x : ℕ → ι → ℝ}
    (X : HeadTrace h a N x) (i : ℕ) : Cache i d := fun j => X.saved j.val

def exactRead (h : AffineHead ι d) (p : Cache i d) (u : ι → ℝ) : Vec d :=
  cacheRead (headQuery h u) (appendKV p (headKV h u))

theorem own_write {h : AffineHead ι d} {x : ℕ → ι → ℝ}
    (X : HeadTrace h a N x) (i : ℕ) :
    historyAt X.saved i = appendKV (past X i) (X.saved i) := by
  funext j
  refine Fin.lastCases ?_ (fun t => ?_) j
  · rw [historyAt_birth, appendKV_current]
  · rw [appendKV_old]
    rfl

private theorem finiteCap {α : Type*} [Fintype α] (v : α → ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ j, v j ≤ C := by
  obtain ⟨C,h⟩ := (Set.finite_range v).bddAbove
  exact ⟨max 1 C,le_max_left _ _,fun j => (h (Set.mem_range_self j)).trans (le_max_right _ _)⟩

private theorem reflNear {α : Type*} (u : α → ℝ) {E : ℝ} (h : 0 ≤ E) : Near u u E :=
  fun _ => by simpa using h

private theorem aff {α : Type} [Fintype α] (W : Matrix α ι ℚ) (b : α → ℚ)
    {R : ℝ} (hr : 1 ≤ R) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ u v (s : α → ℝ) E,
      Bounded u R → Bounded v R → Near u v E → 0 ≤ E →
      Near s (qmul W u + fun k => (b k : ℝ)) (min 1 E) →
      Bounded s K ∧ Bounded (qmul W v + fun k => (b k : ℝ)) K ∧
        Near s (qmul W v + fun k => (b k : ℝ)) (K*E) := by
  obtain ⟨L,hL,hl⟩ := qmul_estimate W
  obtain ⟨M,hM,hm⟩ := finiteCap (fun k => |qmul W 0 k + (b k : ℝ)|)
  let K := L*R + M + 1
  have hk : L + 1 ≤ K := by unfold K; nlinarith
  have bd (v : ι → ℝ) (hv : Bounded v R) (k : α) :
      |(qmul W v + fun j => (b j : ℝ)) k| ≤ L*R + M := by
    have e := hl v 0 R (by linarith) (fun j => by simpa using hv j) k
    simp only [Pi.add_apply]
    have ht := abs_sub_le (qmul W v k + (b k : ℝ)) (qmul W 0 k + (b k : ℝ)) 0
    rw [sub_zero, sub_zero, add_sub_add_right_eq_sub] at ht
    exact ht.trans (add_le_add e (hm k))
  refine ⟨K,by linarith,?_⟩
  intro u v s E hu hv huv hE hs
  refine ⟨?_,fun k => (bd v hv k).trans (by unfold K; linarith),?_⟩
  · intro k
    have e := (hs k).trans (min_le_left _ _)
    unfold K
    linarith [bd u hu k, abs_sub_abs_le_abs_sub (s k) ((qmul W u + fun j => (b j : ℝ)) k)]
  · intro k
    refine (abs_sub_le _ ((qmul W u + fun j => (b j : ℝ)) k) _).trans ?_
    rw [Pi.add_apply, Pi.add_apply, add_sub_add_right_eq_sub]
    have e := (hs k).trans (min_le_right _ _)
    simp only [Pi.add_apply] at e
    linarith [hl u v E hE huv k, mul_le_mul_of_nonneg_right hk hE]

/-- One head under fixed old history. The fresh pair on the left may have
the J.1 write error, or it may be the exact projection itself. -/
theorem head_gain (h : AffineHead ι d) {R : ℝ} (hr : 1 ≤ R) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {a N : ℕ} {x : ℕ → ι → ℝ} (X : HeadTrace h a N x)
      (i : ℕ) (u v : ι → ℝ) (new : KV d) (E : ℝ),
      (∀ j, Bounded (x j) R) → Bounded u R → Bounded v R → Near u v E → 0 ≤ E →
      Near new.key (headKV h u).key (min 1 E) →
      Near new.value (headKV h u).value (min 1 E) →
      Near (cacheRead (headQuery h u) (appendKV (past X i) new))
        (exactRead h (past X i) v) (C * E) := by
  obtain ⟨Q,hQ,q⟩ := aff h.WQ h.bQ hr
  obtain ⟨K,hK,k⟩ := aff h.WK h.bK hr
  obtain ⟨V,hV,val⟩ := aff h.WV h.bV hr
  let M := Q + K + V
  have hM : 1 ≤ M := by unfold M; linarith
  have mq : Q ≤ M := by unfold M; linarith
  have mk : K ≤ M := by unfold M; linarith
  have mv : V ≤ M := by unfold M; linarith
  obtain ⟨C,hC,rd⟩ := cacheRead_estimate (d := d) hM
  refine ⟨C*M,one_le_mul_of_one_le_of_one_le hC hM,?_⟩
  intro a N x X i u v new E hx hu hv hd hE hk hval
  obtain ⟨qu,qv,qd⟩ := q u v (headQuery h u) E hu hv hd hE
    (reflNear _ (le_min zero_le_one hE))
  obtain ⟨ku,kv,kd⟩ := k u v new.key E hu hv hd hE hk
  obtain ⟨_,vv,vd⟩ := val u v new.value E hu hv hd hE hval
  let U := appendKV (past X i) new
  let W := appendKV (past X i) (headKV h v)
  have rows (j : Fin (i+1)) :
      Bounded (U j).key M ∧ Bounded (W j).key M ∧ Bounded (W j).value M ∧
      Near (U j).key (W j).key (M*E) ∧ Near (U j).value (W j).value (M*E) := by
    unfold U W
    refine Fin.lastCases ?_ (fun t => ?_) j
    · rw [appendKV_current, appendKV_current]
      exact ⟨fun l => (ku l).trans mk, fun l => (kv l).trans mk, fun l => (vv l).trans mv,
        kd.mono (mul_le_mul_of_nonneg_right mk hE),vd.mono (mul_le_mul_of_nonneg_right mv hE)⟩
    · rw [appendKV_old, appendKV_old]
      have er : rowError a N t.val ≤ min 1 (1:ℝ) := by
        rw [min_self]
        exact Fixed.error_unit _ _ _
      have kh := (k _ _ (X.saved t.val).key 1 (hx t.val) (hx t.val)
        (reflNear _ zero_le_one) zero_le_one ((X.key_error t.val).mono er)).1
      have vh := (val _ _ (X.saved t.val).value 1 (hx t.val) (hx t.val)
        (reflNear _ zero_le_one) zero_le_one ((X.value_error t.val).mono er)).1
      exact ⟨fun l => (kh l).trans mk,fun l => (kh l).trans mk,fun l => (vh l).trans mv,
        reflNear _ (by positivity),reflNear _ (by positivity)⟩
  have hread := rd i (headQuery h u) (headQuery h v) U W (fun _ => M*E)
    (fun l => (qu l).trans mq) (fun l => (qv l).trans mq)
    (fun j => (rows j).1) (fun j => (rows j).2.1) (fun j => (rows j).2.2.1)
    (fun _ => qd.mono (mul_le_mul_of_nonneg_right mq hE))
    (fun j => (rows j).2.2.2.1) (fun j => (rows j).2.2.2.2)
  have avg : (∑ _ : Fin (i+1), M*E) / ((i:ℝ)+1) = M*E := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one, mul_comm, mul_div_cancel_right₀ _ (by positivity)]
  rw [avg, ← mul_assoc] at hread
  exact hread

end

noncomputable section

variable {ι : Type} [Fintype ι] {B : Layer ι} {last : Bool}
  {a N g : ℕ} {x : ℕ → ι → ℚ}

/-- Projection of a stored per-layer prefix. -/
def oldKV (c : Block a N g B last x) (i : ℕ) (j : Fin B.H) : Cache i (B.width j) :=
  past (toHeadTrace (c.heads j)) i

theorem oldKV_birth (c : Block a N g B last x) (i : ℕ) (j : Fin B.H) (t : Fin i) :
    oldKV c i j t = (born a N g (B.heads j) x t.val).real := rfl

theorem oldKV_kept (c : Block a N g B last x) (i : ℕ) (j : Fin B.H) (t : Fin i) :
    oldKV c (i+1) j t.castSucc = oldKV c i j t := rfl

/-- The new KV is exact on v, whereas the i previous entries stay frozen. -/
def reads (c : Block a N g B last x) (i : ℕ) (v : ι → ℝ) (j : Fin B.H) :
    Vec (B.width j) := exactRead (B.heads j) (oldKV c i j) v

def midFormula (B : Layer ι) (v : ι → ℝ) (s : ∀ j, Vec (B.width j)) : ι → ℝ :=
  layerNorm B.eps (v + B.mix s)

def outFormula (B : Layer ι) (v : ι → ℝ) (s : ∀ j, Vec (B.width j)) : ι → ℝ :=
  let m := midFormula B v s
  layerNorm B.eps (m + B.feedForward m)

def exactMid (c : Block a N g B last x) (i : ℕ) (v : ι → ℝ) : ι → ℝ :=
  midFormula B v (reads c i v)

def exactOut (c : Block a N g B last x) (i : ℕ) (v : ι → ℝ) : ι → ℝ :=
  outFormula B v (reads c i v)

theorem zero_mix (c : Block a N g B last x) (i : ℕ) (v : ι → ℝ)
    (hz : ∀ s, B.mix s = 0) : exactMid c i v = layerNorm B.eps v := by
  rw [exactMid, midFormula, hz, add_zero]

def perfect (B : Layer ι) (v : ι → ℝ) (s : ∀ j, Vec (B.width j))
    {η : ℝ} (hη : 0 ≤ η) : RoundedFinish B v s (outFormula B v s) η :=
  ⟨midFormula B v s, reflNear _ hη, reflNear _ hη⟩

variable [Nonempty ι]

/-- Local error at the first LN as well as at the output. On the right
both LNs are evaluated exactly. -/
theorem finish_gain (B : Layer ι) :
    ∃ F : ℝ, 1 ≤ F ∧ ∀ (u v : ι → ℝ) (s t : ∀ j, Vec (B.width j))
      (y : ι → ℝ) (η E : ℝ) (p : RoundedFinish B u s y η),
      0 ≤ η → η ≤ E → Near u v E → (∀ j, Near (s j) (t j) E) →
      Near p.mid (midFormula B v t) (F*E) ∧ Near y (outFormula B v t) (F*E) := by
  obtain ⟨A,hA,mix⟩ := mix_estimate B
  obtain ⟨L,hL,_,norm⟩ := layerNorm_estimate (ι := ι) B.eps_pos
  obtain ⟨C,hC,_,out⟩ := rounded_finish_estimate B
  refine ⟨max (1+L*(1+A)) C,hC.trans (le_max_right _ _),?_⟩
  intro u v s t y η E p hη he huv hst
  have ep := hη.trans he
  constructor
  · have hm : Near (u+B.mix s) (v+B.mix t) ((1+A)*E) := by
      intro k
      rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm, add_mul, one_mul]
      exact (abs_add_le _ _).trans (add_le_add (huv k) (mix _ _ E ep hst k))
    intro k
    refine (abs_sub_le _ (midFormula B u s k) _).trans ?_
    refine (add_le_add ((p.first k).trans he) (norm _ _ _ (by positivity) hm k)).trans ?_
    exact (show E + L*((1+A)*E) = (1+L*(1+A))*E by ring).le.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) ep)
  · exact Near.mono (out u v s t _ _ η E p (perfect B v t hη) ep he huv hst)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) ep)

omit [Nonempty ι] in
theorem heads_gain (B : Layer ι) {R : ℝ} (hr : 1 ≤ R) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ {a N g : ℕ} {last : Bool} {x : ℕ → ι → ℚ}
      (c : Block a N g B last x) (i : ℕ),
      (∀ j, Bounded (liftVec (x j)) R) →
      (∀ v E, rowError a N i ≤ E → Bounded v R → Near (liftVec (x i)) v E →
        ∀ j, Near ((toHeadTrace (c.heads j)).output i) (reads c i v j) (H*E)) ∧
      (∀ u v E, 0 ≤ E → Bounded u R → Bounded v R → Near u v E →
        ∀ j, Near (reads c i u j) (reads c i v j) (H*E)) := by
  choose K _hK h using (fun j => head_gain (B.heads j) hr)
  obtain ⟨C,hC,hk⟩ := finiteCap K
  refine ⟨1+C, by linarith, ?_⟩
  intro a N g last x c i hx
  constructor
  · intro v E he hv huv j
    let X := toHeadTrace (c.heads j)
    have hE : 0 ≤ E := le_trans (by unfold rowError; positivity) he
    have herr := le_min (Fixed.error_unit a N i) he
    have e := h j X i _ v (X.saved i) E hx (hx i) hv huv hE
      ((X.key_error i).mono herr) ((X.value_error i).mono herr)
    have hread := X.read_error i
    rw [own_write] at hread
    intro k
    refine (abs_sub_le _ _ _).trans ((add_le_add ((hread k).trans he) (e k)).trans ?_)
    rw [add_mul,one_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hk j) hE)
  · intro u v E hE hu hv huv j
    have hz := le_min zero_le_one hE
    have e := h j (toHeadTrace (c.heads j)) i u v (headKV (B.heads j) u) E hx hu hv huv hE
      (reflNear _ hz) (reflNear _ hz)
    exact e.mono (mul_le_mul_of_nonneg_right ((hk j).trans (by linarith)) hE)

/-- Both maps use the very same `oldKV c i`. The two conclusions are
obtained independently: no evaluation noise enters the second one. -/
theorem block_gain (B : Layer ι) {R : ℝ} (hr : 1 ≤ R) :
    ∃ C M : ℝ, 1 ≤ C ∧ R ≤ M ∧ ∀ {a N g : ℕ} {last : Bool} {x : ℕ → ι → ℚ}
      (c : Block a N g B last x) (i : ℕ),
      (∀ j, Bounded (liftVec (x j)) R) →
      (∀ j, Bounded (liftVec (c.output j)) M) ∧ (∀ v, Bounded (exactOut c i v) M) ∧
      (∀ v E, rowError a N i ≤ E → Bounded v R → Near (liftVec (x i)) v E →
        Near (liftVec (c.mid i)) (exactMid c i v) (C*E) ∧
        Near (liftVec (c.output i)) (exactOut c i v) (C*E)) ∧
      (∀ u v E, 0 ≤ E → Bounded u R → Bounded v R → Near u v E →
        Near (exactMid c i u) (exactMid c i v) (C*E) ∧
        Near (exactOut c i u) (exactOut c i v) (C*E)) := by
  obtain ⟨F,hF,finish⟩ := finish_gain B
  obtain ⟨H,hH,heads⟩ := heads_gain B hr
  obtain ⟨M,_,bound,_⟩ := rounded_finish_estimate B
  refine ⟨F*H,max R M, one_le_mul_of_one_le_of_one_le hF hH,le_max_left _ _,?_⟩
  intro a N g last x c i hx
  obtain ⟨ev,st⟩ := heads c i hx
  refine ⟨fun j k => (bound _ _ _ _ (c.finish j) (Fixed.error_unit _ _ _) k).trans
    (le_max_right _ _),fun v k => ?_,?_,?_⟩
  · exact (bound _ _ _ _ (perfect B v (reads c i v) (le_rfl : (0:ℝ) ≤ 0))
      zero_le_one k).trans (le_max_right _ _)
  · intro v E he hv huv
    have hp : 0 ≤ rowError a N i := by unfold rowError; positivity
    have hh := le_mul_of_one_le_left (hp.trans he) hH
    rw [mul_assoc]
    exact finish _ _ _ _ _ _ _ (c.finish i) hp (he.trans hh) (huv.mono hh) (ev v E he hv huv)
  · intro u v E he hu hv huv
    have hh := le_mul_of_one_le_left he hH
    rw [mul_assoc]
    exact finish _ _ _ _ _ _ _ (perfect B u (reads c i u) (le_rfl : (0:ℝ) ≤ 0))
      le_rfl (he.trans hh) (huv.mono hh) (st u v E he hu hv huv)

end

noncomputable section

variable {ι : Type} [Fintype ι] {a N g : ℕ} {L : Layer ι}
  {pre : List (Layer ι)} {x : ℕ → ι → ℚ}

/-- Data projection of a nonempty stack. The input of a successor is
definitionally the output of its predecessor. No fresh state is supplied. -/
inductive Path (a N g : ℕ) (L : Layer ι) : List (Layer ι) → (ℕ → ι → ℚ) → Type where
  | last {x : ℕ → ι → ℚ} (c : Block a N g L true x) : Path a N g L [] x
  | push {B : Layer ι} {bs} {x : ℕ → ι → ℚ} (c : Block a N g B (bs ++ [L]).isEmpty x)
      (tail : Path a N g L bs c.output) : Path a N g L (B :: bs) x

def Path.terminal : {bs : List (Layer ι)} → {u : ℕ → ι → ℚ} → Path a N g L bs u →
    Σ v : ℕ → ι → ℚ, Block a N g L true v
  | _, _, .last c => ⟨_,c⟩
  | _, _, .push _ tail => tail.terminal

def Path.lastBlock (p : Path a N g L pre x) : Block a N g L true p.terminal.1 :=
  p.terminal.2

theorem Path.graph (p : Path a N g L pre x) :
    Graph a N g (pre ++ [L]) x p.lastBlock.output := by
  induction p with
  | last c => exact .cons c (.nil _)
  | push c _ ih => exact .cons c ih

/-- Actual input of each block preceding the terminal writeback block.
The first argument is a zero-based row. The final block input is
`p.terminal.1`. -/
def Path.rows : {bs : List (Layer ι)} → {u : ℕ → ι → ℚ} → Path a N g L bs u →
    ℕ → Fin bs.length → ι → ℚ
  | _, _, .last _, _, j => Fin.elim0 j
  | _, u, .push _ tail, t, j => Fin.cases (u t) (tail.rows t) j

/-- One-based old-row addressing for the K history interface. Only
positions 1 through i are used when appending row i+1. -/
def Path.layerInputs (p : Path a N g L pre x) (t : ℕ) (j : Fin pre.length) : ι → ℝ :=
  liftVec (p.rows (t-1) j)

theorem Path.first_input {B : Layer ι}
    (c : Block a N g B (pre ++ [L]).isEmpty x) (tail : Path a N g L pre c.output) (t : ℕ) :
    (Path.push c tail).layerInputs (t+1) ⟨0,Nat.succ_pos _⟩ = liftVec (x t) := rfl

theorem Path.next_input {B : Layer ι}
    (c : Block a N g B (pre ++ [L]).isEmpty x) (tail : Path a N g L pre c.output)
    (t : ℕ) (j : Fin pre.length) :
    (Path.push c tail).layerInputs t j.succ = tail.layerInputs t j := rfl

/-- Exact prefix, with each old history read from the same numerical
path, followed by the first LN of the terminal block. -/
def Path.before : {bs : List (Layer ι)} → {u : ℕ → ι → ℚ} → Path a N g L bs u →
    ℕ → (ι → ℝ) → ι → ℝ
  | _, _, .last c, i, v => exactMid c i v
  | _, _, .push c tail, i, v => tail.before i (exactOut c i v)

variable [Nonempty ι]

/-- Project the actual I.5 allocations and J.5 stages of compileStack.
Every allocation is indexed by the entire original model. -/
def project (T : Alphabet ι) (model : List (Layer ι)) (a N : ℕ) (L : Layer ι) :
    (bs : List (Layer ι)) → bs ++ [L] ⊆ model → (u : Fixed.Rows ι (Fixed.radiusQ T)) →
      Path a N (Fixed.storeBits (Fixed.radiusQ T) model) L bs (Fixed.raw u)
  | [], h, u =>
    .last (Fixed.stage (Fixed.allocation (Fixed.radiusQ T) model L (h List.mem_cons_self))
      a N L (Fixed.radiusQ_large T) true u)
  | B :: bs, h, u =>
    let A := Fixed.allocation (Fixed.radiusQ T) model B (h List.mem_cons_self)
    let c := Fixed.stage A a N B (Fixed.radiusQ_large T) (bs ++ [L]).isEmpty u
    let v : Fixed.Rows ι (Fixed.radiusQ T) := fun t =>
      ⟨c.output t, Fixed.stage_bound A a N B (Fixed.radiusQ_large T) _ u t⟩
    .push c (project T model a N L bs (fun _ hb => h (List.mem_cons_of_mem _ hb)) v)

theorem project_output (T : Alphabet ι) (model : List (Layer ι)) (a N : ℕ)
    (L : Layer ι) (bs : List (Layer ι)) (h : bs ++ [L] ⊆ model)
    (u : Fixed.Rows ι (Fixed.radiusQ T)) :
    (project T model a N L bs h u).lastBlock.output =
      Fixed.raw ((Fixed.compileStack T model a N (bs ++ [L]) h).eval u) := by
  induction bs generalizing u with
  | nil => rfl
  | cons B bs ih =>
    let A := Fixed.allocation (Fixed.radiusQ T) model B (h List.mem_cons_self)
    let c := Fixed.stage A a N B (Fixed.radiusQ_large T) (bs ++ [L]).isEmpty u
    let v : Fixed.Rows ι (Fixed.radiusQ T) := fun t =>
      ⟨c.output t, Fixed.stage_bound A a N B (Fixed.radiusQ_large T) _ u t⟩
    exact ih (fun _ hb => h (List.mem_cons_of_mem _ hb)) v

def path (T : Alphabet ι) (pre : List (Layer ι)) (L : Layer ι) (a : ℕ) (w : List Bool) :
    Path a (w.length+2) (Fixed.storeBits (Fixed.radiusQ T) (pre ++ [L])) L pre
      (Fixed.run T (pre ++ [L]) a w).input :=
  project T (pre ++ [L]) a (w.length+2) L pre (fun _ h => h)
    (Fixed.inputs T (pre ++ [L]) a w)

theorem path_output (T : Alphabet ι) (pre : List (Layer ι)) (L : Layer ι) (a : ℕ)
    (w : List Bool) :
    (path T pre L a w).lastBlock.output = (Fixed.run T (pre ++ [L]) a w).output :=
  project_output T (pre ++ [L]) a (w.length+2) L pre (fun _ h => h)
    (Fixed.inputs T (pre ++ [L]) a w)

end

noncomputable section

variable {ι : Type} [Fintype ι] [Nonempty ι]

/-- Induction on the fixed depth, with no induction over previous errors.
The first input in the first estimate may have already been perturbed by
earlier layers of this very row. In the second estimate both inputs are
processed by the exact map, with no write/read approximation. -/
theorem path_gain (pre : List (Layer ι)) (L : Layer ι) {R : ℝ} (hr : 1 ≤ R) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {a N g : ℕ} {x : ℕ → ι → ℚ}
      (p : Path a N g L pre x) (i : ℕ), (∀ t, Bounded (liftVec (x t)) R) →
      (∀ v E, rowError a N i ≤ E → Bounded v R → Near (liftVec (x i)) v E →
        Near (liftVec (p.lastBlock.mid i)) (p.before i v) (C*E)) ∧
      (∀ u v E, 0 ≤ E → Bounded u R → Bounded v R → Near u v E →
        Near (p.before i u) (p.before i v) (C*E)) := by
  induction pre generalizing R with
  | nil =>
    obtain ⟨C,_,hc,_,step⟩ := block_gain L hr
    refine ⟨C,hc,?_⟩
    intro a N g x p i hx
    cases p with
    | last c =>
      obtain ⟨_,_,ev,st⟩ := step c i hx
      exact ⟨fun v E he hv h => (ev v E he hv h).1,
        fun u v E he hu hv h => (st u v E he hu hv h).1⟩
  | cons B bs ih =>
    obtain ⟨C,M,hc,hm,step⟩ := block_gain B hr
    obtain ⟨D,hd,tail⟩ := ih (hr.trans hm)
    refine ⟨D*C,one_le_mul_of_one_le_of_one_le hd hc,?_⟩
    intro a N g x p i hx
    cases p with
    | push c t =>
      obtain ⟨hb,hv,ev,st⟩ := step c i hx
      obtain ⟨ev',st'⟩ := tail t i hb
      constructor
      · intro v E he hvb h
        have hp : 0 ≤ E := le_trans (by unfold rowError; positivity) he
        rw [mul_assoc]
        exact ev' _ _ (he.trans (le_mul_of_one_le_left hp hc)) (hv v) (ev v E he hvb h).2
      · intro u v E he hub hvb h
        rw [mul_assoc]
        exact st' _ _ _ (mul_nonneg (zero_le_one.trans hc) he) (hv u) (hv v)
          (st u v E he hub hvb h).2

variable (T : Alphabet ι) (pre : List (Layer ι)) (L : Layer ι)
  (a : ℕ) (w : List Bool) (i : ℕ)

/-- i old positions, so the preceding stored hidden output has index i-1.
Only feedback rows use this accessor. -/
def old : ι → ℝ := liftVec ((Fixed.run T (pre ++ [L]) a w).output (i-1))

def z : ι → ℝ := liftVec ((path T pre L a w).lastBlock.mid i)

def f : (ι → ℝ) → ι → ℝ := (path T pre L a w).before i

theorem old_input (hi : w.length + 2 ≤ i) :
    old T pre L a w i = liftVec ((Fixed.run T (pre ++ [L]) a w).input i) := by
  have h := (Fixed.run T (pre ++ [L]) a w).feedback (i-1) (by omega)
  rw [show i-1+1 = i by omega] at h
  rw [h]
  rfl

theorem range_inputs (t : ℕ) :
    Bounded (liftVec ((Fixed.run T (pre ++ [L]) a w).input t)) (Fixed.radiusQ T : ℝ) := by
  intro k
  unfold liftVec
  exact_mod_cast Fixed.input_bound T (pre ++ [L]) a w t k

theorem range_old : Bounded (old T pre L a w i) (Fixed.radiusQ T : ℝ) := by
  intro k
  unfold old liftVec
  exact_mod_cast Fixed.output_bound T (pre ++ [L]) a w (i-1) k

/-- The extra unit of radius removes any need for a separate range
certificate from the caller for its paired comparison vector. -/
theorem range_neighbor (unit : ℝ) (hu : unit ≤ 1) (y : ι → ℝ)
    (h : Near (old T pre L a w i) y unit) :
    Bounded y ((Fixed.radiusQ T : ℝ)+1) := by
  intro j
  have he := (h j).trans hu
  rw [abs_sub_comm] at he
  linarith [abs_sub_abs_le_abs_sub (y j) (old T pre L a w i j), range_old T pre L a w i j]

/-- The two premises at the terminal FFN in Appendix K, p.141.
We can take one and the same uniform upper bound for C₂ and G.
The hypotheses `0 < a` and `0 ≤ unit` are not needed by the estimate. -/
theorem prefix_to_K :
    ∃ G : ℝ, 1 ≤ G ∧ ∀ (a : ℕ) (w : List Bool) (i : ℕ), w.length + 2 ≤ i →
      Near (z T pre L a w i) (f T pre L a w i (old T pre L a w i))
        (G * rowError a (w.length+2) i) ∧
      ∀ unit : ℝ, unit ≤ 1 → ∀ y : ι → ℝ, Near (old T pre L a w i) y unit →
        Near (f T pre L a w i (old T pre L a w i)) (f T pre L a w i y) (G*unit) := by
  have hr : 1 ≤ (Fixed.radiusQ T : ℝ)+1 := by
    have : (0:ℝ) ≤ Fixed.radiusQ T := by exact_mod_cast Fixed.radiusQ_nonneg T
    linarith
  obtain ⟨C,hc,h⟩ := path_gain pre L hr
  refine ⟨C,hc,?_⟩
  intro a w i hi
  have hb : (Fixed.radiusQ T : ℝ) ≤ (Fixed.radiusQ T : ℝ)+1 := by linarith
  obtain ⟨ev,st⟩ := h (path T pre L a w) i
    (fun t j => (range_inputs T pre L a w t j).trans hb)
  have ho : Bounded (old T pre L a w i) ((Fixed.radiusQ T : ℝ)+1) :=
    fun j => (range_old T pre L a w i j).trans hb
  constructor
  · exact ev _ _ le_rfl ho (by rw [old_input T pre L a w i hi]; exact reflNear _ (by unfold rowError; positivity))
  · intro unit hu y e
    obtain ⟨j⟩ := (inferInstance : Nonempty ι)
    exact st _ _ _ ((abs_nonneg _).trans (e j)) ho (range_neighbor T pre L a w i unit hu y e) e

end

noncomputable section

variable {ι : Type} [Fintype ι] {a N g i d : ℕ} {B L : Layer ι} {last : Bool}
  {pre : List (Layer ι)} {x : ℕ → ι → ℚ}

/-- At the old source with absolute number t+1, each entry still uses
the original q_(t+1)+g grid, even in a much later attention call. -/
def birthKV (a N g t : ℕ) (h : AffineHead ι d) (u : ι → ℝ) : KV d :=
  let z := headKV h u
  ⟨fun k => floorRow a N g t (z.key k), fun k => floorRow a N g t (z.value k)⟩

theorem born_eq (a N g t : ℕ) (h : AffineHead ι d) (x : ℕ → ι → ℚ) :
    (born a N g h x t).real = birthKV a N g t h (liftVec (x t)) := by
  simp only [born,Entry.real,birthKV,headKV,← lift_affine]
  congr 1 <;> funext k <;> exact grid_eq _ _ _ _ _

theorem oldKV_grid (c : Block a N g B last x) (j : Fin B.H) (t : Fin i) :
    oldKV c i j t = birthKV a N g t.val (B.heads j) (liftVec (x t.val)) :=
  born_eq a N g t.val _ x

/-- The same exact block expressed using only the old layer inputs.
The second argument to each head is indexed by the i *past* sources. -/
def fromHistory (B : Layer ι) (a N g i : ℕ) (hist : ℕ → ι → ℝ)
    (v : ι → ℝ) : ι → ℝ :=
  outFormula B v (fun j => exactRead (B.heads j)
    (fun t : Fin i => birthKV a N g t.val (B.heads j) (hist (t.val+1))) v)

theorem exactOut_eq (c : Block a N g B last x) (i : ℕ) (v : ι → ℝ) :
    exactOut c i v = fromHistory B a N g i (fun t => liftVec (x (t-1))) v := by
  refine congrArg (outFormula B v) ?_
  funext j
  exact congrArg (fun kv => exactRead (B.heads j) kv v)
    (funext fun t : Fin i => oldKV_grid c j t)

/-- Exact prefix projection in the one-based addressing used by Appendix K.
All intermediate inputs to the *current* projections are obtained by
composition, never by looking up an input from a stored current row. -/
def exactPrefix (a N g i : ℕ) : (bs : List (Layer ι)) →
    (ℕ → Fin bs.length → ι → ℝ) → (ι → ℝ) → ι → ℝ
  | [], _, v => v
  | C :: bs, hist, v =>
    exactPrefix a N g i bs (fun t j => hist t j.succ)
      (fromHistory C a N g i (fun t => hist t ⟨0,Nat.succ_pos _⟩) v)

theorem Path.before_eq (p : Path a N g L pre x) (i : ℕ) (v : ι → ℝ) :
    p.before i v = exactMid p.lastBlock i (exactPrefix a N g i pre p.layerInputs v) := by
  induction p generalizing v with
  | last c => rfl
  | push c t ih =>
    rw [Path.before, ih, exactOut_eq]
    rfl

theorem Path.before_zero_mix (p : Path a N g L pre x) (i : ℕ) (v : ι → ℝ)
    (hz : ∀ s, L.mix s = 0) :
    p.before i v = layerNorm L.eps (exactPrefix a N g i pre p.layerInputs v) := by
  rw [p.before_eq, zero_mix _ _ _ hz]

end

end Coconut.NoPEPrefixToK
