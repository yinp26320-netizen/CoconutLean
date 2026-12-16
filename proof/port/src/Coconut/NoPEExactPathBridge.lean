import Coconut.NoPERawRecordError

/-! # Exact run for the record bound (145-page edition, H.2, I.4 and K)

A list of native multihead blocks ends in an explicit last block. The
heterogeneous evaluator can reorder heads, but the same static parameters
must act on every row. Only the real side of the record estimate is
transported. The numerical side keeps the KV from its own birth rows.
Index i counts completed rows. The next inclusive read is at position i+1.
-/
namespace Coconut.NoPEExactPathBridge
open T7FirstLower T7FirstLower.Reached T7FirstLower.Reached.Fixed
open NoPEPrefixToK NoPERawRecordError CausalNetwork
noncomputable section

variable {p H d r i : ℕ}

/-- A change of the width index only. -/
def vecCast {a b : ℕ} (e : a = b) (x : Vec a) : Vec b := e ▸ x

def kvCast {a b : ℕ} (e : a = b) (x : KV a) : KV b := e ▸ x

def cacheCast {a b : ℕ} (e : a = b) (x : Cache i a) : Cache i b :=
  fun t => kvCast e (x t)

private theorem cast_append {a b : ℕ} (e : a = b) (k : Cache i a) (x : KV a) :
    appendKV (cacheCast e k) (kvCast e x) = cacheCast e (appendKV k x) := by
  cases e
  rfl

private theorem cast_read {a b : ℕ} (e : a = b) (q : Vec a) (k : Cache (i+1) a) :
    cacheRead (vecCast e q) (cacheCast e k) = vecCast e (cacheRead q k) := by
  cases e
  rfl

/-- Static identities on the matrices and biases as functions. No cache,
token, time, precision, or equality between runs is supplied here. -/
structure Compatible (lower : AttentionBlock.Parameters p H d r → Layer (Fin p ⊕ Fin p)) where
  index : ∀ B, Fin (lower B).H ≃ Fin H
  width : ∀ B j, (lower B).width j = d
  Q : ∀ B j v, headQuery ((lower B).heads j) v =
    vecCast (width B j).symm (query (B.heads (index B j)) v)
  KVeq : ∀ B j v, headKV ((lower B).heads j) v =
    kvCast (width B j).symm (bornKV (B.heads (index B j)) v)
  mix : ∀ B (s : Fin H → Vec d),
    (lower B).mix (fun j => vecCast (width B j).symm (s (index B j))) = AttentionBlock.mix B s
  ffn : ∀ B v, (lower B).feedForward v = AttentionBlock.feedForward B v
  eps : ∀ B, (lower B).eps = B.eps

variable {lower : AttentionBlock.Parameters p H d r → Layer (Fin p ⊕ Fin p)}
  (C : Compatible lower) (L : AttentionBlock.Parameters p H d r)

def toHist (B : AttentionBlock.Parameters p H d r) (k : AttentionBlock.History H i d) :
    Hist i (lower B) := fun j => cacheCast (C.width B j).symm (k (C.index B j))

theorem lower_read (B : AttentionBlock.Parameters p H d r) (k : AttentionBlock.History H i d)
    (v : Phys p) (j : Fin (lower B).H) :
    exactRead ((lower B).heads j) (toHist C B k j) v =
      vecCast (C.width B j).symm (attention (B.heads (C.index B j)) (k (C.index B j)) v) := by
  rw [exactRead, toHist, C.Q, C.KVeq, cast_append, cast_read]
  rfl

theorem write_eq (B : AttentionBlock.Parameters p H d r) (k : AttentionBlock.History H i d)
    (v : Phys p) :
    NoPERawRecordError.write (lower B) (toHist C B k) v =
      toHist C B (AttentionBlock.step B k v).2 := by
  funext j
  rw [NoPERawRecordError.write, toHist, C.KVeq, cast_append]
  rfl

def firstLN (B : AttentionBlock.Parameters p H d r) (k : AttentionBlock.History H i d)
    (v : Phys p) : Phys p :=
  layerNorm B.eps (v + AttentionBlock.mix B (fun a => attention (B.heads a) (k a) v))

theorem mid_eq (B : AttentionBlock.Parameters p H d r) (k : AttentionBlock.History H i d)
    (v : Phys p) :
    midFormula (lower B) v (fun j => exactRead ((lower B).heads j) (toHist C B k j) v) =
      firstLN B k v := by
  simp only [midFormula, lower_read, C.eps]
  rw [C.mix B (fun a => attention (B.heads a) (k a) v)]
  rfl

theorem out_eq (B : AttentionBlock.Parameters p H d r) (k : AttentionBlock.History H i d)
    (v : Phys p) :
    outFormula (lower B) v (fun j => exactRead ((lower B).heads j) (toHist C B k j) v) =
      (AttentionBlock.step B k v).1 := by
  simp only [outFormula, mid_eq, C.ffn, C.eps]
  rfl

/-- Encode every native head at every depth, dropping only the empty
network's trailing unit. -/
def toBank : (bs : Network p H d r) → Caches (bs ++ [L]) i → Bank i (lower L) (bs.map lower)
  | [], k => toHist C L k.1
  | B :: bs, k => (toHist C B k.1, toBank bs k.2)

theorem toBank_empty (bs : Network p H d r) :
    toBank C L bs (empty (bs ++ [L])) = emptyBank (lower L) (bs.map lower) := by
  induction bs with
  | nil =>
    funext j t
    exact Fin.elim0 t
  | cons B bs ih =>
    apply Prod.ext
    · funext j t
      exact Fin.elim0 t
    · exact ih

/-- The last FFN input in a native pass, with arbitrary output projections. -/
def terminalMid : (bs : Network p H d r) → Caches (bs ++ [L]) i → Phys p → Phys p
  | [], k, v => firstLN L k.1 v
  | B :: bs, k, v => terminalMid bs k.2 (AttentionBlock.step B k.1 v).1

theorem pass_eq (bs : Network p H d r) (k : Caches (bs ++ [L]) i) (v : Phys p) :
    exactStep i (lower L) (bs.map lower) (toBank C L bs k) v =
      ⟨toBank C L bs (pass (bs ++ [L]) k v).2, terminalMid L bs k v,
        (pass (bs ++ [L]) k v).1⟩ := by
  induction bs generalizing v with
  | nil =>
    simp only [List.map, toBank, exactStep, write_eq, mid_eq, out_eq]
    rfl
  | cons B bs ih =>
    simp only [List.map, toBank, exactStep, write_eq, out_eq, ih]
    rfl

section Rows

variable (T : Alphabet (Fin p ⊕ Fin p)) (net : Network p H d r) (w : List Bool)

/-- At length |w|+2 the native prompt includes BOS and EOS, even for []. -/
def promptRows (n : ℕ) : Fin n → Phys p := fun j => T.tokens.prompt w j.val

theorem bos : promptRows T w (w.length+2) 0 = liftVec T.bos := rfl

theorem bit (j : Fin w.length) :
    promptRows T w (w.length+2) j.succ.castSucc = liftVec (T.bit (w.get j)) := by
  simp [promptRows, Tokens.prompt, Alphabet.tokens]

theorem eos : promptRows T w (w.length+2) (Fin.last (w.length+1)) = liftVec T.eos := by
  simp [promptRows, Tokens.prompt, Alphabet.tokens]

/-- The existing prefill/feedback stream, indexed from BOS. -/
def stream : AttentionPrefix.Stream p :=
  Prefill.combined net 0 (promptRows T w (w.length+2))

/-- Take just the first i supplied or generated inputs of that stream. -/
def stateAt (i : ℕ) : FeedbackPrefix.State net i :=
  Prefill.prefill net 0 (fun j : Fin i => stream T net w j.val)

theorem state_prompt (hi : i ≤ w.length+2) :
    stateAt T net w i = Prefill.prefill net 0 (promptRows T w i) := by
  unfold stateAt
  apply congrArg (Prefill.prefill net 0)
  funext j
  exact Prefill.combined_prompt net 0 (promptRows T w (w.length+2)) ⟨j.val,lt_of_lt_of_le j.isLt hi⟩

theorem state_step (i : ℕ) :
    stateAt T net w (i+1) =
      let y := pass net (stateAt T net w i).caches (stream T net w i)
      (⟨y.1,y.2⟩ : FeedbackPrefix.State net (i+1)) := by
  rfl

theorem state_continue (k : ℕ) :
    stateAt T net w (w.length+2+k) =
      Prefill.continueRun net (Prefill.prefill net 0 (promptRows T w (w.length+2))) k := by
  induction k with
  | zero => exact state_prompt T net w le_rfl
  | succ k ih =>
    change stateAt T net w (w.length+2+k+1) = _
    rw [state_step, ih, stream, Prefill.combined_generated]
    rfl

theorem state_history (i : ℕ) :
    (stateAt T net w i).caches = history net (stream T net w) i := by
  rw [stateAt, Prefill.prefill_caches]
  apply history_causal
  intro j hj
  exact AttentionPrefix.extend_at (fun t : Fin i => stream T net w t.val) ⟨j,hj⟩

theorem state_input (i : ℕ) :
    rowInput T w i (stateAt T net w i).hidden = stream T net w i := by
  unfold rowInput
  split
  · rename_i h
    rw [Alphabet.lift_prompt]
    exact (Prefill.combined_prompt net 0 (promptRows T w (w.length+2)) ⟨i,by omega⟩).symm
  · rename_i h
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show w.length+2 ≤ i by omega)
    rw [state_continue, stream, Prefill.combined_generated]

end Rows

section Real
variable (T : Alphabet (Fin p ⊕ Fin p)) (bs : Network p H d r) (w : List Bool)

/-- Joint induction keeps the complete hidden vector and every layer cache
in the very same state. It starts before BOS, with both histories empty. -/
theorem reference_eq (i : ℕ) :
    let s := stateAt T (bs ++ [L]) w i
    let u := reference T (bs.map lower) (lower L) w i
    u.hidden = s.hidden ∧ u.kv = toBank C L bs s.caches := by
  induction i with
  | zero => exact ⟨rfl, (toBank_empty C L bs).symm⟩
  | succ i ih =>
    obtain ⟨hh,hk⟩ := ih
    dsimp only
    rw [reference,hk,hh,state_input,pass_eq,state_step]
    exact ⟨rfl,rfl⟩

/-- All prompt prefixes, including the completed EOS state. -/
theorem prefill_eq (hi : i ≤ w.length+2) :
    let s := Prefill.prefill (bs ++ [L]) 0 (promptRows T w i)
    let u := reference T (bs.map lower) (lower L) w i
    u.hidden = s.hidden ∧ u.kv = toBank C L bs s.caches := by
  simpa only [state_prompt T (bs ++ [L]) w hi] using reference_eq C L T bs w i

/-- k=0 is EOS. The next pass consumes this very state's full output. -/
theorem continue_eq (k : ℕ) :
    let net := bs ++ [L]
    let s := Prefill.continueRun net (Prefill.prefill net 0 (promptRows T w (w.length+2))) k
    let u := reference T (bs.map lower) (lower L) w (w.length+2+k)
    u.hidden = s.hidden ∧ u.kv = toBank C L bs s.caches := by
  simpa only [state_continue] using reference_eq C L T bs w (w.length+2+k)

include C in
theorem input_eq (i : ℕ) :
    rowInput T w i (reference T (bs.map lower) (lower L) w i).hidden =
      stream T (bs ++ [L]) w i := by
  rw [(reference_eq C L T bs w i).1,state_input]

include C in
theorem last_mid_eq (i : ℕ) :
    (reference T (bs.map lower) (lower L) w (i+1)).mid =
      terminalMid L bs (stateAt T (bs ++ [L]) w i).caches (stream T (bs ++ [L]) w i) := by
  rw [reference,(reference_eq C L T bs w i).2,input_eq C L T bs w i,pass_eq]

include C in
theorem feedback_mid_eq (k : ℕ) :
    let net := bs ++ [L]
    let s := Prefill.continueRun net (Prefill.prefill net 0 (promptRows T w (w.length+2))) k
    (reference T (bs.map lower) (lower L) w (w.length+2+k+1)).mid =
      terminalMid L bs s.caches s.hidden := by
  dsimp only
  rw [last_mid_eq C, state_continue, stream, Prefill.combined_generated]

end Real

/-- Recover a native cache coordinate using the inverse head renumbering. -/
def fromHist (B : AttentionBlock.Parameters p H d r) (k : Hist i (lower B)) :
    AttentionBlock.History H i d :=
  fun a => cacheCast (C.width B ((C.index B).symm a)) (k ((C.index B).symm a))

private theorem cast_cancel {a b : ℕ} (e : a = b) (k : Cache i b) :
    cacheCast e (cacheCast e.symm k) = k := by
  cases e
  rfl

theorem from_to_hist (B : AttentionBlock.Parameters p H d r) (k : AttentionBlock.History H i d) :
    fromHist C B (toHist C B k) = k := by
  funext a
  rw [fromHist, toHist, cast_cancel, Equiv.apply_symm_apply]

def fromBank : (bs : Network p H d r) → Bank i (lower L) (bs.map lower) → Caches (bs ++ [L]) i
  | [], k => (fromHist C L k, PUnit.unit)
  | B :: bs, k => (fromHist C B k.1, fromBank bs k.2)

theorem from_to_bank (bs : Network p H d r) (k : Caches (bs ++ [L]) i) :
    fromBank C L bs (toBank C L bs k) = k := by
  induction bs with
  | nil =>
    apply Prod.ext
    · exact from_to_hist C L k.1
    · exact Subsingleton.elim (PUnit.unit : PUnit) k.2
  | cons B bs ih => exact Prod.ext (from_to_hist C B k.1) (ih k.2)

/-- Follow the successive inputs of exactStep, including the final layer. -/
def stepInput (lower : AttentionBlock.Parameters p H d r → Layer (Fin p ⊕ Fin p))
    (L : AttentionBlock.Parameters p H d r) : (bs : Network p H d r) →
    Bank i (lower L) (bs.map lower) → Phys p → Fin (bs ++ [L]).length → Phys p
  | [], _, v, _ => v
  | B :: bs, k, v, j =>
    let s := fun a => exactRead ((lower B).heads a) (k.1 a) v
    Fin.cases v (fun t => stepInput lower L bs k.2 (outFormula (lower B) v s) t) j

theorem passInput_eq (bs : Network p H d r) (k : Caches (bs ++ [L]) i) (v : Phys p)
    (j : Fin (bs ++ [L]).length) :
    stepInput lower L bs (toBank C L bs k) v j = passInput (bs ++ [L]) k v j := by
  induction bs generalizing v with
  | nil =>
    refine Fin.cases ?_ (fun t => Fin.elim0 t) j
    rfl
  | cons B bs ih =>
    refine Fin.cases ?_ (fun t => ?_) j
    · rfl
    · change stepInput lower L bs (toBank C L bs k.2)
        (outFormula (lower B) v (fun a => exactRead ((lower B).heads a) (toHist C B k.1 a) v)) t =
        passInput (bs ++ [L]) k.2 (AttentionBlock.step B k.1 v).1 t
      rw [out_eq,ih]

section Coordinates
variable (T : Alphabet (Fin p ⊕ Fin p)) (bs : Network p H d r) (w : List Bool)

theorem caches_eq (i : ℕ) :
    fromBank C L bs (reference T (bs.map lower) (lower L) w i).kv =
      (stateAt T (bs ++ [L]) w i).caches := by
  rw [(reference_eq C L T bs w i).2, from_to_bank]

include C in
theorem layer_input_eq (i : ℕ) (j : Fin (bs ++ [L]).length) :
    let u := reference T (bs.map lower) (lower L) w i
    stepInput lower L bs u.kv (rowInput T w i u.hidden) j =
      passInput (bs ++ [L]) (stateAt T (bs ++ [L]) w i).caches (stream T (bs ++ [L]) w i) j := by
  dsimp only
  rw [(reference_eq C L T bs w i).2, input_eq C L T bs w i, passInput_eq]

/-- Any retained slot is the KV born at its own layer and absolute row.
No assumption that the two executions used identical pasts is needed. -/
theorem cache_birth (i : ℕ) (j : Fin (bs ++ [L]).length) (a : Fin H) (t : Fin i) :
    cacheAt (bs ++ [L]) (fromBank C L bs (reference T (bs.map lower) (lower L) w i).kv) j a t =
      bornKV (layerHead (bs ++ [L]) j a) (layerInput (bs ++ [L]) (stream T (bs ++ [L]) w) j t.val) := by
  rw [caches_eq,state_history,cacheAt_history]

theorem cache_old (i : ℕ) (j : Fin (bs ++ [L]).length) (a : Fin H) (t : Fin i) :
    cacheAt (bs ++ [L]) (fromBank C L bs (reference T (bs.map lower) (lower L) w (i+1)).kv)
      j a t.castSucc =
    cacheAt (bs ++ [L]) (fromBank C L bs (reference T (bs.map lower) (lower L) w i).kv) j a t := by
  rw [cache_birth,cache_birth]
  rfl

theorem cache_current (i : ℕ) (j : Fin (bs ++ [L]).length) (a : Fin H) :
    let u := reference T (bs.map lower) (lower L) w i
    cacheAt (bs ++ [L]) (fromBank C L bs (reference T (bs.map lower) (lower L) w (i+1)).kv)
      j a (Fin.last i) =
      bornKV (layerHead (bs ++ [L]) j a) (stepInput lower L bs u.kv (rowInput T w i u.hidden) j) := by
  dsimp only
  rw [layer_input_eq C L T bs w i j, state_history, passInput_history, cache_birth]
  rfl

end Coordinates

/-- On an actual history the terminal block sees the prefix's full output
and its own cache, including every earlier row. -/
theorem terminalMid_history (bs : Network p H d r) (x : AttentionPrefix.Stream p) (i : ℕ) :
    terminalMid L bs (history (bs ++ [L]) x i) (x i) =
      firstLN L (AttentionBlock.history L (full bs x) i) (full bs x i) := by
  induction bs generalizing x with
  | nil => rfl
  | cons B bs ih =>
    simp only [List.cons_append,terminalMid,history,AttentionBlock.step_history,full]
    exact ih (AttentionBlock.full B x)

include C in
theorem terminalMid_zero (bs : Network p H d r) (x : AttentionPrefix.Stream p) (i : ℕ)
    (hz : ∀ s, (lower L).mix s = 0) :
    terminalMid L bs (history (bs ++ [L]) x i) (x i) =
      layerNorm L.eps (pass bs (history bs x i) (x i)).1 := by
  rw [terminalMid_history, firstLN, ← C.mix, hz, add_zero, pass_history]

private theorem near_cast {a b : ℕ} (e : a = b) (u v : KV a) (E : ℝ)
    (h : Near u.key v.key E ∧ Near u.value v.value E) :
    Near (kvCast e u).key (kvCast e v).key E ∧ Near (kvCast e u).value (kvCast e v).value E := by
  cases e
  exact h

private theorem hist_near (B : AttentionBlock.Parameters p H d r) (u v : Hist i (lower B))
    (E : ℝ) (h : HistNear (B := lower B) (i := i) u v E) (a : Fin H) (t : Fin i) :
    let m := fromHist C B u a t
    let n := fromHist C B v a t
    Near m.key n.key E ∧ Near m.value n.value E :=
  near_cast (C.width B ((C.index B).symm a)) _ _ E (h ((C.index B).symm a) t)

theorem bank_near (bs : Network p H d r) (u v : Bank i (lower L) (bs.map lower)) (E : ℝ)
    (h : bankNear i (lower L) E (bs.map lower) u v)
    (j : Fin (bs ++ [L]).length) (a : Fin H) (t : Fin i) :
    let m := cacheAt (bs ++ [L]) (fromBank C L bs u) j a t
    let n := cacheAt (bs ++ [L]) (fromBank C L bs v) j a t
    Near m.key n.key E ∧ Near m.value n.value E := by
  induction bs with
  | nil =>
    refine Fin.cases ?_ (fun s => Fin.elim0 s) j
    exact hist_near C L u v E h a t
  | cons B bs ih =>
    change HistNear (B := lower B) (i := i) u.1 v.1 E ∧
      bankNear i (lower L) E (bs.map lower) u.2 v.2 at h
    refine Fin.cases ?_ (fun s => ?_) j
    · exact hist_near C B u.1 v.1 E h.1 a t
    · exact ih u.2 v.2 h.2 s

variable (T : Alphabet (Fin p ⊕ Fin p)) (bs : Network p H d r) (w : List Bool)

include C in
theorem last_mid_zero (i : ℕ) (hz : ∀ s, (lower L).mix s = 0) :
    let x := stream T (bs ++ [L]) w
    (reference T (bs.map lower) (lower L) w (i+1)).mid =
      layerNorm L.eps (pass bs (history bs x i) (x i)).1 := by
  dsimp only
  rw [last_mid_eq C,state_history,terminalMid_zero C L bs _ i hz]

variable [Nonempty (Fin p ⊕ Fin p)]

/-- Numerical KV are taken from the fixed run and reindexed, never recomputed
on the exact history. The one H.2 error bounds every native coordinate. -/
theorem record_native (a i : ℕ) :
    let E := error T (bs.map lower) (lower L) a w i
    let s := stateAt T (bs ++ [L]) w i
    let k := fromBank C L bs (slots (path T (bs.map lower) (lower L) a w) i)
    0 ≤ E ∧ Near (storedHidden T (bs.map lower) (lower L) a w i) s.hidden E ∧
      ∀ (j : Fin (bs ++ [L]).length) (b : Fin H) (t : Fin i),
        let m := cacheAt (bs ++ [L]) k j b t
        let n := cacheAt (bs ++ [L]) s.caches j b t
        Near m.key n.key E ∧ Near m.value n.value E := by
  obtain ⟨he,hh,hk⟩ := record_coordinates T (bs.map lower) (lower L) a w i
  rw [(reference_eq C L T bs w i).1] at hh
  refine ⟨he,hh,fun j b t => ?_⟩
  have h := bank_near C L bs _ _ _ hk j b t
  rw [caches_eq] at h
  exact h

include C in
/-- The H.2 coefficient is chosen before a and w. The new record noise has
coefficient one, and the same exact native pass supplies the last FFN input. -/
theorem record_and_mid_native :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ (a : ℕ) (w : List Bool),
      let E := error T (bs.map lower) (lower L) a w
      E 0 = 0 ∧ ∀ i,
        E (i+1) ≤ Λ * E i + rowError a (w.length+2) i ∧
        Near (z T (bs.map lower) (lower L) a w i)
          (terminalMid L bs (stateAt T (bs ++ [L]) w i).caches (stream T (bs ++ [L]) w i))
          (Λ * (E i + rowError a (w.length+2) i)) := by
  obtain ⟨Λ,hΛ,h⟩ := record_and_mid T (bs.map lower) (lower L)
  refine ⟨Λ,hΛ,fun a w => ⟨error_zero _ _ _ _ _,fun i => ?_⟩⟩
  rw [← last_mid_eq C L T bs w i]
  exact h a w i

end
end Coconut.NoPEExactPathBridge
