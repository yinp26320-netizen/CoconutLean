import PEJ5NativeScale
import PEJ3145R8Handoffs

/-!
The head scale at the J.5 to J.3 boundary, pp. 133–139.

Use the inclusive row encodings returned by preparation. The rational
used internally to sum absolute dot products may have a very long common
denominator. The bisection depth depends on the value of that sum. We
bound the value directly from the source words, then use the actual
bisection endpoint and cancellation to bound the two output fields.
-/

namespace CoconutDecember.PEJ5ScaleFrontFields

open PEJ5WindowMachineTime PEJ5NativeScale
open PEJ3ScoreTape (Cell)
open PEJ3CacheRoundCodes (RationalWord encodeRational)
open PEJ3CacheValueProjection (CacheRow cacheCells)
open PEJ3BitSubtract (value value_lt_pow)
open PEJ3BirthValueTape (SignedWord decodeSigned)
open PEJ3CacheBirthWrite (Represents decodeAt)
open PEJ5FramedRowAndCache (HeadPrepared ScaleResult fractionOf fractionOf_positive
  fractionOf_value scaleFromCache scaleFromCache_framed)
open PEJ3FramedHeadBitTime (FramedInput)
open PEJ3Installed
open PEJ3WeightEncode (encode)
open ScaleRoot.Physical (cancel_lengths powerWord powerWord_length)
open LayerOutputResidual (Fits)
open StoredFrames (wire storage)

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {k v n B J U : ℕ}

theorem word_bound (bs : List Bool) (h : bs.length ≤ U) :
    (value bs : ℚ) ≤ 2^U := by
  exact_mod_cast (value_lt_pow bs).le.trans (Nat.pow_le_pow_right (by decide) h)

theorem signed_bound (w : SignedWord) (h : w.2.length ≤ U) :
    |(decodeSigned w : ℚ)| ≤ 2^U := by
  have le := word_bound w.2 h
  unfold decodeSigned PEJ3BitDivision.signedWord
  split <;> simpa using le

theorem rational_bound (w : RationalWord) (h : Fits w U)
    (hd : 0 < value w.denominator) : |w.getValue| ≤ 2^U := by
  have den : (1 : ℚ) ≤ value w.denominator := by exact_mod_cast hd
  rw [RationalWord.getValue,abs_div,abs_of_nonneg (show (0 : ℚ) ≤ value w.denominator from zero_le_one.trans den)]
  exact (div_le_self (abs_nonneg _) den).trans (signed_bound _ h.1)

/-- A strictly positive encoded numerator is an integer at least one.
Padding in either field and absence of a lowest-terms invariant are harmless. -/
theorem tolerance_lower (t : RationalWord) (ht : 0 < t.getValue)
    (hd : 0 < value t.denominator) (h : Fits t U) :
    (1 : ℚ)/2^U ≤ t.getValue := by
  have pos : (0 : ℚ) < value t.denominator := Nat.cast_pos.mpr hd
  rw [RationalWord.getValue, lt_div_iff₀ pos,zero_mul] at ht
  have hp : (0 : ℤ) < decodeSigned t.numerator := by exact_mod_cast ht
  have one : (1 : ℚ) ≤ decodeSigned t.numerator := by
    exact_mod_cast (show (1 : ℤ) ≤ decodeSigned t.numerator by omega)
  exact (div_le_div_of_nonneg_left zero_le_one pos (word_bound _ h.2)).trans
    (div_le_div_of_nonneg_right one pos.le)

theorem key_bound (w : SignedWord) (birth : ℕ) (h : w.2.length ≤ U) :
    |decodeAt birth w| ≤ 2^U := by
  rw [decodeAt,abs_div,abs_of_pos (by positivity : (0 : ℚ) < 2^birth)]
  exact (div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num))).trans (signed_bound w h)

theorem dot_bound (p : HeadPrepared k v) (rows : Fin (n+1) → CacheRow k v)
    (birth : Fin (n+1) → ℕ) (stored : Fin (n+1) → I10.KV k v)
    (rep : ∀ j, Represents (rows j) (birth j) (stored j))
    (hj : n+1 ≤ J) (hJ : J ≤ 2^B)
    (hq : ∀ i, Fits (Bus.queryWords p i) U) (hw : ∀ j, Cache.FitsRow (rows j) U) :
    max 1 (J3.dotBound p.query stored) ≤ 2^(B+k+(U+U)) := by
  have query (i : Fin k) : |p.query i| ≤ 2^U := by
    have h := rational_bound (Bus.queryWords p i) (hq i) (fractionOf_positive _)
    simpa only [Bus.queryWords,fractionOf_value] using h
  have key (j : Fin (n+1)) (i : Fin k) : |(stored j).key i| ≤ 2^U := by
    rw [← (rep j).2.1 i]
    exact key_bound _ _ ((hw j).2.1 i)
  have row (j : Fin (n+1)) : |J3.rationalDot p.query (stored j).key| ≤
      (k : ℚ) * (2^U * 2^U) := by
    unfold J3.rationalDot
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _i : Fin k, (2 : ℚ)^U * 2^U := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul (query i) (key j i) (abs_nonneg _) (by positivity)
      _ = _ := by simp
  refine max_le (one_le_pow₀ (by norm_num)) ?_
  unfold J3.dotBound
  have count : ((n+1 : ℕ) : ℚ) ≤ 2^B := by exact_mod_cast hj.trans hJ
  have dim : (k : ℚ) ≤ 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  calc
    _ ≤ ∑ _j : Fin (n+1), (k : ℚ) * (2^U * 2^U) := Finset.sum_le_sum (fun j _ => row j)
    _ = ((n+1 : ℕ) : ℚ) * ((k : ℚ) * (2^U * 2^U)) := by simp
    _ ≤ (2 : ℚ)^B * (2^k * (2^U * 2^U)) :=
      mul_le_mul count (mul_le_mul_of_nonneg_right dim (by positivity))
        (by positivity) (by positivity)
    _ = _ := by rw [pow_add _ (B+k),pow_add _ B,pow_add _ U,mul_assoc]

theorem exponent_bound (t V : RationalWord) (D : ℚ) (ht : 0 < t.getValue)
    (pt : 0 < value t.denominator) (pv : 0 < value V.denominator)
    (tw : Fits t U) (vw : Fits V U) {b : ℕ} (hD : max 1 D ≤ 2^b) :
    ScalePrecision.exponent t.getValue V.getValue D ≤ U + (3+U) + b := by
  have hV : max 1 V.getValue ≤ 2^U :=
    max_le (one_le_pow₀ (by norm_num)) ((le_abs_self _).trans (rational_bound V vw pv))
  have pos : 0 < (8 : ℚ) * max 1 V.getValue :=
    mul_pos (by norm_num) (zero_lt_one.trans_le (le_max_left _ _))
  have den : 0 < max 1 D := zero_lt_one.trans_le (le_max_left _ _)
  apply (J5.dyadicBits_le_iff _ _ (ScalePrecision.exponent_pos_input _ _ _ ht)).2
  have eight : (2 : ℚ)^3 = 8 := by norm_num
  rw [pow_add,pow_add _ U,pow_add _ 3,eight,← div_div,← div_div]
  apply (div_le_div_of_nonneg_left (by positivity) den hD).trans
  apply div_le_div_of_nonneg_right _ den.le
  apply (div_le_div_of_nonneg_left (by positivity) pos
    (mul_le_mul_of_nonneg_left hV (by norm_num : (0 : ℚ) ≤ 8))).trans
  exact div_le_div_of_nonneg_right (tolerance_lower _ ht pt tw) pos.le

/-- Use the endpoints reached by bisection, including an early exact hit.
Both cancellation and canonical encoding can only shorten those words. -/
theorem endpoint_fits (hk : 0 < k) (τ V D : ℚ) (E : ℕ)
    (he : ScalePrecision.exponent τ V D ≤ E) :
    Fits (fractionOf (J3.headScale k (J3.scoreTolerance τ V) D))
      ((encode k).length + 2 + (E + Nat.clog 2 k)) := by
  let e := ScalePrecision.exponent τ V D
  let a := (seed k e).answer
  obtain ⟨pos,j,hj,grid,len⟩ := seed_answer k e
  change e ≤ E at he
  change a.grid = powerWord j at grid
  change a.top.length ≤ _ at len
  have hv : ScaleRoot.number a.grid / ScaleRoot.number a.top =
      J3.headScale k (J3.scoreTolerance τ V) D := same_scale _ hk _ _ _
  rw [← hv,grid,← Reduce.reduced_fraction j a.top pos]
  obtain ⟨hn,hd⟩ := cancel_lengths (powerWord j) a.top
  rw [powerWord_length] at hn
  exact ⟨(Reduce.encoded_size _).trans (hn.trans (by omega)),
    (Reduce.encoded_size _).trans (hd.trans (by omega))⟩

/-- A fixed coefficient. In particular neither the word nor its observation
horizon figures in this choice. -/
def coefficient (k C : ℕ) : ℕ :=
  (encode k).length + Nat.clog 2 k + k + 5 + 4*C + 1

theorem enlarge (k C B : ℕ) : C*B ≤ coefficient k C*B := by
  apply Nat.mul_le_mul_right
  unfold coefficient
  omega

theorem width_bound (k C : ℕ) (hB : 1 ≤ B) :
    (encode k).length + 2 + (C*B + (3+C*B) + (B+k+(C*B+C*B)) + Nat.clog 2 k)
      ≤ coefficient k C*B := by
  let m := (encode k).length + Nat.clog 2 k + k + 5
  have hm : m ≤ m*B := Nat.le_mul_of_pos_right m hB
  change _ ≤ (m + 4*C + 1)*B
  rw [add_mul,add_mul m,one_mul,mul_assoc 4 C B]
  unfold m at *
  omega


/-- For an empty key dimension, the literal interval is [1,1].
This is a fact about the returned value, with no positive-dimension
assumption on the upstream machine that supplied it. -/
theorem headScale_zero (tol D : ℚ) : J3.headScale 0 tol D = 1 := by
  simp [J3.headScale,J3.scaleDen,J4.bisectionFuel,J4.sqrtBracket]

theorem scale_zero_fits (C : ℕ) (hB : 1 ≤ B) (tol D : ℚ) :
    Fits (fractionOf (J3.headScale 0 tol D)) (coefficient 0 C * B) := by
  rw [headScale_zero]
  have h : Fits (fractionOf 1) 1 := by unfold Fits; decide
  have w : 1 ≤ coefficient 0 C * B := Nat.mul_pos (by unfold coefficient; omega) hB
  exact ⟨h.1.trans w,h.2.trans w⟩

/-- Extract the numerical result from the *same* cache. The representation
hypothesis permits arbitrary padding on keys, values and cached zeroes. -/
theorem returned_scale_fits (C : ℕ) (hB : 1 ≤ B)
    (hj : n+1 ≤ J) (hJ : J ≤ 2^B)
    (p : HeadPrepared k v) (rows : Fin (n+1) → CacheRow k v)
    (birth : Fin (n+1) → ℕ) (stored : Fin (n+1) → I10.KV k v) (tail : List Cell)
    (rep : ∀ i, Represents (rows i) (birth i) (stored i))
    (parked : p.appended.appended.tape = ⟨(cacheCells (List.ofFn rows)).reverse,.endRows::tail⟩)
    (t V : RationalWord) (ht : 0 < t.getValue)
    (pt : 0 < value t.denominator) (pv : 0 < value V.denominator)
    (tw : Fits t (C*B)) (vw : Fits V (C*B))
    (hq : ∀ i, Fits (Bus.queryWords p i) (C*B)) (hw : ∀ j, Cache.FitsRow (rows j) (C*B))
    (s : ScaleResult)
    (result : scaleFromCache n v t.getValue V.getValue p.query p.appended.appended.tape = some s) :
    Fits (fractionOf s.scale) (coefficient k C * B) := by
  have same := scaleFromCache_framed t.getValue V.getValue p.query rows birth stored rep tail
  dsimp only at same
  rw [parked] at result
  have hs := Option.some.inj (result.symm.trans same)
  rw [hs]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact scale_zero_fits C hB _ _
  have hD := dot_bound p rows birth stored rep hj hJ hq hw
  have he := exponent_bound t V _ ht pt pv tw vw hD
  have h := endpoint_fits hk _ _ _ _ he
  have le := width_bound k C hB
  exact ⟨h.1.trans le,h.2.trans le⟩

/-- The query keeps its vector terminator. Each fraction already has
two internal word delimiters, so the scalar needs no vector terminator. -/
theorem query_cells (p : HeadPrepared k v) (f : FramedInput n k v)
    (words : Front.Query.words f = Bus.queryWords p) :
    PEJ3CacheRoundCodes.wordCells (Bus.queryWords p) = Front.Query.query f := by
  rw [← words,PEJ3CacheRoundCodes.wordCells,List.ofFn_eq_map,List.flatMap_map]
  rfl

theorem port_words {T : Type} (p : HeadPrepared k v) (s : ScaleResult)
    (f : FramedInput n k v) (words : Front.Query.words f = Bus.queryWords p)
    (scale : Front.Query.scale f = fractionOf s.scale)
    (t V : RationalWord) (suffix : List (Option Bool)) :
    let bank : PEJ5NativeLayerTail.Mem (Bus.Full k v T) :=
      Bus.frame p suffix t V (wire (encodeRational (fractionOf s.scale)))
    bank Bus.query = wire (Front.Query.query f ++ [.endRows]) ++ suffix ∧
    bank Bus.output = wire (encodeRational (Front.Query.scale f)) ∧
    bank Bus.left = wire p.appended.appended.tape.left := by
  rw [← query_cells p f words, scale]
  exact ⟨rfl,rfl,rfl⟩


/-- Match the four read-only fronts of J.3 with any surrounding tape
contents. Only the query has an endRows cell. The scalar port is exactly
one fraction. Appending st here describes a host suffix, never scratch.
The left and right cache wires retain the complete parked cursor. -/
theorem port_tails {T : Type} (p : HeadPrepared k v) (s : ScaleResult)
    (f : FramedInput n k v) (words : Front.Query.words f = Bus.queryWords p)
    (scale : Front.Query.scale f = fractionOf s.scale)
    (cache : f.cacheEnd = s.cacheAfter) (after : s.cacheAfter = p.appended.appended.tape)
    (t V : RationalWord) (qt st tt vt : List Cell) :
    let m : PEJ5NativeLayerTail.Mem (Bus.Full k v T) :=
      Bus.frame p (wire qt) t V (wire (encodeRational (fractionOf s.scale)))
    m Bus.query = wire (Front.Query.query f ++ .endRows :: qt) ∧
    m Bus.output ++ wire st = wire (encodeRational (Front.Query.scale f) ++ st) ∧
    m (.inr (.inr (.inl (.inl 0)))) ++ m (.inr (.inr (.inl (.inl 1)))) ++ wire tt =
      wire (encodeRational t ++ tt) ∧
    m (.inr (.inr (.inl (.inl 2)))) ++ m (.inr (.inr (.inl (.inl 3)))) ++ wire vt =
      wire (encodeRational V ++ vt) ∧
    m Bus.left = wire f.cacheEnd.left ∧
    wire p.appended.appended.tape.right = wire f.cacheEnd.right := by
  intro m
  obtain ⟨q,o,l⟩ := port_words (T := T) p s f words scale t V (wire qt)
  have split (a b : List Cell) : wire (a ++ b) = wire a ++ wire b := List.map_append
  refine ⟨q.trans ?_,?_,?_,?_,?_,?_⟩
  · rw [← split,List.append_assoc]; rfl
  · rw [split]; exact congrArg (· ++ wire st) o
  · rw [split]; exact congrArg (· ++ wire tt) (PEJ5NativeLayerTail.Active.word_eq t).symm
  · rw [split]; exact congrArg (· ++ wire vt) (PEJ5NativeLayerTail.Active.word_eq V).symm
  · rw [cache,after]; exact l
  · rw [cache,after]

/-- The coefficient is chosen before B, J, the stored rows, the head input
and the scale result. No matrix norm, common grid, or magnitude bound
on a temporary sum is an additional assumption. -/
theorem scale_front_fields (k v C : ℕ) :
    ∃ C' : ℕ, ∀ {n B J : ℕ}, 1 ≤ B → n+1 ≤ J → J ≤ 2^B →
      ∀ (p : HeadPrepared k v) (rows : Fin (n+1) → CacheRow k v)
        (birth : Fin (n+1) → ℕ) (stored : Fin (n+1) → I10.KV k v) (tail : List Cell),
      (∀ i, Represents (rows i) (birth i) (stored i)) →
      p.appended.appended.tape = ⟨(cacheCells (List.ofFn rows)).reverse,.endRows::tail⟩ →
      ∀ (t V : RationalWord), 0 < t.getValue → 0 < value t.denominator →
      0 < value V.denominator → Fits t (C*B) → Fits V (C*B) →
      (∀ i, Fits (Bus.queryWords p i) (C*B)) → (∀ j, Cache.FitsRow (rows j) (C*B)) →
      ∀ s : ScaleResult,
      scaleFromCache n v t.getValue V.getValue p.query p.appended.appended.tape = some s →
      s.cacheAfter = p.appended.appended.tape →
      ∃ f : FramedInput n k v,
        f.query = p.query ∧ f.scale = s.scale ∧ f.cacheEnd = s.cacheAfter ∧
        f.rows = rows ∧ f.birth = birth ∧ f.stored = stored ∧
        Front.Query.words f = Bus.queryWords p ∧
        storage (Bus.queryWords p) = wire (Front.Query.query f ++ [.endRows]) ∧
        Front.Query.scale f = fractionOf s.scale ∧
        wire (encodeRational (fractionOf s.scale)) = wire (encodeRational (Front.Query.scale f)) ∧
        Front.Fields f t V B J C' := by
  refine ⟨coefficient k C,?_⟩
  intro n B J hB hj hJ p rows birth stored tail rep parked t V ht pt pv tw vw hq hw s result after
  let f := HeadScoreHandoff.inputFor p.query s.scale stored birth rows tail rep
  have cache : f.cacheEnd = s.cacheAfter :=
    (HeadScoreHandoff.inputFor_sources p.query s stored birth rows tail rep
      (after.trans parked)).2.2.1
  have words : Front.Query.words f = Bus.queryWords p := rfl
  have scale := returned_scale_fits C hB hj hJ p rows birth stored tail rep parked
    t V ht pt pv tw vw hq hw s result
  have le := enlarge k C B
  refine ⟨f,rfl,rfl,cache,rfl,rfl,rfl,words,?_,rfl,rfl,?_⟩
  · rw [storage,query_cells p f words]
  · refine ⟨hB,hj,hJ,ht,pt,pv,tw.1.trans le,tw.2.trans le,vw.1.trans le,vw.2.trans le,
      fun i => (hq i).1.trans le,fun i => (hq i).2.trans le,scale.1,scale.2,?_,
      fun j i => ((hw j).2.1 i).trans le,fun j i => ((hw j).2.2 i).trans le⟩
    intro i
    change birth i ≤ _
    rw [← (rep i).1]
    exact (Nat.le_succ _).trans ((hw i).1.trans le)

end CoconutDecember.PEJ5ScaleFrontFields
