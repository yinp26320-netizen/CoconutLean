import Coconut.F3CoefficientRun
import Coconut.D3ExecutedPrice
import Coconut.F3ShiftRow

/- Original proofs from the Coconut math-second contributor, relayed by …7bed.
   ninth-checksums.sha256: 6a328bf5f63ff0265a5c177cad0334a00205452ddb4c27fbac8d13a3f781734b
   tenth-checksums.sha256: 540087cd2681769154e729baef68585fdfef034f2cd122192eb6743b1bcfd133
   Local imports consolidated here. Use RealClock.Variable for deployment
   when the initialization step spans a variable number of feedback ticks. -/

-- ClockCuts.lean
namespace Coconut.ExecutedPrice.RealClock
open F3CoefficientRun ReferenceLoaderCost ComputedMomentAccumulator
open MomentCoefficientMacroCost (runCounted)
set_option maxHeartbeats 850000
set_option maxRecDepth 12000


/-- Absolute feedback index after j local transitions. Nothing beyond T
is constrained or used by the timing proof. -/
structure Marks (τ : ℕ → ℕ) (T A : ℕ) : Prop where
  step : ∀ j < T, τ j < τ (j+1) ∧ τ (j+1) ≤ τ j + A

def duration (τ : ℕ → ℕ) (s t : ℕ) := τ (s+t) - τ s

theorem span {τ : ℕ → ℕ} {A T : ℕ} (h : Marks τ T A)
    (s t : ℕ) (ok : s+t ≤ T) :
    τ (s+t) = τ s + duration τ s t ∧ t ≤ duration τ s t ∧ duration τ s t ≤ A*t := by
  have e : τ s+t ≤ τ (s+t) ∧ τ (s+t) ≤ τ s+A*t := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.mul_succ,← Nat.add_assoc s t 1]
      obtain ⟨a,b⟩ := ih (by omega)
      obtain ⟨c,d⟩ := h.step (s+t) (by omega)
      omega
  unfold duration; omega

noncomputable def offsetOf (write : ℕ → ℕ) (k : ℕ) := ((List.range k).map write).sum

noncomputable def record (τ : ℕ → ℕ) (start : ℕ) (write : ℕ → ℕ) (j : ℕ) :=
  duration τ (start + offsetOf write j) (write j)

theorem next_cut (write : ℕ → ℕ) (j : ℕ) :
    offsetOf write (j+1) = offsetOf write j + write j := by
  simp [offsetOf,List.range_succ]

theorem telescopes {τ : ℕ → ℕ} {A T : ℕ} (h : Marks τ T A) (s : ℕ)
    (w : ℕ → ℕ) (k : ℕ) (ok : s+offsetOf w k ≤ T) :
    offsetOf (record τ s w) k = duration τ s (offsetOf w k) := by
  induction k with
  | zero => simp [offsetOf,duration]
  | succ k ih =>
    rw [next_cut] at ok
    rw [next_cut,next_cut,ih (by omega),record]
    have a := (span h s (offsetOf w k) (by omega)).1
    have b := (span h (s+offsetOf w k) (w k) (by omega)).1
    have c := (span h s _ ok).1
    rw [Nat.add_assoc] at b
    omega

theorem writes {τ : ℕ → ℕ} {A T n i : ℕ} (h : Marks τ T A) (s : ℕ)
    (R : Records n) (w : ℕ → ℕ) (ok : s+i ≤ T)
    (time : elapsed (tableWrites R.nodeBits (Array.ofFn R.nodes) w) = i) :
    elapsed (tableWrites R.nodeBits (Array.ofFn R.nodes) (record τ s w)) = duration τ s i := by
  rw [elapsed_eq] at time ⊢
  change offsetOf w (updates R) = i at time
  change offsetOf (record τ s w) (updates R) = _
  rw [← time]
  exact telescopes h s w _ (by omega)

end Coconut.ExecutedPrice.RealClock

-- MomentMarks.lean
namespace Coconut.ExecutedPrice.RealClock
open F3CoefficientRun ReferenceLoaderCost ComputedMomentAccumulator
open MomentCoefficientMacroCost (runCounted)
set_option maxHeartbeats 850000
set_option maxRecDepth 12000


open D3MomentRecordTape.Configured (Bank)
open D3MomentRecordTape.Configured.Routed (perRate)
open ParameterEvaluationPrecision (nodeBits weightBits)

noncomputable def timed (c : MomentTiming) (τ : ℕ → ℕ) (u i tail : ℕ) (w : ℕ → ℕ) :
    MomentTiming :=
  { c with
    nodeWeight := duration τ 0 (1+u)
    productInit := 1
    tableWrite := record τ (2+u) w
    syntheticAndRound := duration τ (2+u+i) tail }

def load (n : ℕ) (R : Records n) (c : MomentTiming) :=
  c.nodeWeight+c.productInit+elapsed (tableWrites R.nodeBits (Array.ofFn R.nodes) c.tableWrite)
    + c.syntheticAndRound

theorem amounts {τ : ℕ → ℕ} {A n u i tail : ℕ} (R : Records n) (w : ℕ → ℕ)
    (h : Marks τ (2+u+i+tail) A) (init : τ (2+u) = τ (1+u)+1)
    (time : elapsed (tableWrites R.nodeBits (Array.ofFn R.nodes) w) = i)
    (c : MomentTiming) :
    let d := timed c τ u i tail w
    let table := elapsed (tableWrites R.nodeBits (Array.ofFn R.nodes) d.tableWrite)
    τ (2+u+i+tail) = τ 0 + load n R d ∧
    d.nodeWeight ≤ A*(1+u) ∧ table + d.syntheticAndRound ≤ A*(i+tail) ∧
    τ (1+u) = τ 0 + d.nodeWeight ∧ τ (2+u) = τ (1+u)+d.productInit ∧
    τ (2+u+i) = τ (2+u)+table ∧ τ (2+u+i+tail) = τ (2+u+i)+d.syntheticAndRound := by
  obtain ⟨a,_,e⟩ := span h 0 (1+u) (by omega)
  rw [Nat.zero_add] at a
  obtain ⟨b,_,f⟩ := span h (2+u) i (by omega)
  obtain ⟨g,_,l⟩ := span h (2+u+i) tail (by omega)
  have sum := writes h (2+u) R w (by omega) time
  dsimp only [load,timed]
  rw [sum,Nat.mul_add A i tail]
  exact ⟨by omega,e,by omega,a,init,b,g⟩

def localUnit (p n : ℕ) := 512*(6*(D3MomentRecordTape.widthCoeff p+17))^2 *
  (n+2)^4 * Nat.clog 2 (n+2) * Nat.clog 2 (n+2)

def scan (rate n : ℕ) := rate * (n+2)^4 * Nat.clog 2 (n+2)

theorem unit_price {p n A rate : ℕ}
    (price : (A+1)*(512*(6*(D3MomentRecordTape.widthCoeff p+17))^2) ≤ rate) :
    (A+1)*localUnit p n ≤ scan rate n * Nat.clog 2 (n+2) := by
  unfold scan localUnit
  rw [← Nat.mul_assoc,← Nat.mul_assoc,← Nat.mul_assoc]
  gcongr

end Coconut.ExecutedPrice.RealClock

-- ResidentFee.lean
namespace Coconut.ExecutedPrice.RealClock
open F3CoefficientRun ReferenceLoaderCost ComputedMomentAccumulator
open MomentCoefficientMacroCost (runCounted)
set_option maxHeartbeats 850000
set_option maxRecDepth 12000


open D3MomentRecordTape (widthCoeff)
open D3MomentRecordTape.Configured (Bank)
open D3MomentRecordTape.Configured.Routed (perRate)
open ParameterEvaluationPrecision (nodeBits weightBits)
open DecodePrecisionSchedule (accumulatorBits coefficientBits)
open GeneratedLoaderMomentRecords (records)

def macros {m : ℕ} (R : Records (m+1)) (r : Fin (m+1)) :=
  (runCounted R.nodeBits (ellOf (m+1)) r.val R.nodes R.weightNumerators R.weightBits).2.macros

def widths (p n : ℕ) : Prop :=
  let W := widthCoeff p * ((n+2)*Nat.clog 2 (n+2))
  accumulatorBits p n ≤ W ∧ coefficientBits n ≤ W ∧
    nodeBits p n ≤ W ∧ weightBits p n ≤ W

theorem covered {m p : ℕ} {eps K : ℚ} (h : widths p (m+1)) :
    let n := m+1
    let R := records p eps K m
    512*(Supply.envelope p n (R.nodeBits+1)+1)^2 ≤ localUnit p n := by
  intro n R
  obtain ⟨ha,hc,hx,hy⟩ := h
  unfold R n
  rw [D3MomentRecordTape.scaleBits_eq]
  exact Supply.rate_ok (Nat.clog_pos (by decide : 1<2) (by omega)) le_rfl ha hc hx hy

/-- Supply the Segment, ledger equality and native bound from the SAME
Resident.Result. Widths are G5SharpLoadTime.precision_widths after the
first conjunct. All charges refer to successive intervals of the actual
index map τ, not to a padded clock. -/
theorem bill {m p A rate i t raw : ℕ} {eps K : ℚ} {τ : ℕ → ℕ}
    {a : Bank} {q : Inlet.Tape} {ts : List ℕ}
    (r : Fin (m+1)) (base : MomentTiming) (w : ℕ → ℕ)
    (seg : Resident.Segment p eps K (m+1) a q ts)
    (wid : widths p (m+1))
    (node : A * overhead p eps K * (2+perRate p eps K) ≤ rate)
    (coeff : (A+1)*(512*(6*(widthCoeff p+17))^2) ≤ rate) :
    let n := m+1
    let R := records p eps K m
    let tail := t+padTicks (slots p n) raw
    let total := 2+ts.sum+i+tail
    let d := timed base τ ts.sum i tail w
    elapsed (tableWrites R.nodeBits (Array.ofFn R.nodes) w) = i →
    (∀ unit : ℕ, 512*(Supply.envelope p n (R.nodeBits+1)+1)^2 ≤ unit →
      i+tail ≤ macros R r * unit) →
    Marks τ total A → τ (2+ts.sum) = τ (1+ts.sum)+1 →
    τ total = τ 0 + load n R d ∧
    d.nodeWeight ≤ n * (max (nodeBits p n) (weightBits p n)+1) * scan rate n ∧
    d.productInit + elapsed (tableWrites R.nodeBits (Array.ofFn R.nodes) d.tableWrite)
      + d.syntheticAndRound ≤ macros R r * (scan rate n * Nat.clog 2 (n+2)) := by
  intro n R tail total d ht hw h init
  obtain ⟨time,a₀,a₁,_⟩ := amounts R w h init ht base
  refine ⟨time,direct (Nat.succ_pos m) ts seg.1 seg.2.1 node a₀,?_⟩
  exact Resident.with_init (Resident.split_price i t ts.sum (slots p n) raw).2
    (hw _ (covered wid)) a₁ (unit_price coeff)

end Coconut.ExecutedPrice.RealClock

-- ClockFromSteps.lean
namespace Coconut.ExecutedPrice.RealClock
open F3CoefficientRun ReferenceLoaderCost ComputedMomentAccumulator
open MomentCoefficientMacroCost (runCounted)
set_option maxHeartbeats 850000
set_option maxRecDepth 12000


/-- Build the clock from local progress. S i j can relate the ith digital
state to the actual hidden frame at absolute feedback index j. During can
retain every strict intermediate frame, including the route guard.
Only the initialization transition is required to last exactly one pass. -/
theorem sample {T A b j₀ : ℕ} (S : ℕ → ℕ → Prop) (During : ℕ → ℕ → ℕ → Prop)
    (start : S 0 j₀)
    (next : ∀ i < T, ∀ j ≤ j₀+A*i, S i j →
      ∃ d, 0 < d ∧ d ≤ A ∧ (i=b → d=1) ∧ During i j d ∧ S (i+1) (j+d)) :
    ∃ τ : ℕ → ℕ, τ 0 = j₀ ∧ Marks τ T A ∧
      (∀ i ≤ T, S i (τ i)) ∧
      (∀ i < T, During i (τ i) (τ (i+1)-τ i)) ∧
      (b < T → τ (b+1) = τ b + 1) := by
  induction T with
  | zero =>
    exact ⟨fun _ => j₀,rfl,⟨by simp⟩,by intro i h; obtain rfl := Nat.eq_zero_of_le_zero h; exact start,
      by simp,by simp⟩
  | succ T ih =>
    obtain ⟨u,h₀,clock,ok,mid,first⟩ :=
      ih (fun i hi => next i (by omega))
    obtain ⟨eq,_,le⟩ := span clock 0 T (by omega)
    rw [zero_add,h₀] at eq
    obtain ⟨d,hd,cost,init,busy,endpt⟩ :=
      next T (Nat.lt_succ_self _) (u T) (by omega) (ok T le_rfl)
    let v := fun i => if i ≤ T then u i else u T + d
    have old (i) (hi : i ≤ T) : v i = u i := if_pos hi
    have live : v (T+1) = u T+d := if_neg (by omega)
    refine ⟨v,(old _ (Nat.zero_le T)).trans h₀,⟨?_⟩,?_,?_,?_⟩
    · intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
      · rw [old i h.le,old (i+1) h]
        exact clock.step i h
      · rw [old _ le_rfl,live]
        omega
    · intro i hi
      rcases Nat.lt_or_eq_of_le hi with h|rfl
      · rw [old i (by omega)]
        exact ok i (by omega)
      · rw [live]
        exact endpt
    · intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
      · rw [old i h.le,old (i+1) h]
        exact mid i h
      · rw [old _ le_rfl,live,Nat.add_sub_cancel_left]
        exact busy
    · intro hb
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hb) with h|rfl
      · rw [old b h.le,old (b+1) h]
        exact first h
      · rw [old _ le_rfl,live,init rfl]

theorem local_charge {n T A s i : ℕ} (R : Records n) (w : ℕ → ℕ)
    {τ : ℕ → ℕ} (h : Marks τ T A) (ok : s+i ≤ T)
    (time : elapsed (tableWrites R.nodeBits (Array.ofFn R.nodes) w) = i)
    (j : ℕ) (hj : j < updates R) :
    let start := s + offsetOf w j
    let cost := record τ s w j
    start + w j ≤ s+i ∧ τ (start+w j) = τ start + cost ∧
      w j ≤ cost ∧ cost ≤ A*w j := by
  rw [elapsed_eq] at time
  change offsetOf w (updates R) = i at time
  have mono : Monotone (offsetOf w) := by
    apply monotone_nat_of_le_succ
    intro k
    rw [next_cut]; omega
  have bound := mono (show j+1 ≤ updates R from hj)
  rw [next_cut,time] at bound
  exact ⟨by omega,span h (s+offsetOf w j) (w j) (by omega)⟩

end Coconut.ExecutedPrice.RealClock

-- VariableInit.lean
namespace Coconut.ExecutedPrice.RealClock
open F3CoefficientRun ReferenceLoaderCost ComputedMomentAccumulator
open MomentCoefficientMacroCost (runCounted)
set_option maxHeartbeats 850000
set_option maxRecDepth 12000


namespace Variable
open D3MomentRecordTape (widthCoeff)
open D3MomentRecordTape.Configured (Bank)
open D3MomentRecordTape.Configured.Routed (perRate)
open ParameterEvaluationPrecision (nodeBits weightBits)
open GeneratedLoaderMomentRecords (records)

theorem sample {T A j₀ : ℕ} (S : ℕ → ℕ → Prop) (During : ℕ → ℕ → ℕ → Prop)
    (start : S 0 j₀)
    (next : ∀ i < T, ∀ j ≤ j₀+A*i, S i j →
      ∃ d, 0 < d ∧ d ≤ A ∧ During i j d ∧ S (i+1) (j+d)) :
    ∃ τ : ℕ → ℕ, τ 0 = j₀ ∧ Marks τ T A ∧
      (∀ i ≤ T, S i (τ i)) ∧ (∀ i < T, During i (τ i) (τ (i+1)-τ i)) := by
  have go : ∀ i < T, ∀ j ≤ j₀+A*i, S i j →
      ∃ d, 0 < d ∧ d ≤ A ∧ (i=T → d=1) ∧ During i j d ∧ S (i+1) (j+d) := by
    intro i hi j hj h
    obtain ⟨d,hd,cap,hold,last⟩ := next i hi j hj h
    exact ⟨d,hd,cap,by omega,hold,last⟩
  obtain ⟨τ,at₀,hτ,ok,hold,_⟩ := RealClock.sample S During start go
  exact ⟨τ,at₀,hτ,ok,hold⟩

noncomputable def timed (c : MomentTiming) (τ : ℕ → ℕ) (u i tail : ℕ) (w : ℕ → ℕ) :
    MomentTiming :=
  { RealClock.timed c τ u i tail w with productInit := τ (2+u) - τ (1+u) }

theorem amounts {τ : ℕ → ℕ} {A n u i tail : ℕ} (R : Records n) (w : ℕ → ℕ)
    (h : Marks τ (2+u+i+tail) A)
    (time : elapsed (tableWrites R.nodeBits (Array.ofFn R.nodes) w) = i)
    (c : MomentTiming) :
    let d := timed c τ u i tail w
    let table := elapsed (tableWrites R.nodeBits (Array.ofFn R.nodes) d.tableWrite)
    τ (2+u+i+tail) = τ 0 + load n R d ∧
    d.nodeWeight ≤ A*(1+u) ∧ table + d.syntheticAndRound ≤ A*(i+tail) ∧
    0 < d.productInit ∧ d.productInit ≤ A ∧
    τ (1+u) = τ 0 + d.nodeWeight ∧ τ (2+u) = τ (1+u)+d.productInit ∧
    τ (2+u+i) = τ (2+u)+table ∧ τ (2+u+i+tail) = τ (2+u+i)+d.syntheticAndRound := by
  obtain ⟨a,_,e⟩ := span h 0 (1+u) (by omega)
  rw [Nat.zero_add] at a
  obtain ⟨p,q⟩ := h.step (1+u) (by omega)
  rw [show 1+u+1=2+u by omega] at p q
  obtain ⟨b,_,f⟩ := span h (2+u) i (by omega)
  obtain ⟨g,_,l⟩ := span h (2+u+i) tail (by omega)
  have sum := writes h (2+u) R w (by omega) time
  dsimp only [load,timed,RealClock.timed]
  rw [sum,Nat.mul_add A i tail]
  exact ⟨by omega,e,by omega,by omega,by omega,a,by omega,b,g⟩

theorem pay {A init table tail M u v k : ℕ} (live : 0 < k) (localTime : k ≤ M*u)
    (first : init ≤ A) (rest : table+tail ≤ A*k) (price : 2*A*u ≤ v) :
    init + table + tail ≤ M*v := by
  have le := Nat.le_mul_of_pos_right A live
  calc
    _ ≤ 2*A*k := by rw [Nat.mul_assoc];omega
    _ ≤ 2*A*(M*u) := Nat.mul_le_mul_left _ localTime
    _ = M*(2*A*u) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ price

theorem paid_unit {p n A rate : ℕ}
    (price : 2*A*(512*(6*(widthCoeff p+17))^2) ≤ rate) :
    2*A*localUnit p n ≤ scan rate n * Nat.clog 2 (n+2) := by
  unfold scan localUnit
  rw [← Nat.mul_assoc,← Nat.mul_assoc,← Nat.mul_assoc]
  gcongr

theorem bill {m p A rate i t raw : ℕ} {eps K : ℚ} {τ : ℕ → ℕ}
    {a : Bank} {q : Inlet.Tape} {ts : List ℕ}
    (r : Fin (m+1)) (base : MomentTiming) (w : ℕ → ℕ)
    (seg : Resident.Segment p eps K (m+1) a q ts)
    (wid : widths p (m+1))
    (node : A * overhead p eps K * (2+perRate p eps K) ≤ rate)
    (coeff : 2*A*(512*(6*(widthCoeff p+17))^2) ≤ rate) :
    let n := m+1
    let R := records p eps K m
    let tail := t+padTicks (slots p n) raw
    let total := 2+ts.sum+i+tail
    let d := timed base τ ts.sum i tail w
    elapsed (tableWrites R.nodeBits (Array.ofFn R.nodes) w) = i →
    (∀ unit : ℕ, 512*(Supply.envelope p n (R.nodeBits+1)+1)^2 ≤ unit →
      i+tail ≤ macros R r * unit) →
    Marks τ total A →
    τ total = τ 0 + load n R d ∧
    d.nodeWeight ≤ n * (max (nodeBits p n) (weightBits p n)+1) * scan rate n ∧
    d.productInit + elapsed (tableWrites R.nodeBits (Array.ofFn R.nodes) d.tableWrite)
      + d.syntheticAndRound ≤ macros R r * (scan rate n * Nat.clog 2 (n+2)) := by
  intro n R tail total d ht hw h
  obtain ⟨time,a₀,a₁,_,first,_⟩ := amounts R w h ht base
  refine ⟨time,direct (Nat.succ_pos m) ts seg.1 seg.2.1 node a₀,?_⟩
  exact pay (Resident.split_price i t ts.sum (slots p n) raw).2
    (hw _ (covered wid)) first a₁ (paid_unit coeff)

end Variable
end Coconut.ExecutedPrice.RealClock

/- Same-call projection by Codex …af74. The parameters of the simulation
   are quantified after the actual call and its write ledger are fixed. -/
namespace Coconut.ExecutedPrice.RealClock.Variable

open F3CoefficientRun ReferenceLoaderCost ComputedMomentAccumulator
open D3MomentRecordTape.Configured (Bank)
open D3MomentRecordTape (terminal widthCoeff)
open F1ReturnToNextRequest (coefficientInteger magnitudeBits)
open GeneratedLoaderMomentRecords (records)
open ParameterEvaluationPrecision (nodeBits weightBits)
open G5SharpLoadTime (Program coefficientMacros logN)
open G5FixedPrice (Family Paid nativeRate)
open G2CaptureResidual (bits)

set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {eps K : ℚ} {p m F G a A : ℕ} {P : Program} {h : Family}

/-- A single allowance for both physical prices. The extra factor two
in the coefficient price covers a variable-length initialization. -/
theorem reserve_both (he : 0 < eps) (hk : 0 < K) (hp : 0 < p)
    (paid : Paid P p F (G5FixedPrice.allowance h p G))
    (stepCap : A ≤ 2^(a * bits p G))
    (room : max (reserve eps K a) (a+9) ≤ h.b) :
    A * overhead p eps K * (2 + D3MomentRecordTape.Configured.Routed.perRate p eps K)
      ≤ P.rate ∧ 2*A*(512*(6*(widthCoeff p+17))^2) ≤ P.rate := by
  obtain ⟨ev,cf⟩ := max_le_iff.mp room
  refine ⟨paid_rate he hk hp paid stepCap ev,?_⟩
  have two : 2 ≤ 2^bits p G := by
    have w := G5FixedPrice.bits_five p G
    exact (show 2 ≤ bits p G by omega).trans (show bits p G < 2^bits p G from Nat.lt_two_pow_self).le
  change 2*A*nativeRate p ≤ P.rate
  calc
    _ ≤ (2^bits p G * 2^(a * bits p G)) * 2^(8 * bits p G) :=
      Nat.mul_le_mul (Nat.mul_le_mul two stepCap) (G5FixedPrice.native_bound p G)
    _ = 2^((a+9)*bits p G) := by
      rw [← pow_add, ← pow_add]
      congr 1
      ring
    _ ≤ G5FixedPrice.allowance h p G :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ cf)
    _ ≤ _ := paid.allow.2

/-- Read the two G.5 bounds and every physical write interval from
the same first return. Neither total cost nor the list of evaluation
times is an input. The caller must simulate the local transitions
including all intermediate frames specified by During. -/
theorem resident {b : Bank} {q : Inlet.Tape} (r : Fin (m+1)) (base : MomentTiming)
    (result : Resident.Result p eps K m r b q)
    (he : 0 < eps) (hk : 0 < K) (hp : 0 < p)
    (paid : Paid P p F (G5FixedPrice.allowance h p G))
    (stepCap : A ≤ 2^(a * bits p G))
    (room : max (reserve eps K a) (a+9) ≤ h.b) :
    let n := m+1
    let R := records p eps K m
    let z := coefficientInteger R r.val
    let port := (RecordRun.pins p eps K).output (terminal p eps K n b.c0)
    ∃ (ts : List ℕ) (i t : ℕ) (s : Bool) (raw : ProductCell.Word),
      let w := WriteClock.charges port.nodes i
      let tail := t+padTicks (slots p n) raw.length
      let T := 2+ts.sum+i+tail
      Resident.Segment p eps K n b q ts ∧
      (∀ j < t+(i+(2+ts.sum)), Resident.returnedBit ((step (link (Resident.fetch p eps K)))^[j]
        (.call (.pull (.entry b q)) false [] []))=false) ∧
      Delivered (Resident.fetch p eps K) (.entry b q) (.rows (Supply.final p n q))
        (List.replicate (slots p n) false) (t+(i+(2+ts.sum))) (padTicks (slots p n) raw.length)
        s raw (magnitudeBits (slots p n) z.natAbs) ∧
      s = decide (z<0) ∧ readWord (ellOf n) s raw = computedCoeff R r ∧
      elapsed (tableWrites R.nodeBits (Array.ofFn R.nodes) w) = i ∧
      ∀ (j₀ : ℕ) (S : ℕ → ℕ → Prop) (During : ℕ → ℕ → ℕ → Prop), S 0 j₀ →
        (∀ k < T, ∀ j ≤ j₀+A*k, S k j →
          ∃ d, 0 < d ∧ d ≤ A ∧ During k j d ∧ S (k+1) (j+d)) →
        ∃ τ : ℕ → ℕ,
          let d := timed base τ ts.sum i tail w
          τ 0 = j₀ ∧ Marks τ T A ∧ (∀ k ≤ T, S k (τ k)) ∧
          (∀ k < T, During k (τ k) (τ (k+1)-τ k)) ∧
          τ T = j₀ + load n R d ∧
          0 < d.productInit ∧ d.productInit ≤ A ∧
          (∀ l < updates R, let start := 2+ts.sum+offsetOf w l
            start + w l ≤ 2+ts.sum+i ∧ τ (start+w l) = τ start + d.tableWrite l ∧
            w l ≤ d.tableWrite l ∧ d.tableWrite l ≤ A*w l) ∧
          d.nodeWeight ≤ n * (max (nodeBits p n) (weightBits p n)+1) * G5SharpLoadTime.scan P n ∧
          d.productInit + elapsed (tableWrites R.nodeBits (Array.ofFn R.nodes) d.tableWrite)
            + d.syntheticAndRound ≤ coefficientMacros R.nodeBits R.nodes R.weightNumerators
              R.weightBits r * (G5SharpLoadTime.scan P n * logN n) := by
  intro n R z port
  obtain ⟨ts,i,t,s,raw,seg,first,_,hit,sign,value,_,time,_,_,native⟩ := result
  refine ⟨ts,i,t,s,raw,?_⟩
  intro w tail T
  refine ⟨seg,first,hit,sign,value,time,?_⟩
  intro j₀ S During start next
  obtain ⟨τ,zero,marks,atCut,between⟩ := sample S During start next
  have wid : widths p n := (G5SharpLoadTime.precision_widths p n (Nat.succ_pos m)).2
  obtain ⟨ev,cf⟩ := reserve_both he hk hp paid stepCap room
  obtain ⟨total,evalTime,coeffTime⟩ := bill (i:=i) (t:=t) (raw:=raw.length)
    r base w seg wid ev cf time native marks
  obtain ⟨_,_,_,pos,cap,_⟩ := amounts (i:=i) (u:=ts.sum) (tail:=tail) R w marks time base
  refine ⟨τ,zero,marks,atCut,between,by rw [← zero]; exact total,pos,cap,?_,evalTime,coeffTime⟩
  exact local_charge R w marks (s:=2+ts.sum) (i:=i) (by unfold T; omega) time

end Coconut.ExecutedPrice.RealClock.Variable

/- Original proof from the Coconut math-second contributor, relayed by …7bed.
   fourteenth-checksums.sha256: 8242d0066b12ed8ee5dfc33948d07a0742ba527c168adca07ebb0fa42bc2aa4c
   ClockAfterNode.lean: 2d1c57bab1f72d7765b4e0f622e690600b2b7fb2f7f1ab5f5002d2226f61ab67
   The VariableInit declarations are above. -/
namespace Coconut.ExecutedPrice.RealClock
open F3CoefficientRun ReferenceLoaderCost ComputedMomentAccumulator
open MomentCoefficientMacroCost (runCounted)
set_option maxHeartbeats 850000
set_option maxRecDepth 12000


namespace Cut
open D3MomentRecordTape (widthCoeff)
open D3MomentRecordTape.Configured (Bank)
open D3MomentRecordTape.Configured.Routed (perRate)
open ParameterEvaluationPrecision (nodeBits weightBits)
open GeneratedLoaderMomentRecords (records)


/-- At the end of the actual node program start a fresh local step index.
The values of τ are still absolute feedback positions, starting at j₁. -/
noncomputable def timed (base : MomentTiming) (d : ℕ) (τ : ℕ → ℕ)
    (i tail : ℕ) (w : ℕ → ℕ) : MomentTiming :=
  {base with
    nodeWeight := d
    productInit := duration τ 0 1
    tableWrite := record τ 1 w
    syntheticAndRound := duration τ (1+i) tail}

theorem amounts {τ : ℕ → ℕ} {A n j₀ d i tail : ℕ} (R : Records n) (w : ℕ → ℕ)
    (cut : τ 0 = j₀+d)
    (h : Marks τ (1+i+tail) A)
    (time : elapsed (tableWrites R.nodeBits (Array.ofFn R.nodes) w) = i)
    (base : MomentTiming) :
    let z := timed base d τ i tail w
    let table := elapsed (tableWrites R.nodeBits (Array.ofFn R.nodes) z.tableWrite)
    τ (1+i+tail) = j₀ + load n R z ∧
    z.nodeWeight = d ∧ table + z.syntheticAndRound ≤ A*(i+tail) ∧
    0 < z.productInit ∧ z.productInit ≤ A ∧
    τ 0 = j₀ + z.nodeWeight ∧ τ 1 = τ 0+z.productInit ∧
    τ (1+i) = τ 1+table ∧ τ (1+i+tail) = τ (1+i)+z.syntheticAndRound := by
  obtain ⟨a,b,c⟩ := span h 0 1 (by omega)
  rw [Nat.zero_add] at a
  rw [Nat.mul_one] at c
  obtain ⟨g,_,l⟩ := span h 1 i (by omega)
  obtain ⟨r,_,e⟩ := span h (1+i) tail (by omega)
  have sum := writes h 1 R w (by omega) time
  dsimp only [load,timed]
  rw [sum,Nat.mul_add A i tail]
  exact ⟨by omega,rfl,by omega,b,c,cut,a,g,r⟩

/-- Supply the measured first part and a separate bound for each actual
successor step. The source count ts.sum is used only in the upper bound. -/
theorem bill {m p A B rate i t raw j₀ d : ℕ} {eps K : ℚ} {τ : ℕ → ℕ}
    {a : Bank} {q : Inlet.Tape} {ts : List ℕ}
    (r : Fin (m+1)) (base : MomentTiming) (w : ℕ → ℕ)
    (seg : Resident.Segment p eps K (m+1) a q ts)
    (wid : widths p (m+1))
    (node : B * overhead p eps K * (2+perRate p eps K) ≤ rate)
    (coeff : 2*A*(512*(6*(widthCoeff p+17))^2) ≤ rate)
    (cut : τ 0 = j₀+d) (fee : d ≤ B*(1+ts.sum)) :
    let n := m+1
    let R := records p eps K m
    let tail := t+padTicks (slots p n) raw
    let total := 1+i+tail
    let z := timed base d τ i tail w
    elapsed (tableWrites R.nodeBits (Array.ofFn R.nodes) w) = i →
    (∀ unit : ℕ, 512*(Supply.envelope p n (R.nodeBits+1)+1)^2 ≤ unit →
      i+tail ≤ macros R r * unit) →
    Marks τ total A →
    τ total = j₀ + load n R z ∧
    z.nodeWeight ≤ n * (max (nodeBits p n) (weightBits p n)+1) * scan rate n ∧
    z.productInit + elapsed (tableWrites R.nodeBits (Array.ofFn R.nodes) z.tableWrite)
      + z.syntheticAndRound ≤ macros R r * (scan rate n * Nat.clog 2 (n+2)) := by
  intro n R tail total z ht hw h
  obtain ⟨time,a₀,a₁,_,first,_⟩ := amounts R w cut h ht base
  refine ⟨time,direct (Nat.succ_pos m) ts seg.1 seg.2.1 node fee,?_⟩
  exact Variable.pay (Resident.split_price i t ts.sum (slots p n) raw).2
    (hw _ (covered wid)) first a₁ (Variable.paid_unit coeff)

/-- A strict-prefix assertion and a first-return test over the same
trace. The successor simulation starts exactly in the returned state. -/
structure Passage (during ready : ℕ → Prop) (j₀ d : ℕ) : Prop where
  pos : 0 < d
  reached : ready (j₀+d)
  prior : ∀ i<d, during (j₀+i) ∧ ¬ready (j₀+i)

theorem sample {T A j₀ d : ℕ} {hold ready : ℕ → Prop}
    (first : Passage hold ready j₀ d)
    (S : ℕ → ℕ → Prop) (during : ℕ → ℕ → ℕ → Prop)
    (start : ready (j₀+d) → S 0 (j₀+d))
    (next : ∀ i < T, ∀ j ≤ j₀+d+A*i, S i j →
      ∃ u, 0 < u ∧ u ≤ A ∧ during i j u ∧ S (i+1) (j+u)) :
    ∃ τ : ℕ → ℕ, τ 0 = j₀+d ∧ Marks τ T A ∧
      ready (τ 0) ∧ (∀ i<d,hold (j₀+i) ∧ ¬ready (j₀+i)) ∧
      (∀ i ≤ T, S i (τ i)) ∧ (∀ i < T, during i (τ i) (τ (i+1)-τ i)) := by
  obtain ⟨τ,a,m,b,c⟩ := Variable.sample S during (start first.reached) next
  exact ⟨τ,a,m,a.symm ▸ first.reached,first.prior,b,c⟩

end Cut
end Coconut.ExecutedPrice.RealClock

/- The first returned label and the exact three stack words belong
   to the same observation. No internal index on the node program
   is interpreted as an absolute feedback position. Codex …af74. -/
namespace Coconut.ExecutedPrice.RealClock.Cut

open F3CoefficientRun ReferenceLoaderCost ComputedMomentAccumulator
open D3MomentRecordTape.Configured (Bank)
open D3MomentRecordTape (terminal)
open F1ReturnToNextRequest (coefficientInteger magnitudeBits)
open GeneratedLoaderMomentRecords (records)
open ParameterEvaluationPrecision (nodeBits weightBits)
open G5SharpLoadTime (Program coefficientMacros logN)
open G5FixedPrice (Family Paid)
open G2CaptureResidual (bits)

set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {eps K : ℚ} {p m F G a A B : ℕ} {P : Program} {h : Family}

theorem Passage.unique {hold ready hold' : ℕ → Prop} {j₀ d e : ℕ}
    (u : Passage hold ready j₀ d) (v : Passage hold' ready j₀ e) : d = e := by
  rcases lt_trichotomy d e with h | h | h
  · exact ((v.prior _ h).2 u.reached).elim
  · exact h
  exact ((u.prior _ h).2 v.reached).elim

/-- Use the cut label alone for the first-return test. Read the
three full words there, so an early visit with incorrect words
cannot be ignored by the timing argument. -/
theorem at_return {j₀ d Q k : ℕ} {hold : ℕ → Prop} (site : PackedEntry.Site Q k)
    (frame : ℕ → C7R6StackTable.Config Q 4 k) (u : Inlet.Port) (flag : ℝ)
    (first : Passage hold (fun j => (frame j).pc = site.tag false) j₀ d)
    (scale : (frame (j₀+d)).stacks (site.cells 1) = u.scale)
    (nodes : (frame (j₀+d)).stacks (site.cells 2) = u.nodes)
    (weights : (frame (j₀+d)).stacks (site.cells 3) = u.weights) :
    let c := frame (j₀+d)
    let v := C7R6StackTable.pack c flag
    let l := PackedEntry.bank site
    PackedEntry.terminal site c u ∧ ProductInit.Port l v u ∧ v (l 5)=1 ∧
      ProductInit.pass l v = C7R6StackTable.pack (PackedEntry.placed site c) flag := by
  have arrived : PackedEntry.terminal site (frame (j₀+d)) u :=
    ⟨first.reached,scale,nodes,weights⟩
  obtain ⟨read,arm⟩ := PackedEntry.read arrived flag
  exact ⟨arrived,read,arm,PackedEntry.pass arrived.1 flag⟩

/-- First fix the successful local run, its actual ledger and last
coefficient word. The physical prefix needs one upper bound, with
no lower bound in terms of ts.sum. The first sample of the suffix
is the absolute return position. -/
theorem resident {b : Bank} {q : Inlet.Tape} (r : Fin (m+1)) (base : MomentTiming)
    (result : Resident.Result p eps K m r b q)
    (he : 0 < eps) (hk : 0 < K) (hp : 0 < p)
    (paid : Paid P p F (G5FixedPrice.allowance h p G))
    (stepCap : max A B ≤ 2^(a * bits p G))
    (room : max (reserve eps K a) (a+9) ≤ h.b) :
    let n := m+1
    let R := records p eps K m
    let z := coefficientInteger R r.val
    let port := (RecordRun.pins p eps K).output (terminal p eps K n b.c0)
    ∃ (ts : List ℕ) (i t : ℕ) (s : Bool) (raw : ProductCell.Word),
      let w := WriteClock.charges port.nodes i
      let tail := t+padTicks (slots p n) raw.length
      let T := 1+i+tail
      Resident.Segment p eps K n b q ts ∧
      (∀ j < t+(i+(2+ts.sum)), Resident.returnedBit ((step (link (Resident.fetch p eps K)))^[j]
        (.call (.pull (.entry b q)) false [] []))=false) ∧
      Delivered (Resident.fetch p eps K) (.entry b q) (.rows (Supply.final p n q))
        (List.replicate (slots p n) false) (t+(i+(2+ts.sum))) (padTicks (slots p n) raw.length)
        s raw (magnitudeBits (slots p n) z.natAbs) ∧
      s = decide (z<0) ∧ readWord (ellOf n) s raw = computedCoeff R r ∧
      elapsed (tableWrites R.nodeBits (Array.ofFn R.nodes) w) = i ∧
      ∀ (j₀ d : ℕ) (hold ready : ℕ → Prop), Passage hold ready j₀ d →
        d ≤ B*(1+ts.sum) →
        ∀ (S : ℕ → ℕ → Prop) (During : ℕ → ℕ → ℕ → Prop),
        (ready (j₀+d) → S 0 (j₀+d)) →
        (∀ k < T, ∀ j ≤ j₀+d+A*k, S k j →
          ∃ u, 0 < u ∧ u ≤ A ∧ During k j u ∧ S (k+1) (j+u)) →
        ∃ τ : ℕ → ℕ,
          let c := timed base d τ i tail w
          τ 0 = j₀+d ∧ Marks τ T A ∧ ready (τ 0) ∧
          (∀ l < d, hold (j₀+l) ∧ ¬ready (j₀+l)) ∧
          (∀ k ≤ T, S k (τ k)) ∧ (∀ k < T, During k (τ k) (τ (k+1)-τ k)) ∧
          τ T = j₀ + load n R c ∧ 0 < d ∧ c.nodeWeight = d ∧
          0 < c.productInit ∧ c.productInit ≤ A ∧ τ 1 = τ 0 + c.productInit ∧
          (∀ l < updates R, let start := 1+offsetOf w l
            start + w l ≤ 1+i ∧ τ (start+w l) = τ start + c.tableWrite l ∧
            w l ≤ c.tableWrite l ∧ c.tableWrite l ≤ A*w l) ∧
          c.nodeWeight ≤ n * (max (nodeBits p n) (weightBits p n)+1) * G5SharpLoadTime.scan P n ∧
          c.productInit + elapsed (tableWrites R.nodeBits (Array.ofFn R.nodes) c.tableWrite)
            + c.syntheticAndRound ≤ coefficientMacros R.nodeBits R.nodes R.weightNumerators
              R.weightBits r * (G5SharpLoadTime.scan P n * logN n) := by
  intro n R z port
  obtain ⟨ts,i,t,s,raw,seg,first,_,hit,sign,value,_,time,_,_,native⟩ := result
  refine ⟨ts,i,t,s,raw,?_⟩
  intro w tail T
  refine ⟨seg,first,hit,sign,value,time,?_⟩
  intro j₀ d hold ready passage fee S During start next
  obtain ⟨τ,cut,marks,arrive,prior,atCut,between⟩ := sample passage S During start next
  have wid : widths p n := (G5SharpLoadTime.precision_widths p n (Nat.succ_pos m)).2
  obtain ⟨ca,cb⟩ := max_le_iff.mp stepCap
  have ev := paid_rate he hk hp paid cb (max_le_iff.mp room).1
  have cf := (Variable.reserve_both he hk hp paid ca room).2
  obtain ⟨total,evalTime,coeffTime⟩ := bill (i:=i) (t:=t) (raw:=raw.length)
    r base w seg wid ev cf cut fee time native marks
  obtain ⟨_,eq,_,pos,cap,_,init,_⟩ := amounts (i:=i) (tail:=tail) R w cut marks time base
  refine ⟨τ,cut,marks,arrive,prior,atCut,between,total,passage.pos,eq,pos,cap,init,?_,
    evalTime,coeffTime⟩
  exact local_charge R w marks (s:=1) (i:=i) (by unfold T; omega) time

end Coconut.ExecutedPrice.RealClock.Cut

namespace Coconut.ExecutedPrice.RealClock.Cut

/-! Keep the choice of the physical step exponent separate from the
epsilon-dependent invoice. The executed endpoint reserve already pays
the factor two for a variable initialization and the width exponent. -/
open D3MomentRecordTape.Configured
open G5FixedPrice
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

variable {eps K : ℚ} {a A B : ℕ}

theorem fixed_step (p G : ℕ) (fee : Nat.clog 2 (max A B) ≤ a) :
    max A B ≤ 2^(a * G2CaptureResidual.bits p G) := by
  have w := bits_five p G
  exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp
    (fee.trans (Nat.le_mul_of_pos_right _ (by omega)))


theorem profile_paid (he : 0 < eps) (hk : 0 < K)
    (b w count d extra after q m : ℕ) (room : max (reserve eps K a) (a+9) ≤ b) :
    let f := Binding.profile eps b w count d extra after q m
    let p := G5DeployedSetup.Effective.physicalWidth f q m
    let G := G5DeployedSetup.Effective.ordinaryCount f
    let P := G5DeployedSetup.Effective.plan f eps q m
    0 < p → max A B ≤ 2^(a * G2CaptureResidual.bits p G) →
    B * overhead p eps K * (2 + Routed.perRate p eps K) ≤ P.rate ∧
      2*A*nativeRate p ≤ P.rate := by
  intro f p G P hp steps
  obtain ⟨ca,cb⟩ := max_le_iff.mp steps
  have paid := (Binding.price eps b w count d extra after q m).2.1
  exact ⟨paid_rate he hk hp paid cb (max_le_iff.mp room).1,
    (Variable.reserve_both he hk hp paid ca room).2⟩

end Coconut.ExecutedPrice.RealClock.Cut

namespace Coconut.F3CoefficientRun.Commit

/-! The fourth Install group writes its empty probe to l 13. A
router must continue to see a zero while the fifth group is pending.
Copy the probe to a separate slot in the fifth group itself, so the
time and the simultaneous signed output are exactly those of Install. -/
open Install (Bank Outside Output Entry Input ticks move probe marked mark raw rev)
open FiniteCircuit hiding encode
open ScaleBounds (Bounded)
open F1ReturnToNextRequest (magnitudeBits)
open NoPECoefficientDivisionWriteback (num)
noncomputable section

variable {p : ℕ} (l : Bank p) (done : Fin p)
def last : Groups.Group p 6 where
  A i := if i=done then basis (l 13) else (move l).A i
  C := (move l).C
  D i := if i=done then 0 else (move l).D i

def groups := [F4PopTagGroup.gate (mark l), F4PopTagGroup.gate (raw l),
  F4PopTagGroup.gate (rev l), probe l, last l done]

def pass := Groups.run (groups l done)

theorem unchanged (v : Vec p) (i : Fin p) (e : i≠done) :
    pass l done v i = Install.pass l v i := by
  let u := Groups.eval (probe l) (marked l v)
  change dot ((last l done).A i) u + dot ((last l done).D i) _ =
    dot ((move l).A i) u + dot ((move l).D i) _
  simp only [last,if_neg e]

theorem signal (v : Vec p) :
    pass l done v done = Install.pass l v (l 13) := by
  let u := Groups.eval (probe l) (marked l v)
  change dot ((last l done).A done) u + dot ((last l done).D done) _ =
    dot ((move l).A (l 13)) u + dot ((move l).D (l 13)) _
  simp +decide [last,move,Install.is_scratch]

theorem prior (v : Vec p) (i : Fin p) (hi : Outside l i) (j : ℕ) (hj : j<5) :
    Groups.run ((groups l done).take j) v i = v i := by
  have g (a : F4PopTagGroup.Layout p) (u : Vec p) (e : a.zero≠i) (f : a.one≠i) :
      Groups.eval (F4PopTagGroup.gate a) u i = u i := by
    have ha : (F4PopTagGroup.gate a).A i = basis i := by
      funext z
      simp [F4PopTagGroup.gate,e.symm,f.symm,basis,eq_comm]
    have hd : (F4PopTagGroup.gate a).D i = 0 := by
      funext z
      simp [F4PopTagGroup.gate,e.symm,f.symm]
    change dot ((F4PopTagGroup.gate a).A i) u + dot ((F4PopTagGroup.gate a).D i) _ = _
    simp [ha,hd]
  have a (u) := g (mark l) u (hi 5) (hi 6)
  have b (u) := g (raw l) u (hi 7) (hi 8)
  have c (u) := g (rev l) u (hi 9) (hi 10)
  have d (u : Vec p) : Groups.eval (probe l) u i = u i := by
    change dot ((probe l).A i) u + dot ((probe l).D i) _ = _
    simp [probe,(hi 13).symm]
  interval_cases j <;> simp only [groups,List.take_succ_cons,List.take_zero,
    Groups.run,a,b,c,d]

variable {l done} {v : Vec p} {m x bs : List Bool} {neg : Bool}

theorem prefix_eq (off : Outside l done) (zero : v done=0)
    (h : Entry l v m x neg) (i : ℕ) (lt : i < ticks m.length x.length) :
    (pass l done)^[i] v = (Install.pass l)^[i] v := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih (by omega)]
    funext j
    by_cases e : j=done
    · subst j
      rw [signal,← Function.iterate_succ_apply' (Install.pass l), (Install.install h.input).2 i lt,
        Install.keep _ _ _ _ off,zero]
    rw [unchanged _ _ _ _ e,Function.iterate_succ_apply']

theorem emit {y z : Vec p} (off : Outside l done) (out : Output l y bs neg)
    (lanes : ∀ i, i≠done → z i=y i) : Output l z bs neg := by
  obtain ⟨a,b,c⟩ := out
  refine ⟨⟨(lanes _ (off 0)).trans a.unit,(lanes _ (off 1)).trans a.width,
    (lanes _ (off 2)).trans a.source,(lanes _ (off 3)).trans a.tmp,
    (lanes _ (off 4)).trans a.dst,?_⟩,?_,(lanes _ (off 13)).trans c⟩
  · rw [lanes _ (off 12),lanes _ (off 11),a.sign]
  · intro i hi
    obtain ⟨j,f,g,rfl⟩ := hi
    exact (lanes _ (off j)).trans (b _ ⟨j,f,g,rfl⟩)

theorem run (off : Outside l done) (zero : v done=0) (h : Entry l v m x neg)
    (box : Bounded 1 v) :
    let n := ticks m.length x.length
    let u := fun i => (pass l done)^[i] v
    let final := u n
    (groups l done).length = 5 ∧
    (∀ i<n, Bounded 1 (u i) ∧ u i done=0 ∧
      ∀ j<5, ∀ k, Outside l k → Groups.run ((groups l done).take j) (u i) k = v k) ∧
    final done = 1 ∧ Bounded 1 final ∧ Output l final (magnitudeBits m.length (num x)) neg ∧
    (∀ i, i ≠ done → final i = ((Install.pass l)^[n] v) i) ∧
    ∀ k, Outside l k → k≠done → final k = v k := by
  intro n u final
  have out := (Install.install h.input).1
  have sig : final done = 1 := by
    change (pass l done)^[m.length+(x.length-m.length)+m.length+1] v done = 1
    rw [Function.iterate_succ_apply',prefix_eq off zero h _ (by unfold ticks; omega),
      signal,← Function.iterate_succ_apply' (Install.pass l)]
    exact out.2.2
  have keep (i : Fin p) (e : i≠done) : final i=((Install.pass l)^[n] v) i := by
    unfold final u n ticks
    rw [Function.iterate_succ_apply',prefix_eq off zero h _ (by unfold ticks; omega),
      unchanged _ _ _ _ e,Function.iterate_succ_apply']
  refine ⟨rfl,?_,sig,?_,emit off out keep,keep,fun i hi e =>
    (keep i e).trans (Install.keep _ _ _ _ hi)⟩
  · intro i hi
    have eq : u i = _ := prefix_eq off zero h i hi
    rw [eq]
    refine ⟨Install.bounded le_rfl box h i hi.le,(Install.keep _ _ _ _ off).trans zero,?_⟩
    intro j hj a ha
    exact (prior l done _ _ ha j hj).trans (Install.keep _ _ _ _ ha)
  · intro i
    by_cases e : i=done
    · rw [e,sig]; norm_num
    rw [keep i e]
    exact Install.bounded le_rfl box h n le_rfl i

end
end Coconut.F3CoefficientRun.Commit

namespace Coconut.F3CoefficientRun.Commit
open FrontSpace (J E embed regs tmp intervals)
open ScaleBounds (Bounded)
noncomputable section
variable {C D a N : ℕ} (fit : C+2+(602+J D a) ≤ N)

/-- The export bit is the last private coordinate, beyond the
combined table's registers. Lanes 10 and 11 are the signed return PCs. -/
def bank : Install.Bank N :=
  ((PackedExit.bank (FrontSpace.exit D)).trans (regs D a)).trans (embed fit)

def flag : Fin N := embed fit (tmp D a 63)

theorem location : (flag fit).val+1 = E C D a ∧ Install.Outside (bank fit) (flag fit) := by
  constructor
  · change C+31+(FrontSpace.R a+C7R6StackTable.width (FrontSpace.q D) 4 FrontSpace.k+63)+1 =
      C+31+(FrontSpace.R a+C7R6StackTable.width (FrontSpace.q D) 4 FrontSpace.k+64)
    omega
  · intro i e
    have lt := (intervals fit ⟨0,by unfold FrontSpace.R;omega⟩
      (PackedExit.coord (FrontSpace.exit D) i) 63).2.2.1
    exact lt.ne (congrArg Fin.val e)

/-- Every strict group prefix of the local install leaves the outer
selection low. The last group exposes the signed output in place. -/
theorem export_at {v : Vec N} {m x : List Bool} {neg : Bool}
    (zero : v (flag fit)=0) (h : Install.Entry (bank fit) v m x neg) (box : Bounded 1 v) :
    let l := bank fit
    let n := Install.ticks m.length x.length
    let word := F1ReturnToNextRequest.magnitudeBits m.length
      (NoPECoefficientDivisionWriteback.num x)
    let u := fun i => (pass l (flag fit))^[i] v
    let b := u n
    (∀ i<n, Bounded 1 (u i) ∧
      ∀ j<5, Groups.run ((groups l (flag fit)).take j) (u i) (flag fit) = 0) ∧
    b (flag fit) = 1 ∧ Bounded 1 b ∧ Install.Output l b word neg ∧
    b (l 4) = F4EncodedPopGate.encode word ∧ b (l 12) = (if neg then 1 else 0) ∧
    b (l 13) = 1 ∧ ∀ i, Install.Outside l i → i≠flag fit → b i = v i := by
  intro l n word u b
  have off := (location fit).2
  obtain ⟨_,before,high,bound,out,_,keep⟩ := run off zero h box
  obtain ⟨_,ready,bits,sign,_⟩ := Install.post_lanes out
  exact ⟨fun i hi => ⟨(before i hi).1,fun j hj =>
    ((before i hi).2.2 j hj _ off).trans zero⟩,high,bound,out,bits,sign,ready,keep⟩

end
end Coconut.F3CoefficientRun.Commit

namespace Coconut.ExecutedPrice.RealClock.Front

/-! The shift row occupies a fixed window in the same program as
the initial publication, framed reads and factor products. Reindex
the row by actual instruction times, independently of the group count. -/
open F3CoefficientRun
open F3CoefficientRun.FrontSpace (Host Aux mount q k rowPort rowPC rowRet)
open F3ShiftRow (Schedule)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {D : ℕ}

def site (D : ℕ) : F3ShiftRow.Site (q D) k :=
  ⟨rowPort,rowPC D,rowRet D,FrontSpace.row_separate⟩

def stage (P : Host D) := F3ShiftRow.attach (site D) P

def table (P : Host D) (A : Aux D) := mount (stage P) A

theorem installed (P : Host D) (A : Aux D) :
    F3ShiftRow.Installed (site D) (table P A) ∧
    ParallelStore.On (table P A) (FrameTable.attach (FrontSpace.frame D) A)
      (FrontSpace.reading D) ∧
    ParallelStore.On (table P A) (ProductBlock.attach (FrontSpace.prod D) A)
      (ProductBlock.inside (FrontSpace.prod D)) := by
  refine ⟨?_,FrontSpace.installed (stage P) A⟩
  intro i h
  have high : D+9964 ≤ (F3ShiftRow.addr (site D) i).val := by
    change D+9964 ≤ D+2^24+(F3ShiftRow.reserve i).val
    omega
  unfold table
  rw [FrontSpace.outside _ _ _ (.inr high)]
  exact F3ShiftRow.installed (site D) P i h

theorem pass_back (P : Host D) (A : Aux D) (s : Bool) :
    (table P A).code (rowRet D s) = P.code (rowRet D s) := by
  have high : D+9964 ≤ (rowRet D s).val := by
    change D+9964 ≤ D+2^24+2^23+(if s then 1 else 0)
    omega
  exact (FrontSpace.outside (stage P) A _ (.inr high)).trans
    (F3ShiftRow.leaves_return (site D) P s)

theorem retain {P : Host D} {x : ℕ → C7R6StackTable.Config (q D) 4 k} {n : ℕ}
    (path : ParallelStore.Walk P x n) (internal : ∀ i<n, (x i).pc.val < D) :
    ParallelStore.Walk (stage P) x n := by
  intro i hi
  obtain ⟨st,live⟩ := path i hi
  have same : (stage P).code (x i).pc = P.code (x i).pc := by
    apply F3ShiftRow.untouched
    intro j h
    have he : D+2^24+j.val = (x i).pc.val := congrArg Fin.val h
    have := internal i hi
    omega
  constructor
  · rw [← st,ParallelStore.apply_next,ParallelStore.apply_next,same]
  · simpa only [C7R6StackTable.halted,C7R6StackTable.instruction,
      ParallelStore.Table.control,same] using live

theorem short {P : Host D} {H : ℕ} (base : ParallelStore.Short P H) (A : Aux D) :
    ParallelStore.Short (table P A) (max 2 H) := by
  have e := FrontSpace.short (F3ShiftRow.short (site D) base) A
  rwa [show max 2 (max 1 H) = max 2 H by omega] at e

/-- Value, stopping time and a complete set of cuts, with the row
installed here. No post-division value or successful run is assumed. -/
theorem value (P : Host D) (A : Aux D) (base : F3ShiftRow.Bank8 k)
    {m : ℕ} (R : ComputedMomentAccumulator.Records (m+1)) (ell r : ℕ) (j : Fin (m+1))
    (inj : Function.Injective R.nodes) (pos : 0 < R.weightNumerators j)
    (a : Shift.Cfg) (ha : Operands R ell r j a) (s : Bool) (x marks : List Bool)
    (hk : marks.length = 2*j.val)
    (b : ℕ) (hspace : space a ≤ b) (hw : x.length ≤ b + 3*j.val) :
    ∃ N z y τ, F3ShiftRow.Return (site D) (table P A) base (.native a s x marks) N marks z y τ ∧
      signed z y = signed s x + 4^j.val * rowTerm R ell r j ∧
      y.length ≤ b + 3*(j.val+1) ∧ N ≤ rowCap b (m+1) ∧
      τ N ≤ 12*rowCap b (m+1) ∧
      (ParallelStore.steps (table P A) (τ N)).length ≤ 36*rowCap b (m+1) :=
  F3ShiftRow.row_value (installed P A).1 base R ell r j inj pos a ha s x marks hk b hspace hw

/-- Subdivide a real time interval at its actual boundaries. -/
theorem covers (ρ : ℕ → ℕ) {i j t : ℕ} (hij : i ≤ j) (lo : ρ i ≤ t) (hi : t < ρ j) :
    ∃ u, i ≤ u ∧ u < j ∧ ρ u ≤ t ∧ t < ρ (u+1) := by
  induction j, hij using Nat.le_induction with
  | base => omega
  | succ j hj ih =>
    by_cases h : ρ j ≤ t
    · exact ⟨j,hj,by omega,h,hi⟩
    obtain ⟨u,a,b,c,d⟩ := ih (by omega)
    exact ⟨u,a,by omega,c,d⟩

theorem measured {P : Host D} {base : F3ShiftRow.Bank8 k} {r : Row}
    {N A : ℕ} {τ ρ : ℕ → ℕ} (steps : Schedule (site D) P base r N τ)
    (paid : Marks ρ (τ N) A) :
    (ρ ∘ τ) 0 = ρ 0 ∧ Marks (ρ ∘ τ) N (12*A) ∧
    ∀ i<N, let run := τ (i+1)-τ i
      1 ≤ run ∧ run ≤ 12 ∧ 3 ≤ 3*run ∧ 3*run ≤ 36 ∧
      F3ShiftRow.Physical (site D) P
        (F3ShiftRow.position (site D) base (rowStep^[i] r))
        (F3ShiftRow.position (site D) base (rowStep^[i+1] r)) run ∧
      ∀ j, (ρ ∘ τ) i ≤ j → j < (ρ ∘ τ) (i+1) →
        ∃ u, τ i ≤ u ∧ u < τ (i+1) ∧ ρ u ≤ j ∧ j < ρ (u+1) := by
  have mono : ∀ b ≤ N, ∀ i ≤ b, τ i ≤ τ b := by
    intro b
    induction b with
    | zero =>
      intro _ i hi
      obtain rfl : i=0 := by omega
      exact le_rfl
    | succ b ih =>
      intro h i hi
      rcases hi.eq_or_lt with rfl | lt
      · exact le_rfl
      exact (ih (by omega) i (by omega)).trans (steps.inc b h).1.le
  refine ⟨congrArg ρ steps.zero,⟨?_⟩,?_⟩
  · intro i hi
    obtain ⟨lo,cap⟩ := steps.inc i hi
    have bound := mono N le_rfl (i+1) hi
    obtain ⟨eq,low,upper⟩ := span paid (τ i) (τ (i+1)-τ i) (by omega)
    rw [Nat.add_sub_of_le lo.le] at eq
    have cost := upper.trans (Nat.mul_le_mul_left A (show τ (i+1)-τ i ≤ 12 by omega))
    simp only [Function.comp_apply]
    omega
  · intro i hi t
    obtain ⟨lo,up,g,h,ph⟩ := steps.each i hi
    exact ⟨lo,up,g,h,ph,fun _ x y => covers ρ (steps.inc i hi).1.le x y⟩

end
end Coconut.ExecutedPrice.RealClock.Front

namespace Coconut.F3CoefficientRun.Commit
open FrontSpace (J)
open ProductCell (Word)
open ScaleBounds (Bounded)
variable {C D r N : ℕ} (fit : C+2+(602+J D r) ≤ N)
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

/-- Pull the actual return from the larger caller by the same address
map that embeds the interpreter. No separate word port is needed. -/
theorem observe {v : Vec N} {m x w : Word} {s : Bool}
    {c : C7R6StackTable.Config (FrontSpace.q D) 4 FrontSpace.k}
    (call : PackedExit.call (FrontSpace.exit D) c m x w s)
    (data : ∀ j, v (FrontSpace.embed fit (FrontSpace.regs D r j)) =
      C7R6StackTable.pack c 0 j) :
    Release.Read (bank fit) v m x w s := by
  have read := PackedExit.read call 0
  have at_lane (i) : v (bank fit i) =
      C7R6StackTable.pack c 0 (PackedExit.bank (FrontSpace.exit D) i) :=
    data (PackedExit.bank (FrontSpace.exit D) i)
  exact ⟨(at_lane 0).trans read.unit,(at_lane 1).trans read.markers,
    (at_lane 2).trans read.accumulator,(at_lane 3).trans read.scale,
    (at_lane 11).trans read.negative⟩

/-- Keep the accumulator, mark stream and scale from the final call.
Use the same signed word as Delivered and the same time allowance as
Release.install. The independent flag stays low through the last probe. -/
theorem from_release {p : ℕ} {eps K : ℚ} {a : Resident.Stage p eps K}
    {c : FactorLoop.Constants} {acc : Inlet.Tape} {marks raw word : Word}
    {time pad : ℕ} {neg : Bool}
    (h : Delivered (Resident.fetch p eps K) a (.rows (.ready c acc marks))
      marks time pad neg raw word) :
    ∃ i s x k y t, (step (link (Resident.fetch p eps K)))^[i] (.call (.pull a) false [] []) =
        .call (.pull (.rows (.ready c acc marks))) s x k ∧
      i+1+(k.length+1)+(y.length+1)+(t.length+1)+Install.ticks marks.length raw.length <
        time+pad ∧
      ∀ {v : Vec N}, Release.Read (bank fit) v marks x k s → Bounded 1 v → v (flag fit)=0 →
        let l := bank fit
        let b := Release.pass l v
        let w := (Rescale.pass l)^[k.length+1] b
        let u := (Recode.pass l)^[y.length+1] w
        let z := (Restore.pass l)^[t.length+1] u
        let n := Install.ticks marks.length raw.length
        let f := fun j => (pass l (flag fit))^[j] z
        Bounded 1 b ∧ Rescale.Entry l b marks x k s ∧
        Bounded 1 w ∧ Recode.Entry l w marks y s ∧
        Bounded 1 u ∧ Restore.Start l u marks t s ∧
        Bounded 1 z ∧ Install.Entry l z marks raw neg ∧
        (∀ j<n, Bounded 1 (f j) ∧
          ∀ e<5, Groups.run ((groups l (flag fit)).take e) (f j) (flag fit) = 0) ∧
        f n (flag fit) = 1 ∧ Bounded 1 (f n) ∧ Install.Output l (f n) word neg ∧
        f n (l 4) = F4EncodedPopGate.encode word ∧ f n (l 12) = (if neg then 1 else 0) ∧
        f n (l 13) = 1 ∧ ∀ j, Install.Outside l j → j≠flag fit → f n j = v j := by
  obtain ⟨i,s,x,k,y,t,call,lt,consume⟩ := Release.install h
  refine ⟨i,s,x,k,y,t,call,lt,?_⟩
  intro v read box cold l b w u z n f
  obtain ⟨bb,e,wb,ee,ub,eh,zb,ent,_,out,_,same⟩ := consume read box
  have off := (location fit).2
  have low : z (flag fit)=0 :=
    (Install.keep l z n _ off).symm.trans ((same _ off).trans cold)
  obtain ⟨_,before,bit,fin,_,lanes,_⟩ := run off low ent zb
  have ok := emit off out lanes
  obtain ⟨_,ready,bits,sign,_⟩ := Install.post_lanes ok
  exact ⟨bb,e,wb,ee,ub,eh,zb,ent,fun j hj => ⟨(before j hj).1,fun a ha =>
    ((before j hj).2.2 a ha _ off).trans low⟩,bit,fin,ok,bits,sign,ready,
    fun r hr ne => (lanes r ne).trans (same r hr)⟩

end Coconut.F3CoefficientRun.Commit

namespace Coconut.ExecutedPrice.RealClock.Front
open F3CoefficientRun
open F3CoefficientRun.FrontSpace (Host Aux q k rowPort rowPC rowRet signedPair)
open C7R6StackTable (Config halted pack)
open ParallelStore (RuleX Short)
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000
variable {D : ℕ}

/-- The caller resumes the factor loop with the sign in the label.
The accumulator and marks stay in place. This is not a terminal call. -/
def headPC (D : ℕ) : Bool ↪ Fin (q D) := signedPair (D+9964) (by unfold q; omega)

def jump (D : ℕ) (z : Bool) : RuleX (q D) 4 k :=
  ⟨headPC D z,fun i => ⟨[],.copy i⟩⟩

def back (P : Host D) : Host D where
  code := Function.extend (rowRet D) (fun z _ => some (jump D z)) P.code

def program (P : Host D) (A : Aux D) := table (back P) A

theorem back_at (P : Host D) (z : Bool) :
    (back P).code (rowRet D z) = fun _ => some (jump D z) :=
  by simp only [back,(rowRet D).injective.extend_apply]

theorem back_low (P : Host D) {i : Fin (q D)} (lo : i.val < D+2^24+2^23) :
    (back P).code i = P.code i := by
  simp only [back]
  apply Function.extend_apply'
  rintro ⟨z,e⟩
  have h : D+2^24+2^23+(if z then 1 else 0) = i.val := congrArg Fin.val e
  omega

theorem keep_head (P : Host D) (A : Aux D) (z : Bool) :
    (program P A).code (headPC D z) = P.code (headPC D z) := by
  have h : (headPC D z).val = D+9964+(if z then 1 else 0) := rfl
  have low : (headPC D z).val < D+2^24 := by rw [h]; split <;> omega
  refine (FrontSpace.outside (stage (back P)) A (headPC D z) (.inr (by omega))).trans ?_
  refine (F3ShiftRow.untouched (site D) (back P) ?_).trans (back_low P (i:=headPC D z) (by omega))
  intro i e
  have : D+2^24+i.val = (headPC D z).val := congrArg Fin.val e
  omega

theorem keep_prefix {P : Host D} {x : ℕ → Config (q D) 4 k} {n : ℕ}
    (path : ParallelStore.Walk P x n) (inside : ∀ i<n, (x i).pc.val < D) :
    ParallelStore.Walk (stage (back P)) x n := by
  refine retain ?_ inside
  intro i hi
  obtain ⟨st,live⟩ := path i hi
  have := inside i hi
  have eq := back_low P (i:=(x i).pc) (by omega)
  constructor
  · rw [← st,ParallelStore.apply_next,ParallelStore.apply_next,eq]
  · simpa only [halted,C7R6StackTable.instruction,ParallelStore.Table.control,eq] using live

theorem price {P : Host D} {H : ℕ} (old : Short P H) (A : Aux D) :
    Short (program P A) (max 2 H) := by
  refine short (P:=back P) ?_ A
  intro b i
  by_cases atRet : ∃ z, rowRet D z=b.1
  · obtain ⟨z,hz⟩ := atRet
    simp only [ParallelStore.edit,ParallelStore.decode,← hz,back_at,jump]
    exact Nat.zero_le _
  · have off : (back P).code b.1 = P.code b.1 := by
      simp only [back,Function.extend_apply' _ _ _ atRet]
    simpa only [ParallelStore.edit,ParallelStore.decode,off] using old b i

theorem resume (P : Host D) (A : Aux D) (z : Bool) (b : ParallelStore.Bank 4 k) :
    let T := program P A
    let c : Config (q D) 4 k := ⟨rowRet D z,b⟩
    let y : Config (q D) 4 k := ⟨headPC D z,b⟩
    ParallelStore.next T c = y ∧ ¬halted T.control c ∧
    Groups.run (ParallelStore.bundle T) (pack c 0) = pack y 0 := by
  intro T c y
  have hit : T.code (rowRet D z) (fun i => (b i).head?) = some (jump D z) := by
    rw [show T=table (back P) A from rfl,pass_back,back_at]
  have eq : (fun i => ((jump D z).write i).read b) = b := rfl
  have h := ParallelStore.write_at (b:=b) hit
  rw [eq] at h
  exact h

variable {P : Host D} {A : Aux D} {base : F3ShiftRow.Bank8 k} {w : Row}
  {N : ℕ} {m y : List Bool} {z : Bool} {τ : ℕ → ℕ}

/-- The first return excludes an earlier absorbing row result. Thus
the logical caller takes exactly N row steps and one return step. -/
theorem logical {α : Type} (issue : α → Signal α) (a : α)
    (h : F3ShiftRow.Return (site D) P base w N m z y τ) :
    (∀ i ≤ N, (step issue)^[i] (.row a w) = .row a (rowStep^[i] w)) ∧
    (step issue)^[N+1] (.row a w) = .call a z y (nextMarks m) := by
  have go : ∀ i ≤ N, (step issue)^[i] (.row a w) = .row a (rowStep^[i] w) := by
    intro i
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro hi
      have low : τ i < τ N := by
        have g : ∀ j ≤ N, i<j → τ i < τ j := by
          intro j
          induction j with
          | zero => omega
          | succ j prev =>
            intro hj lt
            have b := (h.cuts.inc j hj).1
            rcases (show i≤j by omega).eq_or_lt with rfl|less
            · exact b
            exact (prev (by omega) less).trans b
        exact g _ le_rfl hi
      have live := h.first _ low
      rw [(h.cuts.prefix_run i (by omega)).2.2.last] at live
      rw [Function.iterate_succ_apply',ih (by omega),Function.iterate_succ_apply' rowStep]
      generalize rowStep^[i] w = f at live ⊢
      cases f with
      | add u e =>
        cases e with
        | done b t => exact (live b rfl).elim
        | _ => rfl
      | _ => rfl
  exact ⟨go,by rw [Function.iterate_succ_apply',go N le_rfl,h.logical]; rfl⟩

end
end Coconut.ExecutedPrice.RealClock.Front

namespace Coconut.ExecutedPrice.RealClock.Front
open F3CoefficientRun
open F3CoefficientRun.FrontSpace (Host Aux q k rowPort rowRet)
open C7R6StackTable (Config halted pack regIndex carrier data values stack)
open ParallelStore (steps)
open F3ShiftRow (position exitFile bits external)
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000
variable {D n : ℕ} {P : Host D} {A : Aux D} {base : F3ShiftRow.Bank8 k} {w : Row}
  {m y : List Bool} {z : Bool} {τ : ℕ → ℕ}

/-- Include the continuation instruction and its actual three groups.
Keep every stack outside the eight private lanes. The caller's signed
head label is absent at every earlier group boundary. -/
theorem route (h : F3ShiftRow.Return (site D) (program P A) base w n m z y τ) :
    let T := program P A
    let u := position (site D) base w
    let x := fun j => (ParallelStore.next T)^[j] u
    let t := τ n+1
    ParallelStore.Walk T x t ∧
    (x t).pc = headPC D z ∧
    (∀ i : Fin 8, i.val < 6 → (x t).stacks (rowPort i) = []) ∧
    (x t).stacks (rowPort 6) = bits y ∧
    (x t).stacks (rowPort 7) = bits (nextMarks m) ∧
    (∀ i, external (site D) i → (x t).stacks i = base i) ∧
    (steps T t).length = 3*τ n+3 ∧
    Groups.run (steps T t) (pack u 0) = pack (x t) 0 ∧
    ∀ j ≤ 3*t, let v := Groups.run ((steps T t).take j) (pack u 0)
      ScaleBounds.Bounded 1 v ∧ v (regIndex (q D) 4 k carrier) = 1 ∧
      (∀ i, v (regIndex (q D) 4 k (data i)) = values (x (j/3)) 0 i) ∧
      (∀ i, external (site D) i →
        v (regIndex (q D) 4 k (data (stack i))) = Stack.encode (base i)) ∧
      (j<3*t → ∀ b, (x (j/3)).pc ≠ headPC D b) := by
  intro T u x t
  let r := exitFile m z y (site D) base
  have last : x (τ n) = r := h.run.last
  obtain ⟨st,live,_⟩ := resume P A z r.stacks
  have done : x t = ⟨headPC D z,r.stacks⟩ := by
    change (ParallelStore.next T)^[τ n+1] u = _
    rw [Function.iterate_succ_apply',h.run.last]
    exact st
  have walk : ParallelStore.Walk T x t := by
    intro i hi
    refine ⟨(Function.iterate_succ_apply' _ _ _).symm,?_⟩
    rcases (show i ≤ τ n from Nat.le_of_lt_succ hi).eq_or_lt with eq|lt
    · rw [eq,last]
      exact live
    exact (h.run.live i lt).2
  have strictly (i) (hi : i<t) (b : Bool) : (x i).pc ≠ headPC D b := by
    have high : D+2^24 ≤ (x i).pc.val := by
      rcases (show i ≤ τ n from Nat.le_of_lt_succ hi).eq_or_lt with eq|lt
      · rw [eq,last]
        change D+2^24 ≤ D+2^24+2^23+(if z then 1 else 0)
        omega
      obtain ⟨a,ha⟩ := (h.run.live i lt).1
      have e : D+2^24+a.val = (x i).pc.val := congrArg Fin.val ha
      omega
    intro eq
    have e : (x i).pc.val = D+9964+(if b then 1 else 0) := congrArg Fin.val eq
    split at e <;> omega
  obtain ⟨_,empty,acc,marks,kept⟩ := F3ShiftRow.exit_at (site D) base m z y
  have same : (x t).stacks = r.stacks := by rw [done]
  obtain ⟨out,pre⟩ := ParallelStore.physical walk
  refine ⟨walk,congrArg Config.pc done,?_,?_,?_,?_,by rw [ParallelStore.length]; omega,out,?_⟩
  · rw [same]; exact empty
  · rw [same]; exact acc
  · rw [same]; exact marks
  · rw [same]; exact kept
  intro j hj v
  obtain ⟨box,one,view⟩ := pre j hj
  refine ⟨box,one,view,?_,fun lt => strictly _ (by omega)⟩
  intro i away
  refine (view (stack i)).trans ?_
  change Stack.encode ((x (j/3)).stacks i) = _
  apply congrArg Stack.encode
  rcases (show j/3 ≤ t by omega).eq_or_lt with e|e
  · rw [e,same]; exact kept i away
  have keep (l) (hl : l ≤ τ n) : (x l).stacks i = u.stacks i := h.run.save l hl i away
  exact ((keep _ (Nat.le_of_lt_succ e)).trans (keep _ le_rfl).symm).trans
    (by rw [last]; exact kept i away)

def includeJump (τ : ℕ → ℕ) (n i : ℕ) := if i ≤ n then τ i else τ n+1

/-- Extend the absolute feedback cuts by the cost of the return row.
There is no interpolation across table instructions. -/
theorem paid_return {ρ : ℕ → ℕ} {B : ℕ}
    (h : F3ShiftRow.Return (site D) P base w n m z y τ)
    (paid : Marks ρ (τ n+1) B) :
    let σ := ρ ∘ includeJump τ n
    σ 0 = ρ 0 ∧ Marks σ (n+1) (12*B) ∧
    (∀ j ≤ n, σ j = ρ (τ j)) ∧ σ (n+1) = ρ (τ n+1) ∧
    0 < σ (n+1)-σ n ∧ σ (n+1)-σ n ≤ B := by
  intro σ
  have head (i) (hi : i ≤ n) : σ i = ρ (τ i) := by simp [σ,includeJump,hi]
  have endpt : σ (n+1)=ρ (τ n+1) := by simp [σ,includeJump]
  have main : Marks ρ (τ n) B := ⟨fun j hj => paid.step j (by omega)⟩
  have pre := (measured h.cuts main).2.1
  obtain ⟨lo,hi⟩ := paid.step (τ n) (by omega)
  refine ⟨(head 0 (Nat.zero_le _)).trans (congrArg ρ h.cuts.zero),⟨?_⟩,head,endpt,?_,?_⟩
  · intro i hi'
    rcases (Nat.le_of_lt_succ hi').eq_or_lt with eq|lt
    · rw [eq,endpt,head n le_rfl]; omega
    rw [head i lt.le,head (i+1) lt]
    exact pre.step i lt
  · rw [endpt,head n le_rfl]; omega
  · rw [endpt,head n le_rfl]; omega

end
end Coconut.ExecutedPrice.RealClock.Front

namespace Coconut.ExecutedPrice.RealClock.Load
open F3CoefficientRun
open F3CoefficientRun.FrontSpace (Host Aux q k rowPort)
open Front (site)
open F3ShiftRow (View Local Ops heads op8 none8 pos b8 bits written file)
open C7R6StackTable (Config halted)
open ParallelStore (RuleX Short)
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
variable {D : ℕ}

/-- Four phases, with the accumulator, numerator and denominator signs.
Only this fixed set is enumerated. The operands remain on the stacks. -/
abbrev Address := Fin 4 × Bool × Bool × Bool

def pc (D : ℕ) : Address ↪ Fin (q D) :=
  (Fintype.equivFinOfCardEq (show Fintype.card Address = 32 by
    simp [Address])).toEmbedding.trans (FrontSpace.slice (D+9966) (by unfold q; omega))

theorem bounds (D : ℕ) (i : Address) :
    D+9966 ≤ (pc D i).val ∧ (pc D i).val < D+9998 := by
  let j := (Fintype.equivFinOfCardEq (show Fintype.card Address = 32 by simp [Address])) i
  change D+9966 ≤ D+9966+j.val ∧ D+9966+j.val < D+9998
  omega

def command (D : ℕ) (a : Address) (h : View) : Fin (q D) × Ops :=
  let (i,s,sn,sd) := a
  let here := pc D a
  let go := fun j => pc D (j,s,sn,sd)
  if i = 0 then
    if (h 1).isSome then (here,op8 .stay .pop .stay .stay .stay .stay .stay .stay)
    else if (h 0).isSome then (here,op8 .pop .stay .stay .stay .stay .stay .stay .stay)
    else (go 1,none8)
  else if i = 1 then
    match h 5 with
    | some b => (here,op8 .stay .stay .stay .stay (.push b) .pop .stay .stay)
    | none => (go 2,none8)
  else if i = 2 then
    match h 3 with
    | some b => (here,op8 .stay (.push b) .stay .pop .stay .stay .stay .stay)
    | none => (go 3,none8)
  else
    match h 1 with
    | some b => (here,op8 (.push b) .pop .stay .stay .stay .stay .stay .stay)
    | none => (F3ShiftRow.entry (site D) s sn sd,none8)

def rule (D : ℕ) (a : Address) (h : Fin k → Option (Fin 4)) : RuleX (q D) 4 k :=
  let c := command D a (h ∘ rowPort)
  ⟨c.1,F3ShiftRow.writes (site D) c.2⟩

def attach (P : Host D) : Host D where
  code := Function.extend (pc D) (fun a h => some (rule D a h)) P.code

def table (P : Host D) (A : Aux D) := Front.program (attach P) A
def Installed (P : Host D) := ∀ a h, P.code (pc D a) h = some (rule D a h)

theorem keep (P : Host D) {i : Fin (q D)} (lo : i.val < D+9966) :
    (attach P).code i = P.code i := by
  simp only [attach]
  apply Function.extend_apply'
  rintro ⟨a,rfl⟩
  exact (Nat.not_lt_of_ge (bounds D a).1) lo

theorem installed (P : Host D) (A : Aux D) : Installed (table P A) := by
  intro i h
  obtain ⟨l,u⟩ := bounds D i
  have off : (Front.stage (Front.back (attach P))).code (pc D i) =
      (Front.back (attach P)).code (pc D i) := by
    apply F3ShiftRow.untouched
    intro j hj
    have : D+2^24+j.val = (pc D i).val := congrArg Fin.val hj
    omega
  unfold table Front.program Front.table
  rw [FrontSpace.outside _ _ _ (.inr (by omega)),off,Front.back_low _ (by omega)]
  simp only [attach,(pc D).injective.extend_apply]

theorem tiny (D : ℕ) (o : Ops) (i : Fin k) :
    ((F3ShiftRow.writes (site D) o i).1).length ≤ 1 := by
  by_cases h : ∃ j, (site D).p j = i
  · obtain ⟨j,rfl⟩ := h
    simp only [F3ShiftRow.writes,(site D).p.injective.extend_apply]
    cases o j <;> simp [F3ShiftRow.putAt]
  simp only [F3ShiftRow.writes,Function.extend_apply' _ _ _ h]
  exact Nat.zero_le _

theorem short {P : Host D} {H : ℕ} (old : Short P H) (A : Aux D) :
    Short (table P A) (max 2 H) := by
  have short : Short (attach P) (max 1 H) := by
    intro b i
    by_cases hit : ∃ j, pc D j = b.1
    · obtain ⟨a,ha⟩ := hit
      simp only [ParallelStore.edit,ParallelStore.decode,← ha,attach,
        (pc D).injective.extend_apply,rule]
      apply le_trans _ (le_max_left _ _)
      refine tiny D _ _
    · have off : (attach P).code b.1 = P.code b.1 := by
        simp only [attach,Function.extend_apply' _ _ _ hit]
      simpa only [ParallelStore.edit,ParallelStore.decode,off] using
        (old b i).trans (le_max_right 1 H)
  have paid := Front.price short A
  rwa [show max 2 (max 1 H) = max 2 H by omega] at paid

/-- One table instruction for each limb of Link.transfer and for
the actual final dispatch to Shift. -/
structure Path (P : Host D) (x y : Config (q D) 4 k) (n : ℕ) : Prop where
  last : (ParallelStore.next P)^[n] x = y
  live : ∀ i<n, ((ParallelStore.next P)^[i] x).pc ∈ Set.range (pc D) ∧
    ¬ halted P.control ((ParallelStore.next P)^[i] x)
  save : ∀ i≤n, ∀ j, F3ShiftRow.external (site D) j →
    ((ParallelStore.next P)^[i] x).stacks j = x.stacks j

variable {P : Host D} {x y z : Config (q D) 4 k} {n : ℕ}

theorem Path.cons (g : Path P x y 1) (f : Path P y z n) : Path P x z (n+1) := by
  have link : ParallelStore.next P x = y := g.last
  refine ⟨by rw [Function.iterate_succ_apply,link,f.last],?_,?_⟩
  · rintro (_|i) hi
    · exact g.live _ (by decide)
    rw [Function.iterate_succ_apply,link]
    exact f.live i (by omega)
  · rintro (_|i) hi j off
    · rfl
    rw [Function.iterate_succ_apply,link]
    have eq := g.save 1 le_rfl j off
    rw [g.last] at eq
    exact (f.save i (by omega) j off).trans eq

theorem issue (ins : Installed P) (base : F3ShiftRow.Bank8 k) (a : Address) (v : Local)
    (r : Fin (q D)) (o : Ops) (w : Local)
    (cmd : command D a (heads v) = (r,o)) (out : ∀ i, written v i (o i)=w i) :
    Path P (pos (site D) base (pc D a) v) (pos (site D) base r w) 1 := by
  let d := site D
  have eye : ((fun i => (file d base v i).head?) ∘ rowPort) = heads v := by
    funext i
    exact congrArg List.head? (F3ShiftRow.file_at d base v i)
  have hit := ins a (fun i => (file d base v i).head?)
  obtain ⟨st,live,_⟩ := ParallelStore.write_at (b:=file d base v) hit
  have fields : (fun i => (F3ShiftRow.writes (site D) o i).read (file d base v)) =
      file d base w := (F3ShiftRow.write_read d base v o).trans (congrArg (file d base) (funext out))
  simp only [rule,eye,cmd] at st
  rw [fields] at st
  refine ⟨st,?_,?_⟩
  · intro i hi
    obtain rfl : i=0 := by omega
    exact ⟨⟨a,rfl⟩,live⟩
  · intro i hi j off
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · rfl
    rw [Function.iterate_one,show ParallelStore.next P (pos d base (pc D a) v) =
      pos d base r w from st]
    exact (F3ShiftRow.file_off d base w off).trans (F3ShiftRow.file_off d base v off).symm

end
end Coconut.ExecutedPrice.RealClock.Load

namespace Coconut.ExecutedPrice.RealClock.Load
open F3CoefficientRun
open F3CoefficientRun.FrontSpace (Host Aux q k)
open Front (site)
open F3ShiftRow (op8 none8 pos b8 bits position entry Bank8)
open NativeStackCompiler (low)
open ProductCell (Word)
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
variable {D : ℕ} {P : Host D}

def frame {D : ℕ} (base : Bank8 k) (s sn sd : Bool) (count b m : Word)
    (i : Fin 4) (l r j u v : Word) :=
  pos (site D) base (pc D (i,s,sn,sd))
    (b8 (bits l) (bits r) (bits count) (bits j) (bits u) (bits v) (bits b) (bits m))

variable (ins : Installed P) (base : Bank8 k) (s sn sd : Bool) (count b m : Word)
include ins

theorem restore (tmp l den : Word) :
    Path P (frame (D:=D) base s sn sd count b m 3 l tmp [] den [])
      (position (site D) base (.native
        (Shift.atPC .start (tmp.reverse ++ l) count [] den sn sd) s b m))
      (tmp.length+1) := by
  induction tmp generalizing l with
  | nil =>
    rw [List.reverse_nil,List.nil_append,F3ShiftRow.entry_eq]
    exact issue ins base (3,s,sn,sd) _ (entry (site D) s sn sd) none8 _ rfl (fun _ => rfl)
  | cons h t ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    refine Path.cons (issue ins base (3,s,sn,sd)
      (b8 (bits l) (bits (h::t)) (bits count) [] (bits den) [] (bits b) (bits m))
      (pc D (3,s,sn,sd))
      (op8 (.push (low h)) .pop .stay .stay .stay .stay .stay .stay)
      (b8 (bits (h::l)) (bits t) (bits count) [] (bits den) [] (bits b) (bits m))
      rfl ?_) (ih (h::l))
    intro i; fin_cases i <;> rfl

theorem flip (p tmp den : Word) :
    Path P (frame (D:=D) base s sn sd count b m 2 [] tmp p den [])
      (frame (D:=D) base s sn sd count b m 3 [] (p.reverse ++ tmp) [] den [])
      (p.length+1) := by
  induction p generalizing tmp with
  | nil =>
    rw [List.reverse_nil,List.nil_append]
    exact issue ins base (2,s,sn,sd) _ (pc D (3,s,sn,sd)) none8 _ rfl (fun _ => rfl)
  | cons h t ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    refine Path.cons (issue ins base (2,s,sn,sd)
      (b8 [] (bits tmp) (bits count) (bits (h::t)) (bits den) [] (bits b) (bits m))
      (pc D (2,s,sn,sd))
      (op8 .stay (.push (low h)) .stay .pop .stay .stay .stay .stay)
      (b8 [] (bits (h::tmp)) (bits count) (bits t) (bits den) [] (bits b) (bits m))
      rfl ?_) (ih (h::tmp))
    intro i; fin_cases i <;> rfl

theorem divisor (p d den : Word) :
    Path P (frame (D:=D) base s sn sd count b m 1 [] [] p den d)
      (frame (D:=D) base s sn sd count b m 2 [] [] p (d.reverse ++ den) [])
      (d.length+1) := by
  induction d generalizing den with
  | nil =>
    rw [List.reverse_nil,List.nil_append]
    exact issue ins base (1,s,sn,sd) _ (pc D (2,s,sn,sd)) none8 _ rfl (fun _ => rfl)
  | cons h t ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    refine Path.cons (issue ins base (1,s,sn,sd)
      (b8 [] [] (bits count) (bits p) (bits den) (bits (h::t)) (bits b) (bits m))
      (pc D (1,s,sn,sd))
      (op8 .stay .stay .stay .stay (.push (low h)) .pop .stay .stay)
      (b8 [] [] (bits count) (bits p) (bits (h::den)) (bits t) (bits b) (bits m))
      rfl ?_) (ih (h::den))
    intro i; fin_cases i <;> rfl

theorem wipe (p x d y : Word) :
    Path P (frame (D:=D) base s sn sd count b m 0 y x p [] d)
      (frame (D:=D) base s sn sd count b m 1 [] [] p [] d)
      (1+y.length+x.length) := by
  induction x with
  | cons h t ih =>
    refine Path.cons (issue ins base (0,s,sn,sd)
      (b8 (bits y) (bits (h::t)) (bits count) (bits p) [] (bits d) (bits b) (bits m))
      (pc D (0,s,sn,sd))
      (op8 .stay .pop .stay .stay .stay .stay .stay .stay)
      (b8 (bits y) (bits t) (bits count) (bits p) [] (bits d) (bits b) (bits m))
      rfl ?_) ih
    intro i; fin_cases i <;> rfl
  | nil =>
    induction y with
    | nil => exact issue ins base (0,s,sn,sd) _ (pc D (1,s,sn,sd)) none8 _ rfl (fun _ => rfl)
    | cons h t ih =>
      refine Path.cons (issue ins base (0,s,sn,sd)
        (b8 (bits (h::t)) [] (bits count) (bits p) [] (bits d) (bits b) (bits m))
        (pc D (0,s,sn,sd))
        (op8 .pop .stay .stay .stay .stay .stay .stay .stay)
        (b8 (bits t) [] (bits count) (bits p) [] (bits d) (bits b) (bits m))
        rfl ?_) ih
      intro i; fin_cases i <;> rfl

end
end Coconut.ExecutedPrice.RealClock.Load

namespace Coconut.ExecutedPrice.RealClock.Load
open F3CoefficientRun
open F3CoefficientRun.FrontSpace (Host Aux q k)
open Front (site)
open F3ShiftRow (position Bank8 external)
open C7R6StackTable (Config pack regIndex carrier data values stack)
open ProductCell (Word)
open NoPECoefficientDivisionTM2Writeback (Sym)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
variable {D : ℕ} {P : Host D}

theorem Path.cat {x y z : Config (q D) 4 k} {i j : ℕ}
    (g : Path P x y i) (h : Path P y z j) : Path P x z (i+j) := by
  refine ⟨by rw [Nat.add_comm,Function.iterate_add_apply,g.last,h.last],?_,?_⟩
  · intro l hl
    by_cases lt : l < i
    · exact g.live l lt
    rw [← Nat.sub_add_cancel (le_of_not_gt lt),Function.iterate_add_apply,g.last]
    exact h.live _ (by omega)
  · intro l hl r off
    by_cases lt : l < i
    · exact g.save l lt.le r off
    rw [← Nat.sub_add_cancel (le_of_not_gt lt),Function.iterate_add_apply,g.last]
    have eq := g.save i le_rfl r off
    rw [g.last] at eq
    exact (h.save _ (by omega) r off).trans eq

theorem prepare (ins : Installed P) (base : Bank8 k) (s sn sd : Bool)
    (count b m p x d y : Word) :
    Path P (frame base s sn sd count b m 0 y x p [] d)
      (position (site D) base (.native (Shift.atPC .start p count [] d.reverse sn sd) s b m))
      (transfer x y p d + 1) := by
  have a := wipe ins base s sn sd count b m p x d y
  have e := divisor ins base s sn sd count b m p d []
  have f := flip ins base s sn sd count b m p [] d.reverse
  have g := restore ins base s sn sd count b m p.reverse [] d.reverse
  simp only [List.append_nil,List.length_reverse,List.reverse_reverse] at e f g
  have cost : transfer x y p d + 1 =
      1+y.length+x.length+(d.length+1)+(p.length+1)+(p.length+1) := by
    unfold transfer
    omega
  rw [cost]
  exact ((a.cat e).cat f).cat g

/-- The same entry event, one exact instruction per logical transition,
with the initial and final three-group boundaries included. -/
theorem dispatch {α : Type} (fetch : α → Request α) (a : α)
    (P : Host D) (A : Aux D) (base : Bank8 k) (s sn sd : Bool)
    (count b m p x d y : Word) :
    let T := table P A
    let t := transfer x y p d + 1
    let u := frame (D:=D) base s sn sd count b m 0 y x p [] d
    let r := Row.native (Shift.atPC .start p count [] d.reverse sn sd) s b m
    let v := position (site D) base r
    let c := fun i => (ParallelStore.next T)^[i] u
    (step (link fetch))^[t] (.call (.wipe a sn sd (count.map Sym.digit) p x d y) s b m) =
      .row (.pull a) r ∧
    Path T u v t ∧ ParallelStore.Walk T c t ∧ c t = v ∧
    (ParallelStore.steps T t).length = 3*t ∧
    Groups.run (ParallelStore.steps T t) (pack u 0) = pack v 0 ∧
    ∀ j ≤ 3*t, let f := Groups.run ((ParallelStore.steps T t).take j) (pack u 0)
      ScaleBounds.Bounded 1 f ∧ f (regIndex (q D) 4 k carrier) = 1 ∧
      (∀ i, f (regIndex (q D) 4 k (data i)) = values (c (j/3)) 0 i) ∧
      (∀ i, external (site D) i →
        f (regIndex (q D) 4 k (data (stack i))) = Stack.encode (base i)) ∧
      (j<3*t → D+9966 ≤ (c (j/3)).pc.val ∧ (c (j/3)).pc.val < D+9998) := by
  intro T t u r v c
  have go : Path T u v t := prepare (installed P A) base s sn sd count b m p x d y
  have walk : ParallelStore.Walk T c t :=
    fun i hi => ⟨(Function.iterate_succ_apply' _ _ _).symm,(go.live i hi).2⟩
  obtain ⟨done,pre⟩ := ParallelStore.physical walk
  have last : c t = v := go.last
  rw [last] at done
  refine ⟨emit_run (transfer_emit (fetch:=fetch) a sn sd x y p d count) s b m,
    go,walk,last,ParallelStore.length _ _,done,?_⟩
  intro j hj f
  obtain ⟨box,one,view⟩ := pre j hj
  refine ⟨box,one,view,?_,?_⟩
  · intro i off
    refine (view (stack i)).trans ?_
    change Stack.encode ((c (j/3)).stacks i) = _
    exact congrArg Stack.encode ((go.save _ (by omega) i off).trans
      (F3ShiftRow.file_off _ _ _ off))
  · intro lt
    obtain ⟨i,eq⟩ := (go.live (j/3) (by omega)).1
    rw [show (c (j/3)).pc = pc D i from eq.symm]
    exact bounds D i

end
end Coconut.ExecutedPrice.RealClock.Load

namespace Coconut.ExecutedPrice.RealClock.Load
open F3CoefficientRun
open F3CoefficientRun.FrontSpace (Host Aux q k)
open Front (site headPC)
open F3ShiftRow (position Bank8 external bits)
open C7R6StackTable (Config pack regIndex carrier data values stack)
open ProductCell (Word)
open NoPECoefficientDivisionTM2Writeback (Sym)
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {D : ℕ} {P : Host D}

/-- Before the return from D.3 no row installed here is active.
The resulting path is accepted directly by FrontSpace.transfer. -/
theorem initial {x : ℕ → Config (q D) 4 k} {n : ℕ}
    (path : ParallelStore.Walk P x n) (inside : ∀ i<n, (x i).pc.val < D) :
    ParallelStore.Walk (Front.stage (Front.back (attach P))) x n := by
  refine Front.keep_prefix ?_ inside
  intro i hi
  obtain ⟨st,live⟩ := path i hi
  have := inside i hi
  have eq := keep P (i:=(x i).pc) (by omega)
  constructor
  · rw [← st,ParallelStore.apply_next,ParallelStore.apply_next,eq]
  · simpa only [C7R6StackTable.halted,C7R6StackTable.instruction,
      ParallelStore.Table.control,eq] using live

theorem continuation (P : Host D) (A : Aux D) (s : Bool) :
    (table P A).code (headPC D s) = P.code (headPC D s) := by
  refine (Front.keep_head (attach P) A s).trans (keep P ?_)
  change D+9964+(if s then 1 else 0)<D+9966
  split <;> omega

/-- No supplied division result, return time or output word. The start is
the actual wipe frame with both products, both live residual words and
the count. The next factor loop sees exactly the returned two stacks. -/
theorem combine {α : Type} (fetch : α → Request α) (a : α)
    (P : Host D) (A : Aux D) (base : Bank8 k) (s sn sd : Bool)
    (count b m p x d y : Word) {L : ℕ}
    (R : ComputedMomentAccumulator.Records (L+1)) (ell r : ℕ) (j : Fin (L+1))
    (inj : Function.Injective R.nodes) (pos : 0 < R.weightNumerators j)
    (operand : Operands R ell r j (Shift.atPC .start p count [] d.reverse sn sd))
    (marks : m.length = 2*j.val) (B : ℕ)
    (space_le : space (Shift.atPC .start p count [] d.reverse sn sd) ≤ B)
    (width : b.length ≤ B + 3*j.val) :
    let T := table P A
    let t := transfer x y p d + 1
    let u := frame (D:=D) base s sn sd count b m 0 y x p [] d
    let w := Row.native (Shift.atPC .start p count [] d.reverse sn sd) s b m
    let c := fun i => (ParallelStore.next T)^[i] u
    ∃ n z v τ, F3ShiftRow.Return (site D) T base w n m z v τ ∧
      signed z v = signed s b + 4^j.val * rowTerm R ell r j ∧
      v.length ≤ B + 3*(j.val+1) ∧ n ≤ rowCap B (L+1) ∧
      (step (link fetch))^[t+(n+1)] (.call (.wipe a sn sd (count.map Sym.digit) p x d y) s b m) =
        .call (.pull a) z v (nextMarks m) ∧
      let l := t+(τ n+1)
      t+(n+1) ≤ l ∧ l ≤ t+(12*n+1) ∧
      ParallelStore.Walk T c l ∧ c t = position (site D) base w ∧
      (c l).pc = headPC D z ∧
      (c l).stacks (FrontSpace.rowPort 6) = bits v ∧
      (c l).stacks (FrontSpace.rowPort 7) = bits (nextMarks m) ∧
      (∀ i, external (site D) i → (c l).stacks i = base i) ∧
      (∀ i<l, ∀ g, (c i).pc ≠ headPC D g) ∧
      (ParallelStore.steps T l).length = 3*l ∧
      Groups.run (ParallelStore.steps T l) (pack u 0) = pack (c l) 0 ∧
      ∀ h ≤ 3*l, let f := Groups.run ((ParallelStore.steps T l).take h) (pack u 0)
        ScaleBounds.Bounded 1 f ∧ f (regIndex (q D) 4 k carrier) = 1 ∧
        (∀ i, f (regIndex (q D) 4 k (data i)) = values (c (h/3)) 0 i) ∧
        ∀ i, external (site D) i →
          f (regIndex (q D) 4 k (data (stack i))) = Stack.encode (base i) := by
  intro T t u w c
  obtain ⟨logical,path,pre,reach,_,_,_⟩ :=
    dispatch fetch a P A base s sn sd count b m p x d y
  obtain ⟨n,z,v,τ,ret,value,sz,cost,_,_⟩ :=
    Front.value (Front.back (attach P)) A base R ell r j inj pos _ operand s b m marks B space_le width
  refine ⟨n,z,v,τ,ret,value,sz,cost,?_,?_⟩
  · rw [Nat.add_comm t,Function.iterate_add_apply,logical]
    exact (Front.logical (link fetch) (.pull a) ret).2
  intro l
  let f := fun i => (ParallelStore.next T)^[i] (position (site D) base w)
  have join (i : ℕ) : c (t+i) = f i := by
    unfold c
    rw [Nat.add_comm,Function.iterate_add_apply]
    exact congrArg ((ParallelStore.next T)^[i]) reach
  obtain ⟨post,retPC,_,acc,mt,keep,_,_,after⟩ :=
    Front.route (P:=attach P) (A:=A) ret
  have run : ParallelStore.Walk T c l := by
    intro i hi
    by_cases lt : i<t
    · exact pre i lt
    obtain ⟨g,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt lt)
    rw [join,Nat.add_assoc,join]
    exact post g (by omega)
  have endpt : c l = f (τ n+1) := join _
  have low := ret.lower
  have high := ret.upper
  obtain ⟨out,group⟩ := ParallelStore.physical run
  refine ⟨by omega,by omega,run,reach,?_,?_,?_,?_,?_,ParallelStore.length _ _,out,?_⟩
  · rw [endpt]; exact retPC
  · rw [endpt]; exact acc
  · rw [endpt]; exact mt
  · rw [endpt]; exact keep
  · intro i hi g
    by_cases lt : i<t
    · obtain ⟨idx,eq⟩ := (path.live i lt).1
      intro bad
      have e : (pc D idx).val = D+9964+(if g then 1 else 0) :=
        congrArg Fin.val (eq.trans bad)
      have := (bounds D idx).1
      split at e <;> omega
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt lt)
    rw [join]
    have h := (after (3*j) (by omega)).2.2.2.2 (by omega) g
    rw [show 3*j/3=j by omega] at h
    exact h
  intro h hh b'
  obtain ⟨box,one,view⟩ := group h hh
  refine ⟨box,one,view,?_⟩
  intro i off
  refine (view (stack i)).trans ?_
  change Stack.encode ((c (h/3)).stacks i) = _
  apply congrArg Stack.encode
  by_cases lt : h/3 < t
  · exact (path.save _ lt.le i off).trans (F3ShiftRow.file_off _ _ _ off)
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (le_of_not_gt lt)
  rw [hj,join]
  have eq : (position (site D) base w).stacks i = base i := by
    rw [← show c t = position (site D) base w from reach]
    exact (path.save _ le_rfl i off).trans (F3ShiftRow.file_off _ _ _ off)
  rcases (show j ≤ τ n+1 by omega).eq_or_lt with top|less
  · rw [top]; exact keep i off
  exact (ret.run.save j (Nat.le_of_lt_succ less) i off).trans eq

end
end Coconut.ExecutedPrice.RealClock.Load

namespace Coconut.ExecutedPrice.RealClock.Load
open F3CoefficientRun
open F3CoefficientRun.FrontSpace (Host k)
open Front (site)
noncomputable section

/-- The first t instructions are the one-for-one Link transfer. The last
boundary is after the actual signed jump. The middle cuts come from
the machine itself. -/
def atInstruction (t n : ℕ) (τ : ℕ → ℕ) (i : ℕ) :=
  if i < t then i else t + Front.includeJump τ n (i-t)

theorem absolute {D : ℕ} {P : Host D} {base : F3ShiftRow.Bank8 k} {w : Row}
    {m y : List Bool} {z : Bool} {n B : ℕ} {τ ρ : ℕ → ℕ} (t : ℕ)
    (h : F3ShiftRow.Return (site D) P base w n m z y τ)
    (paid : Marks ρ (t+(τ n+1)) B) :
    let σ := ρ ∘ atInstruction t n τ
    σ 0 = ρ 0 ∧ Marks σ (t+(n+1)) (12*B) ∧
    (∀ i ≤ t, σ i = ρ i) ∧ (∀ i ≤ n, σ (t+i) = ρ (t+τ i)) ∧
    σ (t+(n+1)) = ρ (t+(τ n+1)) ∧
    0 < σ (t+(n+1)) - σ (t+n) ∧ σ (t+(n+1)) - σ (t+n) ≤ B := by
  intro σ
  let tail := fun i => ρ (t+i)
  have suffix : Marks tail (τ n+1) B := by
    constructor
    intro i hi
    unfold tail
    rw [← Nat.add_assoc]
    exact paid.step (t+i) (by omega)
  obtain ⟨zero,mk,left,last,lo,hi⟩ := Front.paid_return h suffix
  have after (i : ℕ) : σ (t+i) = (tail ∘ Front.includeJump τ n) i := by
    simp [σ,atInstruction,tail]
  have before (i : ℕ) (le : i ≤ t) : σ i = ρ i := by
    rcases le.eq_or_lt with eq|lt
    · rw [eq]
      simpa only [Nat.add_zero,tail] using (after 0).trans zero
    · simp only [σ,Function.comp_apply,atInstruction,if_pos lt]
  refine ⟨before 0 (Nat.zero_le _),⟨?_⟩,before,fun i e => (after i).trans (left i e),
    (after (n+1)).trans last,?_,?_⟩
  · intro i ilt
    by_cases e : i < t
    · rw [before i e.le,before (i+1) e]
      obtain ⟨l,u⟩ := paid.step i (by omega)
      exact ⟨l,by omega⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt e)
    rw [after,Nat.add_assoc,after]
    exact mk.step j (by omega)
  · rw [after,after]; exact lo
  · rw [after,after]; exact hi

end
end Coconut.ExecutedPrice.RealClock.Load

namespace Coconut.ExecutedPrice.RealClock.Dual
open F3CoefficientRun
open F3CoefficientRun.FrontSpace (Host Aux q k prod rowPort)
open ProductCell (Word)
open ProductBlock (nine file pos first)
open C7R6StackTable (Config pack regIndex data values stack run)
open F3ShiftRow (bits)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
variable {D : ℕ}

/-- Skip the two reversal copies. The heads presented by FactorLoop
already face the multiplier, and neither product may lose a high zero. -/
def input (s sn : Bool) (a x b y : Word) :=
  nine [s] [sn] x y [] a b [] []

def output (s sn : Bool) (p x d y : Word) :=
  nine [s] [sn] x y p d [] [] []

def ticks (a x b y : Word) := Mul.clock x a [] + (1+(Mul.clock y b [] + 1))

theorem products {d : ProductBlock.Site (q D) k} {P : C7R6StackTable.Program (q D) 4 k}
    (h : ProductBlock.Installed d P) (base : ParallelStore.Bank 4 k)
    (s sn : Bool) (a x b y : Word) :
    ProductBlock.Path d P (pos d base (first .ml) (input s sn a x b y))
      (pos d base .out (output s sn (Mul.finishWord x a []) x (Mul.finishWord y b []) y))
      (ticks a x b y) := by
  let p := Mul.finishWord x a []
  let z := Mul.finishWord y b []
  let g := nine [s] [sn] x y p [] b [] []
  have l := ProductBlock.times h base false a.reverse x (input s sn a x b y) g
    (by rw [List.reverse_reverse]; intro i; cases i <;> rfl)
    (by unfold ProductCell.product; rw [List.reverse_reverse]; intro i; cases i <;> rfl)
    (by
      intro i e
      fin_cases i <;> first | rfl | exact (e .x rfl).elim | exact (e .keep rfl).elim)
  have r := ProductBlock.times h base true b.reverse y g (output s sn p x z y)
    (by rw [List.reverse_reverse]; intro i; cases i <;> rfl)
    (by unfold ProductCell.product; rw [List.reverse_reverse]; intro i; cases i <;> rfl)
    (by
      intro i e
      fin_cases i <;> first | rfl | exact (e .x rfl).elim | exact (e .keep rfl).elim)
  rw [List.reverse_reverse] at l r
  exact l.join ((ProductBlock.jump h base .ml g).join
    (r.join (ProductBlock.jump h base .mr (output s sn p x z y))))

theorem run_same (P : Host D) (A : Aux D) (base : ParallelStore.Bank 4 k)
    (s sn : Bool) (a x b y : Word) :
    let T := Load.table P A
    let d := prod D
    let M := ProductBlock.attach d A
    let u := pos d base (first .ml) (input s sn a x b y)
    let v := pos d base .out (output s sn (Mul.finishWord x a []) x (Mul.finishWord y b []) y)
    let n := ticks a x b y
    ∃ t, ProductBlock.Steps d M u v n t ∧ n ≤ t ∧ t ≤ 16*n ∧
      ParallelStore.Walk T (run M u) t ∧ run M u t = v ∧
      (∀ i<t, (run M u i).pc ≠ d.pc .out) ∧
      (ParallelStore.steps T t).length = 3*t ∧
      Groups.run (ParallelStore.steps T t) (pack u 0) = pack v 0 ∧
      ∀ j ≤ 3*t, let w := Groups.run ((ParallelStore.steps T t).take j) (pack u 0)
        ScaleBounds.Bounded 1 w ∧
        ∀ i, (∀ a, d.lane a ≠ i) →
          w (regIndex (q D) 4 k (data (stack i))) = Stack.encode (base i) := by
  intro T d M u v n
  obtain ⟨t,f⟩ := products (ProductBlock.attached d A) base s sn a x b y
  obtain ⟨lo,hi,endpt,live,keep⟩ := f.bounds
  have same := (Front.installed (Front.back (Load.attach P)) A).2.2
  have go : ParallelStore.Walk T (run M u) t := ParallelStore.inherited same u t live
  obtain ⟨out,pre⟩ := ParallelStore.physical go
  have eq : run M u t = v := endpt
  rw [eq] at out
  refine ⟨t,f,lo,hi,go,endpt,?_,ParallelStore.length _ _,out,?_⟩
  · intro i hi e
    obtain ⟨z,hz,h⟩ := (live i hi).1
    exact hz (d.pc.injective (h.symm.trans e))
  intro j hj w
  obtain ⟨box,_,view⟩ := pre j hj
  refine ⟨box,?_⟩
  intro i off
  refine (view (stack i)).trans ?_
  change Stack.encode ((run M u (j/3)).stacks i) = _
  exact congrArg Stack.encode ((keep _ (by omega) i off).trans
    (ProductBlock.file_off d base _ i off))

end
end Coconut.ExecutedPrice.RealClock.Dual

namespace Coconut.ExecutedPrice.RealClock.Dual
open F3CoefficientRun
open F3CoefficientRun.FrontSpace (Host Aux q k prod rowPort)
open ProductCell (Word)
open ProductBlock (nine file pos first)
open C7R6StackTable (Config pack halted)
open F3ShiftRow (bits b8)
open ParallelStore (Bank Edit RuleX Short)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {D : ℕ}

def mark (b : Bool) : Fin 4 := if b then 3 else 2
def load (D : ℕ) (b : Bank 4 k) (sd : Bool) (count acc m : Word) :=
  F3ShiftRow.file (Front.site D) b (b8 [mark sd] [] (bits count) [] [] [] (bits acc) (bits m))

def cleared (D : ℕ) (b : Bank 4 k) := file (prod D) b (fun _ => [])

def across (D : ℕ) : Fin 8 → Edit 4 k :=
  let take := fun i => (⟨[],.copy ((prod D).lane i)⟩ : Edit 4 k)
  let keep := fun i => (⟨[],.copy (rowPort i)⟩ : Edit 4 k)
  ![take 3,take 2,keep 2,take 4,⟨[],.empty⟩,take 5,keep 6,keep 7]

def send (D : ℕ) : Fin k → Edit 4 k :=
  Function.extend rowPort (across D)
    (Function.extend (prod D).lane (fun _ => ⟨[],.empty⟩) (fun i => ⟨[],.copy i⟩))

theorem apart (D : ℕ) (i : Fin 9) (j : Fin 8) : (prod D).lane i ≠ rowPort j := by
  intro e
  have : 89+(0+i.val)=89+(36+j.val) := congrArg Fin.val e
  omega

theorem row_at (D : ℕ) (b : Bank 4 k) (sd : Bool) (count acc m : Word)
    (v : ProductBlock.Local) (i : Fin 8) :
    file (prod D) (load D b sd count acc m) v (rowPort i) =
      b8 [mark sd] [] (bits count) [] [] [] (bits acc) (bits m) i := by
  rw [ProductBlock.file_off _ _ _ _ (fun j => apart D j i)]
  exact F3ShiftRow.file_at (Front.site D) _ _ _

theorem send_file (D : ℕ) (b : Bank 4 k) (s sn sd : Bool) (count acc m p x d y : Word) :
    let u := file (prod D) (load D b sd count acc m) (output s sn p x d y)
    (fun i => (send D i).read u) =
      (Load.frame (D:=D) (cleared D b) s sn sd count acc m 0 y x p [] d).stacks := by
  intro u
  funext i
  by_cases hit : ∃ j, rowPort j = i
  · obtain ⟨j,rfl⟩ := hit
    have hw := F3ShiftRow.file_at (Front.site D) (cleared D b)
      (b8 (bits y) (bits x) (bits count) (bits p) [] (bits d) (bits acc) (bits m)) j
    refine Eq.trans ?_ hw.symm
    rw [show send D (rowPort j) = across D j from rowPort.injective.extend_apply _ _ _]
    have read (i) : (Edit.read u ⟨[],.copy ((prod D).lane i)⟩) =
        bits (output s sn p x d y i) := ProductBlock.file_read _ _ _ _
    have other (i) : (Edit.read u ⟨[],.copy (rowPort i)⟩) =
        b8 [mark sd] [] (bits count) [] [] [] (bits acc) (bits m) i :=
      row_at D b sd count acc m _ i
    fin_cases j
    · exact read 3
    · exact read 2
    · exact other 2
    · exact read 4
    · rfl
    · exact read 5
    · exact other 6
    · exact other 7
  have off : F3ShiftRow.external (Front.site D) i := not_exists.mp hit
  refine Eq.trans ?_ (F3ShiftRow.file_off (Front.site D) (cleared D b)
    (b8 (bits y) (bits x) (bits count) (bits p) [] (bits d) (bits acc) (bits m)) off).symm
  simp only [send,Function.extend_apply' _ _ _ hit]
  by_cases seen : ∃ j, (prod D).lane j = i
  · obtain ⟨j,rfl⟩ := seen
    simp only [(prod D).lane.injective.extend_apply,cleared,ProductBlock.file_read]
    rfl
  simp only [Function.extend_apply' _ _ _ seen]
  change u i = cleared D b i
  unfold u cleared
  rw [ProductBlock.file_off _ _ _ _ (not_exists.mp seen),
    ProductBlock.file_off _ _ _ _ (not_exists.mp seen)]
  exact F3ShiftRow.file_off _ _ _ off

end
end Coconut.ExecutedPrice.RealClock.Dual

namespace Coconut.ExecutedPrice.RealClock.Dual
open F3CoefficientRun
open F3CoefficientRun.FrontSpace (Host Aux q k prod rowPort)
open ProductCell (Word)
open ProductBlock (file pos first)
open C7R6StackTable (Config pack halted)
open ParallelStore (Bank Edit RuleX Short)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
variable {D : ℕ}

def signed (D : ℕ) (s sn sd : Bool) : RuleX (q D) 4 k :=
  ⟨Load.pc D (0,s,sn,sd),send D⟩

/-- On a pair call the first row stack holds the denominator sign as
2 or 3. Its absence leaves the product-table caller's return intact. -/
def tagged (P : Host D) : Host D where
  code i h := if i=(prod D).pc .out ∧ (h (rowPort 0)=some 2 ∨ h (rowPort 0)=some 3)
    then some (signed D (decide (h ((prod D).lane 0) = some 1))
      (decide (h ((prod D).lane 1) = some 1)) (decide (h (rowPort 0) = some 3)))
    else P.code i h

def table (P : Host D) (A : Aux D) := Load.table (tagged P) A

theorem at_out (P : Host D) (A : Aux D) :
    (table P A).code ((prod D).pc .out) = (tagged P).code ((prod D).pc .out) := by
  let i := (prod D).pc .out
  have h : i.val = D+23+(FrontSpace.mulIndex .out).val := rfl
  have lo : i.val < D+9964 := by omega
  have s : (Front.stage (Front.back (Load.attach (tagged P)))).code i =
      (Front.back (Load.attach (tagged P))).code i := by
    apply F3ShiftRow.untouched
    intro j e
    have : D+2^24+j.val = i.val := congrArg Fin.val e
    omega
  exact (FrontSpace.calls (Front.stage (Front.back (Load.attach (tagged P)))) A false).2.trans
    (s.trans ((Front.back_low _ (by omega)).trans (Load.keep _ (by omega))))

theorem previous (P : Host D) (A : Aux D) (h : Fin k → Option (Fin 4))
    (empty : h (rowPort 0) = none) :
    (table P A).code ((prod D).pc .out) h = P.code ((prod D).pc .out) h := by
  rw [at_out]
  simp [tagged,empty]

theorem width (D : ℕ) (i : Fin k) : ((send D i).1).length = 0 := by
  by_cases hit : ∃ j, rowPort j = i
  · obtain ⟨j,rfl⟩ := hit
    simp only [send,rowPort.injective.extend_apply]
    fin_cases j <;> rfl
  simp only [send,Function.extend_apply' _ _ _ hit]
  by_cases seen : ∃ j, (prod D).lane j = i
  · obtain ⟨j,rfl⟩ := seen
    simp only [(prod D).lane.injective.extend_apply,List.length_nil]
  simp only [Function.extend_apply' _ _ _ seen,List.length_nil]

theorem short {P : Host D} {H : ℕ} (old : Short P H) (A : Aux D) :
    Short (table P A) (max 2 H) := by
  refine Load.short (P:=tagged P) ?_ A
  intro b i
  simp only [ParallelStore.edit,ParallelStore.decode,tagged]
  split_ifs
  · simpa only [signed,width] using (Nat.zero_le H)
  · exact old b i

theorem scatter (P : Host D) (A : Aux D) (b : Bank 4 k) (s sn sd : Bool)
    (count acc m p x d y : Word) :
    let T := table P A
    let u := pos (prod D) (load D b sd count acc m) .out (output s sn p x d y)
    let v := Load.frame (D:=D) (cleared D b) s sn sd count acc m 0 y x p [] d
    ParallelStore.next T u = v ∧ ¬halted T.control u ∧
    Groups.run (ParallelStore.bundle T) (pack u 0) = pack v 0 := by
  intro T u v
  have a : u.stacks ((prod D).lane 0) = F3ShiftRow.bits [s] := ProductBlock.file_read _ _ _ _
  have c : u.stacks ((prod D).lane 1) = F3ShiftRow.bits [sn] := ProductBlock.file_read _ _ _ _
  have e : u.stacks (rowPort 0) = [mark sd] :=
    row_at D b sd count acc m (output s sn p x d y) 0
  have head (z : Bool) : decide ((F3ShiftRow.bits [z]).head? = some 1) = z := by
    cases z <;> rfl
  have code : T.code ((prod D).pc .out) (fun i => (u.stacks i).head?) =
      some (signed D s sn sd) := by
    unfold T
    rw [at_out]
    have test : ([mark sd].head? = some 2 ∨ [mark sd].head? = some 3) := by
      cases sd <;> decide
    have bit : decide ([mark sd].head? = some 3) = sd := by cases sd <;> rfl
    simp only [tagged,a,c,e,head,bit,test,and_self,if_true]
  obtain ⟨st,live,go⟩ := ParallelStore.write_at (b:=u.stacks) code
  have file_eq : (fun i => ((signed D s sn sd).write i).read u.stacks) = v.stacks :=
    send_file D b s sn sd count acc m p x d y
  rw [file_eq] at st go
  exact ⟨st,live,go⟩

end
end Coconut.ExecutedPrice.RealClock.Dual

namespace Coconut.ExecutedPrice.RealClock.Dual
open F3CoefficientRun
open ProductCell (Word)
open NoPECoefficientDivisionTM2Writeback (Sym)
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

theorem unique {α : Type} {f : α → Signal α} {u : α} {i j : ℕ} {g h : Signal α}
    (a : Emits f u i g) (b : Emits f u j h)
    (s : ∀ v, g ≠ .tick v) (t : ∀ v, h ≠ .tick v) :
    i=j ∧ g=h := by
  induction a generalizing j with
  | now =>
    cases b with
    | now => exact ⟨rfl,rfl⟩
    | later e _ => exact (s _ e).elim
  | later eq _ ih =>
    cases b with
    | now => exact (t _ eq).elim
    | later e r =>
      cases Signal.tick.inj (eq.symm.trans e)
      obtain ⟨l,x⟩ := ih r s
      exact ⟨congrArg Nat.succ l,x⟩

/-- Extract the actual two multiplication inputs without requesting a
quotient, a successfully completed division, or an independent operand
certificate. Determinism identifies the entry with pair_emit's entry. -/
theorem material {α : Type} {fetch : α → Request α} {u v : α} {f : Factors}
    {m r w : ℕ} {R : ComputedMomentAccumulator.Records (m+1)} {j : Fin (m+1)}
    (hp : fetch u = .pair v f) (h : FactorsAt R r w j f)
    (pos : 0 < R.weightNumerators j) :
    ∃ a x b y count : Word, ∃ sn sd : Bool,
      f = ⟨Mul.outer false false [] x a,Mul.outer false false [] y b,
        count.map Sym.digit,sn,sd⟩ ∧
      let p := Mul.finishWord x a []
      let d := Mul.finishWord y b []
      let cfg := Shift.atPC .start p count [] d.reverse sn sd
      let n := ticks a x b y + (transfer x y p d + 1)
      Emits (link fetch) (.pull u) n (.enter (.pull v) cfg) ∧
      Operands R (ellOf (m+1)) r j cfg ∧ space cfg ≤ dividerSpan w ∧ n ≤ bridgeCap w := by
  obtain ⟨i,cfg,g,op,size,cap⟩ := pair_emit hp h pos
  let T := IntegerProductTable.read (IntegerProductTable.execute R.nodeBits (Array.ofFn R.nodes)).2.1
  let q := MomentSyntheticQuotient.quotientCoeff T R.nodeBits (R.nodes j) (m+1) r
  let z := MomentSyntheticQuotient.denominator R.nodes j
  let sn := decide (q < 0)
  let sd := decide (z < 0)
  obtain ⟨a,x,b,y,count,rfl,_⟩ := h
  refine ⟨a,x,b,y,count,sn,sd,rfl,?_⟩
  intro p d c n
  have t := transfer_emit (fetch:=fetch) v sn sd x y p d count
  have right := right_emit v sn sd (count.map Sym.digit) p x _ _ _ (Mul.multiply b y).1
    (Emits.later (by rfl) t)
  have left := left_emit v sn sd (count.map Sym.digit) _ (Mul.outer false false [] y b) _ _
    (Mul.multiply a x).1 (Emits.later (by rfl) right)
  have path : Emits (link fetch) (.pull u) n (.enter (.pull v) c) := by
    rw [show n = transfer x y p d + 1 + Mul.clock y b [] + 1 + Mul.clock x a [] + 1 by
      unfold n ticks; omega]
    exact .later (by rw [link,hp]) left
  obtain ⟨len,same⟩ := unique g path (fun _ => by simp) (fun _ => by simp)
  obtain ⟨_,eq⟩ := Signal.enter.inj same
  exact ⟨path,eq ▸ op,eq ▸ size,len ▸ cap⟩

end Coconut.ExecutedPrice.RealClock.Dual

namespace Coconut.ExecutedPrice.RealClock.Dual
open F3CoefficientRun
open F3CoefficientRun.FrontSpace (Host Aux q k prod rowPort)
open ProductCell (Word)
open ProductBlock (file pos first)
open C7R6StackTable (Config pack halted run regIndex data stack values carrier)
open F3ShiftRow (bits Bank8)
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {D : ℕ}

def start (D : ℕ) (b : Bank8 k) (s sn sd : Bool) (count acc m a x f y : Word) :=
  pos (prod D) (load D b sd count acc m) (first .ml) (input s sn a x f y)

/-- The extra scatter belongs to the final multiplier return. The
previous caller's program for the product table remains installed. -/
theorem invoke (P : Host D) (A : Aux D) (b : Bank8 k) (s sn sd : Bool)
    (count acc m a x f y : Word) :
    let T := table P A
    let M := ProductBlock.attach (prod D) A
    let p := Mul.finishWord x a []
    let d := Mul.finishWord y f []
    let b₀ := load D b sd count acc m
    let u := start D b s sn sd count acc m a x f y
    let z := pos (prod D) b₀ .out (output s sn p x d y)
    let v := Load.frame (D:=D) (cleared D b) s sn sd count acc m 0 y x p [] d
    let c := fun i => (ParallelStore.next T)^[i] u
    let n := ticks a x f y
    ∃ t, ProductBlock.Steps (prod D) M u z n t ∧ n ≤ t ∧ t+1 ≤ 17*n ∧
      ParallelStore.Walk T c (t+1) ∧ c t = z ∧ c (t+1) = v ∧
      (∀ i<t, (c i).pc ≠ (prod D).pc .out) ∧
      (∀ i<t+1, (c i).pc.val < D+9964) ∧
      (ParallelStore.steps T (t+1)).length = 3*t+3 ∧
      Groups.run (ParallelStore.steps T (t+1)) (pack u 0) = pack v 0 := by
  intro T M p d b₀ u z v c n
  obtain ⟨t,st,lo,hi,go,last,early,_,_,_⟩ := run_same (tagged P) A b₀ s sn a x f y
  have eq : ∀ i ≤ t, c i = run M u i := by
    intro i
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro h
      have hstep : run M u (i+1) = ParallelStore.next T (run M u i) := (go i h).1.symm
      rw [hstep,← ih (by omega)]
      exact Function.iterate_succ_apply' _ _ _
  have endpt : c t = z := (eq t le_rfl).trans last
  obtain ⟨hit,live,_⟩ := scatter P A b s sn sd count acc m p x d y
  have next : c (t+1) = v := by
    rw [show c (t+1)=ParallelStore.next T (c t) from Function.iterate_succ_apply' _ _ _,endpt]
    exact hit
  have walk : ParallelStore.Walk T c (t+1) := by
    intro i hi
    refine ⟨(Function.iterate_succ_apply' _ _ _).symm,?_⟩
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with e|e
    · rw [e,endpt]; exact live
    rw [eq i e.le]
    exact (go i e).2
  have pos : 0<n := by unfold n ticks; omega
  have out := (ParallelStore.physical walk).1
  rw [next] at out
  refine ⟨t,st,lo,by omega,walk,endpt,next,?_,?_,by rw [ParallelStore.length]; omega,out⟩
  · intro i lt
    rw [eq i lt.le]
    exact early i lt
  · intro i lt
    have idx : ∃ j, (c i).pc = (prod D).pc j := by
      rcases (Nat.le_of_lt_succ lt).eq_or_lt with e|e
      · rw [e,endpt]; exact ⟨.out,rfl⟩
      obtain ⟨j,_,hj⟩ := (st.bounds.2.2.2.1 i e).1
      rw [eq i e.le]
      exact ⟨j,hj⟩
    obtain ⟨j,hj⟩ := idx
    rw [hj]
    change D+23+(FrontSpace.mulIndex j).val < D+9964
    omega

end
end Coconut.ExecutedPrice.RealClock.Dual

namespace Coconut.ExecutedPrice.RealClock.Dual
open F3CoefficientRun
open F3CoefficientRun.FrontSpace (Host Aux q k prod rowPort)
open ProductCell (Word)
open ProductBlock (file pos first)
open C7R6StackTable (Config pack regIndex data stack values carrier)
open F3ShiftRow (bits Bank8 external position)
open NoPECoefficientDivisionTM2Writeback (Sym)
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 16000
variable {D : ℕ}

/-- Start at the first native multiplier instruction, just after the
pair request. The logical statement includes the request, so its
leading tick belongs to the producer and is not charged again here. -/
theorem pair {α : Type} {fetch : α → Request α} {u v : α} {f : Factors}
    {m r w : ℕ} {R : ComputedMomentAccumulator.Records (m+1)} {j : Fin (m+1)}
    (hp : fetch u = .pair v f) (h : FactorsAt R r w j f)
    (inj : Function.Injective R.nodes) (posWeight : 0 < R.weightNumerators j)
    (P : Host D) (A : Aux D) (base : Bank8 k) (s : Bool) (acc marks : Word)
    (counted : marks.length = 2*j.val) (B : ℕ)
    (room : dividerSpan w ≤ B) (width : acc.length ≤ B+3*j.val) :
    ∃ a x b y count : Word, ∃ sn sd : Bool,
      f = ⟨Mul.outer false false [] x a,Mul.outer false false [] y b,
        count.map Sym.digit,sn,sd⟩ ∧
      let T := table P A
      let M := ProductBlock.attach (prod D) A
      let p := Mul.finishWord x a []
      let d := Mul.finishWord y b []
      let cfg := Shift.atPC .start p count [] d.reverse sn sd
      let l := ticks a x b y
      let r₀ := transfer x y p d + 1
      let e := start D base s sn sd count acc marks a x b y
      let c := fun i => (ParallelStore.next T)^[i] e
      ∃ t n z word τ,
        ProductBlock.Steps (prod D) M e (c t) l t ∧
        c (t+1) = Load.frame (D:=D) (cleared D base) s sn sd count acc marks 0 y x p [] d ∧
        c (t+1+r₀) = position (Front.site D) (cleared D base) (.native cfg s acc marks) ∧
        F3ShiftRow.Return (Front.site D) T (cleared D base) (.native cfg s acc marks)
          n marks z word τ ∧
        l+r₀ ≤ bridgeCap w ∧ n ≤ rowCap B (m+1) ∧
        (step (link fetch))^[l+r₀+1+(n+1)] (.call (.pull u) s acc marks) =
          .call (.pull v) z word (nextMarks marks) ∧
        F3CoefficientRun.signed z word = F3CoefficientRun.signed s acc +
          4^j.val * rowTerm R (ellOf (m+1)) r j ∧
        word.length ≤ B + 3*(j.val+1) ∧
        let k₀ := t+1+(r₀+(τ n+1))
        l+(r₀+(n+1)) ≤ k₀ ∧ k₀ ≤ 17*l+(r₀+(12*n+1)) ∧
        ParallelStore.Walk T c k₀ ∧ (c k₀).pc = Front.headPC D z ∧
        (c k₀).stacks (rowPort 6) = bits word ∧
        (c k₀).stacks (rowPort 7) = bits (nextMarks marks) ∧
        (∀ i, external (Front.site D) i → (c k₀).stacks i = cleared D base i) ∧
        (∀ i<k₀, ∀ g, (c i).pc ≠ Front.headPC D g) ∧
        (ParallelStore.steps T k₀).length = 3*k₀ ∧
        Groups.run (ParallelStore.steps T k₀) (pack e 0) = pack (c k₀) 0 ∧
        ∀ h ≤ 3*k₀, let val := Groups.run ((ParallelStore.steps T k₀).take h) (pack e 0)
          ScaleBounds.Bounded 1 val ∧ val (regIndex (q D) 4 k carrier)=1 ∧
          ∀ i, val (regIndex (q D) 4 k (data i)) = values (c (h/3)) 0 i := by
  obtain ⟨a,x,b,y,count,sn,sd,atPair,go,op,size,cap⟩ := material hp h posWeight
  refine ⟨a,x,b,y,count,sn,sd,atPair,?_⟩
  intro T M p d cfg l r₀ e c
  obtain ⟨t,prodRun,low,high,before,atOut,atWipe,_,small,_,_⟩ :=
    invoke P A base s sn sd count acc marks a x b y
  obtain ⟨n,z,word,τ,ret,value,wide,cost,_,_,_,after,atShift,pc,ac,ma,keep,first,_,_,_⟩ :=
    Load.combine fetch v (tagged P) A (cleared D base) s sn sd count acc marks p x d y
      R (ellOf (m+1)) r j inj posWeight op counted B (size.trans room) width
  let w₀ := Load.frame (D:=D) (cleared D base) s sn sd count acc marks 0 y x p [] d
  let tail := fun i => (ParallelStore.next T)^[i] w₀
  have glue (i) : c (t+1+i) = tail i := by
    unfold c
    rw [Nat.add_comm,Function.iterate_add_apply]
    exact congrArg ((ParallelStore.next T)^[i]) atWipe
  refine ⟨t,n,z,word,τ,?_,atWipe,(glue _).trans atShift,ret,cap,cost,?_,value,wide,?_⟩
  · rw [show c t = _ from atOut]
    exact prodRun
  · have run := emit_run go s acc marks
    rw [Nat.add_comm (l+r₀+1),Function.iterate_add_apply]
    rw [show (step (link fetch))^[l+r₀+1] (.call (.pull u) s acc marks) =
      .row (.pull v) (.native cfg s acc marks) from run]
    exact (Front.logical (link fetch) (.pull v) ret).2
  intro k₀
  have lo : l ≤ t := low
  have hi : t+1 ≤ 17*l := high
  have nlo := ret.lower
  have nhi := ret.upper
  have walk : ParallelStore.Walk T c k₀ := by
    intro i ii
    by_cases lt : i<t+1
    · exact before i lt
    obtain ⟨g,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt lt)
    rw [glue,Nat.add_assoc,glue]
    exact after g (by omega)
  have endpt : c k₀ = tail (r₀+(τ n+1)) := glue _
  obtain ⟨endState,legal⟩ := ParallelStore.physical walk
  refine ⟨by omega,by omega,walk,?_,?_,?_,?_,?_,ParallelStore.length _ _,endState,legal⟩
  · rw [endpt]; exact pc
  · rw [endpt]; exact ac
  · rw [endpt]; exact ma
  · rw [endpt]; exact keep
  intro i ii g
  by_cases lt : i<t+1
  · have early : (c i).pc.val < D+9964 := small _ lt
    intro eq
    have : (c i).pc.val = D+9964+(if g then 1 else 0) := congrArg Fin.val eq
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt lt)
  rw [glue]
  exact first j (by omega) g

end
end Coconut.ExecutedPrice.RealClock.Dual

namespace Coconut.ExecutedPrice.RealClock.Dual
open F3CoefficientRun
open C7R6StackTable (Config Program)
noncomputable section
set_option maxHeartbeats 1200000

variable {q k n t : ℕ} {d : ProductBlock.Site q k} {P : Program q 4 k}
    {x y : Config q 4 k}

/-- Cuts are sums of actual native step intervals. No abstract tick
is assigned to the scatter itself. -/
theorem boundaries (h : ProductBlock.Steps d P x y n t) :
    ∃ σ : ℕ → ℕ, σ 0=0 ∧ σ n=t ∧ Marks σ n 16 ∧
      ∀ i ≤ n, σ i ≤ t ∧ ∃ v, ProductBlock.Steps d P x v i (σ i) := by
  induction h with
  | idle =>
    refine ⟨fun _ => 0,rfl,rfl,⟨by simp⟩,?_⟩
    intro i hi
    obtain rfl : i = 0 := by omega
    exact ⟨le_rfl,_,.idle⟩
  | @one x y t lo hi go live save =>
    let σ := fun i : ℕ => if i=0 then 0 else t
    refine ⟨σ,rfl,rfl,⟨?_⟩,?_⟩
    · intro i lt
      obtain rfl : i = 0 := by omega
      exact ⟨lo,hi⟩
    · intro i lt
      rcases (show i=0 ∨ i=1 by omega) with rfl | rfl
      · exact ⟨lo.le,_,.idle⟩
      · exact ⟨le_rfl,_,.one lo hi go live save⟩
  | @join x y z n m t u left right a b =>
    obtain ⟨σ,s0,se,ms,s⟩ := a
    obtain ⟨τ,t0,te,mt,r⟩ := b
    let f (i : ℕ) := if i≤n then σ i else t+τ (i-n)
    have first i (hi : i ≤ n) : f i = σ i := by simp [f,hi]
    have second j : f (n+j) = t+τ j := by
      cases j with
      | zero => simp [f,se,t0]
      | succ j => simp [f]
    refine ⟨f,(first 0 (Nat.zero_le _)).trans s0,by rw [second,te],⟨?_⟩,?_⟩
    · intro i hi
      by_cases lt : i < n
      · rw [first i lt.le,first (i+1) lt]
        exact ms.step _ lt
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt lt)
      rw [second,Nat.add_assoc,second]
      obtain ⟨l,h⟩ := mt.step j (by omega)
      omega
    · intro i hi
      by_cases lo : i ≤ n
      · rw [first i lo]
        obtain ⟨h,g⟩ := s i lo
        exact ⟨by omega,g⟩
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : n ≤ i)
      rw [second]
      obtain ⟨low,v,g⟩ := r j (by omega)
      exact ⟨by omega,v,left.join g⟩

theorem charged {ρ : ℕ → ℕ} {A : ℕ} (h : ProductBlock.Steps d P x y n t)
    (hn : 0<n) (paid : Marks ρ (t+1) A) :
    ∃ σ : ℕ → ℕ, σ 0=ρ 0 ∧ σ n=ρ (t+1) ∧ Marks σ n (17*A) ∧
      ∀ i<n, ∃ j≤t, σ i = ρ j ∧ ∃ v, ProductBlock.Steps d P x v i j := by
  obtain ⟨f,zero,last,cut,seen⟩ := boundaries h
  let g := fun i => if i<n then f i else t+1
  refine ⟨ρ ∘ g,by simp [g,hn,zero],by simp [g],⟨?_⟩,?_⟩
  · intro i hi
    obtain ⟨lo,up⟩ := cut.step i hi
    have le := (seen (i+1) hi).1
    have q : g i < g (i+1) ∧ g (i+1) ≤ g i+17 ∧ g (i+1) ≤ t+1 := by
      by_cases below : i+1 < n
      · simp only [g,if_pos hi,if_pos below]; omega
      · have endpt : f (i+1) = t := by rw [show i+1=n by omega,last]
        simp only [g,if_pos hi,if_neg below]; omega
    obtain ⟨eq,pre,post⟩ := span paid (g i) (g (i+1)-g i) (by omega)
    rw [Nat.add_sub_of_le q.1.le] at eq
    have := post.trans (Nat.mul_le_mul_left A (show g (i+1)-g i ≤ 17 by omega))
    simp only [Function.comp_apply]
    omega
  · intro i hi
    obtain ⟨l,v⟩ := seen i hi.le
    exact ⟨f i,l,by simp [g,hi],v⟩

end
end Coconut.ExecutedPrice.RealClock.Dual

namespace Coconut.ExecutedPrice.RealClock.Dual
open F3CoefficientRun
open F3CoefficientRun.FrontSpace (Host Aux q k prod)
open F3ShiftRow (Bank8)
open C7R6StackTable (Config Program)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {D : ℕ}

/-- Charge the native multiplier intervals, the scatter, all limb
transfers, the signed divider and the jump on the same absolute clock.
The triple-group execution of each instruction is priced by the caller. -/
theorem absolute {M : Program (q D) 4 k} {x y : Config (q D) 4 k}
    {P : Host D} {base : Bank8 k} {w : Row} {m v : List Bool} {z : Bool}
    {l t n A : ℕ} {τ ρ : ℕ → ℕ}
    (steps : ProductBlock.Steps (prod D) M x y l t) (hl : 0<l) (r : ℕ)
    (row : F3ShiftRow.Return (Front.site D) P base w n m z v τ)
    (paid : Marks ρ (t+1+(r+(τ n+1))) A) :
    ∃ σ : ℕ → ℕ, σ 0 = ρ 0 ∧ Marks σ (l+(r+(n+1))) (17*A) ∧
      (∀ i<l, ∃ j≤t, σ i = ρ j ∧ ∃ a, ProductBlock.Steps (prod D) M x a i j) ∧
      (∀ i≤r, σ (l+i) = ρ (t+1+i)) ∧
      (∀ i≤n, σ (l+(r+i)) = ρ (t+1+(r+τ i))) ∧
      σ (l+(r+(n+1))) = ρ (t+1+(r+(τ n+1))) ∧
      0 < σ (l+(r+(n+1))) - σ (l+(r+n)) ∧
      σ (l+(r+(n+1))) - σ (l+(r+n)) ≤ A := by
  have left : Marks ρ (t+1) A := ⟨fun i hi => paid.step i (by omega)⟩
  obtain ⟨f,first,mid,a,b⟩ := charged steps hl left
  let tail (i) := ρ (t+1+i)
  have right : Marks tail (r+(τ n+1)) A := by
    constructor
    intro i hi
    unfold tail
    rw [← Nat.add_assoc]
    exact paid.step _ (by omega)
  let g := tail ∘ Load.atInstruction r n τ
  obtain ⟨baseEq,mark,before,after,last,lo,hi⟩ := Load.absolute r row right
  let σ (i) := if i < l then f i else g (i-l)
  have pre (i) (h : i ≤ l) : σ i = f i := by
    rcases h.eq_or_lt with e|e
    · rw [e]
      simp only [σ,lt_self_iff_false,if_false,Nat.sub_self,mid]
      simpa only [tail,Nat.add_zero] using baseEq
    · simp [σ,e]
  have post (i) : σ (l+i) = g i := by simp [σ]
  refine ⟨σ,(pre 0 hl.le).trans first,⟨?_⟩,?_,fun i e => (post i).trans (before i e),
    fun i e => (post _).trans (after i e),(post _).trans last,?_,?_⟩
  · intro i ii
    by_cases e : i<l
    · rw [pre i e.le,pre (i+1) e]
      exact a.step i e
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt e)
    rw [post,Nat.add_assoc,post]
    have h : g j < g (j+1) ∧ g (j+1) ≤ g j + 12*A := mark.step j (by omega)
    omega
  · intro i ii
    rw [pre i ii.le]
    exact b i ii
  · rw [post,post]; exact lo
  · rw [post,post]; exact hi

theorem earlier (P : Host D) {i : Fin (q D)}
    (low : i.val < D+23 ∨ D+9964 ≤ i.val) :
    (tagged P).code i = P.code i := by
  have sep : i ≠ (prod D).pc .out := by
    intro e
    have : i.val = D+23+(FrontSpace.mulIndex .out).val := congrArg Fin.val e
    omega
  funext h
  simp [tagged,sep]

theorem initial {P : Host D} {x : ℕ → Config (q D) 4 k} {n : ℕ}
    (path : ParallelStore.Walk P x n) (inside : ∀ i<n, (x i).pc.val < D) :
    ParallelStore.Walk (Front.stage (Front.back (Load.attach (tagged P)))) x n := by
  refine Load.initial ?_ inside
  intro i hi
  obtain ⟨st,live⟩ := path i hi
  have := inside i hi
  have eq := earlier P (i:=(x i).pc) (.inl (by omega))
  constructor
  · rw [← st,ParallelStore.apply_next,ParallelStore.apply_next,eq]
  · simpa only [C7R6StackTable.halted,C7R6StackTable.instruction,
      ParallelStore.Table.control,eq] using live

theorem continuation (P : Host D) (A : Aux D) (s : Bool) :
    (table P A).code (Front.headPC D s) = P.code (Front.headPC D s) := by
  refine (Load.continuation (tagged P) A s).trans (earlier P (.inr ?_))
  change D+9964 ≤ D+9964+(if s then 1 else 0)
  omega

end
end Coconut.ExecutedPrice.RealClock.Dual

namespace Coconut.F3CoefficientRun.Commit
open FrontSpace (J E embed regs tmp intervals)
open FiniteCircuit hiding encode
open Install (Bank Outside)
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

variable {p : ℕ} {l : Bank p} {e i : Fin p}

/-- These are exactly the unmodified local groups. Control rows
installed by a router can use any of the untouched coordinates. -/
def localRows (l : Bank p) (e : Fin p) : List (Groups.Group p 6) :=
  [Release.arm l] ++ Rescale.groups l ++ Recode.groups l ++ Restore.groups l ++ groups l e

theorem fixed_row (lane : i = l 0 ∨ Outside l i)
    (ne : i ≠ e) (g : Groups.Group p 6) (mem : g ∈ localRows l e) :
    g.A i = basis i ∧ g.D i = 0 := by
  have avoid (j : Fin 14) (nz : j ≠ 0) : i ≠ l j := by
    rcases lane with rfl | ext
    · exact l.injective.ne nz.symm
    exact (ext j).symm
  have skip : ¬ Install.scratch l i := by
    rintro ⟨j,lo,hi,eq⟩
    exact avoid j (by omega) eq.symm
  have tag (a : F4PopTagGroup.Layout p) (z : i ≠ a.zero) (o : i ≠ a.one) :
      (F4PopTagGroup.gate a).A i = basis i ∧ (F4PopTagGroup.gate a).D i = 0 := by
    constructor
    · funext j
      simp [F4PopTagGroup.gate,z,o,basis,eq_comm]
    · funext j
      simp [F4PopTagGroup.gate,z,o]
  have gate₁ := tag (Install.mark l) (avoid 5 (by decide)) (avoid 6 (by decide))
  have gate₂ := tag (Install.raw l) (avoid 7 (by decide)) (avoid 8 (by decide))
  have gate₃ := tag (Install.rev l) (avoid 9 (by decide)) (avoid 10 (by decide))
  have gate₄ := tag (Restore.src l) (avoid 5 (by decide)) (avoid 6 (by decide))
  have gate₅ := tag (Restore.dst l) (avoid 7 (by decide)) (avoid 8 (by decide))
  simp only [localRows,List.mem_append,Rescale.groups,Recode.groups,
    Restore.groups,groups,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first
    | exact gate₁
    | exact gate₂
    | exact gate₃
    | exact gate₄
    | exact gate₅
    | simp [Release.arm,Release.reset,Rescale.write,Recode.complement,Recode.write,
        Restore.turn,Install.probe,last,Install.move,skip,ne,
        avoid 1 (by decide),avoid 2 (by decide),avoid 3 (by decide),avoid 4 (by decide),
        avoid 5 (by decide),avoid 6 (by decide),avoid 7 (by decide),avoid 8 (by decide),
        avoid 9 (by decide),avoid 10 (by decide),avoid 11 (by decide),avoid 12 (by decide),
        avoid 13 (by decide)]

theorem all_prefix (lane : i=l 0 ∨ Outside l i) (ne : i ≠ e)
    (gs : List (Groups.Group p 6)) (src : ∀ g ∈ gs, g ∈ localRows l e)
    (v : Vec p) (j : ℕ) : Groups.run (gs.take j) v i = v i := by
  induction gs generalizing j v with
  | nil => simp [Groups.run]
  | cons a gs ih =>
    cases j with
    | zero => rfl
    | succ j =>
      have tail : ∀ g ∈ gs, g ∈ localRows l e := fun g hg => src g (List.mem_cons_of_mem _ hg)
      have step := ih tail (Groups.eval a v) j
      refine step.trans ?_
      obtain ⟨ha,hd⟩ := fixed_row lane ne a (src a List.mem_cons_self)
      change dot (a.A i) v + dot (a.D i) _ = _
      simp [ha,hd]

variable {C D a N : ℕ} (fit : C+2+(602+J D a) ≤ N)

theorem protection (gs : List (Groups.Group N 6))
    (src : ∀ g ∈ gs, g ∈ localRows (bank fit) (flag fit)) (v : Vec N) (j : ℕ) :
    let y := Groups.run (gs.take j) v
    let carrier := FrontSpace.reg fit C7R6StackTable.carrier
    y carrier = v carrier ∧
    (∀ r : Fin 64, r.val < 63 → y (embed fit (tmp D a r)) = v (embed fit (tmp D a r))) ∧
    ∀ i : Fin N, i.val < C+31 ∨ E C D a ≤ i.val → y i = v i := by
  intro y carrier
  have off := (location fit).2
  refine ⟨all_prefix (.inl (rfl : bank fit 0 = bank fit 0)) (off 0) gs src v j,?_,?_⟩
  · intro r lt
    have h : Outside (bank fit) (embed fit (tmp D a r)) := by
      intro u eq
      have gap := (intervals fit ⟨0,by unfold FrontSpace.R;omega⟩
        (PackedExit.coord (FrontSpace.exit D) u) r).2.2.1
      exact gap.ne (congrArg Fin.val eq)
    refine all_prefix (.inr h) ?_ gs src v j
    intro eq
    have e : r = 63 := (tmp D a).injective ((embed fit).injective eq)
    omega
  · intro u hu
    have away (b : Fin (J D a)) : embed fit b ≠ u := by
      intro eq
      have h : C+31+b.val = u.val := congrArg Fin.val eq
      unfold E at hu
      omega
    exact all_prefix (.inr (fun r => away (regs D a (PackedExit.bank (FrontSpace.exit D) r))))
      (away (tmp D a 63)).symm gs src v j

end
end Coconut.F3CoefficientRun.Commit

namespace Coconut.ExecutedPrice.RealClock.Scan

/-! Product table controller. Only labels and the heads of twelve stacks
are inspected. The node tape stays in D.3's output lane. The product
tape stays in productInit's lane, including after a reverse sweep.
The two endpoints of an arithmetic cell are distinct: dispatch goes
to ProductBlock.first .ca and the unsigned return enters .write. -/
open F3CoefficientRun
open F3CoefficientRun.FrontSpace (Host Aux q k prod)
open F4EncodedPopGate (glyph)
open ParallelStore (Bank RuleX Edit Short)
open C7R6StackTable (Config halted)
open Inlet (Tape)
open ProductCell (Word)
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
variable {D : ℕ}

set_option backward.isDefEq.respectTransparency false in
inductive Lane where
  | src | arch | tab | a | x | low | old | out | dst | last | kind | sign
  deriving DecidableEq, Fintype

def port : Lane ↪ Fin k where
  toFun
    | .src => 9 | .arch => 110 | .tab => 169
    | .a => 89 | .x => 90 | .low => 91 | .old => 92 | .out => 93
    | .dst => 111 | .last => 112 | .kind => 103 | .sign => 104
  inj' := by intro i j e; cases i <;> cases j <;> first | rfl | contradiction

set_option backward.isDefEq.respectTransparency false in
inductive Tag where
  | openRow | take | read | write | emit | rewind | send | ready | release | restore
  deriving DecidableEq, Fintype

def offset : Tag → ℕ
  | .openRow => 1 | .write => 10000
  | .take => 10010 | .read => 10011 | .emit => 10012 | .rewind => 10013
  | .send => 10014 | .ready => 10015 | .release => 10016 | .restore => 10017

theorem limits (t : Tag) :
    offset t = 1 ∨ offset t = 10000 ∨ 10010 ≤ offset t ∧ offset t ≤ 10017 := by
  cases t <;> decide

def pc (D : ℕ) : Tag ↪ Fin (q D) where
  toFun t := ⟨D+offset t,by have := limits t; unfold q; omega⟩
  inj' := by
    intro i j e
    have h : offset i = offset j := Nat.add_left_cancel (congrArg Fin.val e)
    cases i <;> cases j <;> first | rfl | contradiction

def exit (D : ℕ) : Fin (q D) := ⟨D+10008,by unfold q; omega⟩
def enter (D : ℕ) := (prod D).pc (ProductBlock.first .ca)

inductive Action where
  | stay | clear | copy (l : Lane) | pop | push (g : Fin 4)

abbrev Ops := Lane → Action
abbrev Local := Lane → Tape
abbrev Heads := Lane → Option (Fin 4)

def act (l : Lane) : Action → Edit 4 k
  | .stay => ⟨[],.copy (port l)⟩
  | .clear => ⟨[],.empty⟩
  | .copy j => ⟨[],.copy (port j)⟩
  | .pop => ⟨[],.tail (port l)⟩
  | .push g => ⟨[g],.copy (port l)⟩

def applyAt (b : Local) (l : Lane) : Action → Tape
  | .stay => b l
  | .clear => []
  | .copy j => b j
  | .pop => (b l).tail
  | .push g => g::b l

def command (D : ℕ) (h : Heads) : Tag → Fin (q D) × Ops
  | .openRow =>
    match h .src with
    | none => (pc D .restore, fun _ => .stay)
    | some g => (pc D .take, fun | .src => .pop | .arch => .push g | _ => .stay)
  | .take =>
    let g := (h .src).getD 3
    if g.val < 2 then
      (pc D .take, fun | .src => .pop | .arch => .push g | .a => .push (glyph (h .x).isNone)
                       | .x => .push g | _ => .stay)
    else (pc D .read, fun | .src => .pop | .arch => .push g | _ => .stay)
  | .read =>
    match h .tab with
    | none => (enter D,fun | .last => .push 1 | .kind | .sign => .push 0 | _ => .stay)
    | some g =>
      if g = 2 then (enter D,fun | .tab => .pop | .kind | .sign => .push 0 | _ => .stay)
      else (pc D .read, fun | .tab => .pop | .low => .push g | _ => .stay)
  | .write => (pc D .emit,fun | .dst => .push 2 | _ => .stay)
  | .emit =>
    match h .out with
    | some g => (pc D .emit,fun | .out => .pop | .dst => .push g | _ => .stay)
    | none =>
      if (h .last).isSome then (pc D .rewind,fun | .last => .pop | _ => .stay)
      else (pc D .read,fun | .low => .clear | .old => .copy .low | _ => .stay)
  | .rewind =>
    match h .dst with
    | none => (pc D .ready,fun _ => .stay)
    | some g =>
      if g = 2 then (pc D .send,fun | .dst => .pop | .tab => .push 2 | _ => .stay)
      else (pc D .rewind,fun | .dst => .pop | .low => .push g | _ => .stay)
  | .send =>
    match h .low with
    | none => (pc D .rewind,fun _ => .stay)
    | some g => (pc D .send,fun | .low => .pop | .tab => .push g | _ => .stay)
  | .ready => (pc D .release,fun _ => .stay)
  | .release =>
    if (h .a).isSome then (pc D .release,fun | .a | .x => .pop | _ => .stay)
    else (pc D .openRow,fun _ => .stay)
  | .restore =>
    match h .arch with
    | none => (exit D,fun _ => .stay)
    | some g => (pc D .restore,fun | .src => .push g | .arch => .pop | _ => .stay)

def edits (o : Ops) : Fin k → Edit 4 k :=
  Function.extend port (fun l => act l (o l)) (fun i => ⟨[],.copy i⟩)

def rule (D : ℕ) (t : Tag) (h : Fin k → Option (Fin 4)) : RuleX (q D) 4 k :=
  let c := command D (h ∘ port) t
  ⟨c.1, edits c.2⟩

def attach (P : Host D) : Host D where
  code := Function.extend (pc D) (fun t h => some (rule D t h)) P.code

def Installed (P : Host D) := ∀ t h, P.code (pc D t) h = some (rule D t h)

def table (P : Host D) (A : Aux D) := Dual.table (attach P) A

theorem outside (P : Host D) (i : Fin (q D)) (off : ∀ t, pc D t ≠ i) :
    (attach P).code i = P.code i := by
  have hn : ¬ ∃ t, pc D t=i := by rintro ⟨t,h⟩; exact off t h
  simp only [attach,Function.extend_apply' _ _ _ hn]

theorem installed (P : Host D) (A : Aux D) : Installed (table P A) := by
  intro t h
  let i := pc D t
  have f : i.val = D+offset t := rfl
  have lt := limits t
  have a : ¬FrontSpace.reading D i := fun r => by
    have := (FrontSpace.ranges i).1 r
    omega
  have b : ¬ProductBlock.inside (prod D) i := fun r => by
    have := (FrontSpace.ranges i).2 r
    omega
  have c : i ≠ (FrontSpace.entry D).tag false := by
    intro e
    have : i.val=D := congrArg Fin.val e
    omega
  have d : i ≠ (prod D).pc .out := by
    intro e
    have : i.val=D+23+(FrontSpace.mulIndex .out).val := congrArg Fin.val e
    omega
  let B := Dual.tagged (attach P)
  let U := Load.attach B
  have save : (Front.stage (Front.back U)).code i = (Front.back U).code i := by
    apply F3ShiftRow.untouched
    intro j he
    have : D+2^24+j.val=i.val := congrArg Fin.val he
    omega
  have load : U.code i = B.code i := by
    have hn : ¬ ∃ j, Load.pc D j=i := by
      rintro ⟨j,e⟩
      have := Load.bounds D j
      rw [e] at this
      omega
    simp only [U,Load.attach,Function.extend_apply' _ _ _ hn]
  change (FrontSpace.mount (Front.stage (Front.back U)) A).code i h = _
  rw [FrontSpace.others _ _ _ c a b,save,Front.back_low _ (by omega),load]
  simp only [B,Dual.tagged,d,false_and,if_false,i,attach,(pc D).injective.extend_apply]

theorem short {P : Host D} {H : ℕ} (old : Short P H) (A : Aux D) :
    Short (table P A) (max 2 H) := by
  suffices short : Short (attach P) (max 1 H) by
    simpa only [table,show max 2 (max 1 H) = max 2 H by omega] using Dual.short short A
  intro b i
  by_cases hit : ∃ t, pc D t = b.1
  · obtain ⟨t,ht⟩ := hit
    simp only [ParallelStore.edit,ParallelStore.decode,← ht,attach,
      (pc D).injective.extend_apply,rule]
    apply le_trans _ (le_max_left _ _)
    suffices bound : ∀ o, ((edits o i).1).length ≤ 1 from bound _
    intro o
    by_cases yes : ∃ l, port l = i
    · obtain ⟨l,rfl⟩ := yes
      simp only [edits,port.injective.extend_apply]
      cases o l <;> simp [act]
    simp only [edits,Function.extend_apply' _ _ _ yes]
    exact Nat.zero_le _
  · have off : (attach P).code b.1 = P.code b.1 := by
      simp only [attach,Function.extend_apply' _ _ _ hit]
    simpa only [ParallelStore.edit,ParallelStore.decode,off] using
      (old b i).trans (le_max_right 1 H)

def file (b : Bank 4 k) (v : Local) : Bank 4 k := Function.extend port v b

theorem at_port (b : Bank 4 k) (v : Local) (l : Lane) :
    file b v (port l) = v l := port.injective.extend_apply _ _ _

theorem away (b : Bank 4 k) (v : Local) {i : Fin k}
    (off : ∀ l, port l ≠ i) : file b v i = b i :=
  by
    have hn : ¬ ∃ j, port j=i := by rintro ⟨j,h⟩; exact off j h
    simp only [file,Function.extend_apply' _ _ _ hn]

def pos (b : Bank 4 k) (j : Fin (q D)) (v : Local) : Config (q D) 4 k :=
  ⟨j,file b v⟩

def heads (v : Local) : Heads := fun l => (v l).head?

theorem update (b : Bank 4 k) (v w : Local) (o : Ops)
    (eff : ∀ i, applyAt v i (o i) = w i) :
    (fun i => (edits o i).read (file b v)) = file b w := by
  funext i
  by_cases e : ∃ l, port l = i
  · obtain ⟨l,rfl⟩ := e
    rw [at_port,← eff]
    simp only [edits,port.injective.extend_apply]
    cases o l <;> simp [act,Edit.read,ParallelStore.Origin.read,at_port,applyAt]
  have off : ∀ l, port l ≠ i := fun l h => e ⟨l,h⟩
  simp only [edits,Function.extend_apply' _ _ _ e,Edit.read,ParallelStore.Origin.read,
    List.nil_append,away _ _ off]

variable {P : Host D} {b : Bank 4 k}
abbrev Cfg (D : ℕ) := Config (q D) 4 k

structure Run (P : Host D) (x y : Cfg D) (n : ℕ) : Prop where
  last : (ParallelStore.next P)^[n] x = y
  live : ∀ j<n, ((ParallelStore.next P)^[j] x).pc ∈ Set.range (pc D) ∧
    ¬halted P.control ((ParallelStore.next P)^[j] x)
  save : ∀ j≤n, ∀ i, (∀ l, port l ≠ i) →
    ((ParallelStore.next P)^[j] x).stacks i = x.stacks i

theorem Run.join {x y z : Cfg D} {m n : ℕ} (g : Run P x y m) (f : Run P y z n) :
    Run P x z (m+n) := by
  have eq (i : ℕ) : (ParallelStore.next P)^[m+i] x = (ParallelStore.next P)^[i] y := by
    rw [Nat.add_comm,Function.iterate_add_apply,g.last]
  refine ⟨(eq _).trans f.last,?_,?_⟩
  · intro i hi
    by_cases h : i<m
    · exact g.live i h
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
    rw [eq]
    exact f.live a (by omega)
  · intro i hi r off
    by_cases h : i≤m
    · exact g.save i h r off
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (by omega : m ≤ i)
    rw [eq]
    have keep := g.save m le_rfl r off
    rw [g.last] at keep
    exact (f.save a (by omega) r off).trans keep

theorem issue (ins : Installed P) (t : Tag) (v : Local) (r : Fin (q D)) (w : Local)
    (cmd : (command D (heads v) t).1 = r)
    (eff : ∀ i, applyAt v i ((command D (heads v) t).2 i) = w i) :
    Run P (pos b (pc D t) v) (pos b r w) 1 := by
  have eye : ((fun i => (file b v i).head?) ∘ port) = heads v := by
    funext i
    exact congrArg List.head? (at_port b v i)
  obtain ⟨st,live,_⟩ := ParallelStore.write_at (b:=file b v)
    (ins t (fun i => (file b v i).head?))
  simp only [rule,eye,cmd] at st
  rw [update b v w _ eff] at st
  refine ⟨st,?_,?_⟩
  · intro j h
    obtain rfl : j=0 := by omega
    exact ⟨⟨t,rfl⟩,live⟩
  · intro j h i off
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
    · rfl
    rw [Function.iterate_one,show ParallelStore.next P (pos b (pc D t) v) = pos b r w from st]
    exact (away b w off).trans (away b v off).symm

theorem Run.physical {x y : Cfg D} {n : ℕ} (s : Run P x y n) :
    let c := fun i => (ParallelStore.next P)^[i] x
    ParallelStore.Walk P c n ∧ (ParallelStore.steps P n).length = 3*n ∧
    Groups.run (ParallelStore.steps P n) (C7R6StackTable.pack x 0) =
      C7R6StackTable.pack y 0 ∧
    ∀ i<n, (c i).pc ≠ enter D ∧ (c i).pc ≠ exit D ∧ (c i).pc.val ≠ D+2 ∧
      (c i).pc.val ≠ D+3 := by
  intro c
  have go : ParallelStore.Walk P c n := fun i h =>
    ⟨(Function.iterate_succ_apply' _ _ _).symm,(s.live i h).2⟩
  refine ⟨go,ParallelStore.length _ _,(ParallelStore.physical go).1.trans
    (congrArg (fun u => C7R6StackTable.pack u 0) s.last),?_⟩
  intro i hi
  obtain ⟨t,ht⟩ := (s.live i hi).1
  have h : (c i).pc.val=D+offset t := congrArg Fin.val ht.symm
  have := limits t
  refine ⟨?_,?_,by omega,by omega⟩
  · intro e
    have : (c i).pc.val=D+23+(FrontSpace.mulIndex (ProductBlock.first .ca)).val :=
      congrArg Fin.val e
    omega
  · intro e
    have : (c i).pc.val=D+10008 := congrArg Fin.val e
    omega

/-- The caller encodes list spines verbatim. In particular the empty
coefficient is represented by a separator, not by a digit. -/
def row (src arch : Tape) (tab : ProductSweep.Tape) (a x low old out : Word)
    (dst : ProductSweep.Tape) (last busy : Bool) : Local
  | .src => src | .arch => arch | .tab => tab.map ProductInit.cell
  | .a => a.map glyph | .x => x.map glyph | .low => low.map glyph
  | .old => old.map glyph | .out => out.map glyph | .dst => dst.map ProductInit.cell
  | .last => if last then [1] else []
  | .kind | .sign => if busy then [0] else []

def plain (src arch : Tape) (tab : ProductSweep.Tape) (a x : Word) :=
  row src arch tab a x [] [] [] [] false false

def call (src arch : Tape) (tab dst : ProductSweep.Tape) (last : Bool) (a x low old : Word) :=
  row src arch tab a x low old [] dst last true

def back (src arch : Tape) (tab dst : ProductSweep.Tape) (last : Bool) (a x low out : Word) :=
  row src arch tab a x low [] out dst last false

def read (src arch : Tape) (tab dst : ProductSweep.Tape) (a x low old : Word) :=
  row src arch tab a x low old [] dst false false

def rev (src arch : Tape) (tab dst : ProductSweep.Tape) (a x tmp : Word) :=
  row src arch tab a x tmp [] [] dst false false

variable (b : Bank 4 k)

def sweep (D : ℕ) (src arch : Tape) : ProductSweep.State → Cfg D
  | .read a x old t low u => pos b (pc D .read) (read src arch t u a x low old)
  | .cell last t u (.copyA x v) =>
    pos b (enter D) (call src arch t u last (v.stk .out) x (v.stk .save) (v.stk .keep))
  | .cell last t u (.add a x low (.done false w)) =>
    pos b (pc D .write) (back src arch t u last a x low w)
  | .emit last a x low t u w => pos b (pc D .emit) (back src arch t u last a x low w)
  | .rewind a x t y u => pos b (pc D .rewind) (rev src arch u t a x y)
  | .send a x t y u => pos b (pc D .send) (rev src arch u t a x y)
  | .ready a x u => pos b (pc D .ready) (plain src arch u a x)
  | _ => ⟨exit D,b⟩

def state (D : ℕ) : ProductPass.PC → Cfg D
  | .openRow src arch t => pos b (pc D .openRow) (plain src arch t [] [])
  | .take src arch t a x => pos b (pc D .take) (plain src arch t a x)
  | .sweep src arch u => sweep b D src arch u
  | .release src arch t a x => pos b (pc D .release) (plain src arch t a x)
  | .restore src arch t => pos b (pc D .restore) (plain src arch t [] [])
  | .done src t => pos b (exit D) (plain src [] t [] [])
  | .fault => ⟨exit D,b⟩

/-- Opaque arithmetic instructions are excluded until the unsigned
return. The caller never reads a partial multiplication state. -/
def outer : ProductSweep.State → Prop
  | .cell _ _ _ (.add _ _ _ (.done false _)) => True
  | .cell .. => False
  | _ => True

theorem on_return (ins : Installed P) (src arch : Tape) (t u : ProductSweep.Tape)
    (last : Bool) (a x low w : Word) :
    Run P (pos b (pc D .write) (back src arch t u last a x low w))
      (pos b (pc D .emit) (back src arch t (none::u) last a x low w)) 1 :=
  issue ins _ _ _ _ rfl (by intro i; cases i <;> rfl)

theorem sweep_step (ins : Installed P) (src arch : Tape)
    {u v : ProductSweep.State} (st : ProductSweep.step u = .tick v)
    (ok : v ≠ .fault) (ext : outer u) :
    Run P (sweep b D src arch u) (sweep b D src arch v) 1 := by
  cases u with
  | read a x old t low dst =>
    cases t with
    | nil =>
      cases st
      exact issue ins _ _ _ _ rfl (by intro i; cases i <;> rfl)
    | cons g t =>
      cases g with
      | none =>
        cases st
        exact issue ins _ _ _ _ rfl (by intro i; cases i <;> rfl)
      | some g =>
        cases st
        cases g <;> exact issue ins _ _ _ _ rfl (by intro i; cases i <;> rfl)
  | cell last t dst c =>
    cases c <;> try contradiction
    rename_i a x low u
    cases u <;> try contradiction
    rename_i z w
    cases z <;> try contradiction
    cases st
    exact on_return b ins src arch t dst last a x low w
  | emit last a x low t dst w =>
    cases w with
    | cons g w =>
      cases last <;> cases low <;> cases t <;> cases st <;>
        exact issue ins _ _ _ _ rfl (by intro i; cases i <;> rfl)
    | nil =>
      cases last
      · cases st
        exact issue ins _ _ _ _ rfl (by intro i; cases i <;> rfl)
      cases low <;> cases t <;> cases st <;> try contradiction
      exact issue ins _ _ _ _ rfl (by intro i; cases i <;> rfl)
  | rewind a x t y dst =>
    cases t with
    | nil =>
      cases y <;> cases st <;> try contradiction
      exact issue ins _ _ _ _ rfl (by intro i; cases i <;> rfl)
    | cons g t =>
      cases g with
      | none =>
        cases st
        exact issue ins _ _ _ _ rfl (by intro i; cases i <;> rfl)
      | some g =>
        cases st
        cases g <;> exact issue ins _ _ _ _ rfl (by intro i; cases i <;> rfl)
  | send a x t y dst =>
    cases y <;> cases st <;> exact issue ins _ _ _ _ rfl (by intro i; cases i <;> rfl)
  | ready => contradiction
  | fault => cases st; contradiction

open F4ReciprocalBitStream (frame recordBit)
open ProductSweep (tape record)

theorem scan (ins : Installed P) (src arch : Tape) (tab : ProductSweep.Tape)
    (u a x : Word) (hx : x ≠ []) :
    Run P (state b D (.take (Inlet.stream u src) arch tab a x))
      (state b D (.sweep src (3::(u.reverse.map recordBit ++ arch))
        (ProductSweep.start (List.replicate u.length false ++ a) (u.reverse ++ x) tab)))
      (u.length+1) := by
  induction u generalizing arch a x with
  | nil =>
    simp only [List.length_nil,List.replicate_zero,List.nil_append,List.reverse_nil,
      List.map_nil]
    exact issue ins _ _ _ _ rfl (by intro i; cases i <;> rfl)
  | cons g u ih =>
    have step : Run P (state b D (.take (Inlet.stream (g::u) src) arch tab a x))
        (state b D (.take (Inlet.stream u src) (recordBit g::arch) tab (false::a) (g::x))) 1 := by
      cases x with
      | nil => contradiction
      | cons a x => cases g <;> exact issue ins _ _ _ _ rfl (by intro i; cases i <;> rfl)
    have both := step.join (ih (recordBit g::arch) (false::a) (g::x) (by simp))
    rw [List.reverse_cons,List.map_append,List.map_singleton,List.append_assoc,
      List.append_assoc,List.singleton_append,List.singleton_append,List.length_cons,
      List.replicate_add,List.append_assoc,List.replicate_one,List.singleton_append]
    rw [Nat.add_comm 1] at both
    exact both

theorem open_frame (ins : Installed P) (src arch : Tape) (tab : ProductSweep.Tape)
    (x : Word) (f : ℕ) (len : x.length=f+1) :
    Run P (state b D (.openRow (frame x.reverse ++ src) arch tab))
      (state b D (.sweep src ((frame x.reverse).reverse ++ arch)
        (ProductSweep.start (RecordRun.power f).reverse x tab))) (x.length+2) := by
  obtain ⟨d,t,e⟩ : ∃ d t, x.reverse = d::t := by
    cases he : x.reverse with
    | nil => have := congrArg List.length he; simp [len] at this
    | cons d t => exact ⟨d,t,rfl⟩
  have hx : x = t.reverse ++ [d] := by simpa using congrArg List.reverse e
  have l : t.length = f := by rw [hx] at len; simpa using len
  have go := scan b ins src (recordBit d::2::arch) tab t [true] [d] (by simp)
  rw [l,← hx] at go
  rw [e,len]
  have one : Run P (state b D (.openRow (frame (d::t) ++ src) arch tab))
      (state b D (.take (Inlet.stream t src) (recordBit d::2::arch) tab [true] [d])) 2 := by
    have h : frame (d::t) ++ src = 2::recordBit d::Inlet.stream t src := by
      simp [frame,Inlet.stream]
    rw [h]
    have first : Run P (state b D (.openRow (2::recordBit d::Inlet.stream t src) arch tab))
        (state b D (.take (recordBit d::Inlet.stream t src) (2::arch) tab [] [])) 1 :=
      issue ins _ _ _ _ rfl (by intro i; cases i <;> rfl)
    refine first.join (n:=1) ?_
    cases d <;> exact issue ins _ _ _ _ rfl (by intro i; cases i <;> rfl)
  rw [Nat.add_comm _ 2]
  simpa [frame,RecordRun.power,List.append_assoc] using one.join go

theorem release (ins : Installed P) (src arch : Tape) (tab : ProductSweep.Tape)
    (a x : Word) (len : a.length=x.length) :
    Run P (state b D (.sweep src arch (.ready a x tab)))
      (state b D (.openRow src arch tab)) (x.length+2) := by
  have go (y z : Word) (h : y.length=z.length) :
      Run P (state b D (.release src arch tab y z))
        (state b D (.openRow src arch tab)) (z.length+1) := by
    induction y generalizing z with
    | nil => cases z with
      | nil => exact issue ins _ _ _ _ rfl (by intro i; cases i <;> rfl)
      | cons => simp at h
    | cons d y ih => cases z with
      | nil => simp at h
      | cons g z =>
        have p : Run P (state b D (.release src arch tab (d::y) (g::z)))
            (state b D (.release src arch tab y z)) 1 :=
          issue ins _ _ _ _ rfl (by intro i; cases i <;> rfl)
        exact (show 1+(z.length+1)=(g::z).length+1 by simp; omega) ▸
          p.join (ih z (by simpa using h))
  have step : Run P (state b D (.sweep src arch (.ready a x tab)))
      (state b D (.release src arch tab a x)) 1 :=
    issue ins _ _ _ _ rfl (by intro i; cases i <;> rfl)
  exact (show 1+(x.length+1)=x.length+2 by omega) ▸ step.join (go a x len)

theorem restore (ins : Installed P) (arch : Tape) (tab : ProductSweep.Tape) :
    Run P (state b D (.openRow [] arch tab)) (state b D (.done arch.reverse tab))
      (arch.length+2) := by
  have go (v t : Tape) :
      Run P (state b D (.restore t v tab)) (state b D (.done (v.reverse ++ t) tab))
        (v.length+1) := by
    induction v generalizing t with
    | nil => exact issue ins _ _ _ _ rfl (by intro i; cases i <;> rfl)
    | cons d u ih =>
      have p : Run P (state b D (.restore t (d::u) tab))
          (state b D (.restore (d::t) u tab)) 1 :=
        issue ins _ _ _ _ rfl (by intro i; cases i <;> rfl)
      rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
      rw [← show 1+(u.length+1)=u.length+1+1 by omega]
      exact p.join (ih _)
  have step : Run P (state b D (.openRow [] arch tab))
      (state b D (.restore [] arch tab)) 1 :=
    issue ins _ _ _ _ rfl (by intro i; cases i <;> rfl)
  simpa [Nat.add_comm 1] using step.join (go arch [])

/-- Every label below D is preserved as an entire function of the
stack heads, as required by the D.3 first-return program. -/
theorem earlier (P : Host D) (A : Aux D) (i : Fin (q D)) (h : i.val < D) :
    (table P A).code i = P.code i := by
  let B := Dual.tagged (attach P)
  let U := Load.attach B
  have eq : (Front.stage (Front.back U)).code i = (Front.back U).code i := by
    apply F3ShiftRow.untouched
    intro j he
    have : D+2^24+j.val=i.val := congrArg Fin.val he
    omega
  have ne : i ≠ (prod D).pc .out := by
    intro e
    have : i.val=D+23+(FrontSpace.mulIndex .out).val := congrArg Fin.val e
    omega
  change (FrontSpace.mount (Front.stage (Front.back U)) A).code i = _
  rw [FrontSpace.outside _ _ _ (.inl h),eq,Front.back_low _ (by omega),Load.keep _ (by omega)]
  have ee : B.code i = (attach P).code i := by
    funext j
    simp [B,Dual.tagged,ne]
  rw [ee]
  apply outside
  intro t e
  have : D+offset t=i.val := congrArg Fin.val e
  omega

theorem multiplier_out (P : Host D) (A : Aux D) (top : Fin k → Option (Fin 4))
    (quiet : top 125 = none) :
    (table P A).code ((prod D).pc .out) top = P.code ((prod D).pc .out) top := by
  refine (Dual.previous (attach P) A top quiet).trans (congrFun (outside P _ ?_) top)
  intro t e
  have : D+offset t = D+23+(FrontSpace.mulIndex .out).val := congrArg Fin.val e
  have := limits t
  omega

theorem intake (ins : Installed P) (src arch : Tape) (a x old u : Word)
    (t dst : ProductSweep.Tape) :
    Run P (sweep b D src arch (.read a x old (ProductSweep.record u t) [] dst))
      (pos b (enter D) (call src arch t dst false a x u old)) (u.length+1) := by
  have go (y r : Word) :
      Run P (sweep b D src arch (.read a x old (y.map some ++ none::t) r dst))
        (pos b (enter D) (call src arch t dst false a x (y.reverse ++ r) old)) (y.length+1) := by
    induction y generalizing r with
    | nil => exact issue ins _ _ _ _ rfl (by intro i; cases i <;> rfl)
    | cons g y ih =>
      have step : Run P (sweep b D src arch (.read a x old ((g::y).map some ++ none::t) r dst))
          (sweep b D src arch (.read a x old (y.map some ++ none::t) (g::r) dst)) 1 := by
        cases g <;> exact issue ins _ _ _ _ rfl (by intro i; cases i <;> rfl)
      rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
      rw [← show 1+(y.length+1)=y.length+1+1 by omega]
      exact step.join (ih _)
  simpa only [ProductSweep.record,List.reverse_reverse,List.length_reverse,List.append_nil] using go u.reverse []

def free (v : Bank 4 k) : Prop := ∀ i : Fin k, 89 ≤ i.val → i.val ≤ 125 → v i = []

theorem launch {u : Inlet.Port} {c : Cfg D}
    (del : PackedEntry.terminal (FrontSpace.entry D) c u) (blank : free c.stacks) :
    PackedEntry.placed (FrontSpace.entry D) c =
      state c.stacks D (.openRow u.nodes [] (tape [[true]])) := by
  have nodes : c.stacks (port .src) = u.nodes := del.2.2.1
  unfold PackedEntry.placed
  rw [state]
  unfold pos
  refine congrArg (C7R6StackTable.Config.mk (pc D .openRow)) ?_
  funext i
  change Function.update c.stacks (port .tab) ((tape [[true]]).map ProductInit.cell) i =
    file c.stacks (plain u.nodes [] (tape [[true]]) [] []) i
  by_cases on : ∃ l, port l = i
  · obtain ⟨l,rfl⟩ := on
    rw [at_port]
    by_cases e : l=.tab
    · subst l
      exact Function.update_self _ _ _
    rw [Function.update_of_ne (port.injective.ne e)]
    cases l <;> first | exact nodes | contradiction | exact blank _ (by decide) (by decide)
  have off : ∀ l, port l ≠ i := fun l h => on ⟨l,h⟩
  rw [away _ _ off,Function.update_of_ne (Ne.symm (off .tab))]

/-- The first factor may have zero high digits. Only its frame length
is used to generate the power of two. The initial coefficient 1 is
read from the placed table, never supplied separately. -/
theorem first (P : Host D) (A : Aux D) {u : Inlet.Port} {c : Cfg D}
    (del : PackedEntry.terminal (FrontSpace.entry D) c u) (blank : free c.stacks)
    (x : Word) (f : ℕ) (src : Tape) (len : x.length=f+1)
    (node : u.nodes = frame x.reverse ++ src) :
    let T := table P A
    let v := PackedEntry.placed (FrontSpace.entry D) c
    let y := pos c.stacks (enter D)
      (call src (frame x.reverse).reverse [] [] false (RecordRun.power f).reverse x [true] [])
    Run T v y (x.length+4) ∧ y.stacks 125=[] ∧ y.stacks 103=[0] ∧ y.stacks 104=[0] ∧
      y.stacks 8 = u.scale ∧ y.stacks 10 = u.weights ∧
      ∀ i : Fin k, 94 ≤ i.val → i.val ≤ 97 ∨ i.val = 102 ∨
        105 ≤ i.val ∧ i.val ≤ 109 → y.stacks i = [] := by
  intro T v y
  have ins := installed P A
  have h := open_frame c.stacks ins src [] (tape [[true]]) x f len
  rw [List.append_nil] at h
  have j := intake c.stacks ins src (frame x.reverse).reverse (RecordRun.power f).reverse
    x [] [true] [] []
  have path : Run T v y (x.length+4) := by
    unfold v
    rw [launch del blank,node]
    exact h.join j
  have off (i : Fin k) (skip : ∀ l, port l ≠ i) : y.stacks i = c.stacks i :=
    away c.stacks _ skip
  have quiet : y.stacks 125 = [] := (off 125 (by intro l; cases l <;> decide)).trans
    (blank 125 (by decide) (by decide))
  refine ⟨path,quiet,at_port _ _ .kind,at_port _ _ .sign,
    (off 8 (by intro l; cases l <;> decide)).trans del.2.1,
    (off 10 (by intro l; cases l <;> decide)).trans del.2.2.2,?_⟩
  intro i lo hi
  have ext : ∀ l, port l ≠ i := by
    intro l e
    rw [← e] at lo hi
    cases l <;> revert lo hi <;> decide
  exact (off i ext).trans (blank i (by omega) (by omega))

/-- The two accumulator returns still target the caller. The unsigned
cell alone has a continuation here. The sign and mode determine all
other continuations in the lower table. -/
theorem head (P : Host D) (A : Aux D) (z : Bool) :
    (table P A).code (Front.headPC D z) = P.code (Front.headPC D z) := by
  refine (Dual.continuation (attach P) A z).trans (outside P _ ?_)
  intro t e
  have h : D+offset t = D+9964+(if z then 1 else 0) := congrArg Fin.val e
  have := limits t
  split at h <;> omega

theorem retain (P : Host D) (A : Aux D) {i : Fin (q D)}
    (low : D+9998 ≤ i.val) (high : i.val < D+2^24)
    (off : ∀ t, pc D t ≠ i) : (table P A).code i = P.code i := by
  let B := Dual.tagged (attach P)
  let U := Load.attach B
  have eq : (Front.stage (Front.back U)).code i = (Front.back U).code i := by
    apply F3ShiftRow.untouched
    intro j he
    have : D+2^24+j.val=i.val := congrArg Fin.val he
    omega
  have ne : i ≠ (prod D).pc .out := by
    intro e
    have : i.val=D+23+(FrontSpace.mulIndex .out).val := congrArg Fin.val e
    omega
  have load : U.code i = B.code i := by
    have hn : ¬ ∃ j, Load.pc D j=i := by
      rintro ⟨j,e⟩
      have := Load.bounds D j
      rw [e] at this
      omega
    simp only [U,Load.attach,Function.extend_apply' _ _ _ hn]
  change (FrontSpace.mount (Front.stage (Front.back U)) A).code i = _
  rw [FrontSpace.outside _ _ _ (.inr (by omega)),eq,Front.back_low _ (by omega),load]
  have ee : B.code i = (attach P).code i := by
    funext j
    simp [B,Dual.tagged,ne]
  exact ee.trans (outside P i off)

theorem internal (P : Host D) (A : Aux D) {i : Fin (q D)}
    (low : D+10018 ≤ i.val) (high : i.val < D+2^24) :
    (table P A).code i = P.code i := by
  apply retain P A (by omega) high
  intro t he
  have h : D+offset t=i.val := congrArg Fin.val he
  have := limits t
  omega

theorem signed_return (P : Host D) (A : Aux D) {i : Fin (q D)}
    (low : D+10001 ≤ i.val) (high : i.val ≤ D+10009) :
    (table P A).code i = P.code i := by
  apply retain P A (by omega) (by omega)
  intro t he
  have h : D+offset t=i.val := congrArg Fin.val he
  have := limits t
  omega

/-- Starting at the received D.3 terminal, include the single initial
write, open the first frame and dispatch the arithmetic cell. No
portion of the preceding d instructions is executed a second time. -/
theorem received (P : Host D) (A : Aux D) {u : Inlet.Port} {c : Cfg D}
    (del : PackedEntry.terminal (FrontSpace.entry D) c u) (blank : free c.stacks)
    (x : Word) (f : ℕ) (src : Tape) (len : x.length=f+1)
    (node : u.nodes = frame x.reverse ++ src) :
    let T := table P A
    let y := pos c.stacks (enter D)
      (call src (frame x.reverse).reverse [] [] false (RecordRun.power f).reverse x [true] [])
    let steps := x.length+5
    let run := fun i => (ParallelStore.next T)^[i] c
    run 1 = PackedEntry.placed (FrontSpace.entry D) c ∧
    ParallelStore.Walk T run steps ∧ run steps = y ∧
    (ParallelStore.steps T steps).length = 3 + 3*(x.length+4) ∧
    Groups.run (ParallelStore.steps T steps) (C7R6StackTable.pack c 0) =
      C7R6StackTable.pack y 0 ∧
    ∀ i<steps, (run i).pc ≠ enter D ∧ (run i).pc.val ≠ D+2 ∧ (run i).pc.val ≠ D+3 := by
  intro T y steps run
  have path := (first P A del blank x f src len node).1
  let U := Front.stage (Front.back (Load.attach (Dual.tagged (attach P))))
  obtain ⟨init,live,_⟩ := FrontSpace.initial U A c del.1
  have eq (i : ℕ) : run (i+1) =
      (ParallelStore.next T)^[i] (PackedEntry.placed (FrontSpace.entry D) c) := by
    unfold run
    rw [Function.iterate_succ_apply]
    exact congrArg _ init
  have walk : ParallelStore.Walk T run steps := by
    intro i hi
    refine ⟨(Function.iterate_succ_apply' _ _ _).symm,?_⟩
    cases i with
    | zero => exact live
    | succ j =>
      rw [eq]
      exact (path.live j (Nat.lt_of_succ_lt_succ hi)).2
  have last : run steps = y := (eq _).trans path.last
  refine ⟨init,walk,last,by rw [ParallelStore.length]; unfold steps; omega,
    (ParallelStore.physical walk).1.trans (congrArg (fun u => C7R6StackTable.pack u 0) last),?_⟩
  rintro (_|i) hi
  · have h : (run 0).pc.val = D := congrArg Fin.val del.1
    refine ⟨?_,by omega,by omega⟩
    intro e
    have : (run 0).pc.val = D+23+(FrontSpace.mulIndex (ProductBlock.first .ca)).val :=
      congrArg Fin.val e
    omega
  · rw [eq]
    obtain ⟨ne,_,a,b'⟩ := path.physical.2.2.2 i (Nat.lt_of_succ_lt_succ hi)
    exact ⟨ne,a,b'⟩

end
end Coconut.ExecutedPrice.RealClock.Scan

/- SignedCuts by the Coconut project's second mathematical lead (Codex …47c8).
Package 24, checked by …7bed, incorporated by …af74. The source
F3SignedCuts.lean (SHA-256 2aced92c001d6ca8512e5a9d2879cfe9d2336a98ae8e6005d35d7163f829a43a)
already imports the first module of this file. -/

/-! Exact cuts in the given F.3 source walk. All widths in this file occur
only inside existence proofs. The table cannot see them. -/
namespace Coconut.F3CoefficientRun.SignedCuts
open Inlet (join)
open ProductCell (Word)
open NoPECoefficientDivisionTM2Writeback (Sym)
set_option maxHeartbeats 400000
set_option maxRecDepth 8192

variable {α β γ : Type} {F : α → Request α} {G : β → Request β}
    {H : γ → Request γ} {u v out : α} {n i : ℕ}

def Ended (F : α → Request α) (out : α) := ∀ w, F out ≠ .tick w

theorem cut (first : Walk F u i v) (all : Walk F u n out) (endp : Ended F out) :
    ∃ r, n = i + r ∧ Walk F v r out := by
  induction first generalizing n with
  | refl => exact ⟨_,(Nat.zero_add _).symm,all⟩
  | next e _ ih =>
    cases all with
    | refl => exact (endp _ e).elim
    | next a h =>
      cases Request.tick.inj (a.symm.trans e)
      obtain ⟨r,hr,t⟩ := ih h
      exact ⟨r,by omega,t⟩

def Sub (G : β → Request β) (F : α → Request α) (f : β → α) :=
  ∀ b c, G b = .tick c → F (f b) = .tick (f c)

theorem Sub.trans {g : γ → β} {f : β → α} (hg : Sub H G g) (hf : Sub G F f) :
    Sub H F (f ∘ g) :=
  fun _ _ x => hf _ _ (hg _ _ x)

theorem Sub.walk {f : β → α} (hf : Sub G F f) {a b : β} (w : Walk G a i b) :
    Walk F (f a) i (f b) := by
  induction w with
  | refl => exact .refl
  | next e _ ih => exact .next (hf _ _ e) ih

/-- Existence for any *actual* operands, including empty and padded words. -/
theorem signed (sh neg sign : Bool) (x old col : Word) :
    ∃ i s w, 0 < i ∧ Walk SignedCell.fetch
      (SignedCell.start sh neg sign x old (col.map Sym.digit)) i (.finish x (.ready s w)) := by
  obtain ⟨i,s,w,a,_⟩ := SignedCell.run sh neg sign x old col
    (f:=x.length) (b:=x.length+old.length+col.length) le_rfl (by omega) (by omega) (by omega)
  refine ⟨i,s,w,?_,a⟩
  cases i with
  | zero => unfold SignedCell.start at a; cases a
  | succ i => exact Nat.succ_pos i

section Q
open QuotientPass
/-- The current sign in .cell is the continuation sign. The jump
at the actual signed return is charged to exactly one source tick. -/
theorem quotient {f : PC → α} (hf : Sub fetch F f) (endp : Ended F out)
    {s neg sign : Bool} {x y col k : Word} {src rev : ProductSweep.Tape}
    (all : Walk F (f (.cell s k src rev
      (SignedCell.start true neg sign x y (col.map Sym.digit)))) n out) :
    ∃ i z w r, 0 < i ∧ n = i + 1 + r ∧
      Walk SignedCell.fetch (SignedCell.start true neg sign x y (col.map Sym.digit))
        i (.finish x (.ready z w)) ∧
      Walk F (f (.loop s z x w k src rev)) r out := by
  obtain ⟨i,z,w,hi,a⟩ := signed true neg sign x y col
  have block := join (QuotientPass.lift s k src rev a)
    (show Walk fetch _ 1 (.loop s z x w k src rev) from .next rfl .refl)
  obtain ⟨r,hr,g⟩ := cut (hf.walk block) all endp
  exact ⟨i,z,w,r,hi,hr,a,g⟩
end Q

section D
open DenominatorPass
/-- Every factor consumes exactly the two real signed calls on the same
outer clock. No lookup of the second cell of [true] is needed. -/
theorem denominator {f : PC → α} (hf : Sub fetch F f) (endp : Ended F out)
    {x y acc : Word} {z : Bool} {src rev : Inlet.Tape}
    (all : Walk F (f (.copy z src rev (NoPECoefficientFactorCopy.start x y acc))) n out) :
    ∃ i t d j s w r, 0 < i ∧ 0 < j ∧
      n = 3*x.length+4 + i + 1 + j + 1 + (d.length+1) + r ∧
      Walk SignedCell.fetch (SignedCell.start false true false [true] y (x.map Sym.digit))
        i (.finish [true] (.ready t d)) ∧
      Walk SignedCell.fetch (SignedCell.start false (xor z t) false d acc [])
        j (.finish d (.ready s w)) ∧
      Walk F (f (.next x s w src rev)) r out := by
  obtain ⟨i,t,d,hi,a⟩ := signed false true false [true] y x
  obtain ⟨j,s,w,hj,b⟩ := signed false (xor z t) false d acc []
  have diff := DenominatorPass.lift (PC.diff x z acc src rev)
    (by intro u v e; simp [fetch,e]) a
  have mul := DenominatorPass.lift (PC.mul x src rev)
    (by intro u v e; simp [fetch,e]) b
  have tail : Walk fetch (.diff x z acc src rev (.finish [true] (.ready t d)))
      (j+(d.length+1+1)+1) (.next x s w src rev) :=
    .next rfl (join mul (.next rfl (erase x s w src rev d)))
  have block := join (join (prepare x z acc y src rev) diff) tail
  obtain ⟨r,hr,g⟩ := cut (hf.walk block) all endp
  unfold NoPECoefficientFactorCopy.clock at hr
  exact ⟨i,t,d,j,s,w,r,hi,hj,by omega,a,b,g⟩
end D

section Real
theorem pair_end {v : α} {f : Factors} (eq : F out = .pair v f) : Ended F out :=
  by intro w; rw [eq]; simp

theorem close_end {v : α} (eq : F out = .close v) : Ended F out :=
  by intro w; rw [eq]; simp

open Inlet (Tape)

theorem qcall (s y : Word) (marks : List Sym) (ns ws q : Tape) :
    Sub QuotientPass.fetch QuotientRow.fetch (QuotientRow.PC.quotient s y marks ns ws q) :=
  by intro a b e; simp [QuotientRow.fetch,e]

theorem qrow (prior : Tape) :
    Sub QuotientRow.fetch RatioRow.fetch (RatioRow.PC.q prior) :=
  by intro a b e; simp [RatioRow.fetch,e]

theorem before (suffix : Tape) :
    Sub DenominatorPass.fetch DenominatorPass.step (DenominatorPass.Pair.before suffix) :=
  by intro a b e; simp [DenominatorPass.step,e]

theorem after (prior : Tape) :
    Sub DenominatorPass.fetch DenominatorPass.step (DenominatorPass.Pair.after prior) :=
  by intro a b e; simp [DenominatorPass.step,e]

theorem den (saved : RatioRow.Saved) :
    Sub DenominatorPass.step RatioRow.fetch (RatioRow.PC.d saved) :=
  by intro a b e; simp [RatioRow.fetch,e]

theorem row (len prec : Tape) :
    Sub RatioRow.fetch FactorLoop.fetch (FactorLoop.PC.ratio len prec) :=
  by intro a b e; simp [FactorLoop.fetch,e]

theorem supply (acc : Tape) :
    Sub FactorLoop.fetch Supply.fetch (Supply.PC.rows acc) :=
  by intro a b e; simp [Supply.fetch,e]

theorem identity (F : α → Request α) : Sub F F id := fun _ _ e => e

/-- In a successful outer run a self-loop cannot occur, including
a fault loop below any number of the actual wrappers. -/
theorem noLoop {f : β → α} (hf : Sub G F f) (endp : Ended F out)
    {b : β} (stuck : G b = .tick b) (all : Walk F (f b) n out) : False := by
  have e := hf _ _ stuck
  generalize f b = x at e all
  induction all with
  | refl => exact endp _ e
  | next h _ ih =>
    cases Request.tick.inj (h.symm.trans e)
    exact ih endp h

/-- Correctness on actual paths does not require a tail probe at 3.
The bad Reader.fault itself advances to Reader.fault under readRow. -/
theorem scaleTail {f : QuotientRow.PC → α} (hf : Sub QuotientRow.fetch F f)
    (endp : Ended F out) {q tail ns ws : Tape} {cells : ProductSweep.Tape} {s : Word}
    (all : Walk F (f (.readRow q cells (.scale (3::tail) ns ws s))) n out) :
    tail = [] := by
  by_contra ne
  have h : QuotientRow.fetch (.readRow q cells (.scale (3::tail) ns ws s)) =
      .tick (.readRow q cells .fault) := by
    simp [QuotientRow.fetch,Inlet.readStep,ne]
  obtain ⟨r,_,g⟩ := cut (hf.walk (show Walk QuotientRow.fetch _ 1 _ from .next h .refl)) all endp
  exact noLoop hf endp (b:=.readRow q cells .fault) rfl g

/-- The only successful return in the difference phase has the
complete singleton word, not just a leading 1. -/
theorem diffWord {f : DenominatorPass.PC → α} (hf : Sub DenominatorPass.fetch F f)
    (endp : Ended F out) {src rev : Tape} {x acc u w : Word} {z s : Bool}
    (all : Walk F (f (.diff x z acc src rev (.finish u (.ready s w)))) n out) :
    u = [true] := by
  by_contra ne
  have h : DenominatorPass.fetch (.diff x z acc src rev (.finish u (.ready s w))) =
      .tick .fault := by
    cases u with
    | nil => rfl
    | cons b t => cases b <;> cases t <;> first | rfl | exact (ne rfl).elim
  obtain ⟨r,_,g⟩ := cut (hf.walk (show Walk DenominatorPass.fetch _ 1 _ from .next h .refl)) all endp
  exact noLoop hf endp (b:=.fault) rfl g

/-- The three actual embeddings into Supply, before and after
the current node and in the quotient. -/
theorem before_supply (other : Tape) (save : RatioRow.Saved) (l p a : Tape) :
    Sub DenominatorPass.fetch Supply.fetch (fun v =>
      .rows a (.ratio l p (.d save (.before other v)))) :=
  ((before other).trans (den save)).trans ((row l p).trans (supply a))

theorem after_supply (other : Tape) (save : RatioRow.Saved) (l p a : Tape) :
    Sub DenominatorPass.fetch Supply.fetch (fun v =>
      .rows a (.ratio l p (.d save (.after other v)))) :=
  ((after other).trans (den save)).trans ((row l p).trans (supply a))

theorem quotient_supply (s y : Word) (marks : List Sym) (ns ws q prior l p a : Tape) :
    Sub QuotientPass.fetch Supply.fetch (fun v =>
      .rows a (.ratio l p (.q prior (.quotient s y marks ns ws q v)))) :=
  ((qcall s y marks ns ws q).trans (qrow prior)).trans ((row l p).trans (supply a))
end Real

end Coconut.F3CoefficientRun.SignedCuts
