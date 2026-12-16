import Coconut.F3PhysicalClock
import Coconut.G5SingleClock

/-! F.3–F.5, G.4–G.5 in the 145-page manuscript.

The table walk includes the transition to startRows. Its last timestamp
is the origin of the local coefficient delivery. The latter may use fewer
feedback rows than the logical walk. At the first physical commit the
transfer into CALL costs one row. The next two rows are ISSUE and SAVE.
All timestamps in this file are feedback indices, before adding the prompt.
-/
namespace Coconut.ExecutedPrice.RealClock.AfterTable
open F3CoefficientRun ReferenceLoaderCost ComputedMomentAccumulator
open D3MomentRecordTape (widthCoeff terminal)
open D3MomentRecordTape.Configured (Bank)
open D3MomentRecordTape.Configured.Routed (perRate)
open ParameterEvaluationPrecision (nodeBits weightBits)
open GeneratedLoaderMomentRecords (records)
open G5SharpLoadTime (Program coefficientMacros logN extra waitCount rootTerms rootBits)
open G5SingleClock (Front preWait capture throughCapture)
open G5FixedPrice (Paid Family)
open G2CaptureResidual (bits)
open DecodePrecisionSchedule (queryBits)
open F1ReturnToNextRequest (coefficientInteger magnitudeBits)

set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

/-- The loader enters the actual pin program once per invocation. -/
theorem with_loader {B d t : ℕ} (cost : d ≤ B*(1+t)) :
    1+d ≤ (B+1)*(1+t) := by
  rw [Nat.add_mul, one_mul]
  omega

/-- Use the strict unused suffix of the local delivery for the transfer.
The prefix may have length zero. No lower bound on its physical cost is needed. -/
theorem tail_bound {A k u t pad e : ℕ}
    (cut : k+u<t+pad) (prefixCost : e ≤ A*k) (pos : 1 ≤ A) :
    e+u+1 ≤ A*(t+pad) := by
  have h := Nat.mul_le_mul_left A (show k+(u+1) ≤ t+pad by omega)
  rw [Nat.mul_add] at h
  have h' := Nat.le_mul_of_pos_left (u+1) pos
  omega

/-- The positions are the last write, the packed call and the latched
output, in that order. The output row is the input of the transfer. -/
theorem last_row {A k u t pad j jCut jOut : ℕ}
    (cut : k+u<t+pad) (order : j ≤ jCut) (limit : jCut ≤ j+A*k)
    (latched : jOut=jCut+u) (pos : 1 ≤ A) :
    let v := (jCut-j)+u+1
    j+v=jOut+1 ∧ 0<v ∧ v ≤ A*(t+pad) := by
  exact ⟨by omega, by omega, tail_bound cut (by omega) pos⟩

noncomputable def timed (base : MomentTiming) (d : ℕ) (τ w : ℕ → ℕ)
    (v : ℕ) : MomentTiming :=
  { base with
    nodeWeight := d
    productInit := duration τ 0 1
    tableWrite := record τ 1 w
    syntheticAndRound := v }

/-- Each individual write still has the two endpoints of the original
write interval. There are no calls to τ beyond the last such interval. -/
theorem amounts {τ : ℕ → ℕ} {A n j₀ d i v : ℕ} (R : Records n) (w : ℕ → ℕ)
    (cut : τ 0=j₀+d) (h : Marks τ (1+i) A)
    (time : elapsed (tableWrites R.nodeBits (Array.ofFn R.nodes) w)=i)
    (base : MomentTiming) :
    let z := timed base d τ w v
    let table := elapsed (tableWrites R.nodeBits (Array.ofFn R.nodes) z.tableWrite)
    τ (1+i)+v=j₀+load n R z ∧
    0<z.productInit ∧ z.productInit ≤ A ∧ table ≤ A*i ∧
    τ 1=τ 0+z.productInit ∧ τ (1+i)=τ 1+table ∧
    (∀ l < updates R, let start := 1+offsetOf w l
      start+w l ≤ 1+i ∧ τ (start+w l)=τ start+z.tableWrite l ∧
      w l ≤ z.tableWrite l ∧ z.tableWrite l ≤ A*w l) := by
  obtain ⟨a,b,c⟩ := span h 0 1 (by omega)
  rw [Nat.zero_add] at a
  rw [Nat.mul_one] at c
  obtain ⟨g,_,l⟩ := span h 1 i le_rfl
  have sum := writes h 1 R w le_rfl time
  dsimp only [load,timed]
  rw [sum]
  exact ⟨by omega,b,c,l,a,g,local_charge R w h (s:=1) (i:=i) le_rfl time⟩

/-- Retain the original node and coefficient budgets, using the measured
time v between the end of the table walk and the beginning of CALL. -/
theorem bill {m p A B rate i t raw j₀ d v : ℕ} {eps K : ℚ} {τ : ℕ → ℕ}
    {a : Bank} {q : Inlet.Tape} {ts : List ℕ}
    (r : Fin (m+1)) (base : MomentTiming) (w : ℕ → ℕ)
    (seg : Resident.Segment p eps K (m+1) a q ts)
    (wid : widths p (m+1))
    (node : B * overhead p eps K * (2+perRate p eps K) ≤ rate)
    (coeff : 2*A*(512*(6*(widthCoeff p+17))^2) ≤ rate)
    (cut : τ 0=j₀+d) (fee : d ≤ B*(1+ts.sum)) :
    let n := m+1
    let R := records p eps K m
    let tail := t+padTicks (slots p n) raw
    let z := timed base d τ w v
    elapsed (tableWrites R.nodeBits (Array.ofFn R.nodes) w)=i →
    (∀ unit : ℕ, 512*(Supply.envelope p n (R.nodeBits+1)+1)^2 ≤ unit →
      i+tail ≤ macros R r * unit) →
    Marks τ (1+i) A → v ≤ A*tail →
    τ (1+i)+v=j₀+load n R z ∧
    z.nodeWeight ≤ n * (max (nodeBits p n) (weightBits p n)+1) * scan rate n ∧
    z.productInit + elapsed (tableWrites R.nodeBits (Array.ofFn R.nodes) z.tableWrite)
      + z.syntheticAndRound ≤ macros R r * (scan rate n * Nat.clog 2 (n+2)) := by
  intro n R tail z ht hw h hv
  obtain ⟨time,_,first,table,_⟩ := amounts (v:=v) R w cut h ht base
  refine ⟨time,direct (Nat.succ_pos m) ts seg.1 seg.2.1 node fee,?_⟩
  apply Variable.pay (Resident.split_price i t ts.sum (slots p n) raw).2
    (hw _ (covered wid)) first _ (Variable.paid_unit coeff)
  rw [Nat.mul_add]
  exact Nat.add_le_add table hv

/-- Join the measured end of CALL transfer to the first WAIT update and
the zero-based capture row. The position inequality is a consequence of
the outer prefix induction and is not used here. -/
theorem front {P : Program} {p j jCall n : ℕ} {R : Records n}
    (r : Fin n) (c : MomentTiming)
    (call : jCall=j+load n R c)
    (evalTime : c.nodeWeight ≤ n * (max (nodeBits p n) (weightBits p n)+1) *
      G5SharpLoadTime.scan P n)
    (coeffTime : c.productInit + elapsed (tableWrites R.nodeBits (Array.ofFn R.nodes) c.tableWrite)
      + c.syntheticAndRound ≤ coefficientMacros R.nodeBits R.nodes R.weightNumerators
        R.weightBits r * (G5SharpLoadTime.scan P n * logN n))
    (start : c.roundCounter=0)
    (prep : c.prepareQuery ≤
      ((waitCount p n+1)^2 + rootTerms p n * (rootBits p n+1)) * (P.rate*(n+2)^4) + extra P n)
    (wait : c.waitDoublings=waitCount p n) :
    Front P p R.nodeBits R.nodes R.weightNumerators R.weightBits r c ∧
    j + preWait R.nodeBits R.nodes c = jCall+c.prepareQuery ∧
    capture p R.nodeBits R.nodes j c = jCall+c.prepareQuery+(waitCount p n+1) ∧
    n+2+j+throughCapture R.nodeBits R.nodes c =
      n+2+(jCall+c.prepareQuery+(waitCount p n+1))+1 := by
  have reset : j + preWait R.nodeBits R.nodes c = jCall+c.prepareQuery := by
    rw [call]
    unfold preWait load
    simp only [start,zero_add,Nat.add_assoc]
  have cap : capture p R.nodeBits R.nodes j c = jCall+c.prepareQuery+(waitCount p n+1) :=
    congrArg (· + (waitCount p n+1)) reset
  refine ⟨⟨coeffTime,evalTime,prep,wait,by rw [start]; exact Nat.zero_le _⟩,reset,cap,?_⟩
  rw [←cap]
  exact G5SingleClock.capture_index p R.nodeBits R.nodes j c wait

/-- The first two rows are ISSUE and SAVE. The converter takes b rows.
The attachment, k actual pulses and the single seal include RESET. -/
theorem preparation {P : Program} {p n j b k : ℕ}
    (rate : 108 ≤ P.rate) (jr : j<n)
    (word : b ≤ 12*(j+(3+Nat.clog 2 n)+queryBits p n+1)^2)
    (pulses : k+2 ≤ rootTerms p n*(rootBits p n+1)*(20*(n+2))) :
    2+b+1+k+1 ≤
      ((waitCount p n+1)^2 + rootTerms p n * (rootBits p n+1)) * (P.rate*(n+2)^4) +
      extra P n := by
  have log : 0 < logN n := Nat.clog_pos (by decide : 1 < 2) (by omega : 2 ≤ n+2)
  have rest : 2 ≤ extra P n := by
    have h : 2 ≤ G5SharpLoadTime.scan P n :=
      (le_trans (by decide : 2 ≤ 108) rate).trans
        ((Nat.le_mul_of_pos_right _ (by positivity : 0 < (n+2)^4)).trans
          (Nat.le_mul_of_pos_right _ log))
    exact h.trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < (n+2)^2))
  have step : k+2 ≤ 20*(rootTerms p n*(rootBits p n+1))*(n+2) :=
    pulses.trans_eq (by ring)
  have h := G5FixedPrice.preparation (A:=1) (B:=12) jr rate (by omega) word step rest
  omega

/-- The measured fields up to the read are independent of the later
ratio and accumulator. The round counter was installed before this round. -/
noncomputable def atCall (base : MomentTiming) (p n b k : ℕ) : MomentTiming :=
  { base with
    roundCounter := 0
    prepareQuery := 2+b+1+k+1
    waitDoublings := waitCount p n }

/-- Specialize to the two bounds produced by reset_from_install. The
coefficient program supplies only the measured prefix up to its live
handoff, the actual release duration, and the strict local cut. -/
theorem from_packed {m p F G a A B i t raw j₀ jCut d l u b k : ℕ}
    {P : Program} {h : Family} {eps K : ℚ} {τ : ℕ → ℕ}
    {bank : Bank} {q : Inlet.Tape} {ts : List ℕ}
    (r : Fin (m+1)) (base : MomentTiming) (w : ℕ → ℕ)
    (seg : Resident.Segment p eps K (m+1) bank q ts)
    (he : 0<eps) (hk : 0<K) (hp : 0<p)
    (paid : Paid P p F (G5FixedPrice.allowance h p G))
    (stepCap : max A B ≤ 2^(a * bits p G))
    (room : max (reserve eps K a) (a+9) ≤ h.b)
    (cut : τ 0=j₀+d) (fee : d ≤ B*(1+ts.sum)) (marks : Marks τ (1+i) A)
    (order : τ (1+i) ≤ jCut) (limit : jCut ≤ τ (1+i)+A*l) :
    let n := m+1
    let R := records p eps K m
    let tail := t+padTicks (slots p n) raw
    let v := (jCut-τ (1+i))+u+1
    let c := timed (atCall base p n b k) d τ w v
    let out := jCut+u
    let reset := out+1+2+b+1+k+1
    elapsed (tableWrites R.nodeBits (Array.ofFn R.nodes) w)=i →
    (∀ unit : ℕ, 512*(Supply.envelope p n (R.nodeBits+1)+1)^2 ≤ unit →
      i+tail ≤ macros R r * unit) →
    l+u<tail →
    b ≤ 12*(r.val+(3+Nat.clog 2 n)+queryBits p n+1)^2 →
    k+2 ≤ rootTerms p n*(rootBits p n+1)*(20*(n+2)) →
    Front P p R.nodeBits R.nodes R.weightNumerators R.weightBits r c ∧
    j₀+preWait R.nodeBits R.nodes c=reset ∧
    capture p R.nodeBits R.nodes j₀ c=reset+(waitCount p n+1) ∧
    n+2+j₀+throughCapture R.nodeBits R.nodes c=n+2+(reset+(waitCount p n+1))+1 ∧
    j₀+load n R c=out+1 ∧ c.roundCounter=0 ∧
    c.syntheticAndRound=v ∧ 0<v ∧ v ≤ A*tail ∧
    0<c.productInit ∧ c.productInit ≤ A ∧ τ 1=τ 0+c.productInit ∧
    (∀ j < updates R, let start := 1+offsetOf w j
      start+w j ≤ 1+i ∧ τ (start+w j)=τ start+c.tableWrite j ∧
      w j ≤ c.tableWrite j ∧ c.tableWrite j ≤ A*w j) := by
  intro n R tail v c out reset time native before word pulses
  have wid : widths p n := (G5SharpLoadTime.precision_widths p n (Nat.succ_pos m)).2
  obtain ⟨ca,cb⟩ := max_le_iff.mp stepCap
  have ev := paid_rate he hk hp paid cb (max_le_iff.mp room).1
  have cf := (Variable.reserve_both he hk hp paid ca room).2
  obtain ⟨_,pos,le,_,init,_,each⟩ := amounts (v:=v) R w cut marks time (atCall base p n b k)
  have one : 1 ≤ A := le_trans pos le
  obtain ⟨stop,vpos,vmax⟩ := last_row (t:=t) (pad:=padTicks (slots p n) raw)
    (jOut:=out) before order limit rfl one
  obtain ⟨charged,evalTime,coeffTime⟩ := bill (i:=i) (t:=t) (raw:=raw) (v:=v)
    r (atCall base p n b k) w seg wid ev cf cut fee time native marks vmax
  have call : out+1=j₀+load n R c := stop.symm.trans charged
  have rate : 108 ≤ P.rate := le_trans (by decide : 108 ≤ 6001) paid.2.2.2.2.1
  obtain ⟨f,first,cap,rows⟩ := front (R:=R) (p:=p) (P:=P) r c call evalTime coeffTime
    rfl (preparation rate r.isLt word pulses) rfl
  have reach : out+1+c.prepareQuery=reset := by
    change out+1+(2+b+1+k+1)=out+1+2+b+1+k+1
    omega
  rw [reach] at first cap rows
  exact ⟨f,first,cap,rows,call.symm,rfl,rfl,vpos,vmax,pos,le,init,each⟩

end Coconut.ExecutedPrice.RealClock.AfterTable

namespace Coconut.F3CoefficientRun.Release
set_option autoImplicit false

private theorem last_call {α : Type} {f : α → Signal α} {u : Control α}
    {a b z : α} {s s' : Bool} {x k x' k' : List Bool} {i j : ℕ}
    (e : f a = .close z)
    (hi : (step f)^[i] u = .call a s x k)
    (hj : (step f)^[j] u = .call b s' x' k') : j ≤ i := by
  by_contra! lt
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ j from lt)
  have h : (step f)^[i+1] u = .finish z (.drop s x k) := by
    rw [Function.iterate_succ_apply', hi, step, e]
  rw [hd, Nat.add_comm (i+1) d, Function.iterate_add_apply, h, finish_lift] at hj
  cases hj

private theorem same_call {α : Type} {f : α → Signal α} {u : Control α}
    {a b z z' : α} {s s' : Bool} {x k x' k' : List Bool} {i j : ℕ}
    (hi : (step f)^[i] u = .call a s x k) (hj : (step f)^[j] u = .call b s' x' k')
    (ei : f a = .close z) (ej : f b = .close z') :
    i=j ∧ a=b ∧ s=s' ∧ x=x' ∧ k=k' := by
  have e := le_antisymm (last_call ej hj hi) (last_call ei hi hj)
  subst j
  exact ⟨rfl,Control.call.inj (hi.symm.trans hj)⟩

/-- Both the physical handoff and the timing proof use the very same
logical cut, including the sign, bit stack and counter. The close step
enters the final phase, from which no call can be reached. -/
theorem ready_unique {p : ℕ} {eps K : ℚ} {a : Resident.Stage p eps K}
    {c : FactorLoop.Constants} {tape : Inlet.Tape}
    {sign sign' : Bool} {bits bits' count count' marks : List Bool} {i j : ℕ}
    (hi : (step (link (Resident.fetch p eps K)))^[i] (.call (.pull a) false [] []) =
        .call (.pull (.rows (.ready c tape marks))) sign bits count)
    (hj : (step (link (Resident.fetch p eps K)))^[j] (.call (.pull a) false [] []) =
        .call (.pull (.rows (.ready c tape marks))) sign' bits' count') :
    i=j ∧ sign=sign' ∧ bits=bits' ∧ count=count' := by
  have e : link (Resident.fetch p eps K) (.pull (.rows (.ready c tape marks))) =
      .close (.pull (.rows (.ready c tape marks))) := rfl
  obtain ⟨rfl, _, h⟩ := same_call hi hj e e
  exact ⟨rfl,h⟩

end Coconut.F3CoefficientRun.Release
