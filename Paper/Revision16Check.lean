import StatementAudit142

/- Checks introduced in v1.2.0 for (2.6), Lemma 2, and Theorems 3 and 5.
   In the 147-page manuscript see pp. 10, 18 and 26–28. -/
namespace CoconutDecember.Revision16Check
open Coconut PEJ5WindowMachineTime T5UniformSingleTape PET2Polytime
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

/-- The exponent on the prompt length in equation (2.6). -/
def r : PositionalEncoding → ℕ
  | .geometric _ => 1
  | .none => 8

theorem precision (w : List Bool) (a i : ℕ) (mode : PositionalEncoding) :
    J5.rowPrecision a 1 (Schedule145.lengthArg mode w) i =
    a * ((w.length + 2) ^ r mode + i) := by
  cases mode <;> exact Schedule145.base_precision _ w a i

/-- Only the state and tape alphabet sizes, the stabilizer and the fixed table are needed.
    No evaluation of the enormous bound is attempted. -/
def loadConstant (c : NoPEFamily145.Prices) (eps : ℚ) (q m : ℕ) : ℕ :=
  2 ^ (c.power eps * Nat.clog 2 (2 + (q + 1) * (m + 3)^2))

theorem bound_eq (c : NoPEFamily145.Prices) (eps : ℚ) (R : NoPERecognition145.Raw) :
    loadConstant c eps R.q R.m = StatementAudit142.loadingBound c eps R := rfl

variable {eps : ℚ} {d l : ℕ} {net : Fin l → I4.LayerWeights d}
  (D : Recognizer net)

/-- Same fixed single-tape machine for all words and observation windows.
    No recognized language or separation assumption on its outputs is supplied. -/
theorem finiteWindow (adm : Admissible D eps) :
    ∃ (q k : ℕ) (M : PEFixedMachine.Machine (Fin q) (Fin k)) (b : ℕ), WellFormed M ∧
      ∀ (w : List Bool) (H : ℕ),
        ∃ m ≤ b * ((w.length + 2)^r D.encoding + H)^16,
          ∃ answer : Bool, CleanHalt M (pairWord w H) m answer ∧
            (answer = true ↔ windowBit D w H = true) := by
  obtain ⟨q,k,M,b,ok,run⟩ := StatementAudit142.T5 D adm
  refine ⟨q,k,M,b,ok,?_⟩
  intro w H
  obtain ⟨m,cost,answer,stop,iff⟩ := run w H
  have rex : Schedule145.exponent D.encoding = r D.encoding := by
    cases D.encoding <;> rfl
  rw [rex] at cost
  exact ⟨m,cost,answer,stop,iff.trans (windowBit_iff D w H).symm⟩

theorem inclusive (w : List Bool) (H : ℕ) :
    windowBit D w H = true ↔ ∃ s ≤ H, ∃ state x,
      numerical D w (w.length + 2 + s) = some state ∧ state.hidden = some x ∧
      D.threshold ≤ x D.coordinate :=
  windowBit_iff D w H

theorem eosThreshold (w : List Bool) (state : PEJ5KVOnline.State net (w.length+2))
    (x : Fin d → ℚ) (hr : numerical D w (w.length+2) = some state)
    (hx : state.hidden = some x) (eq : x D.coordinate = D.threshold) :
    windowBit D w 0 = true :=
  (eos_only D w).mpr ⟨state,x,hr,hx,eq.ge⟩

#check precision
#check bound_eq
#check finiteWindow
#check inclusive
#check eosThreshold
#print axioms precision
#print axioms bound_eq
#print axioms finiteWindow
#print axioms inclusive
#print axioms eosThreshold
end CoconutDecember.Revision16Check

namespace CoconutDecember.Revision16Check
open Coconut
open NoPERecognition145 (Installation Source Raw LoadClock loadingLimit Decodes)
open NoPERationalRecognition (Design)
open ReferenceLoaderCost (referenceSchedule)
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

/-- Page 26. The same scheduled handoff position controls every later
    decoded configuration. The clock is evaluated on the reference schedule. -/
def AtBudget {eps : ℚ} {S : Source} {p s : ℕ} [Nonempty (Fin p ⊕ Fin p)]
    (I : Installation eps S p s) (μ : ℝ) (D a : ℕ) : Prop :=
  ∀ w : List Bool,
    let r := NoPEStandardWindowRun.run I.alphabet (I.modelAt μ) a (p+p) (I.shapeAt μ) w
    ∃ k, ∃ c : LoadClock I.schedule I.d w.length (w.length+2+k),
      (referenceSchedule I.d c.s c.nodes c.c).handoffPosition ≤
        2 ^ I.schedule.sigma * (w.length+2)^9 ∧
      k+1 ≤ D * (w.length+2)^7 * (Nat.clog 2 (w.length+2))^2 ∧
      ∀ t C, Decodes I.layout (T7FirstLower.Reached.liftVec (r.output (w.length+2+k+t))) C ↔
        C = S.config w t

theorem ofTrace {eps : ℚ} {S : Source} {p s : ℕ} [Nonempty (Fin p ⊕ Fin p)]
    (I : Installation eps S p s) (μ : ℝ) {D a : ℕ}
    (h : I.TraceAt μ D a)
    (bound : ∀ n, n + 2 + loadingLimit D n ≤ 2 ^ I.schedule.sigma * (n+2)^9) :
    AtBudget I μ D a := by
  intro w r
  obtain ⟨k,⟨c⟩,sharp,_,_,rows⟩ := (h w).2
  refine ⟨k,c,?_,sharp,fun t => (rows t).2.2.1⟩
  rw [← c.index, Nat.add_assoc]
  exact (Nat.add_le_add_left sharp _).trans (bound w.length)

/-- No additional assumption on a loader or clock. A single installed
    program, sigma and precision coefficient are used for all words. -/
theorem uniformBudget (eps : ℚ) (he : 0 < eps) :
    ∃ A : Design, A.eps = eps ∧ ∀ R : Raw,
      ∃ (S : Source) (w : ℕ) (next : List (Groups.Group (C7R9Tap.base A.R.d) w))
        (f : R.Renaming S),
        (∀ x t, S.tape x t = f.config (R.tape x t)) ∧
        let X := A.table S next
        letI : Nonempty (Fin X.p ⊕ Fin X.p) := ⟨.inl ⟨0,X.install.hp⟩⟩
        ∃ a : ℕ, 0 < a ∧ AtBudget X.install (X.floorValue A.v) (A.D S.q S.m) a := by
  obtain ⟨A,eq,_,deploy⟩ := NoPEFamily145.raw_result
    (NoPEInstalledFamily145.spec NoPEInstalledFamily145.pair 2 0)
    (NoPEInstalledFamily145.installed_implementation 2 0 (by decide)) eps he
  refine ⟨A,eq,?_⟩
  intro R
  obtain ⟨S,w,B,next,_,_,_,_,res,f,tape,_,_⟩ := deploy R
  let X := A.table S next
  let _ : Nonempty (Fin X.p ⊕ Fin X.p) := ⟨.inl ⟨0,X.install.hp⟩⟩
  obtain ⟨a,ha,trace,_⟩ := res.reads
  refine ⟨S,w,next,f,tape,a,ha,ofTrace X.install (X.floorValue A.v) trace ?_⟩
  intro n
  have bound := res.static.clocks.2.2.2.2 n
  rw [res.static.clocks.2.1] at bound
  exact bound

#print AtBudget
#check ofTrace
#check uniformBudget
#print axioms ofTrace
#print axioms uniformBudget
end CoconutDecember.Revision16Check
