import RecheckJKL

/- Statement audit for the 142-page manuscript, PDF SHA-256
   503aba59acaa28737e9382b2c70c90fd8ae0447de4bf005167425e10c607c372.
   This file imports the 145-R9 project via the supplementary RecheckJKL.
   Section and theorem numbers below refer to the 142-page manuscript. -/
namespace CoconutDecember.StatementAudit142

open Coconut Polynomial PET2Polytime
open PET1T2PaperSimulation (PaperDecoder PaperGeom PaperGeomPoly)
open NoPERecognition145 (Raw Source)
open NoPERationalRecognition (Design)
open NoPEUnified433 (ClockAgreement Readouts)
open T5UniformSingleTape (Admissible Observed numerical)
open PEJ5WindowMachineTime (Recognizer)

set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
set_option quotPrecheck false

def GeomForever (eps : ℚ) (L : Language) : Prop :=
  ∃ (d l : ℕ) (net : Fin l → I4.LayerWeights d) (D : PET1LinearRecognition.Decoder net),
    PaperDecoder D ∧ D.eps = eps ∧ D.Recognizes L

/-- T1. The decoder is fixed before w and t. The two stacks use head-relative coordinates. -/
theorem T1 {q m : ℕ} (M : PEFixedMachine.Machine (Fin q) (Fin m))
    (eps : ℚ) (he : 0 < eps) :
    let P := M.compileWith (Equiv.refl _) (Equiv.refl _)
    let D := PET1T2PaperSimulation.witness M (Equiv.refl _) (Equiv.refl _) eps he
    PaperDecoder D ∧ D.eps = eps ∧ D.low < D.high ∧
    (∀ w : List Bool, ∀ t : ℕ, ∃ state x,
      D.run w (w.length+2+t) = some state ∧ state.hidden = some x ∧
      (∀ c, PET1T2PaperSimulation.Reads P x c ↔
        c = P.run (P.start (by omega) w.get) t) ∧
      (∀ c, PET1T2PaperSimulation.Reads P x c → M.run (M.start w.get) t =
        M.decodeWith (Equiv.refl _) (Equiv.refl _) (P.heads 0 (P.start (by omega) w.get) t) c) ∧
      (D.high ≤ x D.accept ↔ (M.run (M.start w.get) t).state ∈ M.accepting) ∧
      ((M.run (M.start w.get) t).state ∉ M.accepting → x D.accept = D.low)) ∧
    (∀ L, GeomForever eps L ↔ REPred L) := by
  intro P D
  refine ⟨PET1T2PaperSimulation.witness_paper ..,rfl,D.gap,?_,fun L =>
    (PET1T2PaperSimulation.language_iff eps he L).symm⟩
  intro w t
  obtain ⟨s,x,run,hx,_,_,_,_,_,reads,raw,yes,no⟩ :=
    PET1T2PaperSimulation.theorem1_standard_simulation M (Equiv.refl _) (Equiv.refl _) eps he w.get t
  exact ⟨s,x,(PET1LinearRecognition.Forward.run_eq P eps he _
    (PET1LinearRecognition.Forward.coefficient_pos P eps) w _).trans run,hx,reads,raw,yes,no⟩

/-- T2. Real polynomial bound with an eventually positive tail. -/
theorem T2 (eps : ℚ) (he : 0 < eps) :
    PaperGeomPoly eps = P ∧
    ∀ t : ℝ[X], PositiveTail (realTime t) → ∀ L : Language,
      (Time1 (realTime t) L → PaperGeom eps (realTime t) L) ∧
      (PaperGeom eps (realTime t) L → Time1 (fun n => ((n:ℝ)+realTime t n)^16) L) :=
  ⟨PaperWindowClosure.paperGeomPoly_eq_P eps he, PaperWindowClosure.theorem2_inclusions eps he⟩

/-- The numeric constant is bounded by an integer formula with one fixed
    table of coefficients, chosen before eps or the source machine. -/
def loadingBound (c : NoPEFamily145.Prices) (eps : ℚ) (R : Raw) : ℕ :=
  2 ^ (c.power eps * Nat.clog 2 (2 + (R.q+1) * (R.m+3)^2))

/-- One delay per word must serve all negative and positive observations
    and the decoding of both stacks. Absolute positions start at one,
    while output 0 in this definition is the stored BOS row. -/
def Phases {eps : ℚ} {S : Source} {p s : ℕ} [Nonempty (Fin p ⊕ Fin p)]
    (I : NoPERecognition145.Installation eps S p s) (μ : ℝ) (a D : ℕ) (R₀ : Raw) : Prop :=
  ∀ w : List Bool,
    let r := NoPEStandardWindowRun.run I.alphabet (I.modelAt μ) a (p+p) (I.shapeAt μ) w
    let y := fun j => T7FirstLower.Reached.liftVec (r.output (w.length+1+j))
    let v := fun j => NoPEPostload145.read (y j) (I.layout.slot .accept)
    ∃ τ ≤ D * (w.length+2)^7 * (Nat.clog 2 (w.length+2))^2,
      (∀ j < τ, |v j| ≤ 1/16) ∧ ∀ t : ℕ,
        (∀ C, NoPERecognition145.Decodes I.layout (y (τ+t)) C ↔ C = S.config w t) ∧
        ((R₀.tape w t).state ∉ R₀.A → v (τ+t) = 0) ∧
        ((R₀.tape w t).state ∈ R₀.A → 1/4 ≤ v (τ+t))

private theorem phases_of_trace {eps : ℚ} {R : Raw} {S : Source} {p s : ℕ}
    [Nonempty (Fin p ⊕ Fin p)] (I : NoPERecognition145.Installation eps S p s)
    (μ : ℝ) {a D : ℕ} (f : R.Renaming S) (trace : I.TraceAt μ D a) :
    Phases I μ a D R := by
  intro w r y v
  obtain ⟨k,_,sharp,_,before,rows⟩ := (trace w).2
  refine ⟨k+1,sharp,fun j hj => before (w.length+1+j) (by omega),?_⟩
  intro t
  obtain ⟨_,⟨_,_,fr⟩,read,_⟩ := rows t
  have acc : (S.config w t).state ∈ S.A ↔ (R.tape w t).state ∈ R.A := by
    rw [S.state_eq]
    exact f.accept_iff w t
  dsimp only [v,y]
  rw [show w.length+1+(k+1+t) = w.length+2+k+t by omega]
  exact ⟨read,fun h => fr.readout.1 (mt acc.mp h),fun h => fr.readout.2.1 (acc.mpr h)⟩

/-- T3. Use the installed implementation, with no assumed loader,
    read oracle, clock, or simulation. Raw requires disjoint bit/blank
    symbols and accepting states with no outgoing transitions. -/
theorem T3 :
    ∃ c : NoPEFamily145.Prices, ∀ eps : ℚ, 0 < eps →
    (∀ L, December15Audit.Unbounded eps L ↔ REPred L) ∧
    ∃ A : Design, A.eps = eps ∧ ∀ R : Raw,
      ∃ (S : Source) (w : ℕ) (next : List (Groups.Group (C7R9Tap.base A.R.d) w))
        (f : R.Renaming S),
        (∀ x t, S.tape x t = f.config (R.tape x t)) ∧
        let X := A.table S next
        let I := X.install
        let μ := X.floorValue A.v
        let D := A.D S.q S.m
        letI : Nonempty (Fin X.p ⊕ Fin X.p) := ⟨.inl ⟨0,I.hp⟩⟩
        D ≤ loadingBound c eps R ∧
        ∃ a : ℕ, 0 < a ∧
          December15Audit.PaperShape (T3T5NoPEStandardBridge.cfg finSumFinEquiv
            I.alphabet (I.modelAt μ) A.eps a (2*X.p) (.inl (I.layout.slot .accept)) (1/8)) eps ∧
          Phases I μ a (loadingBound c eps R) R ∧
          I.TraceAt μ D a ∧ NoPEStoredTape.Stores I μ D a ∧
          ClockAgreement I μ D a ∧ Readouts I μ D a := by
  let spec := NoPEInstalledFamily145.spec NoPEInstalledFamily145.pair 2 0
  refine ⟨spec.prices,?_⟩
  intro eps he
  obtain ⟨A,eq,a₁,deploy⟩ := NoPEFamily145.raw_result spec
    (NoPEInstalledFamily145.installed_implementation 2 0 (by decide)) eps he
  refine ⟨December15Audit.theorem3_corollary6 eps he,A,eq,?_⟩
  intro R
  obtain ⟨S,w,B,next,_,_,_,bound,res,f,tape,_,_⟩ := deploy R
  let X := A.table S next
  let I := X.install
  let μ := X.floorValue A.v
  let _ : Nonempty (Fin X.p ⊕ Fin X.p) := ⟨.inl ⟨0,I.hp⟩⟩
  obtain ⟨a,ha,trace,stores,_,clock,reads⟩ :=
    NoPEUnified433.stored_of_joined (NoPEUnified433.join_result A S next res)
  refine ⟨S,w,next,f,tape,bound,a,ha,?_,phases_of_trace I μ f (NoPEFamily145.trace_upper trace bound),
    trace,stores,clock,reads⟩
  subst eps
  exact December15Audit.shape I μ a ha

/-- T4. Restrict both inclusions and the P equality to the paper shape. -/
theorem T4 (eps : ℚ) (he : 0 < eps) :
    (∀ L : Language, (∃ H, December15Audit.By eps L H) ↔ P L) ∧
    ∀ t : ℝ[X], PositiveTail (realTime t) → ∀ L : Language,
      let h := fun n : ℕ => realTime t n + ((n:ℝ)+1)^8
      (Time1 (realTime t) L → December15Audit.Timed eps h L) ∧
      (December15Audit.Timed eps h L → Time1 (fun n => (h n)^16) L) :=
  ⟨December15Audit.theorem4_poly eps he, December15Audit.theorem4 eps he⟩

/-- T5. A single fixed single-tape TM for all raw words and binary H.
    Include EOS, H=0 and threshold equality. -/
theorem T5 {eps : ℚ} {d l : ℕ} {net : Fin l → I4.LayerWeights d}
    (D : Recognizer net) (adm : Admissible D eps) :
    ∃ (q k : ℕ) (M : PEFixedMachine.Machine (Fin q) (Fin k)) (b : ℕ), WellFormed M ∧
      ∀ (w : List Bool) (H : ℕ),
        ∃ m ≤ b * ((w.length+2)^PEJ5WindowMachineTime.Schedule145.exponent D.encoding + H)^16,
          ∃ answer : Bool, T5UniformSingleTape.CleanHalt M (T5UniformSingleTape.pairWord w H) m answer ∧
          (answer = true ↔ ∃ s ≤ H, ∃ state x,
            numerical D w (w.length+2+s) = some state ∧ state.hidden = some x ∧
              D.threshold ≤ x D.coordinate) :=
  T5UniformSingleTape.decide_window_iff D (PaperWindowClosure.theorem5 D adm)

/-- Corollary 6. One and the same fixed positive epsilon for both classes. -/
theorem C6 (eps : ℚ) (he : 0 < eps) (L : Language) :
    (GeomForever eps L ↔ REPred L) ∧ (December15Audit.Unbounded eps L ↔ REPred L) :=
  ⟨(PET1T2PaperSimulation.language_iff eps he L).symm, December15Audit.theorem3_corollary6 eps he L⟩

/-- T7. Both strict negative bounds use the original 1/4.
    The lower bound quantifies over every sufficiently long positive input. -/
theorem T7 (eps : ℚ) (he : 0 < eps) :
    (∀ w s, ∃ z, PET7FirstEOS.observation eps w s = some z ∧
      (PET7FirstEOS.FIRST w → (1:ℚ)/2 < z 3) ∧ (¬ PET7FirstEOS.FIRST w → z 3 < (1:ℚ)/4)) ∧
    (∃ (a : ℕ) (ha : 0 < a),
      let M := T7StandardFirst.witness ⟨eps,he⟩ a ha
      M.Recognizes none ∧ M.Recognizes (some (fun n => n+4)) ∧
      (∀ w s, ¬ T7FirstLower.FIRST w → M.stored w s < 1/4) ∧
      ∀ u : List Bool, ∃ s ≤ Nat.clog 2 (8*((true::u).length+2)),
        T7FirstLower.FirstHit M.read none M.high (true::u) s ∧
        T7FirstLower.FirstHit M.read (some (fun n => n+4)) M.high (true::u) s) ∧
    (∀ {κ : Type} [Fintype κ] [Nonempty κ] (M : T7StandardFirst.Model κ eps)
       (D : Option (ℕ → ℕ)), M.Recognizes D →
       ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ u : List Bool, n₀ ≤ u.length + 1 →
         ∃ s, T7FirstLower.FirstHit M.read D M.high (true::u) s ∧
           c * Real.log (((u.length + 1 : ℕ) : ℝ) + 2) ≤ (s : ℝ)) := by
  refine ⟨PET7FirstEOS.recognizes_FIRST he,?_,?_⟩
  · obtain ⟨a,ha,up,strict⟩ := December15Gap.strict_standard eps he
    refine ⟨a,ha,up.unrestricted,up.closed,fun w s => (strict w s).1,?_⟩
    intro u
    obtain ⟨s,hs,x,y,_⟩ := up.positive u
    exact ⟨s,hs,x,y⟩
  · intro κ _ _ M D h
    obtain ⟨c,hc,n₀,lb⟩ := T7StandardFirst.lower M D h
    refine ⟨c,hc,n₀,?_⟩
    intro u hu
    obtain ⟨s,hit,_,bound⟩ := lb u hu
    exact ⟨s,hit,bound⟩

#print NoPERecognition145.Raw
#print PET2Polytime.WellFormed
#print Phases
#print December15Audit.PaperShape
#print T5UniformSingleTape.Admissible
#print PEJ5WindowMachineTime.Recognizer.Valid
#check T1
#check T2
#check T3
#check T4
#check T5
#check C6
#check T7
#print axioms T1
#print axioms T2
#print axioms T3
#print axioms T4
#print axioms T5
#print axioms C6
#print axioms T7

end CoconutDecember.StatementAudit142
