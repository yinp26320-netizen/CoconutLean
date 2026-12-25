import Revision16Check
import Coconut.Circuit

/- Additional checks for the 147-page manuscript.
   Computation blocks below use exact arithmetic. The two machine constructions
   and all recognition and observation results use the paper's stored runs. -/
namespace CoconutDecember.Revision19Check

open Coconut
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

section Compilation
open Coconut.Circuit

/-- §§1 and A.4. Combine two lists of register updates before one simultaneous
    commit. The arrays are fixed before the cache, input and carrier scale.
    This checks the computation blocks after any attention reads. -/
theorem compiledPass {p r : ℕ} (hp : 0 < p) (eps K : ℚ) (he : 0 < eps) (hk : 0 < K)
    (left right : List (Circuit.Layer p r)) (commit : Commit p) :
    let P : Circuit.Program p r := ⟨left ++ right, commit⟩
    (compileWeights K P).length = left.length + right.length + 1 ∧
    Fintype.card (Fin p ⊕ Fin p) = 2*p ∧ Fintype.card (Hidden p r) = 2*p+r ∧
    ∀ t (past : Fin (P.layers.length+1) → Cache t 1) (v : Vec p) (c : ℝ), 0 < c →
      let out := execute eps K P past (c • Coconut.pair v)
      out.2.length = P.layers.length+1 ∧
      ∃ c' : ℝ, 0 < c' ∧
        out.1 = c' • Coconut.pair (evalCommit commit (runLayers right (runLayers left v))) := by
  intro P
  obtain ⟨len,d,f⟩ := compiled_shape K P
  refine ⟨len.trans (by simp [P]),d,f,?_⟩
  intro t past v c hc out
  refine ⟨execute_cache_count .., Groups.runScale eps K (compile P) c v,
    Groups.runScale_pos eps K he hk _ hc v, ?_⟩
  exact (execute_correct hp eps K he hk P past hc v).trans
    (by simp only [Circuit.eval, P, runLayers_append])

/-- Refeeding the full output of a fixed computation pass implements arbitrary
    finite iteration of the source update. No assumption on past cache values
    is needed for the zero-output attention projections of these blocks. -/
theorem feedbackIteration {p r : ℕ} (hp : 0 < p) (eps K : ℚ) (he : 0 < eps) (hk : 0 < K)
    (P : Circuit.Program p r) (past : ∀ t, Fin (P.layers.length+1) → Cache t 1)
    (v : Vec p) (x : ℕ → Phys p) {c : ℝ} (hc : 0 < c) (start : x 0 = c • Coconut.pair v)
    (step : ∀ t, x (t+1) = (execute eps K P (past t) (x t)).1) (t : ℕ) :
    ∃ b : ℝ, 0 < b ∧ x t = b • Coconut.pair ((Circuit.eval P)^[t] v) := by
  induction t with
  | zero => exact ⟨c,hc,start⟩
  | succ t ih =>
    obtain ⟨b,hb,hx⟩ := ih
    refine ⟨_,Groups.runScale_pos eps K he hk (compile P) hb ((Circuit.eval P)^[t] v),?_⟩
    rw [step, hx, execute_correct hp eps K he hk P _ hb, Function.iterate_succ_apply']
end Compilation

/-- Appendix B.5. The geometric construction has five layers with two heads
    each. The count includes the empty top marker on both stacks. -/
theorem geometricSize {q m : ℕ} (hq : 0 < q) (P : PEFixedMachine.Program q m) (eps : ℚ) :
    let p := PET1RationalEps.halfWidth q m
    let W := PET1RationalEps.weights P eps
    p ≤ 60 * (q * (m+1)^2) ∧
    ∀ j : Fin 5, (W j).headCount = 2 ∧
      ∀ h, ((W j).heads h).qkDim = p ∧ ((W j).heads h).valueDim = p := by
  intro p W
  constructor
  · change PEB4FiniteLayout.width q m (q * ((m+1)*(m+1))) ≤ _
    rw [← pow_two]
    exact PEB4FiniteLayout.width_le_branchCount q m hq
  · intro j
    exact ⟨by fin_cases j <;> rfl, PET1RationalEps.head_dimensions P eps j⟩

section NoPE
open NoPERecognition145 (Raw Source loadingLimit polynomialLimit)
open NoPERationalRecognition (Design)

/-- Equation (5.2), including the empty input. -/
theorem polynomialEnvelope (D n : ℕ) :
    D * (n+2)^7 * (Nat.clog 2 (n+2))^2 ≤ 3 * 2^8 * D * (n+1)^8 := by
  calc
    _ ≤ D * (n+2)^7 * (3*(n+2)) := Nat.mul_le_mul_left _ (G5SharpLoadTime.log_square n)
    _ = 3 * D * (n+2)^8 := by ring
    _ ≤ 3 * D * (2*(n+1))^8 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by ring

/-- §§5.3–5.4 and G.6. Size, coefficient encoding and the handoff all concern
    the same table. The design and bit multiplier precede the raw machine.
    The installed network and precision coefficient precede the input word. -/
theorem fixedNoPE (eps : ℚ) (he : 0 < eps) :
    ∃ A : Design, A.eps = eps ∧ ∃ b : ℕ, ∀ R : Raw,
      ∃ (S : Source) (w B : ℕ) (next : List (Groups.Group (C7R9Tap.base A.R.d) w))
        (f : R.Renaming S),
        (∀ x t, S.tape x t = f.config (R.tape x t)) ∧
        MachineCircuit.branches S.q S.m = (R.q+1)*(R.m+3)^2 ∧
        A.Dimensions S next ∧
        let X := A.table S next
        let I := X.install
        let μ := X.floorValue A.v
        let D := A.D S.q S.m
        letI : Nonempty (Fin X.p ⊕ Fin X.p) := ⟨.inl ⟨0,I.hp⟩⟩
        G6RationalDecoder.Encoding (A.denominator S.q S.m B)
          (b * Nat.clog 2 (2+(R.q+1)*(R.m+3)^2)) I.alphabet (I.modelAt μ) ∧
        ∃ a : ℕ, 0 < a ∧ I.TraceAt μ D a ∧
          Revision16Check.AtBudget I μ D a ∧ ∀ n, loadingLimit D n ≤ polynomialLimit D n := by
  obtain ⟨A,eq,a₁,deploy⟩ := NoPEFamily145.raw_result
    (NoPEInstalledFamily145.spec NoPEInstalledFamily145.pair 2 0)
    (NoPEInstalledFamily145.installed_implementation 2 0 (by decide)) eps he
  refine ⟨A,eq,A.bitFactor a₁,?_⟩
  intro R
  obtain ⟨S,w,B,next,_,_,count,_,res,f,tape,_,_⟩ := deploy R
  let X := A.table S next
  let _ : Nonempty (Fin X.p ⊕ Fin X.p) := ⟨.inl ⟨0,X.install.hp⟩⟩
  obtain ⟨a,ha,trace,_⟩ := res.reads
  refine ⟨S,w,B,next,f,tape,count,res.static.size,?_,a,ha,trace,
    Revision16Check.ofTrace X.install (X.floorValue A.v) trace ?_,polynomialEnvelope _⟩
  · rw [← count]
    exact res.static.weights.encoded
  · intro n
    have bound := res.static.clocks.2.2.2.2 n
    rw [res.static.clocks.2.1] at bound
    exact bound
end NoPE

section Windows
open PEJ5WindowMachineTime T5UniformSingleTape PET2Polytime Revision16Check

private theorem radius_le (N H k : ℕ) (hk : k ≠ 0) : N^k + H ≤ (N+H)^k := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [Nat.add_succ, Nat.add_succ]
    exact (Nat.succ_le_succ ih).trans (Nat.pow_lt_pow_left (Nat.lt_succ_self (N+H)) hk)

variable {eps : ℚ} {d l : ℕ} {net : Fin l → I4.LayerWeights d} (D : Recognizer net)

/-- Theorem 5, last sentence. A single machine and constant satisfy both
    bounds, giving exponents 16 and 128 in the number of evaluated positions. -/
theorem replayTime (adm : Admissible D eps) :
    ∃ (q k : ℕ) (M : PEFixedMachine.Machine (Fin q) (Fin k)) (b : ℕ), WellFormed M ∧
      ∀ (w : List Bool) (H : ℕ),
        ∃ m ≤ b * ((w.length+2)^r D.encoding + H)^16,
          m ≤ b * (w.length+2+H)^(r D.encoding * 16) ∧
          ∃ answer : Bool, CleanHalt M (pairWord w H) m answer ∧
            (answer = true ↔ windowBit D w H = true) := by
  obtain ⟨q,k,M,b,ok,run⟩ := finiteWindow D adm
  refine ⟨q,k,M,b,ok,?_⟩
  intro w H
  obtain ⟨m,cost,answer⟩ := run w H
  refine ⟨m,cost,cost.trans ?_,answer⟩
  rw [pow_mul]
  exact Nat.mul_le_mul_left b (Nat.pow_le_pow_left
    (radius_le _ _ _ (by cases D.encoding <;> simp [r])) 16)

/-- Corollary 6. Once a window succeeds all larger windows succeed, and
    searching finite windows is equivalent to observing an unrestricted hit. -/
theorem windowSearch (w : List Bool) :
    (∀ H K, H ≤ K → windowBit D w H = true → windowBit D w K = true) ∧
    ((∃ H, windowBit D w H = true) ↔ ∃ s, Observed D w s) := by
  constructor
  · intro H K le hit
    obtain ⟨s,hs,yes⟩ := (windowBit_iff D w H).mp hit
    exact (windowBit_iff D w K).mpr ⟨s,hs.trans le,yes⟩
  · constructor
    · rintro ⟨H,hit⟩
      obtain ⟨s,_,yes⟩ := (windowBit_iff D w H).mp hit
      exact ⟨s,yes⟩
    · rintro ⟨s,yes⟩
      exact ⟨s,(windowBit_iff D w s).mpr ⟨s,le_rfl,yes⟩⟩
end Windows

section First
open T7StandardFirst

/-- Use the NoPE language predicate for both witnesses, including the empty
    word. The geometric witness already separates at feedback step zero. -/
theorem geometricEOS (eps : ℚ) (he : 0 < eps) (w : List Bool) :
    ∃ z, PET7FirstEOS.observation eps w 0 = some z ∧
      (T7FirstLower.FIRST w → (1:ℚ)/2 < z 3) ∧
      (¬ T7FirstLower.FIRST w → z 3 < (1:ℚ)/4) := by
  have eq : T7FirstLower.FIRST w ↔ PET7FirstEOS.FIRST w := by
    cases w <;> simp [PET7FirstEOS.FIRST, T7FirstLower.FIRST]
  rw [eq]
  exact PET7FirstEOS.recognizes_FIRST he w 0

/-- §8 allows a prescribed deadline in (2.5). One and the same NoPE model
    works for the logarithmic deadline itself and every pointwise larger one. -/
theorem logDeadline (eps : ℚ) (he : 0 < eps) :
    ∃ (a : ℕ) (ha : 0 < a),
      let M := witness ⟨eps,he⟩ a ha
      M.Recognizes none ∧
      ∀ H : ℕ → ℕ, (∀ n, Nat.clog 2 (8*(n+2)) ≤ H n) → M.Recognizes (some H) := by
  obtain ⟨a,ha,up,strict⟩ := December15Gap.strict_standard eps he
  let M := witness ⟨eps,he⟩ a ha
  refine ⟨a,ha,up.unrestricted,?_⟩
  intro H bound
  refine (M.recognizes_iff _).mpr ⟨((M.recognizes_iff _).mp up.unrestricted).1,?_,
    fun w hw s _ => up.negative w hw s⟩
  intro w hw
  exact ⟨Nat.clog 2 (8*(w.length+2)),bound w.length,
    (M.bit_iff _ _).mpr ((strict w _).2 hw le_rfl).le⟩

variable {eps : ℚ} {ι : Type} [Fintype ι] [Nonempty ι] (M : Model ι eps) (H : ℕ → ℕ)

/-- There is no monotonicity or polynomiality hypothesis on the deadline. -/
theorem deadlineLower (h : M.Recognizes (some H)) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, c * Real.log ((n:ℝ)+2) ≤ (H n : ℝ) := by
  obtain ⟨c,hc,k,all⟩ := lower M (some H) h
  refine ⟨c,hc,k+1,?_⟩
  intro n hn
  let u := List.replicate (n-1) false
  have eq : u.length+1 = n := by simp only [u,List.length_replicate]; omega
  obtain ⟨s,hit,_,lb⟩ := all u (by omega)
  have le : s ≤ H (u.length+1) := hit.1
  rw [eq] at lb le
  exact lb.trans (by exact_mod_cast le)

/-- In particular the constant-budget separation in the conclusion holds
    even if the proposed NoPE deadline is only eventually bounded. -/
theorem noBoundedDeadline (b k : ℕ) (hb : ∀ n ≥ k, H n ≤ b) :
    ¬ M.Recognizes (some H) := by
  intro h
  obtain ⟨c,hc,n₀,all⟩ := deadlineLower M H h
  obtain ⟨i,hi⟩ := exists_nat_ge (Real.exp (((b:ℝ)+1)/c))
  let n := max i (max n₀ k)
  have le : (i:ℝ) ≤ (n:ℝ) := by exact_mod_cast (show i ≤ n from le_max_left _ _)
  have large := Real.log_le_log (Real.exp_pos _) (hi.trans (le.trans
    (show (n:ℝ) ≤ (n:ℝ)+2 by linarith)))
  rw [Real.log_exp, div_le_iff₀ hc, mul_comm] at large
  have lowerBound := all n (by unfold n; omega)
  have upperBound : (H n:ℝ) ≤ b := by exact_mod_cast hb n (by unfold n; omega)
  linarith
end First

#check compiledPass
#check feedbackIteration
#check geometricSize
#check polynomialEnvelope
#check fixedNoPE
#check replayTime
#check windowSearch
#check geometricEOS
#check logDeadline
#check deadlineLower
#check noBoundedDeadline

#print axioms compiledPass
#print axioms feedbackIteration
#print axioms geometricSize
#print axioms polynomialEnvelope
#print axioms fixedNoPE
#print axioms replayTime
#print axioms windowSearch
#print axioms geometricEOS
#print axioms logDeadline
#print axioms deadlineLower
#print axioms noBoundedDeadline

end CoconutDecember.Revision19Check
