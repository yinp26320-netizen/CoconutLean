import Coconut.NoPEStandardWindowRun
import Coconut.G2ExitGainBits
import Coconut.G5DeployedSetup
import Coconut.G6DecoderSize
import Coconut.G5SharpLoadTime
import Coconut.NoPEPostload145
import Coconut.T3RawSource
import Mathlib.Algebra.Polynomial.Div

/-!
# Recognition from a single deployed NoPE run

Pages 9–10, 15–16, 23–25 and 141–142 of the 145-page version.
The network obligation is `Implementation.Supply` for the chosen rule.
The older `Supply` specializes to the local 4.19 implementation. It fixes the model, its
precision, read coordinate and loading bound before quantifying over words.
The proof only reads the output of the original run, including at EOS.
The language and time lemmas use a StoredRun family. Only the installation
and fixed-model corollaries specialize that family to Reached.Fixed.run.
No equality between numerical evaluators is presumed.
-/

namespace Coconut.NoPERecognition145

open Polynomial
open T7FirstLower (Layer Readout StoredRun storedCoordinate)
open T7FirstLower.Reached (Alphabet liftVec Run)
open T7FirstLower.Reached.Fixed (run stored read_stored)
open NoPEPostloadRoundedRun.A7 (Layout)
open NoPEPostload145 (Frame read)
open RobustCodeStackDecode (symbol)

/-- Feedback passes after EOS, including the handoff. Only natural
arithmetic is used once the coefficient has been computed. -/
def loadingLimit (D n : ℕ) := D * (n+2)^7 * (Nat.clog 2 (n+2))^2

/-- The polynomial envelope used for the finite window. -/
def polynomialLimit (D n : ℕ) := 3 * 2^8 * D * (n+1)^8

noncomputable section

abbrev Word := List Bool
abbrev Language := Word → Prop

/- Port of the polynomial majorant in PET2Polytime, 4c296af6.
The finite prefix can contain all the zeros and negative values of p. -/
/-- An eventual upper bound, with a natural multiplicative constant. -/
def Within (f : ℕ → ℕ) (t : ℕ → ℝ) : Prop :=
  ∃ C N : ℕ, ∀ n ≥ N, (f n : ℝ) ≤ C * t n

def PositiveTail (t : ℕ → ℝ) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, 0 < t n

def realTime (p : ℝ[X]) (n : ℕ) : ℝ := p.eval n

/-- A nonzero real polynomial admits a natural polynomial of comparable
size. In the Horner step the new constant is absorbed once the old
polynomial has been multiplied by the input length. -/
private theorem comparable (p : ℝ[X]) (hp : p ≠ 0) :
    ∃ (B : ℕ[X]) (K N : ℕ), ∀ n ≥ N, 1 ≤ B.eval n ∧
      (↑(B.eval n) : ℝ) ≤ K * |p.eval (n : ℝ)| ∧
      |p.eval (n : ℝ)| ≤ K * (↑(B.eval n) : ℝ) := by
  by_cases h : p.divX = 0
  · have he : p = C (p.coeff 0) := by simpa only [h, zero_mul, zero_add] using p.divX_mul_X_add.symm
    have ha : 0 < |p.coeff 0| := abs_pos.mpr fun z => hp (he.trans (by rw [z, map_zero]))
    obtain ⟨K, hK⟩ := exists_nat_gt (max |p.coeff 0| (1 / |p.coeff 0|))
    refine ⟨1,K,0,fun n _ => ?_⟩
    have heval : p.eval (n : ℝ) = p.coeff 0 := by
      exact (congrArg (eval (n : ℝ)) he).trans eval_C
    rw [heval, eval_one, Nat.cast_one, mul_one]
    exact ⟨le_rfl, (div_le_iff₀ ha).mp ((le_max_right _ _).trans hK.le),
      (le_max_left _ _).trans hK.le⟩
  obtain ⟨B,K,N,hB⟩ := comparable p.divX h
  obtain ⟨A,hA⟩ := exists_nat_gt |p.coeff 0|
  refine ⟨B * X, 2*K+A, N+2*K*A+1, ?_⟩
  intro n hn
  obtain ⟨hb, hlo, hhi⟩ := hB n (by omega)
  have hbn : n ≤ B.eval n * n := Nat.le_mul_of_pos_left _ hb
  have ha : (2:ℝ)*K*|p.coeff 0| ≤ (↑(B.eval n) : ℝ)*n := by
    refine (mul_le_mul_of_nonneg_left hA.le (by positivity : (0:ℝ) ≤ 2*K)).trans ?_
    exact_mod_cast (show 2*K*A ≤ B.eval n*n by omega)
  have one : (1:ℝ) ≤ (↑(B.eval n) : ℝ)*n := by exact_mod_cast (show 1 ≤ B.eval n*n by omega)
  have e : p.eval (n : ℝ) = p.divX.eval (n : ℝ) * n + p.coeff 0 := by
    simpa only [eval_add, eval_mul, eval_X, eval_C] using
      congrArg (eval (n : ℝ)) p.divX_mul_X_add.symm
  have step : |p.divX.eval (n : ℝ)| * n ≤ |p.eval (n : ℝ)| + |p.coeff 0| := by
    simpa only [abs_mul, abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)] using
      (show |p.divX.eval (n : ℝ) * n| ≤ |p.eval (n : ℝ)| + |p.coeff 0| by
        rw [show p.divX.eval (n : ℝ) * n = p.eval (n : ℝ) - p.coeff 0 by rw [e]; ring]
        exact abs_sub _ _)
  rw [eval_mul, eval_X]
  refine ⟨by omega, ?_, ?_⟩
  · push_cast
    have hmul := mul_le_mul_of_nonneg_right hlo (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    have ht := mul_le_mul_of_nonneg_left step (Nat.cast_nonneg K : (0:ℝ) ≤ K)
    nlinarith only [hmul,ht,ha,mul_nonneg (Nat.cast_nonneg A) (abs_nonneg (p.eval (n : ℝ)))]
  · push_cast
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    have hmul := mul_le_mul_of_nonneg_right hhi (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    have hbA := mul_le_mul_of_nonneg_left one (Nat.cast_nonneg A : (0:ℝ) ≤ A)
    nlinarith only [hmul,hbA,hA, mul_nonneg (Nat.cast_nonneg K) (zero_le_one.trans one)]
termination_by p.natDegree
decreasing_by
  have he := natDegree_mul_X h
  have hl : (C (p.coeff 0)).natDegree < (p.divX * X).natDegree := by
    rw [natDegree_C, he]
    omega
  have hx := natDegree_add_eq_left_of_natDegree_lt hl
  rw [p.divX_mul_X_add, he] at hx
  omega

/-- The finite prefix is paid for by a constant added to the deadline. -/
theorem deadline_majorant {p : ℝ[X]} (hp : PositiveTail (realTime p))
    {f : ℕ → ℕ} (hf : Within f (realTime p)) :
    ∃ H : ℕ[X], (∀ n, f n ≤ H.eval n) ∧ Within H.eval (realTime p) := by
  obtain ⟨N₀,h₀⟩ := hp
  obtain ⟨c,N₁,h₁⟩ := hf
  have hn : p ≠ 0 := fun h => by simpa [realTime, h] using h₀ N₀ le_rfl
  obtain ⟨B,K,N₂,hB⟩ := comparable p hn
  let N := N₀ + N₁ + N₂
  let A := ∑ i ∈ Finset.range N, f i
  refine ⟨C (c*K) * B + C A, ?_, (c*K+A)*K, N, ?_⟩
  · intro n
    rw [eval_add, eval_mul, eval_C, eval_C]
    by_cases h : n < N
    · have small : f n ≤ A := Finset.single_le_sum (f := f) (fun i _ => Nat.zero_le _)
        (Finset.mem_range.mpr h)
      exact small.trans (Nat.le_add_left _ _)
    · have big : N ≤ n := Nat.le_of_not_gt h
      dsimp [N] at big
      have hu := (hB n (by omega)).2.2
      rw [abs_of_pos (show 0 < p.eval (n : ℝ) from h₀ n (by omega))] at hu
      apply le_trans _ (Nat.le_add_right _ _)
      have hu' := (h₁ n (by omega)).trans (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg c))
      rw [← mul_assoc] at hu'
      exact_mod_cast hu'
  · intro n hn'
    dsimp [N] at hn'
    obtain ⟨hb,hl,_⟩ := hB n (by omega)
    rw [abs_of_pos (show 0 < p.eval (n : ℝ) from h₀ n (by omega))] at hl
    dsimp only
    rw [eval_add, eval_mul, eval_C, eval_C]
    have small : c*K*B.eval n+A ≤ (c*K+A)*B.eval n := by
      rw [Nat.add_mul]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hb) _
    refine (Nat.cast_le.mpr small).trans ?_
    rw [Nat.cast_mul, Nat.cast_mul (c*K+A) K, mul_assoc]
    exact mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)


/-- The deterministic two-way tape of §2.2. The fixed input codes are 0 and 1.
The initial head scans position 0. Each defined write/move costs one step.
There can be rejecting halts as well as runs that never halt. -/
structure Source where
  q : ℕ
  m : ℕ
  hq : 2 ≤ q
  hm : 2 ≤ m
  M : TapeMachine.Program q m
  q₀ : Fin q
  A : Finset (Fin q)
  blank : ∀ b, M.blank ≠ symbol hm b
  absorbing : ∀ s ∈ A, ∀ x, M.delta s x = none

namespace Source

variable (S : Source)

def tape (w : Word) :=
  TapeMachine.run S.M (TapeMachine.initial S.M.blank S.q₀ (w.map (symbol S.hm)))

def config (w : Word) :=
  MachineScale.configurations (TapeMachine.compile S.M) ⟨S.q₀, [], w.map (symbol S.hm)⟩

theorem state_eq (w : Word) (t : ℕ) : (S.config w t).state = (S.tape w t).state :=
  T3RawSource.raw_step S.M S.hm S.q₀ w t

theorem config_eq (w : Word) (t : ℕ) :
    S.config w t = (Machine.step (TapeMachine.compile S.M))^[t]
      (NoPEPostload145.initial S.q₀ (w.map (symbol S.hm))) :=
  NoPEPostload145.source_time S.M S.hm S.q₀ w t

/-- The time bound concerns a halt on every input, with the answer read
only at that halt. There is no assumption on intermediate observations. -/
def Decides (L : Language) (f : ℕ → ℕ) : Prop :=
  ∀ w : Word, ∃ t ≤ f w.length,
    let c := S.tape w t
    S.M.delta c.state (c.tape c.head) = none ∧ (c.state ∈ S.A ↔ L w)

theorem stationary (w : Word) {t : ℕ}
    (halt : S.M.delta (S.tape w t).state ((S.tape w t).tape (S.tape w t).head) = none)
    {j : ℕ} (le : t ≤ j) : S.tape w j = S.tape w t := by
  induction j, le using Nat.le_induction with
  | base => rfl
  | succ j _ ih =>
    change TapeMachine.step S.M (S.tape w j) = S.tape w t
    rw [ih, TapeMachine.step, halt]

theorem all_times {L : Language} {f : ℕ → ℕ} (dec : S.Decides L f) (w : Word) :
    (L w → ∃ t ≤ f w.length, (S.config w t).state ∈ S.A) ∧
    (¬ L w → ∀ t, (S.config w t).state ∉ S.A) := by
  obtain ⟨t, ht, halt, answer⟩ := dec w
  constructor
  · intro yes
    exact ⟨t, ht, by rw [state_eq]; exact answer.mpr yes⟩
  · intro no j hit
    rw [state_eq] at hit
    apply no
    apply answer.mp
    rcases le_total t j with h | h
    · rw [S.stationary w halt h] at hit
      exact hit
    · rw [S.stationary w (S.absorbing _ hit _) h]
      exact hit

end Source

/-- TIME₁ uses a length bound only asymptotically. Finite exceptional
lengths must still have a halting witness in the same machine. -/
def Time1 (t : ℕ → ℝ) (L : Language) : Prop :=
  ∃ (S : Source) (f : ℕ → ℕ), S.Decides L f ∧ Within f t

structure Decoder (eps : ℚ) (p q s : ℕ) [Nonempty (Fin p ⊕ Fin p)] where
  layout : Layout p q s
  T : Alphabet (Fin p ⊕ Fin p)
  model : List (Layer (Fin p ⊕ Fin p))
  nonempty : model ≠ []
  common : ∀ B ∈ model, B.eps = eps
  a : ℕ
  positive : 0 < a
  history : ∀ w, StoredRun T.tokens model a w

namespace Decoder
variable {eps : ℚ} {p q s : ℕ} [Nonempty (Fin p ⊕ Fin p)]
  (D : Decoder eps p q s)

/-- The positive acceptance coordinate of the stored physical vector. -/
def observe : Readout :=
  storedCoordinate D.history (.inl (D.layout.slot .accept))

theorem observe_eq (w : Word) (s : ℕ) :
    D.observe w s = read ((D.history w).output (w.length+1+s)) (D.layout.slot .accept) := rfl

/-- An arbitrary certified rational history can be projected to its
stored vectors without changing the observation coordinate. -/
def of_run (L : Layout p q s) (T : Alphabet (Fin p ⊕ Fin p))
    (bs : List (Layer (Fin p ⊕ Fin p))) (ne : bs ≠ [])
    (common : ∀ B ∈ bs, B.eps = eps) {a guard : ℕ} (ha : 0 < a)
    (r : ∀ w, Run T bs a guard w) : Decoder eps p q s :=
  ⟨L,T,bs,ne,common,a,ha,fun w => (r w).stored⟩

theorem observe_of_run (L : Layout p q s) (T : Alphabet (Fin p ⊕ Fin p))
    (bs : List (Layer (Fin p ⊕ Fin p))) (ne : bs ≠ [])
    (common : ∀ B ∈ bs, B.eps = eps) {a guard : ℕ} (ha : 0 < a)
    (r : ∀ w, Run T bs a guard w) (w : Word) (k : ℕ) :
    (of_run L T bs ne common ha r).observe w k =
      read (liftVec ((r w).output (w.length+1+k))) (L.slot .accept) := rfl

/-- This property specifies just the local Lean 4.19 fixed evaluator. -/
def IsFixed : Prop := D.history = stored D.T D.model D.a

theorem observe_fixed (same : D.IsFixed) (w : Word) (k : ℕ) :
    D.observe w k = read (liftVec ((run D.T D.model D.a w).output (w.length+1+k)))
      (D.layout.slot .accept) := by
  unfold IsFixed at same
  rw [observe, same, read_stored]
  rfl

/-- The fixed rational thresholds are c/4 and c/2 with c = 1/4.
Both observation windows start at s = 0. -/
def NoDeadline (L : Language) : Prop :=
  (∀ w, L w → ∃ s, 1/8 ≤ D.observe w s) ∧
  (∀ w, ¬ L w → ∀ s, D.observe w s ≤ 1/16)

def ByDeadline (L : Language) (H : ℕ[X]) : Prop :=
  (∀ w, L w → ∃ s ≤ H.eval w.length, 1/8 ≤ D.observe w s) ∧
  (∀ w, ¬ L w → ∀ s ≤ H.eval w.length, D.observe w s ≤ 1/16)

theorem ByDeadline.hit_iff {L : Language} {H : ℕ[X]} (h : D.ByDeadline L H) (w : Word) :
    (∃ s ≤ H.eval w.length, 1/8 ≤ D.observe w s) ↔ L w := by
  refine ⟨?_, h.1 w⟩
  rintro ⟨s, hs, yes⟩
  by_contra no
  exact (by norm_num : ¬ (1:ℝ)/8 ≤ 1/16) (yes.trans (h.2 w no s hs))

end Decoder

/-- The loading window is measured after EOS. The absolute output index
i is zero-based. The same run supplies all earlier rows and every frame.
There is no acceptance premise for the suffix. -/
structure Handoff {eps : ℚ} {p s : ℕ} [Nonempty (Fin p ⊕ Fin p)]
    (S : Source) (D : Decoder eps p S.q s) (C₀ : ℕ) (w : Word) (i : ℕ) : Prop where
  eos : w.length + 2 ≤ i + 1
  bound : i + 1 ≤ w.length + 2 + C₀ * (w.length+1)^8
  before : ∀ j < i,
    |read ((D.history w).output j) (D.layout.slot .accept)| ≤ 1/16
  frames : ∀ t, ∃ u unit : ℝ, Frame D.layout S.A (S.config w t)
    ((D.history w).output (i+t)) u unit

namespace Handoff
variable {eps : ℚ} {p s : ℕ} [Nonempty (Fin p ⊕ Fin p)]
  {S : Source} {D : Decoder eps p S.q s} {C₀ : ℕ} {w : Word} {i : ℕ}

/-- Direct adapter for the K suffix in its iterate form. Error allowances
and grid units may vary with t. The control readout follows from Frame. -/
theorem of_frames (eos : w.length + 2 ≤ i + 1)
    (bound : i + 1 ≤ w.length + 2 + C₀ * (w.length+1)^8)
    (before : ∀ j < i,
      |read ((D.history w).output j) (D.layout.slot .accept)| ≤ 1/16)
    (u unit : ℕ → ℝ)
    (frames : ∀ t, Frame D.layout S.A
      ((Machine.step (TapeMachine.compile S.M))^[t]
        (NoPEPostload145.initial S.q₀ (w.map (symbol S.hm))))
      ((D.history w).output (i+t)) (u t) (unit t)) :
    Handoff S D C₀ w i := by
  refine ⟨eos, bound, before, fun t => ⟨u t, unit t, ?_⟩⟩
  rw [Source.config_eq]
  exact frames t

theorem high_iff (h : Handoff S D C₀ w i) (t : ℕ) :
    1/8 ≤ D.observe w (i - (w.length+1) + t) ↔ (S.config w t).state ∈ S.A := by
  have he := h.eos
  rw [Decoder.observe_eq, show w.length+1+(i-(w.length+1)+t) = i+t by omega]
  obtain ⟨_,_,f⟩ := h.frames t
  exact f.readout.2.2

/-- Characterize all high observations from EOS, including the equality
case at handoff. A strict prefix cannot contain a spurious hit. -/
theorem detect_iff (h : Handoff S D C₀ w i) (k : ℕ) :
    1/8 ≤ D.observe w k ↔
      ∃ t, w.length+1+k = i+t ∧ (S.config w t).state ∈ S.A := by
  have he := h.eos
  constructor
  · intro yes
    by_cases early : w.length+1+k < i
    · rw [Decoder.observe_eq] at yes
      exact False.elim ((by norm_num : ¬ (1:ℝ)/8 ≤ 1/16)
        ((yes.trans (le_abs_self _)).trans (h.before _ early)))
    · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt early)
      refine ⟨t, ht, (h.high_iff t).mp ?_⟩
      rwa [show i-(w.length+1)+t = k by omega]
  · rintro ⟨t,ht,hit⟩
    rw [show k = i-(w.length+1)+t by omega]
    exact (h.high_iff t).mpr hit

theorem low (h : Handoff S D C₀ w i)
    (no : ∀ t, (S.config w t).state ∉ S.A) (k : ℕ) : D.observe w k ≤ 1/16 := by
  rw [Decoder.observe_eq]
  by_cases early : w.length+1+k < i
  · exact (le_abs_self _).trans (h.before _ early)
  · obtain ⟨t, he⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt early)
    obtain ⟨_,_,f⟩ := h.frames t
    rw [he, f.readout.1 (no t)]
    norm_num

theorem timely (h : Handoff S D C₀ w i) {t b : ℕ} (ht : t ≤ b)
    (hit : (S.config w t).state ∈ S.A) :
    ∃ k ≤ C₀*(w.length+1)^8+b, 1/8 ≤ D.observe w k := by
  have endAt := h.bound
  exact ⟨i-(w.length+1)+t, by omega, (h.high_iff t).mpr hit⟩

end Handoff

/-- This is the remaining deployment obligation for an individual source.
Choose all parameters before the word, including the constant in (5.2). -/
def Deployed (eps : ℚ) (S : Source) : Prop :=
  ∃ (p s : ℕ) (_ : Nonempty (Fin p ⊕ Fin p)) (D : Decoder eps p S.q s) (C₀ : ℕ),
    D.IsFixed ∧ ∀ w, ∃ i, Handoff S D C₀ w i

def Supply (eps : ℚ) : Prop := ∀ S : Source, Deployed eps S

section Installed

open NoPEPostload145 NoPEPostloadRoundedRun A7
open F4FixedFeedbackSchedule CausalNetwork

variable {p s : ℕ} [Nonempty (Fin p ⊕ Fin p)]
    (S : Source) {L : Layout p S.q s} {D : SampleSlots.Layout p}
    {P : NativeTarget.Layout S.q S.m p}

omit [Nonempty (Fin p ⊕ Fin p)] in
/-- The loader uses K. The output block can have a different gain and
gate count. All we use here is the value of its LayerNorm parameter. -/
theorem common_epsilon_for_last (body : Body L P (TapeMachine.compile S.M))
    (hp : 0 < p) (eps K scalar : ℚ) (heps : 0 < eps)
    (last : Layer (Fin p ⊕ Fin p)) (hlast : last.eps = eps) :
    ∀ B ∈ (timedNetwork D body hp eps K scalar heps).map lower ++ [last], B.eps = eps := by
  intro B hb
  rcases List.mem_append.mp hb with pre | late
  · obtain ⟨b,hmem,eqB⟩ := List.mem_map.mp pre
    rw [← eqB]
    simp only [timedNetwork, NativeReaders.calculation, NativeReaders.withTail,
      MultiHeadPhysical.network, List.mem_cons, List.mem_map] at hmem
    rcases hmem with rfl | rfl | ⟨_,_,rfl⟩ <;> rfl
  · rw [List.mem_singleton.mp late]
    exact hlast

/-- Only the actual last layer is appended. Its exact identity is fixed
before any input word and used unchanged for both readout facts. -/
theorem deployed_of_last_frames (body : Body L P (TapeMachine.compile S.M))
    (hp : 0 < p) (eps K scalar : ℚ) (heps : 0 < eps)
    (last : Layer (Fin p ⊕ Fin p)) (hlast : last.eps = eps)
    (T : Alphabet (Fin p ⊕ Fin p)) (C₀ a : ℕ) (ha : 0 < a)
    (trace :
      let bs := timedNetwork D body hp eps K scalar heps
      let model := bs.map lower ++ [last]
      ∀ w : Word, let r := run T model a w
        ∃ i, w.length+2 ≤ i+1 ∧ i+1 ≤ w.length+2+C₀*(w.length+1)^8 ∧
          (∀ j < i, |read (liftVec (r.output j)) (L.slot .accept)| ≤ 1/16) ∧
          ∀ t, ∃ u unit : ℝ, Frame L S.A
            ((Machine.step (TapeMachine.compile S.M))^[t]
              (initial S.q₀ (w.map (symbol S.hm))))
            (liftVec (r.output (i+t))) u unit) :
    Deployed eps S := by
  let bs := timedNetwork D body hp eps K scalar heps
  let dec : Decoder eps p S.q s :=
    ⟨L,T,bs.map lower ++ [last],by simp,
      common_epsilon_for_last S (D := D) body hp eps K scalar heps last hlast,
      a,ha,stored T (bs.map lower ++ [last]) a⟩
  refine ⟨p,s,inferInstance,dec,C₀,rfl,?_⟩
  intro w
  obtain ⟨i,eos,limit,low,frames⟩ := trace w
  refine ⟨i,eos,limit,low,?_⟩
  intro t
  rw [S.config_eq]
  exact frames t

omit [Nonempty (Fin p ⊕ Fin p)] in
/-- All blocks of the timed loader and its final layer use the same ε. -/
theorem common_epsilon (pc : Fin s) (body : Body L P (TapeMachine.compile S.M))
    (hp : 0 < p) (eps K scalar : ℚ) (heps : 0 < eps) :
    let bs := timedNetwork D body hp eps K scalar heps
    let last := finalLayer L pc S.q₀ body.commit S.A (baseBlock D eps K heps) K
    ∀ B ∈ bs.map lower ++ [last], B.eps = eps :=
  common_epsilon_for_last S (D := D) body hp eps K scalar heps _ rfl

/-- Consumer of the two output facts in K's installed readout. The caller
can use the projections `out.1` and `fun t => (out.2 t).1`. The accuracy
margin and the separately returned threshold equivalence are unnecessary. -/
theorem deployed_of_frames (pc : Fin s) (body : Body L P (TapeMachine.compile S.M))
    (hp : 0 < p) (eps K scalar : ℚ) (heps : 0 < eps)
    (T : Alphabet (Fin p ⊕ Fin p)) (C₀ a : ℕ) (ha : 0 < a)
    (trace :
      let bs := timedNetwork D body hp eps K scalar heps
      let last := finalLayer L pc S.q₀ body.commit S.A (baseBlock D eps K heps) K
      let model := bs.map lower ++ [last]
      ∀ w : Word, let r := run T model a w
        ∃ i, w.length+2 ≤ i+1 ∧ i+1 ≤ w.length+2+C₀*(w.length+1)^8 ∧
          (∀ j < i, |read (liftVec (r.output j)) (L.slot .accept)| ≤ 1/16) ∧
          ∃ u unit : ℕ → ℝ, ∀ t, Frame L S.A
            ((Machine.step (TapeMachine.compile S.M))^[t]
              (initial S.q₀ (w.map (symbol S.hm))))
            (liftVec (r.output (i+t))) (u t) (unit t)) :
    Deployed eps S := by
  let last := finalLayer L pc S.q₀ body.commit S.A (baseBlock D eps K heps) K
  apply deployed_of_last_frames S (D := D) body hp eps K scalar heps last rfl T C₀ a ha
  dsimp only
  intro w
  obtain ⟨i,eos,limit,low,u,unit,frames⟩ := trace w
  exact ⟨i,eos,limit,low,fun t => ⟨u t,unit t,frames t⟩⟩

open T7FirstLower.Reached.Fixed (storeBits radiusQ)
open NoPEPostloadRoundedRun.Budget (dyadic)

/-- Legacy single-gain specialization (59cabe87). The large-gain premise
is independent of hk and may fail at the deployed loader gain. The unproved
loader obligations are the actual merge input, quiet prefix, exit fields,
carrier and time bound on the very network being installed. No numerical
prefix estimates or later observations are requested from the caller. -/
theorem deployed_of_install (W : Wiring L D P) (pc : Fin s) (distinct : pc ≠ L.initFlag)
    (body : Body L P (TapeMachine.compile S.M)) (ports : ClockPorts L D)
    (hp : 0 < p) (eps K scalar : ℚ) (heps : 0 < eps)
    (hk : ScaleBounds.gain eps ≤ K) (μ : ℝ) (hμ : 0 < μ)
    (floor : μ ≤ targetFloor D body eps) (large : (eps:ℝ) ≤ ((K:ℝ)*μ)^2)
    (T : Alphabet (Fin p ⊕ Fin p)) (fit : 2+body.width = p+p+A7.Gates S.q s)
    (heads : Fin 2 → Head p p) (g : Groups.Group p (2+body.width))
    (linear : g.D = 0) (matchA : g.A = body.commit) (C₀ : ℕ)
    (loader :
      let old := MultiHeadPhysical.block hp (by decide : 0 < 2) eps K heps heads g
      let bs := timedNetwork D body hp eps K scalar heps
      ∀ w : Word, ∃ (i : ℕ) (c : ℝ), w.length+2 ≤ i+1 ∧
        i+1 ≤ w.length+2+C₀*(w.length+1)^8 ∧
        (∀ j < i, let z := mergeInput T bs old w j
          Quiet L pc (A7.proposed body.commit z) ∧ ∃ v, z = pair v) ∧
        μ ≤ c ∧ ExitFields L pc (A7.proposed body.commit (mergeInput T bs old w i))
          c (Stack.encode (w.map (symbol S.hm)))) :
    Deployed eps S := by
  let bs := timedNetwork D body hp eps K scalar heps
  let last := finalLayer L pc S.q₀ body.commit S.A (baseBlock D eps K heps) K
  let guard := storeBits (radiusQ T) (bs.map lower ++ [last])
  obtain ⟨_,_,_,_,_,_,_,_,plan⟩ :=
    installed_readout W pc S.q₀ distinct (TapeMachine.compile S.M) body ports S.A
      hp eps K scalar heps hk μ hμ floor large T (symbol S.hm) fit heads g linear matchA
  obtain ⟨a,_,γ,_,precision,rows⟩ := plan C₀
  apply deployed_of_frames S (D := D) pc body hp eps K scalar heps T C₀ a precision.positive
  dsimp only
  intro w
  obtain ⟨i,c,eos,limit,pre,hc,exit⟩ := loader w
  have out := rows w i eos limit pre c hc exit
  exact ⟨i,eos,limit,out.1,allowance γ,
    fun t => dyadic (rowBits a w.length (i+t+1)+guard),fun t => (out.2 t).1⟩

end Installed

theorem without_deadline {eps : ℚ} {p s : ℕ} [Nonempty (Fin p ⊕ Fin p)]
    {S : Source} {D : Decoder eps p S.q s} {C₀ : ℕ}
    (h : ∀ w, ∃ i, Handoff S D C₀ w i) :
    D.NoDeadline (fun w => ∃ t, (S.config w t).state ∈ S.A) := by
  constructor
  · rintro w ⟨t, hit⟩
    obtain ⟨i,r⟩ := h w
    exact ⟨i-(w.length+1)+t, (r.high_iff t).mpr hit⟩
  · intro w no
    obtain ⟨i,r⟩ := h w
    exact r.low (fun t hit => no ⟨t,hit⟩)

/-- Forward recognition without a deadline, conditional on deployment.
Supply covers all sources. This proof applies it only to the single
machine constructed by the RE compiler. -/
theorem re_of_supply {eps : ℚ} (supply : Supply eps)
    {L : Language} (hL : REPred L) :
    ∃ (p q s : ℕ) (_ : Nonempty (Fin p ⊕ Fin p)) (D : Decoder eps p q s),
      D.IsFixed ∧ D.NoDeadline L := by
  obtain ⟨q,m,hq,hm,M,q₀,A,blank,halt,lang⟩ := T3RawSource.raw_machine_of_re hL
  let S : Source := ⟨q,m,hq,hm,M,q₀,A,blank,halt⟩
  obtain ⟨p,s,hp,D,C₀,same,h⟩ := supply S
  let _ := hp
  refine ⟨p,q,s,hp,D,same,?_⟩
  have heq : L = (fun w => ∃ t, (S.config w t).state ∈ S.A) :=
    funext fun w => propext (lang w)
  rw [heq]
  exact without_deadline h

/-- The polynomial deadline counts feedback steps only. -/
def deadline (C₀ : ℕ) (B : ℕ[X]) : ℕ[X] := C C₀ * (X + 1)^8 + B

theorem deadline_eval (C₀ : ℕ) (B : ℕ[X]) (n : ℕ) :
    (deadline C₀ B).eval n = C₀ * (n+1)^8 + B.eval n := by
  simp [deadline]

def augmented (t : ℕ → ℝ) (n : ℕ) := t n + ((n:ℝ)+1)^8

theorem deadline_within {t : ℕ → ℝ} (pos : PositiveTail t)
    {B : ℕ[X]} (major : Within B.eval t) (C₀ : ℕ) :
    Within (deadline C₀ B).eval (augmented t) := by
  obtain ⟨N,hN⟩ := pos
  obtain ⟨K,N',hK⟩ := major
  refine ⟨C₀+K, max N N', fun n hn => ?_⟩
  have h := hK n (le_trans (le_max_right _ _) hn)
  have ht := hN n (le_trans (le_max_left _ _) hn)
  change (↑((deadline C₀ B).eval n) : ℝ) ≤ (↑(C₀+K) : ℝ) * augmented t n
  change (↑(B.eval n) : ℝ) ≤ K*t n at h
  rw [deadline_eval, augmented]
  push_cast
  have hc : 0 ≤ (C₀ : ℝ) * t n := mul_nonneg (Nat.cast_nonneg _) ht.le
  have hk : 0 ≤ (K : ℝ) * ((n:ℝ)+1)^8 := by positivity
  linarith only [h, hc, hk]

/-- A decider's last step may coincide with the final observation.
Negative inputs remain low even beyond this deadline. -/
theorem with_deadline {eps : ℚ} {p s : ℕ} [Nonempty (Fin p ⊕ Fin p)]
    {S : Source} {D : Decoder eps p S.q s} {C₀ : ℕ}
    (h : ∀ w, ∃ i, Handoff S D C₀ w i)
    {L : Language} {f : ℕ → ℕ} (dec : S.Decides L f)
    {P : ℝ[X]} (pos : PositiveTail (realTime P)) (cost : Within f (realTime P)) :
    ∃ B : ℕ[X], (∀ n, f n ≤ B.eval n) ∧ Within B.eval (realTime P) ∧
      Within (deadline C₀ B).eval (augmented (realTime P)) ∧
      D.ByDeadline L (deadline C₀ B) ∧
      (∀ w, ¬ L w → ∀ k, D.observe w k ≤ 1/16) := by
  obtain ⟨B, cover, major⟩ := deadline_majorant pos cost
  have neg : ∀ w, ¬ L w → ∀ k, D.observe w k ≤ 1/16 := by
    intro w no
    obtain ⟨i,r⟩ := h w
    exact r.low ((S.all_times dec w).2 no)
  refine ⟨B, cover, major, deadline_within pos major C₀, ⟨?_,fun w no k _ => neg w no k⟩, neg⟩
  intro w yes
  obtain ⟨i,r⟩ := h w
  obtain ⟨t,ht,hit⟩ := (S.all_times dec w).1 yes
  rw [deadline_eval]
  exact r.timely (ht.trans (cover w.length)) hit

theorem time1_of_supply {eps : ℚ} (supply : Supply eps)
    {P : ℝ[X]} (pos : PositiveTail (realTime P)) {L : Language}
    (time : Time1 (realTime P) L) :
    ∃ (p q s : ℕ) (_ : Nonempty (Fin p ⊕ Fin p)) (D : Decoder eps p q s)
      (C₀ : ℕ) (B : ℕ[X]), D.IsFixed ∧ D.ByDeadline L (deadline C₀ B) ∧
        Within (deadline C₀ B).eval (augmented (realTime P)) := by
  obtain ⟨S,f,dec,cost⟩ := time
  obtain ⟨p,s,hp,D,C₀,same,h⟩ := supply S
  let _ := hp
  obtain ⟨B,_,_,size,ok,_⟩ := with_deadline h dec pos cost
  exact ⟨p,S.q,s,hp,D,C₀,B,same,ok,size⟩

/-! ## Bare tape input before fixing the two bit codes

As in the single-tape definition of TIME₁, q and m are arbitrary finite
cardinalities. Only the start state and blank witness nonemptiness. In
particular a one-state machine is allowed. All runs below are runs of
TapeMachine, with the head initially at zero. -/

structure Raw where
  q : ℕ
  m : ℕ
  M : TapeMachine.Program q m
  q₀ : Fin q
  A : Finset (Fin q)
  bit : Bool → Fin m
  distinct : bit false ≠ bit true
  blank : ∀ b, M.blank ≠ bit b
  absorbing : ∀ s ∈ A, ∀ x, M.delta s x = none

namespace Raw

open TapeMachine
variable (R : Raw)

def tape (w : Word) :=
  TapeMachine.run R.M (initial R.M.blank R.q₀ (w.map R.bit))

def Decides (L : Language) (f : ℕ → ℕ) : Prop :=
  ∀ w : Word, ∃ t ≤ f w.length,
    let c := R.tape w t
    R.M.delta c.state (c.tape c.head) = none ∧ (c.state ∈ R.A ↔ L w)

def instruction {q m q' m' : ℕ} (u : Fin q → Fin q') (v : Fin m → Fin m')
    (r : Instruction q m) : Instruction q' m' :=
  ⟨u r.next, v r.write, r.move⟩

/-- A single change of names for the whole transition table. The control
embedding leaves one fresh, unreachable state, so q' ≥ 2 even if q = 1. -/
structure Renaming (S : Source) where
  u : Fin R.q ↪ Fin S.q
  v : Fin R.m ↪ Fin S.m
  fresh : ∃ j, ∀ k, u k ≠ j
  start : S.q₀ = u R.q₀
  blank : S.M.blank = v R.M.blank
  bits : ∀ b, v (R.bit b) = symbol S.hm b
  accepts : ∀ j, u j ∈ S.A ↔ j ∈ R.A
  delta : ∀ j x, S.M.delta (u j) (v x) = (R.M.delta j x).map (instruction u v)

theorem renumber : ∃ S : Source, Nonempty (R.Renaming S) := by
  classical
  obtain ⟨m,hm,code,inj,bits⟩ := T3RawSource.number_symbols R.bit R.distinct
  let u : Fin R.q ↪ Fin (R.q+1) :=
    ⟨fun i => i.castSucc, fun _ _ h => Fin.ext (congrArg (fun j : Fin (R.q+1) => j.val) h)⟩
  let v : Fin R.m ↪ Fin m := ⟨code,inj⟩
  let : Nonempty (Fin R.q) := ⟨R.q₀⟩
  let : Nonempty (Fin R.m) := ⟨R.M.blank⟩
  have lu := Function.leftInverse_invFun u.injective
  have lv := Function.leftInverse_invFun v.injective
  let M : Program (R.q+1) m := ⟨v R.M.blank, fun j x =>
    (R.M.delta (Function.invFun u j) (Function.invFun v x)).map (instruction u v)⟩
  have blank : ∀ b, M.blank ≠ symbol hm b := by
    intro b
    rw [← bits]
    exact inj.ne (R.blank b)
  have halt : ∀ j ∈ R.A.map u, ∀ x, M.delta j x = none := by
    intro j hj x
    obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hj
    simp [M, lu k, R.absorbing k hk]
  have hq : 2 ≤ R.q+1 := by have := R.q₀.isLt; omega
  let S : Source := ⟨R.q+1,m,hq,hm,M,u R.q₀,R.A.map u,blank,halt⟩
  have fresh : ∀ k, u k ≠ Fin.last R.q := by
    intro k h
    exact k.isLt.ne (congrArg (fun j : Fin (R.q+1) => j.val) h)
  refine ⟨S, ⟨⟨u,v,⟨_,fresh⟩,rfl,rfl,bits,?_,?_⟩⟩⟩
  · intro j
    exact Finset.mem_map' u
  · intro j x
    change (R.M.delta (Function.invFun u (u j)) (Function.invFun v (v x))).map _ = _
    rw [lu j,lv x]

/-- Arbitrary finite label sets can first be presented by the existing
Fin-indexed tape machine. The two equivalences transport the entire
transition table, including none and every movement direction. -/
theorem of_finite {Q Γ : Type} [Finite Q] [Finite Γ] (start : Q) (blank : Γ)
    (bit : Bool → Γ) (A : Finset Q) (δ : Q → Γ → Option (Q × Γ × Move))
    (ne : bit false ≠ bit true) (sep : ∀ b, blank ≠ bit b)
    (halt : ∀ j ∈ A, ∀ x, δ j x = none) :
    ∃ (R : Raw) (u : Q ≃ Fin R.q) (v : Γ ≃ Fin R.m),
      R.q₀ = u start ∧ R.M.blank = v blank ∧ (∀ b, R.bit b = v (bit b)) ∧
      (∀ j, u j ∈ R.A ↔ j ∈ A) ∧
      (∀ j x, R.M.delta (u j) (v x) =
        (δ j x).map (fun r => ⟨u r.1,v r.2.1,r.2.2⟩)) ∧
      ∃ S, Nonempty (R.Renaming S) := by
  classical
  let _ := Fintype.ofFinite Q
  let _ := Fintype.ofFinite Γ
  let u := Fintype.equivFin Q
  let v := Fintype.equivFin Γ
  let M : Program (Fintype.card Q) (Fintype.card Γ) := ⟨v blank, fun j x =>
    (δ (u.symm j) (v.symm x)).map fun r => ⟨u r.1,v r.2.1,r.2.2⟩⟩
  have stop : ∀ j ∈ A.map u.toEmbedding, ∀ x, M.delta j x = none := by
    intro j hj x
    obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hj
    simp [M, halt k hk]
  let R : Raw := ⟨_,_,M,u start,A.map u.toEmbedding,v ∘ bit,
    v.injective.ne ne,fun b => v.injective.ne (sep b),stop⟩
  refine ⟨R,u,v,rfl,rfl,fun _ => rfl,fun _ => Finset.mem_map' u.toEmbedding,?_,R.renumber⟩
  intro j x
  simp [R,M]

namespace Renaming
variable {R} {S : Source} (e : R.Renaming S)

def config (c : Config R.q R.m) : Config S.q S.m :=
  ⟨e.u c.state, c.head, e.v ∘ c.tape⟩

theorem initial_eq (w : Word) :
    initial S.M.blank S.q₀ (w.map (symbol S.hm)) =
      e.config (initial R.M.blank R.q₀ (w.map R.bit)) := by
  have hw : w.map (symbol S.hm) = (w.map R.bit).map e.v := by
    rw [List.map_map]
    exact List.map_congr_left fun b _ => (e.bits b).symm
  rw [hw, e.blank, e.start]
  apply Config.ext
  · rfl
  · rfl
  · funext z
    cases z with
    | ofNat n => exact List.getD_map (n := n) (w.map R.bit) R.M.blank e.v
    | negSucc n => rfl

theorem execute_eq (r : Instruction R.q R.m) (c : Config R.q R.m) :
    execute (instruction e.u e.v r) (e.config c) = e.config (execute r c) := by
  apply Config.ext
  · rfl
  · rfl
  · funext z
    by_cases hz : z = c.head
    · subst z
      simp [config, execute, instruction]
    · simp [config, execute, instruction, Function.update_of_ne hz]

theorem step_eq (c : Config R.q R.m) :
    step S.M (e.config c) = e.config (step R.M c) := by
  unfold step
  have eq : S.M.delta (e.config c).state ((e.config c).tape (e.config c).head) =
      (R.M.delta c.state (c.tape c.head)).map (instruction e.u e.v) := e.delta _ _
  rw [eq]
  cases h : R.M.delta c.state (c.tape c.head) with
  | none => rfl
  | some r => exact e.execute_eq r c

theorem run_eq (c : Config R.q R.m) (t : ℕ) :
    TapeMachine.run S.M (e.config c) t = e.config (TapeMachine.run R.M c t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [TapeMachine.run, TapeMachine.run, ih, e.step_eq]

theorem tape_eq (w : Word) (t : ℕ) : S.tape w t = e.config (R.tape w t) := by
  unfold Source.tape Raw.tape
  rw [e.initial_eq, e.run_eq]

include e in
theorem unreachable : ∃ j : Fin S.q, ∀ w t, (S.config w t).state ≠ j := by
  obtain ⟨j,h⟩ := e.fresh
  refine ⟨j,fun w t => ?_⟩
  rw [S.state_eq,e.tape_eq]
  exact h _

include e in
theorem halt_iff (w : Word) (t : ℕ) :
    S.M.delta (S.tape w t).state ((S.tape w t).tape (S.tape w t).head) = none ↔
    R.M.delta (R.tape w t).state ((R.tape w t).tape (R.tape w t).head) = none := by
  rw [e.tape_eq]
  simp only [config, Function.comp_apply, e.delta, Option.map_eq_none_iff]

include e in
theorem accept_iff (w : Word) (t : ℕ) :
    (S.tape w t).state ∈ S.A ↔ (R.tape w t).state ∈ R.A := by
  rw [e.tape_eq]
  exact e.accepts _

include e in
theorem decides_iff (L : Language) (f : ℕ → ℕ) : S.Decides L f ↔ R.Decides L f := by
  simp only [Source.Decides, Raw.Decides, e.halt_iff, e.accept_iff]

end Renaming

end Raw

/-- Unrestricted finite cardinalities and arbitrary binary input names.
The timing function is unchanged by conversion to Source. -/
def TIME₁ (t : ℕ → ℝ) (L : Language) : Prop :=
  ∃ (R : Raw) (f : ℕ → ℕ), R.Decides L f ∧ Within f t

def P (L : Language) : Prop :=
  ∃ (R : Raw) (B : ℕ[X]), R.Decides L B.eval

theorem time1_iff (t : ℕ → ℝ) (L : Language) : TIME₁ t L ↔ Time1 t L := by
  constructor
  · rintro ⟨R,f,dec,cost⟩
    obtain ⟨S,⟨e⟩⟩ := R.renumber
    exact ⟨S,f,(e.decides_iff _ _).mpr dec,cost⟩
  · rintro ⟨S,f,dec,cost⟩
    have ne : symbol S.hm false ≠ symbol S.hm true := by
      intro h
      have := congrArg Fin.val h
      simp [RobustCodeStackDecode.symbol] at this
    exact ⟨⟨S.q,S.m,S.M,S.q₀,S.A,symbol S.hm,ne,S.blank,S.absorbing⟩,f,dec,cost⟩

/-! ## One numerical rule for the two observation conventions

An implementation is fixed before the language, source and word. Its
arguments describe the physical decoder, precision, word and row. It
does not receive a handoff signal or deadline. A partial implementation
must produce a certified complete stored row at every index on each
model used by the supply theorem. -/

structure Implementation where
  output : ∀ {p : ℕ} [Nonempty (Fin p ⊕ Fin p)],
    Alphabet (Fin p ⊕ Fin p) → List (Layer (Fin p ⊕ Fin p)) →
    ℕ → Word → ℕ → Option ((Fin p ⊕ Fin p) → ℚ)

namespace Implementation

/-- The local rule. The guard, precision and evaluator come from Fixed. -/
def fixed : Implementation where
  output T bs a w i := some ((run T bs a w).output i)

variable (E : Implementation) {eps : ℚ} {p q s : ℕ} [Nonempty (Fin p ⊕ Fin p)]

/-- The equality concerns the whole output vector on every row, including
prompt rows. A valid abstract error trajectory by itself does not suffice. -/
def SameRun (D : Decoder eps p q s) : Prop :=
  ∀ w i, ∃ y, E.output D.T D.model D.a w i = some y ∧
    (D.history w).output i = liftVec y

theorem fixed_same {D : Decoder eps p q s} (h : D.IsFixed) : fixed.SameRun D := by
  intro w i
  unfold Decoder.IsFixed at h
  exact ⟨_,rfl,by rw [h]; rfl⟩

theorem same_of_run (L : Layout p q s) (T : Alphabet (Fin p ⊕ Fin p))
    (bs : List (Layer (Fin p ⊕ Fin p))) (ne : bs ≠ [])
    (common : ∀ B ∈ bs, B.eps = eps) {a guard : ℕ} (ha : 0 < a)
    (r : ∀ w, Run T bs a guard w)
    (rows : ∀ w i, E.output T bs a w i = some ((r w).output i)) :
    E.SameRun (Decoder.of_run L T bs ne common ha r) :=
  fun w i => ⟨_,rows w i,rfl⟩

/-- Even if there are multiple certificates, they determine the same
stored outputs for this physical model. -/
theorem output_unique {D D' : Decoder eps p q s}
    (h : E.SameRun D) (h' : E.SameRun D')
    (t : D.T = D'.T) (bs : D.model = D'.model) (a : D.a = D'.a)
    (w : Word) (i : ℕ) : (D.history w).output i = (D'.history w).output i := by
  obtain ⟨x,hx,ox⟩ := h w i
  obtain ⟨y,hy,oy⟩ := h' w i
  rw [t,bs,a,hy] at hx
  rw [ox,oy,Option.some.inj hx]

/-- No chosen history in the read operation. Failure stays observable as
none. -/
def value (D : Decoder eps p q s) (w : Word) (k : ℕ) : Option ℝ :=
  (E.output D.T D.model D.a w (w.length+1+k)).map
    (fun y => (y (.inl (D.layout.slot .accept)) : ℝ))

theorem value_eq {D : Decoder eps p q s} (h : E.SameRun D) (w : Word) (k : ℕ) :
    E.value D w k = some (D.observe w k) := by
  obtain ⟨y,ey,hy⟩ := h w (w.length+1+k)
  rw [value,ey,Decoder.observe_eq,hy]
  rfl

/-- One selected index and a pair of rational thresholds under both
conventions. The bound, if present, includes its right endpoint. -/
def Recognizes (D : Decoder eps p q s) (L : Language) (H : Option ℕ[X]) : Prop :=
  E.SameRun D ∧
  (∀ w, L w → ∃ k, (∀ B ∈ H, k ≤ B.eval w.length) ∧
    ∃ y, E.value D w k = some y ∧ 1/8 ≤ y) ∧
  (∀ w, ¬ L w → ∀ k, (∀ B ∈ H, k ≤ B.eval w.length) →
    ∃ y, E.value D w k = some y ∧ y ≤ 1/16)

theorem no_deadline {D : Decoder eps p q s} (same : E.SameRun D)
    {L : Language} (h : D.NoDeadline L) : E.Recognizes D L none := by
  refine ⟨same,?_,?_⟩
  · intro w yes
    obtain ⟨k,hk⟩ := h.1 w yes
    exact ⟨k,by simp,_,E.value_eq same w k,hk⟩
  · intro w no k _
    exact ⟨_,E.value_eq same w k,h.2 w no k⟩

theorem by_deadline {D : Decoder eps p q s} (same : E.SameRun D)
    {L : Language} {B : ℕ[X]} (h : D.ByDeadline L B) :
    E.Recognizes D L (some B) := by
  refine ⟨same,?_,?_⟩
  · intro w yes
    obtain ⟨k,le,hk⟩ := h.1 w yes
    exact ⟨k,by simpa using le,_,E.value_eq same w k,hk⟩
  · intro w no k le
    exact ⟨_,E.value_eq same w k,h.2 w no k (le B rfl)⟩

/-- This supply fixes the implementation first, then a single decoder per
machine. It never asks for the recognition conclusion or a deadline. -/
def Deployed (eps : ℚ) (S : Source) : Prop :=
  ∃ (p s : ℕ) (_ : Nonempty (Fin p ⊕ Fin p)) (D : Decoder eps p S.q s) (C₀ : ℕ),
    E.SameRun D ∧ ∀ w, ∃ i, Handoff S D C₀ w i

def Supply (eps : ℚ) : Prop := ∀ S : Source, E.Deployed eps S

theorem fixed_deployed {S : Source} (h : NoPERecognition145.Deployed eps S) :
    fixed.Deployed eps S := by
  obtain ⟨p,s,hp,D,C₀,same,trace⟩ := h
  exact ⟨p,s,hp,D,C₀,fixed_same same,trace⟩

theorem fixed_supply (h : NoPERecognition145.Supply eps) : fixed.Supply eps :=
  fun S => fixed_deployed (h S)

def Unrestricted (eps : ℚ) (L : Language) : Prop :=
  ∃ (p q s : ℕ) (_ : Nonempty (Fin p ⊕ Fin p)) (D : Decoder eps p q s),
    E.Recognizes D L none

def PolynomialTime (eps : ℚ) (L : Language) : Prop :=
  ∃ (p q s : ℕ) (_ : Nonempty (Fin p ⊕ Fin p)) (D : Decoder eps p q s)
    (H : ℕ[X]), E.Recognizes D L (some H)

theorem re_subset (supply : E.Supply eps) {L : Language} (hL : REPred L) :
    E.Unrestricted eps L := by
  obtain ⟨q,m,hq,hm,M,q₀,A,blank,halt,lang⟩ := T3RawSource.raw_machine_of_re hL
  let S : Source := ⟨q,m,hq,hm,M,q₀,A,blank,halt⟩
  obtain ⟨p,s,hp,D,_,same,h⟩ := supply S
  let _ := hp
  refine ⟨p,q,s,hp,D,E.no_deadline same ?_⟩
  have heq : L = (fun w => ∃ t, (S.config w t).state ∈ S.A) :=
    funext fun w => propext (lang w)
  rw [heq]
  exact without_deadline h

theorem time1_subset (supply : E.Supply eps) {B : ℝ[X]}
    (pos : PositiveTail (realTime B)) {L : Language} (time : TIME₁ (realTime B) L) :
    ∃ (p q s : ℕ) (_ : Nonempty (Fin p ⊕ Fin p)) (D : Decoder eps p q s)
      (C₀ : ℕ) (A : ℕ[X]), E.Recognizes D L (some (deadline C₀ A)) ∧
      Within (deadline C₀ A).eval (augmented (realTime B)) := by
  obtain ⟨S,f,dec,cost⟩ := (time1_iff _ _).mp time
  obtain ⟨p,s,hp,D,C₀,same,h⟩ := supply S
  let _ := hp
  obtain ⟨A,_,_,size,ok,_⟩ := with_deadline h dec pos cost
  exact ⟨p,S.q,s,hp,D,C₀,A,E.by_deadline same ok,size⟩

/-- A polynomial decider can have a zero clock. Use its given natural
polynomial directly, without an eventual positivity assumption. -/
theorem p_subset (supply : E.Supply eps) {L : Language} (hL : P L) :
    E.PolynomialTime eps L := by
  obtain ⟨R,B,dec⟩ := hL
  obtain ⟨S,⟨e⟩⟩ := R.renumber
  have answer := S.all_times ((e.decides_iff _ _).mpr dec)
  obtain ⟨p,s,hp,D,C₀,same,h⟩ := supply S
  let _ := hp
  refine ⟨p,S.q,s,hp,D,deadline C₀ B,E.by_deadline same ⟨?_,?_⟩⟩
  · intro w yes
    obtain ⟨i,r⟩ := h w
    obtain ⟨t,le,hit⟩ := (answer w).1 yes
    rw [deadline_eval]
    exact r.timely le hit
  · intro w no k _
    obtain ⟨i,r⟩ := h w
    exact r.low ((answer w).2 no) k

theorem lower_inclusions (supply : E.Supply eps) :
    (∀ L : Language, REPred L → E.Unrestricted eps L) ∧
    (∀ L : Language, P L → E.PolynomialTime eps L) :=
  ⟨fun _ => E.re_subset supply, fun _ => E.p_subset supply⟩

end Implementation


/-! ## The sharper G.5 load time and the polynomial deadline

The physical proof must identify the actual handoff with the position
computed by the schedule. Keep the elapsed count from EOS separate
from its polynomial envelope. Both constants are fixed before the word. -/

open ReferenceLoaderCost ConstantParserPrefixCost G5SharpLoadTime

structure LoadClock (P₀ : G5SharpLoadTime.Program) (p n i : ℕ) where
  s : ℕ
  nodes : Fin n → ℤ
  num : Fin n → ℕ
  bits : Fin n → ℕ
  c : Timing n
  clocks : LocalClocks P₀ p s nodes num bits c
  parse : c.parseConstants + c.recoverLength ≤
    parserTicks P₀.payloads + C7R7Loader.publicationCoefficient * C7R5Sizes.L (n+2)^5
  index : i+1 = (referenceSchedule p s nodes c).handoffPosition

namespace LoadClock

variable {P₀ : G5SharpLoadTime.Program} {p n i : ℕ} (clock : LoadClock P₀ p n i)

include clock in
theorem sharp : i-(n+1) ≤ P₀.D p * (n+2)^7 * logN n^2 := by
  have h := sharp_load_time P₀ p clock.s clock.nodes clock.num clock.bits clock.c
    clock.clocks clock.parse
  rw [← clock.index] at h
  omega

include clock in
theorem polynomial : i+1 ≤ n+2 + P₀.C p * (n+1)^8 := by
  have h := clock.sharp.trans (polynomial_deadline P₀ p n)
  omega

end LoadClock

/-! ## Effective simulation at the same stored rows -/

open NoPEPostload145 (Precision rowBits ratio)
open NoPEPostloadRoundedRun
open NoPEPostloadRoundedRun.Budget (dyadic dyadic_nonneg dyadic_antitone)
open NoPETargetWeightedCertificate (err selected_weighted)

/-- The grid unit and the weighted stack allowance are different numbers.
Pay the former at the actual handoff, then use monotonicity of the grid. -/
theorem grid_margin {m D a b q n i : ℕ} {Λ J μ C₂ G γ ρ : ℝ} {eps K : ℚ}
    (plan : Precision m D a b q Λ J μ C₂ G γ ρ eps K)
    (start : n+2 ≤ i+1) (stop : i+1 ≤ n+2+D*(n+1)^8) (guard t : ℕ) :
    dyadic (rowBits a n (i+t+1)+guard) ≤ TargetRow.margin m := by
  have h := (plan.loader n (i+1) start stop).2 guard μ 0 le_rfl le_rfl
    (mul_nonneg plan.local_nonneg (mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans plan.expanding) _))
      (dyadic_nonneg _)))
  simp only [mul_zero, zero_div, add_zero] at h
  have hd := dyadic_nonneg (rowBits a n (i+1)+guard)
  have hb := one_le_pow₀ (n := n) (Stack.base_gt_one m).le
  have hh := (le_mul_of_one_le_left (mul_nonneg (by norm_num : (0:ℝ) ≤ 12) hd) hb).trans h
  have step : rowBits a n (i+1)+guard ≤ rowBits a n (i+t+1)+guard := by
    unfold rowBits
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
  exact (dyadic_antitone step).trans (by linarith only [hh,hd,plan.margin])

theorem stack_unique {m : ℕ} {xs ys : List (Fin m)} {z : ℝ}
    (hx : err xs z ≤ TargetRow.margin m) (hy : err ys z ≤ TargetRow.margin m) :
    xs = ys := by
  have top {xs ys : List (Fin m)} {z : ℝ}
      (h₁ : err xs z ≤ TargetRow.margin m) (h₂ : err ys z ≤ TargetRow.margin m) :
      Stack.top xs ≤ Stack.top ys := by
    have near {v : List (Fin m)} (h : err v z ≤ TargetRow.margin m) :
        |z - Stack.encode v| ≤ TargetRow.margin m :=
      (NoPETargetWeightedCertificate.absolute_le_weighted v z).trans h
    by_contra hn
    have h := (TargetRow.threshold_correct (k := Stack.top xs) xs z (near h₁)).symm.trans
      (TargetRow.threshold_correct ys z (near h₂))
    simp [hn] at h
  induction xs generalizing ys z with
  | nil =>
    have eq := top hy hx
    cases ys with
    | nil => rfl
    | cons y ys => simp [Stack.top] at eq
  | cons x xs ih =>
    have eq := le_antisymm (top hx hy) (top hy hx)
    cases ys with
    | nil => simp [Stack.top] at eq
    | cons y ys =>
      have xy : x = y := Fin.ext (Nat.succ.inj eq)
      subst y
      exact congrArg (List.cons x) (ih
        ((selected_weighted .pop (x::xs) z).trans hx)
        ((selected_weighted .pop (x::ys) z).trans hy))

/-- A predicate on stored coordinates only. The reference configuration
and the handoff time are not inputs to the readout. -/
def Decodes {p q m s : ℕ} (L : Layout p q s)
    (y : (Fin p ⊕ Fin p) → ℝ) (C : Machine.Config q m) : Prop :=
  1/8 ≤ read y (L.slot (.control C.state)) ∧
  err C.left (ratio L y (L.slot .left)) ≤ TargetRow.margin m ∧
  err C.right (ratio L y (L.slot .right)) ≤ TargetRow.margin m

theorem frame_decode {p q m s : ℕ} {L : Layout p q s}
    {y : (Fin p ⊕ Fin p) → ℝ} {C : Machine.Config q m} {A : Finset (Fin q)}
    {u unit : ℝ} (f : Frame L A C y u unit) (hu : u ≤ TargetRow.margin m) :
    ∀ C' : Machine.Config q m, Decodes L y C' ↔ C' = C := by
  obtain ⟨_,_,_,stored⟩ := f.stored
  have control := stored.observation.2.2.1
  intro C'
  constructor
  · rintro ⟨active,left,right⟩
    apply Machine.Config.ext
    · by_contra h
      rw [control,A7Platform.control,if_neg h] at active
      norm_num at active
    · exact stack_unique left (f.left.trans hu)
    · exact stack_unique right (f.right.trans hu)
  · rintro rfl
    refine ⟨?_,f.left.trans hu,f.right.trans hu⟩
    rw [control,A7Platform.control,if_pos rfl]
    exact le_trans (by norm_num : (1:ℝ)/8 ≤ 1/4) stored.base

/-- The sharper elapsed count, both error bounds and all configuration
witnesses refer to the same run and the same absolute handoff index. -/
structure Simulation {eps : ℚ} {p s : ℕ} [Nonempty (Fin p ⊕ Fin p)]
    (S : Source) (D : Decoder eps p S.q s) (P₀ : G5SharpLoadTime.Program)
    (a : ℕ) (w : Word) (i : ℕ) : Prop where
  handoff : Handoff S D (P₀.C a) w i
  elapsed : i-(w.length+1) ≤ P₀.D a * (w.length+2)^7 * logN w.length^2
  margins : ∀ t, ∃ u unit : ℝ, Frame D.layout S.A (S.config w t)
    ((D.history w).output (i+t)) u unit ∧
    u ≤ TargetRow.margin S.m ∧ unit ≤ TargetRow.margin S.m

theorem Simulation.decode {eps : ℚ} {p s : ℕ} [Nonempty (Fin p ⊕ Fin p)]
    {S : Source} {D : Decoder eps p S.q s} {P₀ : G5SharpLoadTime.Program}
    {a i : ℕ} {w : Word} (h : Simulation S D P₀ a w i) {E : Implementation}
    (same : E.SameRun D) (t : ℕ) :
    ∃ y, E.output D.T D.model D.a w (i+t) = some y ∧
      ∀ C : Machine.Config S.q S.m, Decodes D.layout (liftVec y) C ↔ C = S.config w t := by
  obtain ⟨y,hy,eq⟩ := same w (i+t)
  obtain ⟨_,_,f,hu,_⟩ := h.margins t
  rw [eq] at f
  exact ⟨y,hy,frame_decode f hu⟩

namespace Implementation

def Effective (E : Implementation) (eps : ℚ) (S : Source) : Prop :=
  ∃ (p s : ℕ) (_ : Nonempty (Fin p ⊕ Fin p)) (D : Decoder eps p S.q s)
    (P₀ : G5SharpLoadTime.Program) (a : ℕ),
    E.SameRun D ∧ ∀ w, ∃ i, Simulation S D P₀ a w i

theorem Effective.deployed {E : Implementation} {eps : ℚ} {S : Source}
    (h : E.Effective eps S) : E.Deployed eps S := by
  obtain ⟨p,s,hp,D,P₀,a,same,trace⟩ := h
  exact ⟨p,s,hp,D,P₀.C a,same,fun w => (trace w).imp fun _ sim => sim.handoff⟩

/-- The supplied facts are the physical clock and the K fields. Neither
an elapsed bound nor a decoding conclusion is required as input. -/
theorem of_clock (E : Implementation) {eps : ℚ} {p s : ℕ}
    [Nonempty (Fin p ⊕ Fin p)] {S : Source} {D : Decoder eps p S.q s}
    (same : E.SameRun D) (P₀ : G5SharpLoadTime.Program) (a : ℕ)
    (trace : ∀ w : Word, ∃ i, Nonempty (LoadClock P₀ a w.length i) ∧
      w.length+2 ≤ i+1 ∧
      (∀ j < i, |read ((D.history w).output j) (D.layout.slot .accept)| ≤ 1/16) ∧
      ∀ t, ∃ u unit : ℝ, Frame D.layout S.A (S.config w t)
        ((D.history w).output (i+t)) u unit ∧
        u ≤ TargetRow.margin S.m ∧ unit ≤ TargetRow.margin S.m) :
    E.Effective eps S := by
  refine ⟨p,s,inferInstance,D,P₀,a,same,?_⟩
  intro w
  obtain ⟨i,⟨clock⟩,eos,before,frames⟩ := trace w
  refine ⟨i,⟨eos,clock.polynomial,before,?_⟩,clock.sharp,frames⟩
  intro t
  obtain ⟨u,unit,f,_,_⟩ := frames t
  exact ⟨u,unit,f⟩

/-- Read a reached model with the actual guard of its complete layer
list. The precision plan supplies the grid bound even on the first row.
The loading clock supplies the polynomial envelope used by that plan. -/
theorem effective_of_run (E : Implementation) {eps K : ℚ} {p s : ℕ}
    [Nonempty (Fin p ⊕ Fin p)] (S : Source) (L : Layout p S.q s)
    (T : Alphabet (Fin p ⊕ Fin p)) (bs : List (Layer (Fin p ⊕ Fin p)))
    (ne : bs ≠ []) (common : ∀ B ∈ bs, B.eps = eps)
    (P₀ : G5SharpLoadTime.Program) (k : ℕ) {a b guard : ℕ} {Λ J μ C₂ G γ ρ : ℝ}
    (plan : Precision S.m (P₀.C k) a b S.q Λ J μ C₂ G γ ρ eps K)
    (r : ∀ w, Run T bs a guard w)
    (rows : ∀ w i, E.output T bs a w i = some ((r w).output i))
    (trace : ∀ w : Word, ∃ i, Nonempty (LoadClock P₀ k w.length i) ∧
      w.length+2 ≤ i+1 ∧
      (∀ j < i, |read (liftVec ((r w).output j)) (L.slot .accept)| ≤ 1/16) ∧
      ∀ t, Frame L S.A ((Machine.step (TapeMachine.compile S.M))^[t]
        (NoPEPostload145.initial S.q₀ (w.map (symbol S.hm))))
        (liftVec ((r w).output (i+t))) (NoPEPostload145.allowance γ t)
        (dyadic (rowBits a w.length (i+t+1)+guard))) :
    E.Effective eps S := by
  apply E.of_clock (S := S) (E.same_of_run L T bs ne common plan.positive r rows) P₀ k
  intro w
  obtain ⟨i,⟨clock⟩,eos,before,frames⟩ := trace w
  refine ⟨i,⟨clock⟩,eos,before,?_⟩
  intro t
  rw [S.config_eq]
  exact ⟨_,_,frames t,(NoPEPostload145.allowance_le plan.positive_cap.le t).trans plan.margin,
    grid_margin plan eos clock.polynomial guard t⟩

theorem effective_lower (E : Implementation) {eps : ℚ} (h : ∀ S, E.Effective eps S) :
    (∀ L : Language, REPred L → E.Unrestricted eps L) ∧
    (∀ L : Language, P L → E.PolynomialTime eps L) :=
  E.lower_inclusions fun S => (h S).deployed

end Implementation

/-- The carrier lower bound is about the proposed main register of
the old merge. ExitFields reads that exact register at the same row. -/
theorem exit_carrier {p q s : ℕ} {L : Layout p q s} (N : NoPELayout.Layout p)
    (slot : L.slot .carrier = Initialization.slot N.base 0)
    {pc : Fin s} {v : Fin p → ℝ} {μ c r : ℝ} (h : NoPEPostload145.ExitFields L pc v c r)
    (bound : μ ≤ v (Initialization.slot N.base 0)) : μ ≤ c := by
  rw [← h.carrier,slot]
  exact bound

/-- Convert the absolute clock once. The first feedback row costs one
step beyond EOS, so feedback index zero still contributes one. -/
theorem LoadClock.feedback {P₀ : G5SharpLoadTime.Program} {d n k : ℕ}
    (clock : LoadClock P₀ d n (n+2+k)) :
    k+1 ≤ P₀.D d * (n+2)^7 * logN n^2 ∧ k+1 ≤ P₀.C d * (n+1)^8 := by
  have h := clock.sharp
  rw [show n+2+k-(n+1) = k+1 by omega] at h
  exact ⟨h,h.trans (polynomial_deadline _ _ _)⟩

/-! ## The standard run and its fixed physical width

The maximum persistent dimension on the deployed models is the hidden
stream width. In particular the terminal FFN may use more temporary
neurons. The proof of Shape is independent of the word and the horizon. -/

namespace Implementation
open NoPEStandardWindowRun (Shape)
open NoPEPostload145 (lower)
open CausalNetwork

def standard (eps : ℚ) : Implementation where
  output {p} _ T bs a w i := by
    classical
    exact if hs : Shape bs eps (p+p) then
      some ((NoPEStandardWindowRun.run T bs a (p+p) hs w).output i)
    else none

variable {eps : ℚ} {p q s : ℕ} [Nonempty (Fin p ⊕ Fin p)]
    {bs : List (Layer (Fin p ⊕ Fin p))}

theorem standard_row (T : Alphabet (Fin p ⊕ Fin p)) (hs : Shape bs eps (p+p))
    (a : ℕ) (w : Word) (i : ℕ) :
    (standard eps).output T bs a w i =
      some ((NoPEStandardWindowRun.run T bs a (p+p) hs w).output i) := by
  simp [standard,hs]

theorem standard_exact (T : Alphabet (Fin p ⊕ Fin p)) (hs : Shape bs eps (p+p))
    (a : ℕ) (w : Word) :
    let r := NoPEStandardWindowRun.run T bs a (p+p) hs w
    NoPEStandardWindowRun.Execution a (w.length+2) (NoPEStandardWindowRun.guard T bs (p+p))
      (NoPEStandardWindowRun.Cev T bs) (NoPEStandardWindowRun.noPERadius T) bs r.input r.output ∧
    ∀ i, (standard eps).output T bs a w i = some (r.output i) :=
  ⟨NoPEStandardWindowRun.run_exact T bs a (p+p) hs w,standard_row T hs a w⟩

omit [Nonempty (Fin p ⊕ Fin p)] in
theorem standard_shape {H d H' d' : ℕ}
    (pre : List (AttentionBlock.Parameters p H p d))
    (last : AttentionBlock.Parameters p H' p d')
    (pos : 0 < eps) (common : ∀ B ∈ pre.map lower ++ [lower last], B.eps = eps) :
    Shape (pre.map lower ++ [lower last]) eps (p+p) := by
  refine ⟨pos,common,by simp,?_⟩
  intro B h
  rcases List.mem_append.mp h with old | final
  · obtain ⟨b,_,rfl⟩ := List.mem_map.mp old
    exact fun _ => Nat.le_add_right p p
  · rw [List.mem_singleton.mp final]
    exact fun _ => Nat.le_add_right p p

/-- The standard rule cannot witness successful recognition by silently
falling back to some other evaluator on an ill-shaped model. -/
theorem standard_shape_of_same {D : Decoder eps p q s} (h : (standard eps).SameRun D) :
    Shape D.model eps (p+p) := by
  obtain ⟨y,hy,_⟩ := h [] 1
  by_contra bad
  simp [standard,bad] at hy

theorem standard_same {D : Decoder eps p q s} (h : (standard eps).SameRun D)
    (hs : Shape D.model eps (p+p)) (w : Word) (i : ℕ) :
    (D.history w).output i = liftVec
      ((NoPEStandardWindowRun.run D.T D.model D.a (p+p) hs w).output i) := by
  obtain ⟨y,hy,eq⟩ := h w i
  rw [standard_row D.T hs] at hy
  rw [eq,← Option.some.inj hy]

/-- Recover the full configuration and the positive acceptance slot on
the same output vector. The clock and precision bounds belong to this
very simulation, including the initial frame at t = 0. -/
theorem standard_decode {S : Source} {D : Decoder eps p S.q s}
    {P₀ : G5SharpLoadTime.Program} {d i : ℕ} {w : Word}
    (same : (standard eps).SameRun D) (sim : Simulation S D P₀ d w i) (t : ℕ) :
    let r := NoPEStandardWindowRun.run D.T D.model D.a (p+p) (standard_shape_of_same same) w
    let y := liftVec (r.output (i+t))
    (∀ C : Machine.Config S.q S.m, Decodes D.layout y C ↔ C = S.config w t) ∧
    (1/8 ≤ read y (D.layout.slot .accept) ↔ (S.tape w t).state ∈ S.A) := by
  obtain ⟨_,_,f,margin,_⟩ := sim.margins t
  rw [standard_same same (standard_shape_of_same same)] at f
  exact ⟨frame_decode f margin,by rw [← S.state_eq]; exact f.readout.2.2⟩

theorem standard_hit {D : Decoder eps p q s} {L : Language} {H : Option ℕ[X]}
    (h : (standard eps).Recognizes D L H) (w : Word) :
    (∃ k, (∀ B ∈ H, k ≤ B.eval w.length) ∧ (1/8 : ℚ) ≤
      (NoPEStandardWindowRun.run D.T D.model D.a (p+p) (standard_shape_of_same h.1) w).output
        (w.length+1+k) (.inl (D.layout.slot .accept))) ↔ L w := by
  let hs := standard_shape_of_same h.1
  let r := NoPEStandardWindowRun.run D.T D.model D.a (p+p) hs w
  have seen (k : ℕ) :
      (1/8 : ℚ) ≤ r.output (w.length+1+k) (.inl (D.layout.slot .accept)) ↔
      1/8 ≤ D.observe w k := by
    rw [Decoder.observe_eq,standard_same h.1 hs]
    change _ ↔ (1/8 : ℝ) ≤ (↑(r.output (w.length+1+k) (.inl (D.layout.slot .accept))) : ℝ)
    rw [← Rat.cast_le (K := ℝ)]
    norm_num
  constructor
  · rintro ⟨k,le,hk⟩
    apply Classical.byContradiction
    intro no
    obtain ⟨y,ey,lo⟩ := h.2.2 w no k le
    rw [(standard eps).value_eq h.1] at ey
    have hit := (seen k).mp hk
    exact (by norm_num : ¬(1:ℝ)/8 ≤ 1/16) (hit.trans ((Option.some.inj ey).trans_le lo))
  · intro yes
    obtain ⟨k,le,y,ey,high⟩ := h.2.1 w yes
    rw [(standard eps).value_eq h.1] at ey
    exact ⟨k,le,(seen k).mpr (high.trans_eq (Option.some.inj ey).symm)⟩

/-- The actual rational window computation uses the same stored vector,
including at EOS and at the upper endpoint. -/
theorem standard_window {D : Decoder eps p q s} {L : Language} {B : ℕ[X]}
    (h : (standard eps).Recognizes D L (some B)) (w : Word) :
    NoPEStandardWindowRun.windowBit D.T (standard_shape_of_same h.1) D.a
      (.inl (D.layout.slot .accept)) (1/8) w (B.eval w.length) = true ↔ L w := by
  rw [NoPEStandardWindowRun.windowBit_iff]
  simpa using standard_hit h w

/-- Specialize the effective interface to the standard rule. Feedback
index k is the (k+1)-st generated row after EOS. The physical clock,
low prefix, and whole simulation suffix use that one position. -/
theorem standard_feedback {K : ℚ} (S : Source) (L : Layout p S.q s)
    (T : Alphabet (Fin p ⊕ Fin p)) (ne : bs ≠ []) (hs : Shape bs eps (p+p))
    (P₀ : G5SharpLoadTime.Program) (d : ℕ) {a b : ℕ} {Λ J μ C₂ G γ ρ : ℝ}
    (plan : Precision S.m (P₀.C d) a b S.q Λ J μ C₂ G γ ρ eps K)
    (trace : ∀ w : Word, let r := NoPEStandardWindowRun.run T bs a (p+p) hs w
      let guard := NoPEStandardWindowRun.guard T bs (p+p)
      ∃ k : ℕ, let i := w.length+2+k
        Nonempty (LoadClock P₀ d w.length i) ∧
        (∀ j < i, |read (liftVec (r.output j)) (L.slot .accept)| ≤ 1/16) ∧
        ∀ t, Frame L S.A ((Machine.step (TapeMachine.compile S.M))^[t]
          (NoPEPostload145.initial S.q₀ (w.map (symbol S.hm))))
          (liftVec (r.output (i+t))) (NoPEPostload145.allowance γ t)
          (dyadic (rowBits a w.length (i+t+1)+guard))) :
    (standard eps).Effective eps S := by
  apply (standard eps).effective_of_run S L T bs ne hs.uniform P₀ d plan
    (NoPEStandardWindowRun.run T bs a (p+p) hs) (fun w => (standard_exact T hs a w).2)
  intro w
  obtain ⟨k,clock,low,frames⟩ := trace w
  exact ⟨w.length+2+k,clock,by omega,low,frames⟩

/-- A polynomial decider yields the Boolean result of the concrete
inclusive window on the very same decoder as the gap certificate. -/
theorem standard_p (supply : (standard eps).Supply eps) {L : Language} (hL : P L) :
    ∃ (p q s : ℕ) (_ : Nonempty (Fin p ⊕ Fin p)) (D : Decoder eps p q s)
      (B : ℕ[X]) (hs : Shape D.model eps (p+p)),
      (standard eps).Recognizes D L (some B) ∧ ∀ w,
      NoPEStandardWindowRun.windowBit D.T hs D.a (.inl (D.layout.slot .accept))
        (1/8) w (B.eval w.length) = true ↔ L w := by
  obtain ⟨p,q,s,hp,D,B,h⟩ := (standard eps).p_subset supply hL
  let _ := hp
  exact ⟨p,q,s,hp,D,B,standard_shape_of_same h.1,h,standard_window h⟩

/-- The same physical rule gives unbounded detection. -/
theorem standard_re (supply : (standard eps).Supply eps) {L : Language} (hL : REPred L) :
    ∃ (p q s : ℕ) (_ : Nonempty (Fin p ⊕ Fin p)) (D : Decoder eps p q s)
      (hs : Shape D.model eps (p+p)),
      (standard eps).Recognizes D L none ∧ ∀ w,
      (∃ t, (1/8 : ℚ) ≤ (NoPEStandardWindowRun.run D.T D.model D.a (p+p) hs w).output
        (w.length+1+t) (.inl (D.layout.slot .accept))) ↔ L w := by
  obtain ⟨p,q,s,hp,D,h⟩ := (standard eps).re_subset supply hL
  let _ := hp
  let hs := standard_shape_of_same h.1
  refine ⟨p,q,s,hp,D,hs,h,?_⟩
  intro w
  simpa using standard_hit h w

theorem standard_time1 (supply : (standard eps).Supply eps) {B : ℝ[X]}
    (pos : PositiveTail (realTime B)) {L : Language} (time : TIME₁ (realTime B) L) :
    ∃ (p q s : ℕ) (_ : Nonempty (Fin p ⊕ Fin p)) (D : Decoder eps p q s)
      (C₀ : ℕ) (A : ℕ[X]) (hs : Shape D.model eps (p+p)),
      (standard eps).Recognizes D L (some (deadline C₀ A)) ∧
      Within (deadline C₀ A).eval (augmented (realTime B)) ∧
      ∀ w, NoPEStandardWindowRun.windowBit D.T hs D.a (.inl (D.layout.slot .accept))
        (1/8) w ((deadline C₀ A).eval w.length) = true ↔ L w := by
  obtain ⟨p,q,s,hp,D,C₀,A,h,size⟩ := (standard eps).time1_subset supply pos time
  let _ := hp
  exact ⟨p,q,s,hp,D,C₀,A,standard_shape_of_same h.1,h,size,standard_window h⟩

end Implementation

section DualInstall
open NoPEPostload145 A7 F4FixedFeedbackSchedule CausalNetwork

variable {p s : ℕ} [Nonempty (Fin p ⊕ Fin p)]
    (S : Source) {L : Layout p S.q s} {D : SampleSlots.Layout p}
    {P : NativeTarget.Layout S.q S.m p}

/-- The deployed dual-gain call for the 4.19 Fixed rule. The same μ is
used in the choice of the output gain, the plan and every exit estimate.
This call has no large-gain obligation on K and no common FFN width.
Use Effective.deployed for the language-only projection. -/
theorem Implementation.deployed_of_install (W : Wiring L D P) (pc : Fin s) (distinct : pc ≠ L.initFlag)
    (body : Body L P (TapeMachine.compile S.M)) (ports : ClockPorts L D)
    (hp : 0 < p) (eps K scalar : ℚ) (heps : 0 < eps)
    (hk : ScaleBounds.gain eps ≤ K) (μ : ℝ) (hμ : 0 < μ)
    (floor : μ ≤ targetFloor D body eps)
    (T : Alphabet (Fin p ⊕ Fin p))
    (heads : Fin 2 → Head p p) (g : Groups.Group p (2+body.width))
    (linear : g.D = 0) (matchA : g.A = body.commit) (P₀ : G5SharpLoadTime.Program) (k : ℕ)
    (loader :
      let old := MultiHeadPhysical.block hp (by decide : 0 < 2) eps K heps heads g
      let bs := timedNetwork D body hp eps K scalar heps
      ∀ w : Word, ∃ (i : ℕ) (c : ℝ), w.length+2 ≤ i+1 ∧
        Nonempty (LoadClock P₀ k w.length i) ∧
        (∀ j < i, let z := mergeInput T bs old w j
          Quiet L pc (A7.proposed body.commit z) ∧ ∃ v, z = pair v) ∧
        μ ≤ c ∧ ExitFields L pc (A7.proposed body.commit (mergeInput T bs old w i))
          c (Stack.encode (w.map (symbol S.hm)))) :
    Implementation.fixed.Effective eps S := by
  let bs := timedNetwork D body hp eps K scalar heps
  let last := dualLayer L pc S.q₀ body.commit S.A (baseBlock D eps K heps) K (outputGain eps μ)
  let model := bs.map lower ++ [last]
  obtain ⟨_,_,_,_,_,plan⟩ :=
    dual_readout W pc S.q₀ distinct (TapeMachine.compile S.M) body ports S.A
      hp eps K scalar heps hk μ hμ floor T (symbol S.hm) heads g linear matchA
  obtain ⟨a,b,γ,ρ,precision,rows⟩ := plan (P₀.C k)
  apply Implementation.fixed.effective_of_run S L T model (by simp [model])
    (common_epsilon_for_last S (D := D) body hp eps K scalar heps last rfl)
    P₀ k precision (run T model a) (fun _ _ => rfl)
  intro w
  obtain ⟨i,c,eos,⟨clock⟩,pre,hc,exit⟩ := loader w
  have out := rows w i eos clock.polynomial pre c hc exit
  exact ⟨i,⟨clock⟩,eos,out.1,fun t => (out.2 t).1⟩

end DualInstall

/-! ## One standard deployment per source

The exact loading trajectory uses the original linear commit. On the
same trajectory the target workspace is zero through the handoff.
The numerical execution starts from the raw prompt with the restored
terminal and the common feed-forward width already installed. -/

section StandardInstallation

open NoPEPostload145 A7 F4FixedFeedbackSchedule CausalNetwork
open G2DeployedParameters (gain)
open C7SameNetworkBoot (constant)
open G2TerminalTransport (feedbackZ QuietPair)

/-- Rational separation on the single stored coordinate. The horizon
is inclusive, and offset zero is the EOS output. -/
def Separated {ι : Type} [Fintype ι] [Nonempty ι] (T : Alphabet ι)
    {bs : List (Layer ι)} {eps : ℚ} {dmax : ℕ}
    (hs : NoPEStandardWindowRun.Shape bs eps dmax) (a : ℕ) (port : ι) (hi lo : ℚ)
    (lang : Word → Prop) (H : Option ℕ[X]) : Prop :=
  lo < hi ∧
  (∀ w, lang w → ∃ s, (∀ B ∈ H, s ≤ B.eval w.length) ∧
    hi ≤ (NoPEStandardWindowRun.run T bs a dmax hs w).output (w.length+1+s) port) ∧
  ∀ w, ¬ lang w → ∀ s, (∀ B ∈ H, s ≤ B.eval w.length) →
    (NoPEStandardWindowRun.run T bs a dmax hs w).output (w.length+1+s) port ≤ lo

theorem Implementation.separated {eps : ℚ} {p q s d : ℕ} [Nonempty (Fin p ⊕ Fin p)]
    {D : Decoder eps p q s} {L : Language} {H : Option ℕ[X]}
    (hs : NoPEStandardWindowRun.Shape D.model eps d) (dim : d = p+p)
    (recog : (Implementation.standard eps).Recognizes D L H) :
    Separated D.T hs D.a (.inl (D.layout.slot .accept)) (1/8) (1/16) L H := by
  subst d
  have observed (w : Word) (k : ℕ) :
      (Implementation.standard eps).value D w k = some
        (((NoPEStandardWindowRun.run D.T D.model D.a (p+p) hs w).output
          (w.length+1+k) (.inl (D.layout.slot .accept))) : ℝ) := by
    rw [Implementation.value,Implementation.standard_row D.T hs]
    rfl
  refine ⟨by norm_num,?_,?_⟩
  · intro w yes
    obtain ⟨k,win,y,eq,high⟩ := recog.2.1 w yes
    rw [observed,Option.some.injEq] at eq
    subst y
    refine ⟨k,win,?_⟩
    rw [← Rat.cast_le (K := ℝ)]
    push_cast
    exact high
  · intro w no k win
    obtain ⟨y,eq,low⟩ := recog.2.2 w no k win
    rw [observed,Option.some.injEq] at eq
    subst y
    rw [← Rat.cast_le (K := ℝ)]
    push_cast
    exact low

/-- Fixed data of the clocked program and the target circuit. Restoration
acts after the original commit. The carrier floor is derived below. -/
structure Installation (eps : ℚ) (S : Source) (p s : ℕ) where
  hp : 0 < p
  he : 0 < eps
  layout : Layout p S.q s
  sample : SampleSlots.Layout p
  target : NativeTarget.Layout S.q S.m p
  pc : Fin s
  slots : DeployedSlots sample.base layout pc
  wiring : Wiring layout sample target
  ports : ClockPorts layout sample
  body : Body layout target (TapeMachine.compile S.M)
  fs : List (List Bool)
  commit : Groups.Group p (2+body.width)
  linear : commit.D = 0
  count : ℕ
  live : Fin count ↪ Fin p
  sh : Fin count ↪ Fin p
  matrix : body.commit = TargetInsert.restore live sh * commit.A
  τ : ℕ
  C : ℕ
  B : ℝ
  box : 4 + |((constant fs):ℝ)| ≤ B
  boot : ∀ j, Groups.run (timedGroups sample body ++ [commit])
    (InitProtocol.bootState sample.base.base (constant fs) (BosRead.fingerprint j))
    (Initialization.slot sample.base.base 0) = 1
  schedule : G5SharpLoadTime.Program
  d : ℕ

namespace Installation

variable {eps : ℚ} {S : Source} {p s : ℕ} (I : Installation eps S p s)

def scalar := constant I.fs
def groups := timedGroups I.sample I.body
def prefixNet := timedNetwork I.sample I.body I.hp eps (gain eps) I.scalar I.he
def old := C7R3ReaderPrefix.compute I.sample.base eps (gain eps) I.he I.commit
def alphabet := rawAlphabet I.sample.base
def mid (w : Word) (j : ℕ) := mergeInput I.alphabet I.prefixNet I.old w j

theorem prefix_eq :
    I.prefixNet = C7DeployedLayout.network I.sample.base I.groups eps (gain eps) I.he I.fs :=
  rfl

/-- The exact terminal input is recovered from the same cached history. -/
theorem mid_eq (w : Word) (j : ℕ) :
    I.mid w (w.length+2+j) =
      feedbackZ I.sample.base I.groups I.commit eps (gain eps) I.he I.fs 0 w.get j :=
  G2TerminalTransport.native_feedback I.sample.base I.groups I.commit eps (gain eps)
    I.he I.fs I.alphabet w (raw_tokens I.sample.base w) j

def Recovery (w : Word) (j : ℕ) : Prop :=
  w ≠ [] → ∃ cut : ℕ, cut ≤ I.τ+I.C*C7R5Sizes.L (w.length+2)^5 ∧
    cut ≤ j ∧ cut+w.length ≤ j+1 ∧
    (∀ t < cut, G2CarrierRecovery.Transient I.sample.base I.groups I.commit
      eps (gain eps) I.he I.fs 0 w.get t) ∧
    (∀ t, cut ≤ t → t ≤ j → G2ExitCarrierBound.Legal I.sample.base I.groups I.commit
      eps (gain eps) I.he I.fs 0 w.get I.B t)

/-- Quiet rows stop strictly before the pulse. The zero workspace
includes the pulse itself. All these facts concern the original matrix. -/
def PulseAt (w : Word) (j : ℕ) (c : ℝ) : Prop :=
  let i := w.length+2+j
  Nonempty (LoadClock I.schedule I.d w.length i) ∧ I.Recovery w j ∧
    (∀ t ≤ i, ∀ e, A7.proposed I.commit.A (I.mid w t) (I.sh e) = 0) ∧
    (∀ t < i, QuietPair I.sample.base I.commit.A (I.mid w t)) ∧
    0 < c ∧ ExitFields I.layout I.pc (A7.proposed I.commit.A (I.mid w i))
      c (Stack.encode (w.map (symbol S.hm)))

def Loads : Prop := ∀ w : Word, ∃ j c, I.PulseAt w j c

/-- The lower bound belongs to the same measured pulse, including on
the empty word. It may be supplied by a quantitative carrier proof. -/
def loadsAt (μ : ℝ) : Prop :=
  ∀ w : Word, ∃ (j : ℕ) (c : ℝ), μ ≤ c ∧ I.PulseAt w j c

theorem forget_floor {μ : ℝ} (h : I.loadsAt μ) : I.Loads := by
  intro w
  obtain ⟨j,c,_,route⟩ := h w
  exact ⟨j,c,route⟩

theorem gain_bound (he : 0 < eps) : ScaleBounds.gain eps ≤ (gain eps : ℚ) :=
  deployed_gain he

def baseAt (μ : ℝ) :=
  I.prefixNet.map lower ++ [dualLayer I.layout I.pc S.q₀ I.body.commit S.A
    (baseBlock I.sample eps (gain eps) I.he) (gain eps) (outputGain eps μ)]

def modelAt (μ : ℝ) := CommonWidth.model (I.baseAt μ)

/-- Explicitly existentially bind the shape only while changing the
notation for the width. All vector and guard occurrences change together. -/
def SuffixAt (μ : ℝ) [Nonempty (Fin p ⊕ Fin p)] (a : ℕ) (γ : ℝ) (w : Word) (i width : ℕ) : Prop :=
  ∃ hs : NoPEStandardWindowRun.Shape (I.modelAt μ) eps width,
    let r := NoPEStandardWindowRun.run I.alphabet (I.modelAt μ) a width hs w
    let guard := NoPEStandardWindowRun.guard I.alphabet (I.modelAt μ) width
    (∀ j < i, |read (liftVec (r.output j)) (I.layout.slot .accept)| ≤ 1/16) ∧
    ∀ t, Frame I.layout S.A ((Machine.step (TapeMachine.compile S.M))^[t]
        (initial S.q₀ (w.map (symbol S.hm))))
      (liftVec (r.output (i+t))) (allowance γ t)
      (dyadic (rowBits a w.length (i+t+1)+guard))

/-- The plan selects one coefficient and numerical model before
quantification over words. The loading proof only discharges the
per-word premises of the original program. -/
def PlanFor (μ : ℝ) (premise : Prop) : Prop :=
  ∃ (G Λ : ℝ) (a b : ℕ) (γ ρ : ℝ),
    Precision S.m (I.schedule.C I.d) a b S.q Λ
      (mergeGain I.layout I.pc S.q₀ I.body.commit) μ (max Λ G) G γ ρ eps
      (outputGain eps μ) ∧
    ∀ [Nonempty (Fin p ⊕ Fin p)], premise → ∀ w : Word, ∃ j,
      Nonempty (LoadClock I.schedule I.d w.length (w.length+2+j)) ∧
      I.SuffixAt μ a γ w (w.length+2+j) (p+p)

def Plan (μ : ℝ) := I.PlanFor μ I.Loads

/-- Fixed floor for the actual padded numerical model. In particular
no existentially chosen smaller floor is substituted at the empty word. -/
theorem plan_at (μ : ℝ) (pos : 0 < μ) (floor : μ ≤ targetFloor I.sample I.body eps) :
    I.PlanFor μ (I.loadsAt μ) := by
  let : Nonempty (Fin p ⊕ Fin p) := ⟨.inl ⟨0,I.hp⟩⟩
  obtain ⟨_,_,G,Λ,_,_,select⟩ :=
    restored_readout I.wiring I.pc S.q₀ I.slots.distinct (TapeMachine.compile S.M)
      I.body I.ports S.A I.hp eps (gain eps) I.scalar I.he (gain_bound I.he)
      μ pos floor I.alphabet (symbol S.hm) (fun _ => BootNetwork.zeroHead I.sample.base)
      I.commit I.linear I.live I.sh I.matrix
  obtain ⟨a,b,γ,ρ,plan,go⟩ := select (I.schedule.C I.d)
  refine ⟨G,Λ,a,b,γ,ρ,plan,?_⟩
  intro _ loaded w
  obtain ⟨j,c,bound,⟨clock⟩,_,free,quiet,_,exit⟩ := loaded w
  have out := (go w (w.length+2+j)).2 (by omega) clock.polynomial free
    (fun t ht => I.slots.quiet (quiet t ht)) c bound exit
  refine ⟨j,⟨clock⟩,?_⟩
  rw [← two_mul]
  exact ⟨CommonWidth.shape (dual_shape I.body I.sample I.pc S.q₀ S.A I.hp eps
    (gain eps) I.scalar I.he μ),out.1,fun t => (out.2 t).1⟩

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 10000 in
theorem recover : ∃ μ : ℝ, 0 < μ ∧ μ ≤ targetFloor I.sample I.body eps ∧ I.Plan μ := by
  let : Nonempty (Fin p ⊕ Fin p) := ⟨.inl ⟨0,I.hp⟩⟩
  obtain ⟨μ,pos,floor,_,_,G,Λ,_,_,select⟩ :=
    recovery_readout I.wiring I.pc S.q₀ I.slots (TapeMachine.compile S.M) I.body I.ports S.A
      I.hp eps I.he I.fs (symbol S.hm) I.commit I.linear I.live I.sh I.matrix
      I.τ I.C I.B I.box I.boot
  obtain ⟨a,b,γ,ρ,plan,go⟩ := select (I.schedule.C I.d)
  refine ⟨μ,pos,floor,G,Λ,a,b,γ,ρ,plan,?_⟩
  intro _ loaded w
  obtain ⟨j,c,⟨clock⟩,cut,free,quiet,posc,exit⟩ := loaded w
  rw [I.mid_eq w j] at exit
  have out := (go w j).2 clock.feedback.2 cut free quiet c posc exit
  refine ⟨j,⟨clock⟩,?_⟩
  rw [← two_mul]
  exact ⟨CommonWidth.shape (dual_shape I.body I.sample I.pc S.q₀ S.A I.hp eps
    (gain eps) I.scalar I.he μ),out.1,fun t => (out.2 t).1⟩

/-- Only the real precision and terminal gain use the recovered floor.
The natural coefficient of the loading clock is independent of this choice. -/
def μ : ℝ := I.recover.choose

theorem positive : 0 < I.μ := I.recover.choose_spec.1
theorem floor : I.μ ≤ targetFloor I.sample I.body eps := I.recover.choose_spec.2.1

def baseModel := I.baseAt I.μ
def model := I.modelAt I.μ

theorem common : I.model.length = I.body.rows.length+5 ∧
    ∀ B ∈ I.model, B.r = CommonWidth.width I.baseModel := by
  obtain ⟨size,width⟩ := CommonWidth.common I.baseModel
  refine ⟨size.trans ?_,width⟩
  simp only [baseModel,baseAt,List.length_append,List.length_map,List.length_cons,List.length_nil]
  exact timed_depth I.sample I.body I.hp eps _ I.scalar I.he

theorem zero_bias_at (μ : ℝ) : ∀ B ∈ I.modelAt μ, B.bO = 0 :=
  common_bias I.body I.sample I.pc S.q₀ S.A I.hp eps (gain eps) I.scalar I.he μ

theorem zero_bias : ∀ B ∈ I.model, B.bO = 0 := I.zero_bias_at I.μ

theorem shapeAt₂ (μ : ℝ) : NoPEStandardWindowRun.Shape (I.modelAt μ) eps (2*p) :=
  CommonWidth.shape (dual_shape I.body I.sample I.pc S.q₀ S.A I.hp eps
    (gain eps) I.scalar I.he μ)

theorem shapeAt (μ : ℝ) : NoPEStandardWindowRun.Shape (I.modelAt μ) eps (p+p) := by
  rw [← two_mul]
  exact I.shapeAt₂ μ

theorem shape₂ : NoPEStandardWindowRun.Shape I.model eps (2*p) := I.shapeAt₂ I.μ

theorem shape : NoPEStandardWindowRun.Shape I.model eps (p+p) := I.shapeAt I.μ

variable [Nonempty (Fin p ⊕ Fin p)]

def Suffix (a : ℕ) (γ : ℝ) (w : Word) (i width : ℕ) : Prop :=
  I.SuffixAt I.μ a γ w i width

/-- Choose the coefficient once. The witness records the depth, the
actual output gain and the common precision plan as well as every row. -/
theorem certify (loaded : I.Loads) :
    I.model.length = I.body.rows.length+5 ∧
    ∃ (G Λ : ℝ) (a b : ℕ) (γ ρ : ℝ),
      Precision S.m (I.schedule.C I.d) a b S.q Λ
        (mergeGain I.layout I.pc S.q₀ I.body.commit) I.μ (max Λ G) G γ ρ eps
        (outputGain eps I.μ) ∧
      ∀ w : Word, ∃ k, Nonempty (LoadClock I.schedule I.d w.length (w.length+2+k)) ∧
        I.Suffix a γ w (w.length+2+k) (p+p) := by
  obtain ⟨G,Λ,a,b,γ,ρ,plan,go⟩ := I.recover.choose_spec.2.2
  exact ⟨I.common.1,G,Λ,a,b,γ,ρ,plan,go loaded⟩

/-- An explicit, same-model view of the standard execution. No existential
choice of another decoder is needed to access the stored configuration. -/
def TraceAt (μ : ℝ) (D a : ℕ) : Prop :=
    ∀ w : Word,
      let r := NoPEStandardWindowRun.run I.alphabet (I.modelAt μ) a (p+p) (I.shapeAt μ) w
      let g := NoPEStandardWindowRun.guard I.alphabet (I.modelAt μ) (p+p)
      NoPEStandardWindowRun.Execution a (w.length+2) g
        (NoPEStandardWindowRun.Cev I.alphabet (I.modelAt μ))
        (NoPEStandardWindowRun.noPERadius I.alphabet) (I.modelAt μ) r.input r.output ∧
      ∃ k, let i := w.length+2+k
        Nonempty (LoadClock I.schedule I.d w.length i) ∧
        k+1 ≤ loadingLimit D w.length ∧
        k+1 ≤ polynomialLimit D w.length ∧
        (∀ j < i, |read (liftVec (r.output j)) (I.layout.slot .accept)| ≤ 1/16) ∧
        ∀ t, let y := liftVec (r.output (i+t))
          let unit := dyadic (rowBits a w.length (i+t+1)+g)
          unit ≤ TargetRow.margin S.m ∧
          (∃ u, u ≤ TargetRow.margin S.m ∧ Frame I.layout S.A (S.config w t) y u unit) ∧
          (∀ C : Machine.Config S.q S.m, Decodes I.layout y C ↔ C = S.config w t) ∧
          (1/8 ≤ read y (I.layout.slot .accept) ↔ (S.tape w t).state ∈ S.A)

def Trace (D a : ℕ) := I.TraceAt I.μ D a

def SimulationWithin (D : ℕ) : Prop := ∃ a : ℕ, 0 < a ∧ I.Trace D a

theorem trace_of_plan {μ : ℝ} {premise : Prop} (fixed : I.PlanFor μ premise)
    (loaded : premise) {D : ℕ} (upper : I.schedule.D I.d ≤ D) :
    ∃ a : ℕ, 0 < a ∧ I.TraceAt μ D a := by
  obtain ⟨_,_,a,_,γ,_,plan,go⟩ := fixed
  refine ⟨a,plan.positive,?_⟩
  intro w
  obtain ⟨k,⟨clock⟩,hs,low,frames⟩ := go loaded w
  refine ⟨NoPEStandardWindowRun.run_exact I.alphabet (I.modelAt μ) a (p+p) (I.shapeAt μ) w,
    k,⟨clock⟩,clock.feedback.1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ upper)),
    clock.feedback.2.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ upper)),low,?_⟩
  intro t
  have f := frames t
  rw [← S.config_eq] at f
  have hu := (allowance_le plan.positive_cap.le t).trans plan.margin
  exact ⟨grid_margin plan (by omega) clock.polynomial _ t,⟨_,hu,f⟩,
    frame_decode f hu,by rw [← S.state_eq]; exact f.readout.2.2⟩

theorem simulation_at {μ : ℝ} (pos : 0 < μ) (floor : μ ≤ targetFloor I.sample I.body eps)
    (loaded : I.loadsAt μ) {D : ℕ} (upper : I.schedule.D I.d ≤ D) :
    0 < outputGain eps μ ∧ (eps:ℝ) ≤ ((outputGain eps μ:ℝ)*μ)^2 ∧
    ∃ a : ℕ, 0 < a ∧ I.TraceAt μ D a :=
  ⟨outputGain_pos _ _,outputGain_large I.he pos,
    I.trace_of_plan (I.plan_at μ pos floor) loaded upper⟩

theorem simulation_bounded (loaded : I.Loads) {D : ℕ} (upper : I.schedule.D I.d ≤ D) :
    I.SimulationWithin D :=
  I.trace_of_plan I.recover.choose_spec.2.2 loaded upper

theorem simulation (loaded : I.Loads) :
    ∃ a : ℕ, 0 < a ∧ ∀ w : Word,
      let r := NoPEStandardWindowRun.run I.alphabet I.model a (p+p) I.shape w
      let g := NoPEStandardWindowRun.guard I.alphabet I.model (p+p)
      NoPEStandardWindowRun.Execution a (w.length+2) g
        (NoPEStandardWindowRun.Cev I.alphabet I.model)
        (NoPEStandardWindowRun.noPERadius I.alphabet) I.model r.input r.output ∧
      ∃ k, let i := w.length+2+k
        k+1 ≤ I.schedule.D I.d * (w.length+2)^7 * logN w.length^2 ∧
        k+1 ≤ I.schedule.C I.d * (w.length+1)^8 ∧
        (∀ j < i, |read (liftVec (r.output j)) (I.layout.slot .accept)| ≤ 1/16) ∧
        ∀ t, let y := liftVec (r.output (i+t))
          let unit := dyadic (rowBits a w.length (i+t+1)+g)
          unit ≤ TargetRow.margin S.m ∧
          (∃ u, u ≤ TargetRow.margin S.m ∧ Frame I.layout S.A (S.config w t) y u unit) ∧
          (∀ C : Machine.Config S.q S.m, Decodes I.layout y C ↔ C = S.config w t) ∧
          (1/8 ≤ read y (I.layout.slot .accept) ↔ (S.tape w t).state ∈ S.A) := by
  obtain ⟨a,ha,all⟩ := I.simulation_bounded loaded le_rfl
  refine ⟨a,ha,fun w => ?_⟩
  obtain ⟨run,k,_,sharp,poly,rows⟩ := all w
  exact ⟨run,k,sharp,poly,rows⟩

theorem effective (loaded : I.Loads) : (Implementation.standard eps).Effective eps S := by
  obtain ⟨_,_,_,a,_,γ,_,plan,trace⟩ := I.certify loaded
  apply Implementation.standard_feedback S I.layout I.alphabet (by simp [model,modelAt,CommonWidth.model,baseAt])
    I.shape I.schedule I.d plan
  intro w
  obtain ⟨k,clock,_,low,frames⟩ := trace w
  exact ⟨k,clock,low,frames⟩

/-- The concrete hypotheses for a decoder of dimension 2*p, together
with the simulation at its own precision and on its own entire model. -/
structure Physical (D a : ℕ) : Prop where
  loaded : I.Loads
  upper : I.schedule.D I.d ≤ D
  positive : 0 < a
  zero : ∀ B ∈ I.model, B.bO = 0
  trace : I.Trace D a

/-- Both language rules use the same clock, precision, dimension and
left acceptance coordinate. This also covers a zero-time decider. -/
theorem separated_at (μ : ℝ) {D a : ℕ} (ha : 0 < a) (trace : I.TraceAt μ D a) :
    Separated I.alphabet (I.shapeAt₂ μ) a (.inl (I.layout.slot .accept)) (1/8) (1/16)
      (fun w => ∃ t, (S.config w t).state ∈ S.A) none ∧
    ∀ {L : Language} {f : ℕ → ℕ}, S.Decides L f → ∀ A : ℕ[X],
      (∀ n, f n ≤ A.eval n) →
      Separated I.alphabet (I.shapeAt₂ μ) a (.inl (I.layout.slot .accept)) (1/8) (1/16)
        L (some (deadline (768*D) A)) := by
  have ne : (I.modelAt μ) ≠ [] := by simp [modelAt,CommonWidth.model,baseAt]
  let run := NoPEStandardWindowRun.run I.alphabet (I.modelAt μ) a (p+p) (I.shapeAt μ)
  let dec := Decoder.of_run I.layout I.alphabet (I.modelAt μ) ne (I.shapeAt μ).uniform ha run
  have same : (Implementation.standard eps).SameRun dec :=
    (Implementation.standard eps).same_of_run I.layout I.alphabet (I.modelAt μ) ne (I.shapeAt μ).uniform
      ha run (Implementation.standard_row I.alphabet (I.shapeAt μ) a)
  have events : ∀ w, ∃ i, Handoff S dec (768*D) w i := by
    intro w
    obtain ⟨k,_,_,poly,low,rows⟩ := (trace w).2
    have bound : k+1 ≤ 768*D*(w.length+1)^8 := poly
    refine ⟨w.length+2+k,by omega,by omega,low,?_⟩
    intro t
    obtain ⟨u,_,frame⟩ := (rows t).2.1
    exact ⟨u,_,frame⟩
  constructor
  · exact Implementation.separated (D := dec) (I.shapeAt₂ μ) (two_mul p)
      ((Implementation.standard eps).no_deadline same (without_deadline events))
  · intro L f decided A cover
    apply Implementation.separated (D := dec) (I.shapeAt₂ μ) (two_mul p)
    apply (Implementation.standard eps).by_deadline same
    constructor
    · intro w yes
      obtain ⟨i,r⟩ := events w
      obtain ⟨t,le,hit⟩ := (S.all_times decided w).1 yes
      rw [deadline_eval]
      exact r.timely (le.trans (cover w.length)) hit
    · intro w no k _
      obtain ⟨i,r⟩ := events w
      exact r.low ((S.all_times decided w).2 no) k

theorem separated {D a : ℕ} (ha : 0 < a) (trace : I.Trace D a) :
    Separated I.alphabet I.shape₂ a (.inl (I.layout.slot .accept)) (1/8) (1/16)
      (fun w => ∃ t, (S.config w t).state ∈ S.A) none ∧
    ∀ {L : Language} {f : ℕ → ℕ}, S.Decides L f → ∀ A : ℕ[X],
      (∀ n, f n ≤ A.eval n) →
      Separated I.alphabet I.shape₂ a (.inl (I.layout.slot .accept)) (1/8) (1/16)
        L (some (deadline (768*D) A)) :=
  I.separated_at I.μ ha trace

end Installation

/-- The remaining construction fixes one installation for each source.
No assumption about numerical observations, decoding or acceptance is
included in this predicate. -/
def Deployments (eps : ℚ) : Prop :=
  ∀ S : Source, ∃ (p s : ℕ) (I : Installation eps S p s), I.Loads

theorem Deployments.effective {eps : ℚ} (h : Deployments eps) (S : Source) :
    (Implementation.standard eps).Effective eps S := by
  obtain ⟨p,s,I,load⟩ := h S
  let : Nonempty (Fin p ⊕ Fin p) := ⟨.inl ⟨0,I.hp⟩⟩
  exact I.effective load

theorem Deployments.supply {eps : ℚ} (h : Deployments eps) :
    (Implementation.standard eps).Supply eps := fun S => (h.effective S).deployed

theorem Deployments.lower {eps : ℚ} (h : Deployments eps) :
    (∀ L : Language, REPred L → (Implementation.standard eps).Unrestricted eps L) ∧
    (∀ L : Language, P L → (Implementation.standard eps).PolynomialTime eps L) :=
  (Implementation.standard eps).effective_lower h.effective

/-- Direct language statements for the standard rule, with the actual
unbounded rational readout and the inclusive polynomial window. -/
theorem Deployments.recognition {eps : ℚ} (h : Deployments eps) :
    (∀ L : Language, REPred L →
      ∃ (p q s : ℕ) (_ : Nonempty (Fin p ⊕ Fin p)) (D : Decoder eps p q s)
        (hs : NoPEStandardWindowRun.Shape D.model eps (p+p)),
        (Implementation.standard eps).Recognizes D L none ∧ ∀ w,
        (∃ t, (1/8 : ℚ) ≤ (NoPEStandardWindowRun.run D.T D.model D.a (p+p) hs w).output
          (w.length+1+t) (.inl (D.layout.slot .accept))) ↔ L w) ∧
    (∀ (B : ℝ[X]) (L : Language), PositiveTail (realTime B) → TIME₁ (realTime B) L →
      ∃ (p q s : ℕ) (_ : Nonempty (Fin p ⊕ Fin p)) (D : Decoder eps p q s)
        (C₀ : ℕ) (A : ℕ[X]) (hs : NoPEStandardWindowRun.Shape D.model eps (p+p)),
        (Implementation.standard eps).Recognizes D L (some (deadline C₀ A)) ∧
        Within (deadline C₀ A).eval (augmented (realTime B)) ∧
        ∀ w, NoPEStandardWindowRun.windowBit D.T hs D.a (.inl (D.layout.slot .accept))
          (1/8) w ((deadline C₀ A).eval w.length) = true ↔ L w) := by
  have supply := h.supply
  exact ⟨fun _ re => Implementation.standard_re supply re,
    fun _ _ pos time => Implementation.standard_time1 supply pos time⟩

/-- This proposition binds a single installation and a single clock
coefficient before any input is seen. The supplier must separately
exhibit executable code for the coefficient on finite source data. -/
def BoundedDeployments (eps : ℚ) (bound : ℚ → ℕ → ℕ → ℕ) : Prop :=
  ∀ S : Source, ∃ (p s : ℕ) (I : Installation eps S p s),
    I.Loads ∧ I.schedule.D I.d ≤ bound eps S.q S.m

namespace BoundedDeployments

variable {eps : ℚ} {bound : ℚ → ℕ → ℕ → ℕ}

theorem deployments (h : BoundedDeployments eps bound) : Deployments eps := by
  intro S
  obtain ⟨p,s,I,load,_⟩ := h S
  exact ⟨p,s,I,load⟩

/-- The schedule comparison and the numerical simulation refer to the
same installation. Both feedback bounds count through the very same
stored output, with the precision fixed before the input. -/
theorem simulation (h : BoundedDeployments eps bound) (S : Source) :
    ∃ (p s : ℕ) (_ : Nonempty (Fin p ⊕ Fin p)) (I : Installation eps S p s),
      I.Loads ∧ I.schedule.D I.d ≤ bound eps S.q S.m ∧
      I.SimulationWithin (bound eps S.q S.m) := by
  obtain ⟨p,s,I,load,upper⟩ := h S
  let : Nonempty (Fin p ⊕ Fin p) := ⟨.inl ⟨0,I.hp⟩⟩
  exact ⟨p,s,inferInstance,I,load,upper,I.simulation_bounded load upper⟩

theorem physical (h : BoundedDeployments eps bound) (S : Source) :
    ∃ (p s : ℕ) (_ : Nonempty (Fin p ⊕ Fin p)) (I : Installation eps S p s) (a : ℕ),
      I.Physical (bound eps S.q S.m) a := by
  obtain ⟨p,s,inst,I,load,upper,a,ha,trace⟩ := h.simulation S
  exact ⟨p,s,inst,I,a,load,upper,ha,I.zero_bias,trace⟩

theorem re_separated (h : BoundedDeployments eps bound) {L : Language} (re : REPred L) :
    ∃ (S : Source) (p s : ℕ) (_ : Nonempty (Fin p ⊕ Fin p))
      (I : Installation eps S p s) (a : ℕ), I.Physical (bound eps S.q S.m) a ∧
      Separated I.alphabet I.shape₂ a (.inl (I.layout.slot .accept)) (1/8) (1/16) L none := by
  obtain ⟨q,m,hq,hm,M,q₀,A,blank,halt,lang⟩ := T3RawSource.raw_machine_of_re re
  let S : Source := ⟨q,m,hq,hm,M,q₀,A,blank,halt⟩
  obtain ⟨p,s,inst,I,a,phys⟩ := h.physical S
  have heq : L = (fun w => ∃ t, (S.config w t).state ∈ S.A) :=
    funext fun w => propext (lang w)
  refine ⟨S,p,s,inst,I,a,phys,?_⟩
  rw [heq]
  exact (I.separated phys.positive phys.trace).1

theorem p_separated (h : BoundedDeployments eps bound) {L : Language} (poly : P L) :
    ∃ (S : Source) (p s : ℕ) (_ : Nonempty (Fin p ⊕ Fin p))
      (I : Installation eps S p s) (a : ℕ) (A : ℕ[X]),
      I.Physical (bound eps S.q S.m) a ∧
      Separated I.alphabet I.shape₂ a (.inl (I.layout.slot .accept)) (1/8) (1/16) L
        (some (deadline (768*bound eps S.q S.m) A)) := by
  obtain ⟨R,A,dec⟩ := poly
  obtain ⟨S,⟨e⟩⟩ := R.renumber
  obtain ⟨p,s,inst,I,a,phys⟩ := h.physical S
  exact ⟨S,p,s,inst,I,a,A,phys,(I.separated phys.positive phys.trace).2
    ((e.decides_iff _ _).mpr dec) A (fun _ => le_rfl)⟩

theorem time1_separated (h : BoundedDeployments eps bound) {L : Language} {B : ℝ[X]}
    (pos : PositiveTail (realTime B)) (time : TIME₁ (realTime B) L) :
    ∃ (S : Source) (p s : ℕ) (_ : Nonempty (Fin p ⊕ Fin p))
      (I : Installation eps S p s) (a : ℕ) (A : ℕ[X]),
      I.Physical (bound eps S.q S.m) a ∧
      Within (deadline (768*bound eps S.q S.m) A).eval (augmented (realTime B)) ∧
      Separated I.alphabet I.shape₂ a (.inl (I.layout.slot .accept)) (1/8) (1/16) L
        (some (deadline (768*bound eps S.q S.m) A)) := by
  obtain ⟨S,f,dec,cost⟩ := (time1_iff _ _).mp time
  obtain ⟨p,s,inst,I,a,phys⟩ := h.physical S
  obtain ⟨A,cover,major⟩ := deadline_majorant pos cost
  exact ⟨S,p,s,inst,I,a,A,phys,deadline_within pos major _,
    (I.separated phys.positive phys.trace).2 dec A cover⟩

end BoundedDeployments

/-! ## A single WAIT-gated installation

The target reservation and the caller are fixed before the six fields
are encoded. The publication, the protected prefix, the later read and
the exact terminal input use this very same table. -/

namespace Gate

open C7DeployedLayout (Fits entrySlot)
open C7FixedTrialToRecords
open C7R7BinaryPublish (rawWidth nativeBody radius)
open C7R6Recirculate (ports)
open C7R7Loader (publicationCoefficient)
open G2DeployedParameters (config Costs)
open G2WaitCommit (Room Pulse Before)
open TargetInsert

set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
set_option quotPrecheck false

/-- Keep the publication code abstract during elaboration. The actual
specialization below fixes all four ports and the threshold machine. -/
structure Publisher where
  Q : ℕ
  k : ℕ
  program : C7R6StackTable.Program Q 2 k
  entry : Fin Q
  pin : Fin k
  pout : Fin k

def threshold : Publisher :=
  ⟨_,_,C7R6ThresholdProgram.program,C7R7ThresholdNative.entry,
    C7R7ThresholdNative.inputPort,C7R7ThresholdNative.outputPort⟩

def Publisher.Confirmed (F : Publisher) :=
  G2WaitCommit.WithPrefix F.program F.entry F.pin F.pout ∧
  G2WaitCommit.RecoveryPrefix F.program F.entry F.pin F.pout ∧
  G2WaitCommit.PrefixDispatch F.program F.entry F.pin F.pout ∧
  G2ExitGainBits.FixedExit F.program F.entry F.pin F.pout ∧
  G5DeployedSetup.OnWait.Parse F.program F.entry F.pin F.pout

theorem confirm_program {q k : ℕ} {P : C7R6StackTable.Program q 2 k}
    {e : Fin q} {i o : Fin k}
    (pub : G2WaitCommit.WithPrefix P e i o)
    (pre : G2WaitCommit.RecoveryPrefix P e i o)
    (armed : G2WaitCommit.PrefixDispatch P e i o)
    (low : G2ExitGainBits.FixedExit P e i o)
    (parse : G5DeployedSetup.OnWait.Parse P e i o) :
    Publisher.Confirmed ⟨q,k,P,e,i,o⟩ :=
  ⟨pub,pre,armed,low,parse⟩

theorem confirmed : threshold.Confirmed :=
  confirm_program G2WaitCommit.from_empty_kv_with G2WaitCommit.through_release
    G2WaitCommit.from_empty_kv G2ExitGainBits.fixed_exit G5DeployedSetup.OnWait.parse_cost

structure FixedLayout (d : ℕ) (eps : ℚ) (S : Source) where
  he : 0 < eps
  h : ℕ
  r : ℕ
  next : List (Groups.Group (C7R9Tap.base d) r)
  p : ℕ
  sample : SampleSlots.Layout p
  fit : Fits d sample.base
  room : Room d (size S.q S.m) sample.base
  num : Fin S.q ≃ Fin sample.base.base.states
  costs : Costs
  radiusBound : ℝ

def Table (F : Publisher) (eps : ℚ) (S : Source) :=
  Σ sz : ℕ, FixedLayout (rawWidth F.Q F.k sz+4) eps S

namespace Table

variable {F : Publisher} {eps : ℚ} {S : Source} (X : Table F eps S)

abbrev sz := X.1
abbrev layout := X.2
abbrev he := X.layout.he
abbrev h := X.layout.h
abbrev r := X.layout.r
abbrev next := X.layout.next
abbrev p := X.layout.p
abbrev sample := X.layout.sample
abbrev fit := X.layout.fit
abbrev room := X.layout.room
abbrev num := X.layout.num
abbrev costs := X.layout.costs
abbrev radiusBound := X.layout.radiusBound

structure Places where
  s : ℕ
  L : Layout X.p S.q s
  pc : Fin s
  slots : DeployedSlots X.sample.base L pc
  left : L.slot .left = entrySlot X.sample.base 22
  right : L.slot .right = entrySlot X.sample.base 23
  states : ∀ j, L.slot (.control j) = C7DeployedLayout.targetAt X.sample.base (X.num j)

def places : X.Places := Classical.choice (by
  obtain ⟨s,L,pc,slots,ll,rr,states⟩ := deployed_slots X.sample.base X.num
  exact ⟨⟨s,L,pc,slots,ll,rr,states⟩⟩)

local notation "srcCode" => nativeBody F.program F.entry F.pin F.pout
local notation "ops" => C7R8Retire.rows srcCode radius
local notation "bus" => ports srcCode
local notation "M" => TapeMachine.compile S.M
local notation "src" => live (D:=X.sample) (m:=S.m) X.room X.places.slots X.places.left X.places.right
local notation "dst" => area X.room

def pr := C7R9Handoff.program bus ops X.sz X.next
def ts := start X.h (rows X.places.L src dst M)
def body := Gated.body (D:=X.sample) X.h X.fit X.pr X.room X.places.slots X.places.left X.places.right M
def cm := G2WaitCommit.commit (bank S.q S.m) X.fit X.pr X.room
def fg := G2WaitCommit.frontRows X.ts X.fit X.pr X.room
def G := X.ts.length + G2DeployedParameters.groups X.pr
def schedule := config X.costs X.p X.G eps
def fs := X.schedule.payloads
def B := max (4 + |((constant X.fs):ℝ)|) X.radiusBound

theorem passive : G2WaitCommit.Passive X.room X.ts :=
  Gated.passive (D:=X.sample) X.h X.room X.places.slots X.places.left X.places.right M

theorem deployed : timedGroups X.sample X.body = X.fg ∧
    X.body.commit = restore src dst * X.cm.A ∧ X.cm.D = 0 ∧ X.body.rows.length = X.G :=
  Gated.deployed (D:=X.sample) X.h X.fit X.pr X.room X.places.slots X.places.left X.places.right M

/-- A finite expression for the comparison field independent of the
particular slot enumeration, including genuine reserved groups. -/
theorem depth : X.G = X.h + (1 + (Circuit.compile (TargetRow.program M)).length) +
    G2DeployedParameters.groups X.pr := by
  unfold G ts
  rw [start_length,TargetInsert.depth]

def install : Installation eps S X.p X.places.s where
  hp := (Nat.zero_le _).trans_lt (X.places.L.slot .carrier).isLt
  he := X.he
  layout := X.places.L
  sample := X.sample
  target := placed (q:=S.q) (m:=S.m) src
  pc := X.places.pc
  slots := X.places.slots
  wiring := (wire_layout (D:=X.sample) (m:=S.m) X.room X.places.slots X.places.left X.places.right).1
  ports := (wire_layout (D:=X.sample) (m:=S.m) X.room X.places.slots X.places.left X.places.right).2
  body := X.body
  fs := X.fs
  commit := X.cm
  linear := X.deployed.2.2.1
  count := size S.q S.m
  live := src
  sh := dst
  matrix := X.deployed.2.1
  τ := parserTicks X.fs
  C := publicationCoefficient+2
  B := X.B
  box := le_max_left _ _
  boot := G2WaitCommit.boot_unit (m:=X.sz) X.ts X.room bus ops X.next X.fit X.fs X.passive
  schedule := X.schedule
  d := X.p

theorem installed_depth : X.install.model.length = X.G+5 :=
  X.install.common.1.trans (congrArg (·+5) X.deployed.2.2.2)

local notation "loaderGain" => (gain eps : ℚ)
local notation "pass" => (fun (w : Word) i =>
  feedbackZ X.sample.base X.fg X.cm eps loaderGain X.he X.fs 0 w.get i)
local notation "legal" => (fun (w : Word) =>
  G2ExitCarrierBound.Legal X.sample.base X.fg X.cm eps loaderGain X.he X.fs 0 w.get X.B)

/-- A receipt from empty caches. The early clock and the transient
are derived together at the actual publication time. -/
structure Release (w : Word) (t : ℕ) (b c : Bool) (v z : Word) : Prop where
  pub : G2WaitCommit.Publication (m:=X.sz) X.ts X.room bus ops X.next X.fit
    eps loaderGain X.he X.fs 0 0 w.get rfl publicationCoefficient t b c v z
  before : Before X.ts X.room X.fit X.pr eps loaderGain X.he X.fs 0 w.get (t+2)
  path : G2WaitCommit.Continuation (m:=X.sz) X.ts X.room bus ops X.next X.fit
    eps loaderGain X.he X.fs 0 w.get rfl t b c v z
  charge : PostC7BudgetSetup.Charge X.schedule w.length t
  short : w.length ≤ 1 → t = parserTicks X.fs
  long : 2 ≤ w.length → ∃ tr, G2WaitCommit.PrefixTrials (m:=X.sz) X.ts X.room srcCode radius
    X.next X.fit eps loaderGain X.he X.fs 0 w.get t tr
  time : t+2 ≤ parserTicks X.fs+(publicationCoefficient+2)*C7R5Sizes.L (w.length+2)^5
  early : ∀ j < t+2, G2CarrierRecovery.Transient X.sample.base X.fg X.cm
    eps loaderGain X.he X.fs 0 w.get j

theorem publish
    (run : G2WaitCommit.WithPrefix F.program F.entry F.pin F.pout)
    (early : G2WaitCommit.RecoveryPrefix F.program F.entry F.pin F.pout) :
    G2WaitCommit.Fixed X.ts X.room X.fit X.pr eps X.he X.costs ∧
    ∀ w : Word, ∃ t b c v z, X.Release w t b c v z := by
  obtain ⟨fixed,go⟩ := run X.sz X.r X.next X.sample.base X.fit X.ts X.room eps X.he
    X.costs X.passive
  refine ⟨fixed,?_⟩
  intro w
  obtain ⟨t,b,c,v,z,pub,pre,path,charge,short,long⟩ := go 0 0 w.length w.get
  obtain ⟨time,prior⟩ := early X.sz X.r X.next X.fit X.ts X.room X.passive eps loaderGain X.he
    pre.positive X.fs rfl 0 0 w.length w.get t b c v z pub
  exact ⟨t,b,c,v,z,pub,pre,path,charge,short,long,time,prior⟩

theorem published (ok : F.Confirmed) :
    G2WaitCommit.Fixed X.ts X.room X.fit X.pr eps X.he X.costs ∧
    ∀ w : Word, ∃ t b c v z, X.Release w t b c v z :=
  X.publish ok.1 ok.2.1

/-- The coefficient measured by the recovery argument is literally
register zero of the original proposal at feedback pass j. -/
def carrier (w : Word) (j : ℕ) : ℝ :=
  A7.proposed X.cm.A (pass w j) (Initialization.slot X.sample.base.base 0)

def clock (w : Word) (j : ℕ) : Prop :=
  Nonempty (LoadClock X.schedule X.p w.length (w.length+2+j))

/-- The release row is counted once. The old comparison with an extra
two passes belongs only to the transient estimate. -/
theorem parse_bound (ok : F.Confirmed) {w : Word} {t : ℕ} {b c : Bool} {v z : Word}
    (rel : X.Release w t b c v z) :
    t+1 ≤ parserTicks X.fs + publicationCoefficient * C7R5Sizes.L (w.length+2)^5 :=
  ok.2.2.2.2 (G2DeployedParameters.gain_bos eps X.he).1 rel.pub.reference

theorem clock_of_fields (ok : F.Confirmed) {w : Word} {t j : ℕ} {b c : Bool} {v z : Word}
    (rel : X.Release w t b c v z)
    (s : ℕ) (nodes : Fin w.length → ℤ) (num bits : Fin w.length → ℕ) (timing : Timing w.length)
    (localClocks : LocalClocks X.schedule X.p s nodes num bits timing)
    (paid : timing.parseConstants + timing.recoverLength = t+1)
    (endRow : w.length+2+j+1 = (referenceSchedule X.p s nodes timing).handoffPosition) :
    X.clock w j :=
  ⟨⟨s,nodes,num,bits,timing,localClocks,paid.le.trans (X.parse_bound ok rel),endRow⟩⟩

def Check (w : Word) (j : ℕ) : Prop :=
  Gated.Checkpoint X.ts X.room X.fit X.pr eps loaderGain X.he X.fs w X.places.L X.places.pc j
    (Stack.encode (w.map (symbol S.hm)))

/-- Even for an empty word, the quantitative carrier estimate uses
the closed interval from release up to and including the last proposal. -/
structure Finish (w : Word) (t j : ℕ) : Prop where
  bill : X.clock w j
  order : t+2 ≤ j
  count : t+2+w.length ≤ j+1
  later : ∀ u, t+2 ≤ u → u ≤ j → legal w u
  checkpoint : X.Check w j

/-- Use the inclusive interval furnished by K's wait_handoff.
The caller discharges only the open interval up to that stage. -/
theorem finish_of_join {w : Word} {t j i : ℕ}
    (bill : X.clock w i) (released : t+2 ≤ j)
    (prior : ∀ u, t+2 ≤ u → u < j → legal w u)
    (join : ∀ cut ≤ j, cut+w.length ≤ i ∧
      ((∀ u, cut ≤ u → u < j → legal w u) →
        ∀ u, cut ≤ u → u ≤ i → legal w u))
    (cp : X.Check w i) :
    X.Finish w t i := by
  obtain ⟨time,close⟩ := join (t+2) released
  exact ⟨bill,(Nat.le_add_right _ _).trans time,Nat.le_succ_of_le time,close prior,cp⟩

theorem measured {w : Word} {t j : ℕ} {b c : Bool} {v z : Word}
    (rel : X.Release w t b c v z) (out : X.Finish w t j) :
    X.install.PulseAt w j (X.carrier w j) := by
  obtain ⟨free,quiet,k,hk,fields⟩ := out.checkpoint
  have eq : X.carrier w j = k := by
    rw [← fields.carrier,X.places.slots.carrier]
    rfl
  rw [eq]
  refine ⟨out.bill,fun _ => ⟨t+2,rel.time,out.order,out.count,rel.early,out.later⟩,
    free,quiet,hk,?_⟩
  rw [X.install.mid_eq w j]
  exact fields

def Empty (j : ℕ) : Prop :=
  Pulse X.ts X.room X.fit X.pr eps loaderGain X.he X.fs 0 ([] : Word).get j

theorem empty_check {j : ℕ} (pulse : X.Empty j) : X.Check [] j :=
  Gated.empty_checkpoint X.places.slots X.passive pulse

theorem finish_empty {t : ℕ} {b c : Bool} {v z : Word}
    (rel : X.Release [] t b c v z)
    (pulse : X.Empty (parserTicks X.fs+3))
    (bill : X.clock [] (parserTicks X.fs+3))
    (later : ∀ u, parserTicks X.fs+2 ≤ u → u ≤ parserTicks X.fs+3 → legal [] u) :
    X.Finish [] t (parserTicks X.fs+3) := by
  rw [rel.short (by decide)]
  exact ⟨bill,Nat.le_succ _,Nat.le_add_right _ 2,later,X.empty_check pulse⟩

/-- A bypass must refer to this caller, including its WAIT permutation
and its six payloads. No pulse from a smaller table is substituted. -/
theorem finish_bypass {t : ℕ} {b c : Bool} {v z : Word}
    (bypass : G5DeployedSetup.OnWait.Bypass (D:=bus) (work:=ops) (m:=X.sz)
      (code:=X.next) (fit:=X.fit) (eps:=eps) (K:=loaderGain) (hp:=X.he) X.schedule
      (start:=0) (raw:=([] : Word).get) (t:=t) (b:=b) (c:=c) (v:=v) (z:=z) X.ts X.room)
    (bill : X.clock [] (t+3)) : X.Finish [] t (t+3) := by
  have one : 1 ≤ X.B := le_max_of_le_left (by
    have h : (1:ℝ) ≤ 4 := by norm_num
    exact h.trans (le_add_of_nonneg_right (abs_nonneg _)))
  exact ⟨bill,Nat.le_succ _,Nat.le_add_right _ 2,bypass.2.2.2.2.1 X.B one,
    X.empty_check bypass.2.2.2.1⟩

/-- This specialization is for the armed table only. Altering the
caller changes the program, the six payloads and the observation time. -/
def armed (safe : PostC7BudgetSetup.BudgetTape.SafeRoom (rawWidth F.Q F.k X.sz+4)) :
    Table F eps S :=
  ⟨X.sz,{ X.layout with r := _, next := G2TerminalTransport.armedRows _ safe }⟩

theorem armed_dispatch (dispatch : G2WaitCommit.PrefixDispatch F.program F.entry F.pin F.pout)
    (safe : PostC7BudgetSetup.BudgetTape.SafeRoom (rawWidth F.Q F.k X.sz+4)) :
    let Y := X.armed safe
    Y.Empty (parserTicks Y.fs+3) := by
  intro Y
  obtain ⟨_,go⟩ := dispatch X.sz safe X.sample.base X.fit Y.ts X.room eps X.he X.costs Y.passive
  obtain ⟨t,b,c,v,z,trace,_,short,_⟩ := go 0 0 0 ([] : Word).get
  have pulse := (trace.empty rfl).pulse
  have eq := short (by decide)
  subst t
  exact pulse

/-- Residual obligation for the very same publication and caller.
The bill contains the original parser and the whole post-release cost. -/
def Completes : Prop :=
  ∀ (w : Word) t b c v z, X.Release w t b c v z → ∃ j, X.Finish w t j

theorem loads (ok : F.Confirmed) (done : X.Completes) : X.install.Loads := by
  intro w
  obtain ⟨t,b,c,v,z,rel⟩ := (X.published ok).2 w
  obtain ⟨j,out⟩ := done w t b c v z rel
  exact ⟨j,X.carrier w j,X.measured rel out⟩

/-- Static growth and width bounds on the pre-terminal table.
There is no hypothesis on a downstream numerical run. -/
structure Bounds (d v : ℕ) : Prop where
  growth : G2CaptureResidual.searchFactor bus ops X.sz ≤ (2:ℝ)^d
  budget : G2ExitGainBits.Budget (X.fg ++ [X.cm]) X.B X.G d (parserTicks X.fs)
    publicationCoefficient
  target : max 2 (GroupBudget.radius X.fg:ℝ) ≤ (2:ℝ)^(G2ExitGainBits.logWidth X.p*v)

def floorValue (v : ℕ) :=
  G2ExitGainBits.lower eps (G2ExitGainBits.exponent X.p X.G v)

theorem output_eq (v : ℕ) :
    outputGain eps (X.floorValue v) =
    G2ExitGainBits.output eps (G2ExitGainBits.exponent X.p X.G v) := rfl

def bitLimit (v : ℕ) := (7+2*⌈eps⌉₊+2*(X.G+2+v))*G2ExitGainBits.logWidth X.p

/-- The unpadded physical proposal and K read precisely register zero
of the same linear commit. -/
theorem carrier_eq (w : Word) (j : ℕ) :
    X.carrier w j = G2TerminalTransport.proposed (G2WaitCommit.J X.fit X.pr X.room)
      (pass w j) (Initialization.slot X.sample.base.base 0) := by
  unfold carrier cm
  rw [G2WaitCommit.commit_A]
  rfl

theorem quantitative (ok : F.Confirmed) {d v : ℕ} (bounds : X.Bounds d v) (done : X.Completes) :
    let μ := X.floorValue v
    let out := outputGain eps μ
    0 < μ ∧ μ ≤ targetFloor X.sample X.body eps ∧ 0 < out ∧
    (eps:ℝ) ≤ ((out:ℝ)*μ)^2 ∧ G2ExitGainBits.cost out ≤ X.bitLimit v ∧
    X.install.loadsAt μ := by
  intro μ out
  have cert := ok.2.2.2.1 X.sz X.r X.next X.fit X.ts
    X.room X.passive eps loaderGain X.he (G2DeployedParameters.gain_bos eps X.he)
    X.fs rfl X.B (le_max_left _ _) d v bounds.growth bounds.budget bounds.target
  refine ⟨cert.1,?_,cert.2.2.1,cert.2.2.2.1,cert.2.2.2.2.1,?_⟩
  · unfold targetFloor targetRadius
    rw [X.deployed.1]
    exact cert.2.1
  intro w
  obtain ⟨t,b,c,x,y,rel⟩ := (X.published ok).2 w
  obtain ⟨j,out⟩ := done w t b c x y rel
  refine ⟨j,X.carrier w j,?_,X.measured rel out⟩
  rw [X.carrier_eq]
  have raw := cert.2.2.2.2.2 w 0 t b c x y rel.pub j out.order out.count out.later
  exact raw

/-- K is instantiated at the same floor used in the bit estimate.
Its count starts at EOS, so feedback pass j costs exactly j+1. -/
theorem plan_gain (μ : ℝ) (pos : 0 < μ) (small : μ ≤ targetFloor X.sample X.body eps) :
    X.install.PlanFor μ (X.install.loadsAt μ) := by
  let : Nonempty (Fin X.p ⊕ Fin X.p) := ⟨.inl ⟨0,X.install.hp⟩⟩
  obtain ⟨_,_,_,G,Λ,_,_,select⟩ := Gated.readout_gain (D:=X.sample) X.h X.fit X.pr
    X.room X.places.slots X.places.left X.places.right M S.q₀ S.A S.hm X.install.hp
    eps X.he X.fs μ pos small (outputGain eps μ) (outputGain_pos _ _)
    (outputGain_large X.he pos)
  obtain ⟨a,b,γ,ρ,plan,go⟩ := select (X.schedule.C X.p)
  refine ⟨G,Λ,a,b,γ,ρ,plan,?_⟩
  intro _ loaded w
  obtain ⟨j,c,bound,⟨bill⟩,_,free,quiet,hc,fields⟩ := loaded w
  rw [X.install.mid_eq w j] at fields
  have cp : X.Check w j := ⟨free,quiet,c,hc,fields⟩
  have lo : μ ≤ X.carrier w j := by
    rw [← fields.carrier,X.install.slots.carrier] at bound
    exact bound
  have result := (go w j).2 bill.feedback.2 cp lo
  refine ⟨j,⟨bill⟩,?_⟩
  rw [← two_mul]
  exact ⟨X.install.shapeAt₂ μ,result.1,fun t => (result.2 t).1⟩

theorem run (ok : F.Confirmed) {d v D : ℕ} (bounds : X.Bounds d v)
    (done : X.Completes) (upper : X.schedule.D X.p ≤ D)
    [Nonempty (Fin X.p ⊕ Fin X.p)] :
    let μ := X.floorValue v
    let out := outputGain eps μ
    0 < μ ∧ 0 < out ∧ (eps:ℝ) ≤ ((out:ℝ)*μ)^2 ∧
    G2ExitGainBits.cost out ≤ X.bitLimit v ∧ X.install.loadsAt μ ∧
    ∃ a : ℕ, 0 < a ∧ X.install.TraceAt μ D a := by
  obtain ⟨pos,small,hout,large,bits,loaded⟩ := X.quantitative ok bounds done
  exact ⟨pos,hout,large,bits,loaded,
    X.install.trace_of_plan (X.plan_gain _ pos small) loaded upper⟩

/-- A single actual common-width model, gain and positive coefficient
serve unrestricted recognition and every covered finite time bound. -/
theorem recognition (ok : F.Confirmed) {d v D : ℕ} (bounds : X.Bounds d v)
    (done : X.Completes) (upper : X.schedule.D X.p ≤ D)
    [Nonempty (Fin X.p ⊕ Fin X.p)] :
    let μ := X.floorValue v
    let I := X.install
    G2ExitGainBits.cost (outputGain eps μ) ≤ X.bitLimit v ∧
    (∀ B ∈ I.modelAt μ, B.bO = 0) ∧
    ∃ a : ℕ, 0 < a ∧ I.TraceAt μ D a ∧
    Separated I.alphabet (I.shapeAt₂ μ) a (.inl (I.layout.slot .accept)) (1/8) (1/16)
      (fun w => ∃ t, (S.config w t).state ∈ S.A) none ∧
    ∀ {L : Language} {f : ℕ → ℕ}, S.Decides L f → ∀ A : ℕ[X],
      (∀ n, f n ≤ A.eval n) →
      Separated I.alphabet (I.shapeAt₂ μ) a (.inl (I.layout.slot .accept)) (1/8) (1/16)
        L (some (deadline (768*D) A)) := by
  obtain ⟨_,_,_,bits,_,a,ha,trace⟩ := X.run ok bounds done upper
  exact ⟨bits,X.install.zero_bias_at _,a,ha,trace,X.install.separated_at _ ha trace⟩

end Table

/-- Only the layout, actual post-release execution, static estimates
and clock comparison remain to be supplied by the construction. -/
def Tables (F : Publisher) (eps : ℚ) (bound : ℚ → ℕ → ℕ → ℕ) : Prop :=
  ∀ S : Source, ∃ (X : Table F eps S) (d v : ℕ),
    X.Bounds d v ∧ X.Completes ∧ X.schedule.D X.p ≤ bound eps S.q S.m

/-- Forget the specified gain only for the older deployment interface.
For its bit cost and both recognition rules use `Table.recognition`. -/
theorem Tables.bounded {eps : ℚ} {bound : ℚ → ℕ → ℕ → ℕ} {F : Publisher}
    (tables : Tables F eps bound) (ok : F.Confirmed) : BoundedDeployments eps bound := by
  intro S
  obtain ⟨X,_,_,_,done,upper⟩ := tables S
  exact ⟨X.p,X.places.s,X.install,X.loads ok done,upper⟩

theorem threshold_bounded {eps : ℚ} {bound : ℚ → ℕ → ℕ → ℕ}
    (tables : Tables threshold eps bound) : BoundedDeployments eps bound :=
  tables.bounded confirmed

/-! ## The READY square of one priced caller

The inner width is chosen before the outer target layout. Only the
number of ordinary groups enters the six fields. The caller itself
is kept unchanged when the profile is interpreted. -/

namespace Ready

open G5DeployedSetup
open G5DeployedSetup.Effective
open G6DecoderSize (half Inventory feedFactor widthFactor entries entryFactor)
open MachineCircuit (branches)
open C7DeployedLayout (Shape rootBound)
open G2DeployedParameters (groups)

set_option maxHeartbeats 1200000
set_option maxRecDepth 13000

def inner (F : Publisher) (f : Profile) : ℕ :=
  rawWidth F.Q F.k (padding f) + 4

theorem inner_of_program {q k : ℕ} (P : C7R6StackTable.Program q 2 k)
    (e : Fin q) (i o : Fin k) (f : Profile)
    (eq : narrow (padding f) = rawWidth q k (padding f)+4) :
    narrow (padding f) = inner ⟨q,k,P,e,i,o⟩ f :=
  eq

theorem inner_eq (f : Profile) : narrow (padding f) = inner threshold f :=
  inner_of_program C7R6ThresholdProgram.program C7R7ThresholdNative.entry
    C7R7ThresholdNative.inputPort C7R7ThresholdNative.outputPort f (narrow_eq (padding f))

/-- The BOOT constant has magnitude at most one on every payload.
This allows exactly the radius five used in the short table budget. -/
theorem constant_bound (fs : List (List Bool)) : |(constant fs : ℝ)| ≤ 1 := by
  unfold constant BootParserFeedbackEntry.encodedConstant
  rw [BootstrapConstant.cast_encode, abs_of_nonneg (Stack.encode_bounds _).1]
  exact (Stack.encode_bounds _).2.trans
    ((Stack.cap_lt_half _).le.trans (by norm_num))

variable (S : Source) {eps : ℚ} (he : 0 < eps) (f : Profile)

def baseShape (q : ℕ) := Shape.forStates (max 1 q) (le_max_left _ _)

theorem enough {d : ℕ} (width : narrow (padding f) = d) :
    rootBound d (shape S.q S.m) ≤ root f S.q S.m := by
  unfold root
  rw [width]

def squareLayout {d : ℕ} (width : narrow (padding f) = d) :
    ReadySlots.Layout (physicalWidth f S.q S.m) :=
  G2WaitCommit.readySquare d (MachineCircuit.width S.q S.m)
    (baseShape S.q) (root f S.q S.m) (enough S f width)

theorem states {d : ℕ} (width : narrow (padding f) = d) :
    S.q = (squareLayout S f width).base.base.base.states :=
  (max_eq_right ((by decide : 1 ≤ 2).trans S.hq)).symm

def layout {d : ℕ} (width : narrow (padding f) = d) (h : ℕ)
    {r : ℕ} (next : List (Groups.Group (C7R9Tap.base d) r)) : FixedLayout d eps S where
  he := he
  h := h
  r := r
  next := next
  p := physicalWidth f S.q S.m
  sample := (squareLayout S f width).base
  fit := G2WaitCommit.readySquare_fits d (MachineCircuit.width S.q S.m)
    (baseShape S.q) (root f S.q S.m) (enough S f width)
  room := G2WaitCommit.readySquare_room d (MachineCircuit.width S.q S.m)
    (baseShape S.q) (root f S.q S.m) (enough S f width)
  num := finCongr (states S f width)
  costs := let p := physicalWidth f S.q S.m
           let G := ordinaryCount f
           reserveSetup (costs f p G eps) p G eps
  radiusBound := 5

variable {F : Publisher} (width : narrow (padding f) = inner F f) (h : ℕ)
    {r : ℕ} (next : List (Groups.Group (C7R9Tap.base (inner F f)) r))

def table : Table F eps S :=
  ⟨padding f,layout S he f width h next⟩

local notation "net" => table S he f width h next

theorem physical : (net).p = physicalWidth f S.q S.m := rfl
theorem unchanged : (net).pr.next = next := rfl

/-- Original state numbers are preserved also when the initial state
is nonzero. -/
theorem number (i : Fin S.q) : ((net).num i).val = i.val := rfl

theorem controls (i : Fin S.q) :
    (net).places.L.slot (.control i) =
      C7DeployedLayout.targetAt (net).sample.base ((net).num i) ∧
      ((net).num i).val = i.val :=
  ⟨(net).places.states i,rfl⟩

theorem box : (net).B = 5 := by
  exact max_eq_right (show 4 + |(constant (net).fs : ℝ)| ≤ 5 from
    (add_le_add (le_refl (4 : ℝ)) (constant_bound _)).trans (by norm_num))

theorem half_eq :
    (net).p = half (inner F f) (shape S.q S.m) :=
  congrArg (fun x => half x (shape S.q S.m)) width

theorem reservation : (net).ts.length = h+6 :=
  G6DecoderSize.target_depth _ _ _ (TapeMachine.compile S.M) h

theorem native :
    groups (net).pr = 185 + (net).pr.next.length :=
  native_depth F.program F.entry F.pin F.pout (padding f) next

variable (reserve : h+6 = f.reserved) (successor : next.length = max 10 f.successor)

include reserve successor in
theorem ordinary : (net).G = ordinaryCount f := by
  change (net).ts.length + groups (net).pr = _
  rw [reservation, native, unchanged, reserve]
  exact congrArg (fun n => f.reserved + (185+n)) successor

include reserve successor in
theorem fixed_costs :
    (net).costs = reserveSetup (costs f (net).p (net).G eps) (net).p (net).G eps := by
  rw [ordinary S he f width h next reserve successor]
  rfl

include reserve successor in
theorem same_plan : (net).schedule = plan f eps S.q S.m := by
  unfold Table.schedule
  rw [ordinary S he f width h next reserve successor]
  rfl

include reserve successor in
theorem fields : (net).fs = (plan f eps S.q S.m).payloads :=
  congrArg G5SharpLoadTime.Program.payloads (same_plan S he f width h next reserve successor)

include reserve successor in
theorem coefficient : (net).schedule.D (net).p = boundFor f eps S.q S.m :=
  congrArg (fun p : G5SharpLoadTime.Program => p.D (net).p)
    (same_plan S he f width h next reserve successor)

def bodyWidth {d u t : ℕ} (_ : C7R9Network.Program d u t) := u

include reserve successor in
/-- This is the model run by `Table.recognition`. Both projections
use exactly its output gain. No second precision or floor is selected. -/
theorem inventory {b : ℕ} (caller : r ≤ b * branches S.q S.m) (μ : ℝ) :
    let X := net
    let I := X.install
    let d := inner F f
    let u := bodyWidth X.pr
    let ff := CommonWidth.width (I.baseAt μ)
    let model := I.modelAt μ
    let N := ordinaryCount f
    branches S.q S.m ≤ X.p ∧ X.p ≤ widthFactor d 206 * branches S.q S.m ∧
      Inventory eps (N+5) ff I.alphabet model ∧
      0 < ff ∧ ff ≤ feedFactor d u 206 b * branches S.q S.m ∧
      entries I.alphabet model + model.length + 2*X.p + 1 ≤
        entryFactor d u 206 b N * branches S.q S.m ^ 2 :=
  G6DecoderSize.ready_decoder (D:=(net).sample) h (net).fit (net).pr (net).room
    (net).places.slots (net).places.left (net).places.right (TapeMachine.compile S.M)
    S.q₀ S.A eps he (net).fs (outputGain eps μ) (half_eq S he f width h next)
    caller reserve (native S he f width h next) successor

include reserve successor in
/-- Static inputs of the quantitative proof on the very rows that
will be used at publication. The search exponent is independent of
the dimension of the inner reader. -/
theorem bounds {a v : ℕ}
    (search : G2CaptureResidual.searchFactor
      (ports (nativeBody F.program F.entry F.pin F.pout))
      (C7R8Retire.rows (nativeBody F.program F.entry F.pin F.pout) radius)
      (padding f) ≤ (2:ℝ)^a)
    (budget : G2ExitGainBits.Budget ((net).fg ++ [(net).cm]) 5 (ordinaryCount f) a
      (parserTicks (plan f eps S.q S.m).payloads) publicationCoefficient)
    (target : max 2 (GroupBudget.radius (net).fg:ℝ) ≤
      (2:ℝ)^(G2ExitGainBits.logWidth (physicalWidth f S.q S.m)*v)) :
    (net).Bounds a v := by
  refine ⟨search,?_,target⟩
  rw [box,ordinary S he f width h next reserve successor,fields S he f width h next reserve successor]
  exact budget

include reserve successor in
/-- Quantitative handoff on the original priced table. The inventory,
bit budget, stored trace and both acceptance rules all concern one
`modelAt` and the same floor, including at the empty word. -/
theorem certified (ok : F.Confirmed) {a v b : ℕ}
    (caller : r ≤ b * branches S.q S.m) (limits : (net).Bounds a v)
    (done : (net).Completes) :
    let X := net
    let I := X.install
    let μ := X.floorValue v
    let D := boundFor f eps S.q S.m
    letI : Nonempty (Fin X.p ⊕ Fin X.p) := ⟨.inl ⟨0,I.hp⟩⟩
    I.loadsAt μ ∧
    Inventory eps (ordinaryCount f+5) (CommonWidth.width (I.baseAt μ))
      I.alphabet (I.modelAt μ) ∧
    G2ExitGainBits.cost (outputGain eps μ) ≤ X.bitLimit v ∧
    (∀ B ∈ I.modelAt μ, B.bO = 0) ∧
    ∃ precision : ℕ, 0 < precision ∧ I.TraceAt μ D precision ∧
    Separated I.alphabet (I.shapeAt₂ μ) precision (.inl (I.layout.slot .accept)) (1/8) (1/16)
      (fun w => ∃ t, (S.config w t).state ∈ S.A) none ∧
    ∀ {L : Language} {u : ℕ → ℕ}, S.Decides L u → ∀ A : ℕ[X],
      (∀ n, u n ≤ A.eval n) →
      Separated I.alphabet (I.shapeAt₂ μ) precision (.inl (I.layout.slot .accept)) (1/8) (1/16)
        L (some (deadline (768*D) A)) := by
  let : Nonempty (Fin (net).p ⊕ Fin (net).p) := ⟨.inl ⟨0,(net).install.hp⟩⟩
  have size := inventory S he f width h next reserve successor caller ((net).floorValue v)
  have paid := coefficient S he f width h next reserve successor
  exact ⟨((net).quantitative ok limits done).2.2.2.2.2,size.2.2.1,
    (net).recognition ok limits done paid.le⟩

/-- A concrete threshold caller, using the original six fields.
This definition accepts its actual list of groups at any caller width. -/
def actual (h₀ : ℕ) {t : ℕ}
    (caller : List (Groups.Group (C7R9Tap.base (inner threshold f)) t)) :
    Table threshold eps S :=
  table S he f (inner_eq f) h₀ caller

end Ready

end Gate

end StandardInstallation

end
end Coconut.NoPERecognition145
