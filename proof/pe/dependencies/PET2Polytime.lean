import PET1LinearRecognition

/-! §4, Theorem 2 (145 pages, (2.5)–(2.6) and J.6). The machine starts on the raw binary word. Its clock
counts one transition of the integer-head tape per step. A deadline is
an actual polynomial with natural coefficients, evaluated also on the
finitely many lengths outside the asymptotic estimate. -/

namespace CoconutDecember.PET2Polytime

open Polynomial PEFixedMachine PET1LinearRecognition
open PEJ5WindowMachineTime

abbrev Language := Word → Prop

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

/-- The only acceptance states are halting. Both symbols are distinct
from the blank, as required by raw two-way single-tape input. -/
def WellFormed {q k : ℕ} (M : Machine (Fin q) (Fin k)) : Prop :=
  (∀ b, M.bit b ≠ M.blank) ∧ (∀ s ∈ M.accepting, ∀ a, M.transition s a = none)

def HaltsWith {q k : ℕ} (M : Machine (Fin q) (Fin k)) (w : Word)
    (t : ℕ) (answer : Prop) : Prop :=
  let c := M.run (M.start w.get) t
  M.transition c.state (c.tape c.head) = none ∧ (c.state ∈ M.accepting ↔ answer)

def Decides {q k : ℕ} (M : Machine (Fin q) (Fin k)) (L : Language) (f : ℕ → ℕ) : Prop :=
  WellFormed M ∧ ∀ w, ∃ t ≤ f w.length, HaltsWith M w t (L w)

def Time1 (t : ℕ → ℝ) (L : Language) : Prop :=
  ∃ (q k : ℕ) (M : Machine (Fin q) (Fin k)) (f : ℕ → ℕ), Decides M L f ∧ Within f t

def P (L : Language) : Prop :=
  ∃ (q k : ℕ) (M : Machine (Fin q) (Fin k)) (H : ℕ[X]), Decides M L H.eval

variable {d l : ℕ} {net : Fin l → I4.LayerWeights d}

/-- Equation (2.6) applies to the configuration actually passed to J.5. -/
theorem geometric_precision (D : Decoder net) (w : Word) (i : ℕ) :
    J5.rowPrecision D.windowConfig.a D.windowConfig.k0 w.length i =
      D.coefficient * (eosRow w + i) :=
  D.precision w i

/-- Equation (2.5), including the negative margin at *every* observation. -/
def RecognizesBy (D : Decoder net) (L : Language) (H : ℕ[X]) : Prop :=
  (∀ w, L w → ∃ s ≤ H.eval w.length, D.Seen w s) ∧
  ∀ w, ¬ L w → ∀ s ≤ H.eval w.length, ∀ state x,
    D.run w (Decoder.eos w+s) = some state → state.hidden = some x → x D.accept ≤ D.low

def Geom (eps : ℚ) (t : ℕ → ℝ) (L : Language) : Prop :=
  ∃ (d l : ℕ) (net : Fin l → I4.LayerWeights d) (D : Decoder net) (H : ℕ[X]),
    D.eps = eps ∧ RecognizesBy D L H ∧ Within H.eval t

def GeomPoly (eps : ℚ) (L : Language) : Prop :=
  ∃ (d l : ℕ) (net : Fin l → I4.LayerWeights d) (D : Decoder net) (H : ℕ[X]),
    D.eps = eps ∧ RecognizesBy D L H

theorem window_iff (D : Decoder net) {L : Language} {H : ℕ[X]}
    (h : RecognizesBy D L H) (w : Word) :
    finiteWindowHit D.windowConfig w (H.eval w.length) = true ↔ L w := by
  rw [D.finiteWindowHit_iff_seen]
  refine ⟨?_, h.1 w⟩
  rintro ⟨s, hs, state, x, run, hx, high⟩
  by_contra hn
  exact (not_le_of_gt D.gap) (high.trans (h.2 w hn s hs state x run hx))

section ForwardTime

variable {q k : ℕ} (M : Machine (Fin q) (Fin k)) {L : Language} {f : ℕ → ℕ}

private theorem stationary (w : Word) {t : ℕ}
    (halt : (M.transition (M.run (M.start w.get) t).state
      ((M.run (M.start w.get) t).tape (M.run (M.start w.get) t).head)) = none)
    {s : ℕ} (le : t ≤ s) : M.run (M.start w.get) s = M.run (M.start w.get) t := by
  induction s, le using Nat.le_induction with
  | base => rfl
  | succ s _ ih =>
    rw [Machine.run, ih]
    simp only [Machine.step, halt]

theorem never_on_reject (h : Decides M L f) (w : Word) (hn : ¬L w) (s : ℕ) :
    (M.run (M.start w.get) s).state ∉ M.accepting := by
  obtain ⟨t, _, halt, accept⟩ := h.2 w
  intro hs
  apply hn
  apply accept.mp
  rcases le_total t s with ts | st
  · rwa [stationary M w halt ts] at hs
  · rw [stationary M w (h.1.2 _ hs _) st]
    exact hs

/-- Fixed five-layer decoder with the linear rule from its BOS row. -/
abbrev compiledDecoder (eps : ℚ) (heps : 0 < eps) (a : ℕ) (ha : 0 < a) :=
  Forward.decoder (M.compileWith (Equiv.refl _) (Equiv.refl _)) eps heps a ha

/-- All rows of the finite window agree with the very same compact
linear run, including the hidden vector and all cached data. -/
theorem compiled_run (eps : ℚ) (heps : 0 < eps) (a : ℕ) (ha : 0 < a)
    (w : Word) (i : ℕ) :
    let prog := M.compileWith (Equiv.refl _) (Equiv.refl _)
    let D := compiledDecoder M eps heps a ha
    reference D.windowConfig w i = Forward.run prog eps a w.get i :=
  ((compiledDecoder M eps heps a ha).windowReference_eq_run w i).trans
    (Forward.run_eq _ eps heps a ha w i)

/-- Per-step contract of Theorem 1 on the actual stored vector. No
language, time bound or first-hit statement is included. -/
def StepReadout (eps : ℚ) (heps : 0 < eps) (a : ℕ) (ha : 0 < a) : Prop :=
  let D := compiledDecoder M eps heps a ha
  ∀ (w : Word) (t : ℕ),
    (D.Seen w t ↔ (M.run (M.start w.get) t).state ∈ M.accepting) ∧
    ((M.run (M.start w.get) t).state ∉ M.accepting →
      ∀ s x, D.run w (Decoder.eos w+t) = some s → s.hidden = some x → x D.accept ≤ D.low)

/-- An alternative adapter directly from the carrier and the physical
acceptance field on the stored output of Forward.run. -/
theorem readout_of_fields {eps : ℚ} {heps : 0 < eps} {a : ℕ} {ha : 0 < a}
    (fields : let prog := M.compileWith (Equiv.refl _) (Equiv.refl _)
              let layout := PEB4CompactRuleWiring.layout prog
              ∀ (w : Word) (t : ℕ) s x,
                Forward.run prog eps a w.get (Decoder.eos w+t) = some s → s.hidden = some x →
                let carrier := x (Fin.castAdd _ layout.carrier)
                1/4 ≤ carrier ∧ x (Fin.castAdd _ layout.accept) =
                  if (PET1StandardRun.runConfig prog (by omega) w.get t).1.val ∈ layout.accepting
                  then carrier else 0) :
    StepReadout M eps heps a ha := by
  intro w t
  let D := compiledDecoder M eps heps a ha
  have control := PEB4CompactEOSDriver.reference_accepting_iff M (Equiv.refl _) (Equiv.refl _) w.get t
  have run := Forward.run_eq (M.compileWith (Equiv.refl _) (Equiv.refl _)) eps heps a ha w (Decoder.eos w+t)
  have low (hn : (M.run (M.start w.get) t).state ∉ M.accepting) :
      ∀ s x, D.run w (Decoder.eos w+t) = some s → s.hidden = some x → x D.accept ≤ D.low := by
    intro s x hs hx
    have hz := (fields w t s x (run.symm.trans hs) hx).2
    rw [if_neg (fun h => hn (control.mp h))] at hz
    exact hz.le
  refine ⟨⟨?_,?_⟩,low⟩
  · rintro ⟨s,x,hs,hx,high⟩
    by_contra hn
    exact (not_le_of_gt D.gap) (high.trans (low hn s x hs hx))
  · intro hit
    obtain ⟨s,x,hs,hx⟩ : ∃ s x, D.run w (Decoder.eos w+t) = some s ∧ s.hidden = some x := by
      rw [show Decoder.eos w+t = (w.length+1+t)+1 by unfold Decoder.eos; omega]
      exact D.run_has_hidden _ _
    obtain ⟨hc,hv⟩ := fields w t s x (run.symm.trans hs) hx
    rw [if_pos (control.mpr hit)] at hv
    exact ⟨s,x,hs,hx,hc.trans_eq hv.symm⟩

/-- For every cutoff, the first high observation is the first accepting
configuration, including both an initial halt and a halt at the deadline. -/
theorem first_hit_by {eps : ℚ} {heps : 0 < eps} {a : ℕ} {ha : 0 < a}
    (fields : StepReadout M eps heps a ha) (w : Word) (H t : ℕ) :
    let high := (compiledDecoder M eps heps a ha).Seen w
    let hit := fun j => (M.run (M.start w.get) j).state ∈ M.accepting
    (t ≤ H ∧ high t ∧ ∀ j < t, ¬high j) ↔ (t ≤ H ∧ hit t ∧ ∀ j < t, ¬hit j) := by
  have hh (j : ℕ) := (fields w j).1
  simp only [hh]

theorem compiled_window {eps : ℚ} {heps : 0 < eps} {a : ℕ} {ha : 0 < a}
    (fields : StepReadout M eps heps a ha) (w : Word) (H : ℕ) :
    finiteWindowHit (compiledDecoder M eps heps a ha).windowConfig w H = true ↔
      ∃ t ≤ H, (M.run (M.start w.get) t).state ∈ M.accepting := by
  let D := compiledDecoder M eps heps a ha
  rw [D.finiteWindowHit_iff_seen]
  exact exists_congr fun t => and_congr_right fun _ => (fields w t).1

theorem compile_deadline {eps : ℚ} {heps : 0 < eps} {a : ℕ} {ha : 0 < a}
    (fields : StepReadout M eps heps a ha) (h : Decides M L f)
    (H : ℕ[X]) (bound : ∀ n, f n ≤ H.eval n) :
    RecognizesBy (compiledDecoder M eps heps a ha) L H := by
  constructor
  · intro w hl
    obtain ⟨t,ht,_,hit⟩ := h.2 w
    exact ⟨t,ht.trans (bound _),(fields w t).1.mpr (hit.mpr hl)⟩
  · intro w hn t _
    exact (fields w t).2 (never_on_reject M h w hn t)

end ForwardTime

def LinearSimulation (eps : ℚ) (heps : 0 < eps) : Prop :=
  ∀ {q k : ℕ} (M : Machine (Fin q) (Fin k)), WellFormed M →
    ∃ (a : ℕ) (ha : 0 < a), StepReadout M eps heps a ha

theorem time1_subset_geom (eps : ℚ) (heps : 0 < eps) (fields : LinearSimulation eps heps)
    (p : ℝ[X]) (hp : PositiveTail (realTime p)) {L : Language} (h : Time1 (realTime p) L) :
    Geom eps (realTime p) L := by
  obtain ⟨q,k,M,_,dec,clock⟩ := h
  obtain ⟨H, bound, order⟩ := deadline_majorant hp clock
  obtain ⟨a,ha,rows⟩ := fields M dec.1
  exact ⟨_,_,_,_,H,rfl,compile_deadline M rows dec H bound,order⟩

theorem P_subset_geom (eps : ℚ) (heps : 0 < eps) (fields : LinearSimulation eps heps)
    {L : Language} (h : P L) : GeomPoly eps L := by
  obtain ⟨q,k,M,H,dec⟩ := h
  obtain ⟨a,ha,rows⟩ := fields M dec.1
  exact ⟨_,_,_,_,H,rfl,compile_deadline M rows dec H (fun _ => le_rfl)⟩

section Replay

open Turing MachineCost
open FixedWindow (rowLabel bootPayload inputTicks)
open EntryMachine (tapeContents reverseInstruction)
open RowPrecisionMachine (payloadPorts atRow setupInstruction)

/-- The exact width in J.6, p.139, including the last row and the ceiling
logarithm. The maximum is attained at J. -/
def bits (D : Decoder net) (w : Word) (H : ℕ) : ℕ :=
  2 + Q D.windowConfig w H + Nat.clog 2 (windowLength w H + 1)

def bitFactor (a : ℕ) := 2 + 2*a

theorem precision_max (D : Decoder net) (w : Word) (H : ℕ) :
    (Finset.range (windowLength w H)).sup
      (fun i => J5.rowPrecision D.windowConfig.a D.windowConfig.k0 w.length (i+1)) =
        D.coefficient * (eosRow w + windowLength w H) := by
  rw [Q_eq_sup]
  exact geometric_precision D w _

theorem bits_linear (D : Decoder net) (w : Word) (H : ℕ) :
    bits D w H ≤ bitFactor D.coefficient * windowLength w H := by
  let J := windowLength w H
  have hj : 2 ≤ J := by unfold J windowLength eosRow; omega
  have hlog : Nat.clog 2 (J+1) ≤ J :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self
  have hq : Q D.windowConfig w H ≤ 2*D.coefficient*J := by
    rw [Q,geometric_precision,show 2*D.coefficient*J = D.coefficient*(2*J) by ring]
    exact Nat.mul_le_mul_left _ (by unfold J windowLength; omega)
  change 2 + Q D.windowConfig w H + Nat.clog 2 (J+1) ≤ (2+2*D.coefficient)*J
  rw [Nat.add_mul]
  omega

/-- Per-row work from p.139. For row i ≤ J, i exponential calls use
O(i b^5), and the i sums over i b²-bit integers use O(i³ b^4). -/
def rowWork (J b : ℕ) := J*b^5 + J^3*b^4

/-- Work of J rows at a symbolic bit width. This arithmetic lemma does
not assume any particular precision program. -/
theorem window_width {J b B : ℕ} (hj : 1 ≤ J) (hb : b ≤ B*J) :
    J * rowWork J b ≤ (B^5+B^4)*J^8 := by
  calc
    _ ≤ J * (J*(B*J)^5 + J^3*(B*J)^4) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _))
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)))
    _ = B^5*J^7 + B^4*J^8 := by ring
    _ ≤ _ := by
      rw [Nat.add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hj (by decide))) le_rfl

def replayFactor (a c : ℕ) := 5 + c * (bitFactor a ^ 5 + bitFactor a ^ 4) + c

theorem window_work (D : Decoder net) (w : Word) (H row clean c : ℕ)
    (hr : row ≤ c * rowWork (windowLength w H) (bits D w H))
    (hc : clean ≤ c * windowLength w H ^8) :
    inputTicks w H + 2*w.length + 3 + windowLength w H*row + clean + 1 ≤
      replayFactor D.coefficient c * windowLength w H ^8 := by
  let J := windowLength w H
  let b := bits D w H
  let B := bitFactor D.coefficient
  have hj : 2 ≤ J := by unfold J windowLength eosRow; omega
  have hb : b ≤ B * J := bits_linear D w H
  have hrows : J*row ≤ c * (B^5+B^4) * J^8 := by
    calc
      J*row ≤ J * (c * rowWork J b) := Nat.mul_le_mul_left J hr
      _ = c * (J * rowWork J b) := by ring
      _ ≤ _ := by
        rw [Nat.mul_assoc c]
        exact Nat.mul_le_mul_left c (window_width (by omega) hb)
  have he : inputTicks w H + 2*w.length + 3 ≤ 4*J := FixedWindow.precisionEntryTicks_le w H
  have hj' := Nat.le_pow (a := J) (b := 8) (by decide)
  change clean ≤ c * J^8 at hc
  change _ + J*row + clean + 1 ≤ (5 + c*(B^5+B^4) + c)*J^8
  rw [Nat.add_mul, Nat.add_mul]
  omega

/-- A fixed TM2 label may execute nested commands in one transition.
Measure the longest push path in that command, rather than assuming
one new cell per label. -/
def pushes {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ u => pushes u + 1
  | .peek _ _ u | .pop _ _ u | .load _ u => pushes u
  | .branch _ u v => max (pushes u) (pushes v)
  | .goto _ | .halt => 0

theorem pushes_bound {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (u : TM2.Stmt Γ Λ σ) (v : σ) (s : ∀ k, List (Γ k)) (j : K) :
    ((TM2.stepAux u v s).stk j).length ≤ (s j).length + pushes u := by
  induction u generalizing v s with
  | push k f u ih =>
    rw [TM2.stepAux, pushes]
    refine (ih _ _).trans ?_
    by_cases he : j = k
    · subst j
      rw [Function.update_self, List.length_cons]
      omega
    · rw [Function.update_of_ne he]
      omega
  | pop k f u ih =>
    rw [TM2.stepAux, pushes]
    refine (ih _ _).trans ?_
    by_cases he : j = k
    · subst j
      rw [Function.update_self, List.length_tail]
      omega
    · rw [Function.update_of_ne he]
  | peek k f u ih => exact ih _ _
  | load f u ih => exact ih _ _
  | branch f u w iu iw =>
    rw [TM2.stepAux, pushes]
    cases f v
    · exact (iw _ _).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (iu _ _).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto | halt => exact le_rfl

noncomputable def pushLimit (T : FinTM2) : ℕ :=
  letI := T.ΛFin
  Finset.univ.sup (fun j => pushes (T.m j))

theorem stack_step (T : FinTM2) {x y : T.Cfg} (h : T.step x = some y) (j : T.K) :
    (y.stk j).length ≤ (x.stk j).length + pushLimit T := by
  let inst := T.ΛFin
  rcases x with ⟨_ | label,v,s⟩
  · contradiction
  change some (TM2.stepAux (T.m label) v s) = some y at h
  cases Option.some.inj h
  exact (pushes_bound _ _ _ _).trans (Nat.add_le_add_left
    (Finset.le_sup (f := fun l => pushes (T.m l)) (Finset.mem_univ label)) _)


open RowPrecisionMachine (readyBank precisionBudget schedulerAllowance schedulerCoefficient)

/-- A fixed J.5 host with the actual power-k precision program installed.
All ports have alphabet Option Bool. The finite data are fixed independently
of the word and the horizon. -/
structure HostFor (k : ℕ) where
  A : Type
  Caller : Type
  Store : Type
  [eqA : DecidableEq A]
  [finA : Fintype A]
  [finCaller : Fintype Caller]
  [finStore : Fintype Store]
  event : A
  out : A
  first : RowPrecisionMachine.Installed.PC k Caller
  initial : Store
  caches : List A
  order : List (EntryMachine.Ports A)
  ready : Caller
  callerCode : Caller → EntryMachine.Stmt A
    (FixedWindow.Control (RowPrecisionMachine.Installed.PC k Caller)) Store
  slots : Fin 7 ↪ A
  back : RowPrecisionMachine.Installed.PC k Caller
  setup : RowPrecisionMachine.Installed.PC k Caller

attribute [local instance] HostFor.eqA HostFor.finA HostFor.finCaller HostFor.finStore

def HostFor.body {k : ℕ} (R : HostFor k) :=
  RowPrecisionMachine.Installed.codeAt k (payloadPorts R.slots) R.ready R.callerCode

def HostFor.tm {k : ℕ} (R : HostFor k) : FinTM2 :=
  FixedWindow.machine R.event R.out R.first R.initial R.caches R.order R.body

def HostFor.seed {k : ℕ} (R : HostFor k) : RowPrecisionMachine.Installed.PC k R.Caller :=
  RowPrecisionMachine.Installed.control 0

/-- Equation (2.6) for geometric PE installs the linear scheduler. -/
abbrev Host := HostFor 1

/-- Static code checks for the parser, length counter and precision setup. -/
def Installed (R : Host) (a : ℕ) : Prop :=
  (∀ i, bootPayload R.event R.caches (R.slots i) = []) ∧
  R.body R.first = reverseInstruction (.inl .word) (.inl .temporary)
    (rowLabel R.first) (rowLabel R.back) ∧
  R.body R.back = LengthMachine.restoreCount (.inl .word) (.inl .temporary) (.inr (R.slots 1))
    (rowLabel R.back) (rowLabel R.setup) ∧
  R.body R.setup = setupInstruction (.inr (R.slots 1)) (.inr (R.slots 4)) a (rowLabel R.seed) ∧
  ∀ k, k ∈ R.order

/-- Remaining host work starts with the actual precision words on the
scheduler's return ports. No whole-window or cleanup bound is supplied. -/
def RowExecution (R : Host) (D : Decoder net) (c : ℕ) (w : Word) (H : ℕ) : Prop :=
  ∃ (classify : R.tm.Cfg → Phase)
    (rep : {i : ℕ} → Prefix net i → R.tm.Cfg → Prop) (budget : Counts),
    rep start (atRow (payloadPorts R.slots) (rowLabel R.seed) R.initial
      (tapeContents [] [] (w.map some) (H.bits.map some) (bootPayload R.event R.caches))
      0 (w.length+3) D.coefficient 0) ∧
    (∀ i < windowLength w H, ∀ (prev : Prefix net i) src, rep prev src →
      ∃ (host : R.Store) (ambient : EntryMachine.Ports R.A → List (Option Bool)),
        src = atRow (payloadPorts R.slots) (rowLabel R.seed) host ambient
          0 (w.length+i+3) D.coefficient i) ∧
    (∀ i < windowLength w H, ∀ (prev : Prefix net i) (after : Prefix net (i+1))
      (host : R.Store) (ambient : EntryMachine.Ports R.A → List (Option Bool)),
      step D.windowConfig w prev = some after →
      rep prev (atRow (payloadPorts R.slots) (rowLabel R.seed) host ambient
        0 (w.length+i+3) D.coefficient i) →
      let mid := readyBank (payloadPorts R.slots)
        (rowLabel (RowPrecisionMachine.Installed.resume (k := 1) R.ready)) host ambient
        (w.length+i+3) D.coefficient i (J5.rowPrecision D.coefficient 1 w.length (i+1))
      ∃ dst ticks, Runs R.tm.step mid dst ticks ∧ rep after dst ∧
        (tally (phaseAt R.tm.step classify mid) ticks).Fits budget) ∧
    (∀ (result : Prefix net (windowLength w H)) src, rep result src →
      src.l = some (FixedWindow.exitLabel result.accepted)) ∧
    budget.total ≤ c * rowWork (windowLength w H) (bits D w H)

def withScheduler (a c : ℕ) := 7*schedulerCoefficient a 1 * 4 + c

theorem scheduler_work (D : Decoder net) (w : Word) (H c : ℕ) (rest : Counts)
    (hr : rest.total ≤ c * rowWork (windowLength w H) (bits D w H)) :
    ((precisionBudget (schedulerAllowance D.coefficient 1 (windowLength w H)
      (Q D.windowConfig w H))).plus rest).total ≤
      withScheduler D.coefficient c * rowWork (windowLength w H) (bits D w H) := by
  let J := windowLength w H
  let q := Q D.windowConfig w H
  let b := bits D w H
  have hJ : 2 ≤ J := by unfold J windowLength eosRow; omega
  have hb : q+2 ≤ b := by unfold q b bits; omega
  have hsum : J+q+1 ≤ 2*J*b := by
    have h₁ : J ≤ J*b := Nat.le_mul_of_pos_right _ (by omega)
    have h₂ : b ≤ J*b := Nat.le_mul_of_pos_left _ (by omega)
    rw [Nat.mul_assoc]
    omega
  have mul : (J+q+1)^2 ≤ 4 * rowWork J b := by
    calc
      _ ≤ (2*J*b)^2 := Nat.pow_le_pow_left hsum _
      _ = 4 * (J^2 * b^2) := by ring
      _ ≤ 4 * (J^3 * b^4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul
        (Nat.pow_le_pow_right (by omega : 0 < J) (by decide))
        (Nat.pow_le_pow_right (by omega : 0 < b) (by decide)))
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  rw [Counts.total_plus, withScheduler, Nat.add_mul, Nat.mul_assoc (7*schedulerCoefficient _ _)]
  exact Nat.add_le_add ((RowPrecisionMachine.precisionBudget_le D.coefficient 1 J q).trans
    (Nat.mul_le_mul_left _ mul)) hr

/-- Growth of each track uses the maximum number of pushes on a single
branch of a fixed instruction, including all nested statements. -/
theorem stack_run {k : ℕ} (R : HostFor k) (w : Word) (H t : ℕ) {dst : R.tm.Cfg}
    (run : Runs R.tm.step (initList R.tm (windowInput w H)) dst t) (j : R.tm.K) :
    (dst.stk j).length ≤ windowLength w H + t * pushLimit R.tm := by
  induction t generalizing dst with
  | zero =>
    cases Option.some.inj run
    have small : (windowInput w H).length ≤ windowLength w H := by
      rw [windowInput_length]
      have hh := FixedWindow.inputTicks_le w H
      unfold FixedWindow.inputTicks windowLength eosRow at hh
      unfold windowLength eosRow
      omega
    by_cases hj : j = R.tm.k₀
    · subst j
      dsimp only [initList]
      rw [dif_pos rfl, Nat.zero_mul, Nat.add_zero]
      exact small
    · simp [initList, hj]
  | succ t ih =>
    obtain ⟨src,hsrc⟩ := runs_live_prefix _ run (Nat.le_succ t)
    have hop : R.tm.step src = some dst := by
      unfold Runs at run
      rw [Function.iterate_succ_apply', hsrc] at run
      exact run
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact (stack_step R.tm hop j).trans (Nat.add_le_add_right (ih hsrc) _)

noncomputable def hostFactor (R : Host) (a c : ℕ) : ℕ :=
  let B := replayFactor a (withScheduler a c)
  B + Fintype.card (EntryMachine.Ports R.A) * (1 + B * pushLimit R.tm)

/-- Derive the clearing cost from the reached stacks and the actual ticks. -/
theorem exit_work (R : Host) (a c : ℕ) (w : Word) (H t : ℕ) {dst : R.tm.Cfg}
    (run : Runs R.tm.step (initList R.tm (windowInput w H)) dst t)
    (ht : t+1 ≤ replayFactor a (withScheduler a c) * windowLength w H ^8) :
    t + (FixedExit.liveCells (K := EntryMachine.Ports R.A) dst.stk + 1) ≤
      hostFactor R a c * windowLength w H ^8 := by
  let J := windowLength w H
  let B := replayFactor a (withScheduler a c)
  let m := (1+B*pushLimit R.tm) * J^8
  have hw (j : EntryMachine.Ports R.A) : (dst.stk j).length ≤ m := by
    refine (stack_run R w H t run j).trans ?_
    have hp := Nat.mul_le_mul_right (pushLimit R.tm) ((Nat.le_succ t).trans ht)
    unfold m
    rw [Nat.add_mul, Nat.one_mul, show B*pushLimit R.tm*J^8 = B*J^8*pushLimit R.tm by ring]
    exact Nat.add_le_add (Nat.le_pow (by decide)) hp
  have hu : FixedExit.liveCells (K := EntryMachine.Ports R.A) dst.stk ≤
      Fintype.card (EntryMachine.Ports R.A) * m := by
    unfold FixedExit.liveCells
    simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun j _ => hw j)
  unfold hostFactor
  dsimp only
  rw [Nat.add_mul, Nat.mul_assoc (Fintype.card _), Nat.add_comm _ 1, ← Nat.add_assoc]
  exact Nat.add_le_add ht hu

/-- The actual J.5 entry, scheduler, row loop and clearing exit are
executed on one fixed machine. Only the post-scheduler row is external. -/
theorem window_tm2 (R : Host) (D : Decoder net) (c : ℕ) (w : Word) (H : ℕ)
    (hi : Installed R D.coefficient) (hr : RowExecution R D c w H) :
    Nonempty (TM2OutputsInTime R.tm (windowInput w H)
      (some [some (finiteWindowHit D.windowConfig w H)])
      (hostFactor R D.coefficient c * windowLength w H ^8)) := by
  obtain ⟨free,scan,restore,setup,cover⟩ := hi
  obtain ⟨classify,rep,budget,entry,shape,rest,finish,hb⟩ := hr
  have boot := RowPrecisionMachine.windowMachine_first_atRow
    R.event R.out R.first R.initial R.caches R.order R.body R.slots R.back R.setup R.seed
    D.coefficient free scan restore setup w H
  have rows := RowPrecisionMachine.rowRuns_after_precision D.windowConfig R.slots
    R.event R.out R.first R.initial R.caches R.order R.ready R.callerCode w H classify rep
    budget shape rest
  obtain ⟨out,src,t,computed,represented,body,ht⟩ := runWindow_bitTime_le
    D.windowConfig w H R.tm.step classify rep _ D.base_gt_one _ entry rows
  have reached := RowPrecisionMachine.thenRun R.tm.step boot body
  have last := FixedWindow.windowMachine_finish R.event R.out R.first R.initial
    R.caches R.order R.body cover out.accepted src (finish out src represented)
  have hcost := window_work D w H _ 0 _ (scheduler_work D w H c budget hb) (Nat.zero_le _)
  rw [Nat.add_zero] at hcost
  have hfinal := exit_work R D.coefficient c w H _ reached
    ((Nat.add_le_add_right (Nat.add_le_add_left ht _) 1).trans hcost)
  rw [show finiteWindowHit D.windowConfig w H = out.accepted by simp [finiteWindowHit,computed]]
  exact ⟨⟨⟨_,RowPrecisionMachine.thenRun R.tm.step reached last⟩,hfinal⟩⟩

end Replay

section SingleTape

open Turing MachineCost

private theorem run_add {q k : ℕ} (M : Machine (Fin q) (Fin k)) (x : TapeConfig (Fin q) (Fin k))
    (i j : ℕ) : M.run x (i+j) = M.run (M.run x i) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [← Nat.add_assoc, Machine.run, ih, Machine.run]

/-- Local compiler obligations for a raw-word decider. The boot phase
must actually compute H and install the framed input. The scan bound
is in terms of the longest current stack, with no global time oracle. -/
def LocalSimulation {power : ℕ} (R : HostFor power) (H : ℕ[X]) {q k : ℕ} (M : Machine (Fin q) (Fin k))
    (rep : R.tm.Cfg → TapeConfig (Fin q) (Fin k) → Prop) (a : ℕ) : Prop :=
  WellFormed M ∧
  (∀ w : Word, ∃ s ≤ a * windowLength w (H.eval w.length) ^ 2,
    rep (initList R.tm (windowInput w (H.eval w.length))) (M.run (M.start w.get) s)) ∧
  (∀ x y z m, R.tm.step x = some y → rep x z → (∀ j, (x.stk j).length ≤ m) →
    ∃ s ≤ a*(m+1), rep y (M.run z s)) ∧
  (∀ (b : Bool) z, rep (haltList R.tm [some b]) z →
    ∃ s ≤ a, let u := M.run z s
             M.transition u.state (u.tape u.head) = none ∧ (u.state ∈ M.accepting ↔ b = true))

/-- Trace a successful physical TM2 run. Every step is charged at the
stack length proved from the preceding code, including nested pushes. -/
theorem simulate_prefix {power : ℕ} (R : HostFor power) (H : ℕ[X]) {q k : ℕ} (M : Machine (Fin q) (Fin k))
    (rep : R.tm.Cfg → TapeConfig (Fin q) (Fin k) → Prop) (a : ℕ)
    (sim : LocalSimulation R H M rep a) (w : Word) (t : ℕ) {y : R.tm.Cfg}
    (run : Runs R.tm.step (initList R.tm (windowInput w (H.eval w.length))) y t) :
    let J := windowLength w (H.eval w.length)
    let P := pushLimit R.tm
    (∀ j, (y.stk j).length ≤ J+t*P) ∧
      ∃ s ≤ a*J^2 + t*(a*(J+t*P+1)), rep y (M.run (M.start w.get) s) := by
  let J := windowLength w (H.eval w.length)
  let P := pushLimit R.tm
  dsimp only
  induction t generalizing y with
  | zero =>
    change some (initList R.tm (windowInput w (H.eval w.length))) = some y at run
    cases Option.some.inj run
    exact ⟨stack_run R w _ 0 rfl,by simpa using sim.2.1 w⟩
  | succ t ih =>
    obtain ⟨prev,hprev⟩ := runs_live_prefix _ run (Nat.le_succ t)
    have hop : R.tm.step prev = some y := by
      unfold Runs at run
      rw [Function.iterate_succ_apply', hprev] at run
      exact run
    obtain ⟨hst,s,hs,hrep⟩ := ih hprev
    have he : J + (t+1)*P = J + t*P + P := by ring
    constructor
    · intro j
      exact (stack_step R.tm hop j).trans ((Nat.add_le_add_right (hst j) P).trans_eq he.symm)
    · obtain ⟨u,hu,hu'⟩ := sim.2.2.1 _ _ _ _ hop hrep hst
      refine ⟨s+u, ?_, by rw [run_add]; exact hu'⟩
      change s+u ≤ a*J^2 + (t+1)*(a*(J+(t+1)*P+1))
      have hmono := Nat.mul_le_mul_left a (show J+t*P+1 ≤ J+(t+1)*P+1 by omega)
      rw [Nat.succ_mul, ← Nat.add_assoc]
      exact Nat.add_le_add (hs.trans (Nat.add_le_add_left (Nat.mul_le_mul_left t hmono) _))
        (hu.trans hmono)

def singleFactor (a B P : ℕ) := a + B*(a*(2+B*P)) + a

/-- The exponent doubles for any polynomial bound on the number of
host transitions. The initial word, framing, and final halt are charged. -/
theorem square_clock {J t B d : ℕ} (hj : 1 ≤ J) (hd : 1 ≤ d) (ht : t ≤ B*J^d) (a P : ℕ) :
    a*J^2 + t*(a*(J+t*P+1)) + a ≤ singleFactor a B P * J^(d+d) := by
  have jd := Nat.le_pow (a := J) (b := d) hd
  have width : J+t*P+1 ≤ (2+B*P)*J^d := by
    have hprod := Nat.mul_le_mul_right P ht
    rw [Nat.add_mul, show B*P*J^d = B*J^d*P by ring]
    omega
  have scan := Nat.mul_le_mul ht (Nat.mul_le_mul_left a width)
  rw [show B*J^d*(a*((2+B*P)*J^d)) = B*(a*(2+B*P))*J^(d+d) by rw [pow_add]; ring] at scan
  have boot := Nat.mul_le_mul_left a (Nat.pow_le_pow_right hj (show 2 ≤ d+d by omega))
  have stop : a ≤ a*J^(d+d) := Nat.le_mul_of_pos_right _ (pow_pos hj _)
  unfold singleFactor
  rw [Nat.add_mul, Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add boot scan) stop

/-- Pure clock specialization. An actual linear-width schedule and host
execution are separate obligations. -/
theorem linear_width_clock {J b B t c : ℕ} (hj : 1 ≤ J) (hb : b ≤ B*J)
    (ht : t ≤ c*(J*rowWork J b + J^8)) (a P : ℕ) :
    a*J^2 + t*(a*(J+t*P+1)) + a ≤ singleFactor a (c*(B^5+B^4+1)) P * J^16 := by
  apply square_clock (d := 8) hj (by decide) _ a P
  rw [Nat.mul_assoc, Nat.add_mul, Nat.one_mul]
  exact ht.trans (Nat.mul_le_mul_left c (Nat.add_le_add_right (window_width hj hb) _))

/-- Legacy algebra only, for an independent exponent-two schedule. -/
theorem single_clock {J t B : ℕ} (hj : 1 ≤ J) (ht : t ≤ B*J^12) (a P : ℕ) :
    a*J^2 + t*(a*(J+t*P+1)) + a ≤ singleFactor a B P * J^24 :=
  square_clock hj (by decide) ht a P

theorem single_clock16 {J t B : ℕ} (hj : 1 ≤ J) (ht : t ≤ B*J^8) (a P : ℕ) :
    a*J^2 + t*(a*(J+t*P+1)) + a ≤ singleFactor a B P * J^16 :=
  square_clock hj (by decide) ht a P

/-- The single-tape compiler needs the concrete host computation only
at the deadlines actually used by this language. Its accepting and
rejecting runs are both obtained by reading the final symbol. -/
theorem decide_runs (D : Decoder net) (H : ℕ[X]) {L : Language} (lang : RecognizesBy D L H)
    {power : ℕ} (R : HostFor power) (B : ℕ)
    (outputs : ∀ w : Word, let h := H.eval w.length
      Nonempty (TM2OutputsInTime R.tm (windowInput w h)
        (some [some (finiteWindowHit D.windowConfig w h)]) (B * windowLength w h ^ 8)))
    {q k : ℕ} (M : Machine (Fin q) (Fin k)) (rep : R.tm.Cfg → TapeConfig (Fin q) (Fin k) → Prop)
    (a : ℕ) (sim : LocalSimulation R H M rep a) :
    Decides M L (fun n => singleFactor a B (pushLimit R.tm) * (n+2+H.eval n)^16) := by
  refine ⟨sim.1, ?_⟩
  intro w
  let h := H.eval w.length
  let flag := finiteWindowHit D.windowConfig w h
  obtain ⟨run⟩ := outputs w
  obtain ⟨_,s,hs,hrep⟩ := simulate_prefix R H M rep a sim w run.steps
    (y := haltList R.tm [some flag]) run.evals_in_steps
  obtain ⟨u,hu,halt,accept⟩ := sim.2.2.2 flag _ hrep
  have hJ : 1 ≤ windowLength w h := by unfold windowLength eosRow; omega
  refine ⟨s+u,(Nat.add_le_add hs hu).trans (single_clock16 hJ run.steps_le_m _ _),?_⟩
  unfold HaltsWith
  rw [run_add]
  exact ⟨halt, accept.trans (window_iff D lang w)⟩

theorem decide_window (D : Decoder net) (H : ℕ[X]) {L : Language} (lang : RecognizesBy D L H)
    (R : Host) (c : ℕ) (installed : Installed R D.coefficient)
    (rows : ∀ w : Word, RowExecution R D c w (H.eval w.length))
    {q k : ℕ} (M : Machine (Fin q) (Fin k)) (rep : R.tm.Cfg → TapeConfig (Fin q) (Fin k) → Prop)
    (a : ℕ) (sim : LocalSimulation R H M rep a) :
    Decides M L (fun n => singleFactor a (hostFactor R D.coefficient c) (pushLimit R.tm) *
      (n+2+H.eval n)^16) :=
  decide_runs D H lang R _ (fun w => window_tm2 R D c w _ installed (rows w)) M rep a sim

end SingleTape

/-- Remaining J.5 obligation at the installed scheduler's return ports. -/
def WindowSupply (eps : ℚ) : Prop :=
  ∀ {d l : ℕ} {net : Fin l → I4.LayerWeights d} (D : Decoder net), D.eps = eps →
    ∃ (R : Host) (c : ℕ), Installed R D.coefficient ∧ ∀ w h, RowExecution R D c w h

def TapeCompilation : Prop :=
  ∀ {power : ℕ} (R : HostFor power) (H : ℕ[X]), ∃ (q k : ℕ) (M : Machine (Fin q) (Fin k))
    (rep : R.tm.Cfg → TapeConfig (Fin q) (Fin k) → Prop) (a : ℕ), LocalSimulation R H M rep a

end CoconutDecember.PET2Polytime

/-! ## Compiling the fixed host to one tape

The prologue runs on ten scratch stacks. Its cost is linear in the
length of the framed window, including a unary evaluation of the fixed
polynomial and the carry cost of producing its binary digits. The driver
executes the resulting program on tracks of a single two-way tape. -/

namespace CoconutDecember.PET2Polytime.Prep

abbrev Stacks := Fin 10 → List (Option Bool)
abbrev unary (n : ℕ) := List.replicate n (some false : Option Bool)
def input (l : List (Option Bool)) : Stacks := Function.update (fun _ => []) 0 l

inductive Code where
  | skip
  | push (j : Fin 10) (b : Option Bool)
  | pop (j : Fin 10)
  | seq (f g : Code)
  | branch (j : Fin 10) (test : Option (Option Bool) → Bool) (yes no : Code)
  | loop (j : Fin 10) (test : Option (Option Bool) → Bool) (body : Code)

inductive Exec : Code → Stacks → Stacks → ℕ → Prop where
  | skip (s : Stacks) : Exec .skip s s 1
  | push (s : Stacks) (j : Fin 10) (b : Option Bool) :
      Exec (.push j b) s (Function.update s j (b :: s j)) 1
  | pop (s : Stacks) (j : Fin 10) :
      Exec (.pop j) s (Function.update s j (s j).tail) 1
  | seq {f g s t u n m} (h : Exec f s t n) (k : Exec g t u m) :
      Exec (.seq f g) s u (n+m+1)
  | yes {j : Fin 10} {test : Option (Option Bool) → Bool} {f g} {s : Stacks} {t n} (cond : test (s j).head? = true) (h : Exec f s t n) :
      Exec (.branch j test f g) s t (n+1)
  | no {j : Fin 10} {test : Option (Option Bool) → Bool} {f g} {s : Stacks} {t n} (cond : test (s j).head? = false) (h : Exec g s t n) :
      Exec (.branch j test f g) s t (n+1)
  | done {j : Fin 10} {test : Option (Option Bool) → Bool} {f} {s : Stacks} (cond : test (s j).head? = false) : Exec (.loop j test f) s s 1
  | more {j : Fin 10} {test : Option (Option Bool) → Bool} {f} {s : Stacks} {t u n m} (cond : test (s j).head? = true) (h : Exec f s t n)
      (k : Exec (.loop j test f) t u m) : Exec (.loop j test f) s u (n+m+1)

end CoconutDecember.PET2Polytime.Prep

namespace CoconutDecember.PET2Polytime.Prep
open Polynomial

namespace Horner

/-- Stack 1 is the input, 2 the accumulator, 3 and 4 temporary counters. -/
def frame (s : Stacks) (n x y z : ℕ) : Stacks := fun j =>
  if j = 1 then unary n else if j = 2 then unary x else
  if j = 3 then unary y else if j = 4 then unary z else s j

variable (s : Stacks) (n x y z : ℕ)

theorem write1 (k : ℕ) :
    Function.update (frame s n x y z) 1 (unary k) = frame s k x y z := by
  funext j
  fin_cases j <;> rfl

theorem write2 (k : ℕ) :
    Function.update (frame s n x y z) 2 (unary k) = frame s n k y z := by
  funext j
  fin_cases j <;> rfl

theorem write3 (k : ℕ) :
    Function.update (frame s n x y z) 3 (unary k) = frame s n x k z := by
  funext j
  fin_cases j <;> rfl

theorem write4 (k : ℕ) :
    Function.update (frame s n x y z) 4 (unary k) = frame s n x y k := by
  funext j
  fin_cases j <;> rfl

theorem pop1 :
    Exec (.pop 1) (frame s (n+1) x y z) (frame s n x y z) 1 := by
  rw [← write1 s (n+1) x y z n]
  exact Exec.pop _ _

theorem push1 :
    Exec (.push 1 (some false)) (frame s n x y z) (frame s (n+1) x y z) 1 := by
  rw [← write1 s n x y z (n+1)]
  exact Exec.push _ _ _

theorem pop2 :
    Exec (.pop 2) (frame s n (x+1) y z) (frame s n x y z) 1 := by
  rw [← write2 s n (x+1) y z x]
  exact Exec.pop _ _

theorem push2 :
    Exec (.push 2 (some false)) (frame s n x y z) (frame s n (x+1) y z) 1 := by
  rw [← write2 s n x y z (x+1)]
  exact Exec.push _ _ _

theorem pop3 :
    Exec (.pop 3) (frame s n x (y+1) z) (frame s n x y z) 1 := by
  rw [← write3 s n x (y+1) z y]
  exact Exec.pop _ _

theorem push3 :
    Exec (.push 3 (some false)) (frame s n x y z) (frame s n x (y+1) z) 1 := by
  rw [← write3 s n x y z (y+1)]
  exact Exec.push _ _ _

theorem pop4 :
    Exec (.pop 4) (frame s n x y (z+1)) (frame s n x y z) 1 := by
  rw [← write4 s n x y (z+1) z]
  exact Exec.pop _ _

theorem push4 :
    Exec (.push 4 (some false)) (frame s n x y z) (frame s n x y (z+1)) 1 := by
  rw [← write4 s n x y z (z+1)]
  exact Exec.push _ _ _

def transfer : Code :=
  .loop 2 Option.isSome (.seq (.pop 2) (.push 3 (some false)))

def duplicate : Code :=
  .loop 1 Option.isSome (.seq (.pop 1) (.seq (.push 2 (some false)) (.push 4 (some false))))

def restore : Code :=
  .loop 4 Option.isSome (.seq (.pop 4) (.push 1 (some false)))

def copies : Code :=
  .loop 3 Option.isSome (.seq (.pop 3) (.seq duplicate restore))

def scale : Code := .seq transfer copies

def add : ℕ → Code
  | 0 => .skip
  | a+1 => .seq (add a) (.push 2 (some false))

theorem transfer_exec :
    Exec transfer (frame s n x y 0) (frame s n 0 (y+x) 0) (4*x+1) := by
  induction x generalizing y with
  | zero => exact .done rfl
  | succ x ih =>
    rw [show y + (x+1) = y+1+x by omega, show 4*(x+1)+1 = 3+(4*x+1)+1 by omega]
    exact .more rfl (.seq (pop2 s n x y 0) (push3 s n x y 0)) (ih (y+1))

theorem duplicate_exec :
    Exec duplicate (frame s n x y z) (frame s 0 (x+n) y (z+n)) (6*n+1) := by
  induction n generalizing x z with
  | zero => exact .done rfl
  | succ n ih =>
    rw [show x + (n+1) = x+1+n by omega, show z + (n+1) = z+1+n by omega,
      show 6*(n+1)+1 = 5+(6*n+1)+1 by omega]
    exact .more rfl (.seq (pop1 s n x y z)
      (.seq (push2 s n x y z) (push4 s n (x+1) y z))) (ih (x+1) (z+1))

theorem restore_exec :
    Exec restore (frame s n x y z) (frame s (n+z) x y 0) (4*z+1) := by
  induction z generalizing n with
  | zero => exact .done rfl
  | succ z ih =>
    rw [show n + (z+1) = n+1+z by omega, show 4*(z+1)+1 = 3+(4*z+1)+1 by omega]
    exact .more rfl (.seq (pop4 s n x y z) (push1 s n x y z)) (ih (n+1))

theorem copies_exec :
    Exec copies (frame s n x y 0) (frame s n (x+y*n) 0 0) (y*(10*n+6)+1) := by
  induction y generalizing x with
  | zero =>
    simp only [Nat.zero_mul, Nat.add_zero]
    exact .done rfl
  | succ y ih =>
    have d := duplicate_exec s n x y 0
    have r := restore_exec s 0 (x+n) y n
    rw [Nat.zero_add] at d r
    rw [show x+(y+1)*n = x+n+y*n by ring,
      show (y+1)*(10*n+6)+1 = (1+((6*n+1)+(4*n+1)+1)+1)+(y*(10*n+6)+1)+1 by ring]
    exact .more rfl (.seq (pop3 s n x y 0) (.seq d r)) (ih (x+n))

theorem scale_exec :
    Exec scale (frame s n x 0 0) (frame s n (x*n) 0 0) (10*x+10*x*n+3) := by
  have tr := transfer_exec s n x 0
  have cp := copies_exec s n 0 x
  rw [Nat.zero_add] at tr cp
  rw [show 10*x+10*x*n+3 = (4*x+1)+(x*(10*n+6)+1)+1 by ring]
  exact .seq tr cp

theorem add_exec (a : ℕ) :
    Exec (add a) (frame s n x 0 0) (frame s n (x+a) 0 0) (2*a+1) := by
  induction a with
  | zero => exact .skip _
  | succ a ih =>
    rw [show 2*(a+1)+1 = (2*a+1)+1+1 by omega]
    exact Exec.seq (n := 2*a+1) (m := 1) ih (push2 s n (x+a) 0 0)

def Computes (H : ℕ[X]) : Prop :=
  ∃ (p : Code) (c : ℕ), ∀ (s : Stacks) (n : ℕ),
    ∃ t ≤ c*(n+2+H.eval n), Exec p (frame s n 0 0 0) (frame s n (H.eval n) 0 0) t

theorem computes (H : ℕ[X]) : Computes H := by
  induction H using Polynomial.recOnHorner with
  | M0 =>
    refine ⟨.skip, 1, fun s n => ?_⟩
    rw [eval_zero]
    exact ⟨1, by omega, .skip _⟩
  | MC H a _ _ ih =>
    obtain ⟨p,c,h⟩ := ih
    refine ⟨.seq p (add a), c+2, fun s n => ?_⟩
    rw [eval_add, eval_C]
    obtain ⟨t, ht, e⟩ := h s n
    refine ⟨_, ?_, Exec.seq e (add_exec s n (H.eval n) a)⟩
    rw [Nat.add_mul c 2]
    have hl := ht.trans (Nat.mul_le_mul_left c
      (show n+2+H.eval n ≤ n+2+(H.eval n+a) by omega))
    omega
  | MX H _ ih =>
    obtain ⟨p,c,h⟩ := ih
    refine ⟨.seq p scale, (c+10)*(H.coeff 0+2), fun s n => ?_⟩
    rw [eval_mul, eval_X]
    obtain ⟨t, ht, e⟩ := h s n
    refine ⟨_, ?_, Exec.seq e (scale_exec s n (H.eval n))⟩
    -- At zero the previous accumulator is a fixed coefficient of the program.
    have hu : H.eval n ≤ H.coeff 0 + H.eval n*n := by
      cases n with
      | zero => simp [coeff_zero_eq_eval_zero]
      | succ k => exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos k)).trans (Nat.le_add_left _ _)
    have hw : n+2+H.eval n+H.eval n*n ≤ (H.coeff 0+2)*(n+2+H.eval n*n) := by
      have hq := Nat.le_mul_of_pos_right (H.coeff 0) (show 0 < n+2+H.eval n*n by omega)
      rw [Nat.add_mul (H.coeff 0) 2]
      omega
    rw [Nat.mul_assoc (c+10)]
    refine le_trans ?_ (Nat.mul_le_mul_left (c+10) hw)
    have hl := ht.trans (Nat.mul_le_mul_left c (Nat.le_add_right _ (H.eval n*n)))
    rw [Nat.add_mul c 10, Nat.mul_assoc 10 (H.eval n)]
    omega

end Horner

/-- A fixed stack program computes the deadline, preserving the input and
    its length, with a linear bound in the sum of both unary lengths. -/
theorem unary_program (H : Polynomial ℕ) :
    ∃ (p : Code) (c : ℕ), ∀ (s : Stacks) (n : ℕ),
      s 1 = unary n → (∀ j : Fin 10, 2 ≤ j.val → s j = []) →
      ∃ t ≤ c*(n+2+H.eval n), Exec p s (Function.update s 2 (unary (H.eval n))) t := by
  obtain ⟨p,c,h⟩ := Horner.computes H
  refine ⟨p,c,fun s n hn hz => ?_⟩
  have init : Horner.frame s n 0 0 0 = s := by
    funext j
    fin_cases j
    · rfl
    · exact hn.symm
    · exact (hz 2 (by decide)).symm
    · exact (hz 3 (by decide)).symm
    · exact (hz 4 (by decide)).symm
    all_goals rfl
  obtain ⟨t,ht,e⟩ := h s n
  rw [← Horner.write2 s n 0 0 0 (H.eval n), init] at e
  exact ⟨t,ht,e⟩

end CoconutDecember.PET2Polytime.Prep

namespace CoconutDecember.PET2Polytime.Prep

namespace RawWindow

private abbrev Cells := List (Option Bool)

private def bank (a b c d : Cells) : Stacks :=
  fun i => match i.val with
    | 0 => a
    | 1 => b
    | 2 => c
    | 3 => d
    | _ => []

private theorem u0 (a b c d x : Cells) :
    Function.update (bank a b c d) 0 x = bank x b c d := by
  funext i
  fin_cases i <;> rfl

private theorem u1 (a b c d x : Cells) :
    Function.update (bank a b c d) 1 x = bank a x c d := by
  funext i
  fin_cases i <;> rfl

private theorem u2 (a b c d x : Cells) :
    Function.update (bank a b c d) 2 x = bank a b x d := by
  funext i
  fin_cases i <;> rfl

private theorem u3 (a b c d x : Cells) :
    Function.update (bank a b c d) 3 x = bank a b c x := by
  funext i
  fin_cases i <;> rfl

private theorem input_eq (a : Cells) : input a = bank a [] [] [] := by
  funext i
  fin_cases i <;> rfl

private theorem p0 (a b c d : Cells) (x : Option Bool) :
    Exec (.push 0 x) (bank a b c d) (bank (x :: a) b c d) 1 := by
  simpa only [u0] using! Exec.push (bank a b c d) 0 x

private theorem p1 (a b c d : Cells) (x : Option Bool) :
    Exec (.push 1 x) (bank a b c d) (bank a (x :: b) c d) 1 := by
  simpa only [u1] using! Exec.push (bank a b c d) 1 x

private theorem p3 (a b c d : Cells) (x : Option Bool) :
    Exec (.push 3 x) (bank a b c d) (bank a b c (x :: d)) 1 := by
  simpa only [u3] using! Exec.push (bank a b c d) 3 x

private theorem d0 (a b c d : Cells) :
    Exec (.pop 0) (bank a b c d) (bank a.tail b c d) 1 := by
  simpa only [u0] using! Exec.pop (bank a b c d) 0

private theorem d1 (a b c d : Cells) :
    Exec (.pop 1) (bank a b c d) (bank a b.tail c d) 1 := by
  simpa only [u1] using! Exec.pop (bank a b c d) 1

private theorem d2 (a b c d : Cells) :
    Exec (.pop 2) (bank a b c d) (bank a b c.tail d) 1 := by
  simpa only [u2] using! Exec.pop (bank a b c d) 2

private theorem d3 (a b c d : Cells) :
    Exec (.pop 3) (bank a b c d) (bank a b c d.tail) 1 := by
  simpa only [u3] using! Exec.pop (bank a b c d) 3

private def isOne (x : Option (Option Bool)) : Bool := x == some (some true)

private def saveBit (x : Bool) : Code :=
  .seq (.pop 0) (.seq (.push 3 (some x)) (.push 1 (some false)))

private def save : Code :=
  .loop 0 Option.isSome (.branch 0 isOne (saveBit true) (saveBit false))

private def rewindBit (x : Bool) : Code := .seq (.pop 3) (.push 0 (some x))

private def rewind : Code :=
  .loop 3 Option.isSome (.branch 3 isOne (rewindBit true) (rewindBit false))

private def flipBit (x : Bool) : Code := .seq (.pop 3) (.push 1 (some x))

private def flipWord : Code :=
  .loop 3 Option.isSome (.branch 3 isOne (flipBit true) (flipBit false))

private def restoreBit (x : Bool) : Code := .seq (.pop 1) (.push 0 (some x))

private def restore : Code :=
  .loop 1 Option.isSome (.branch 1 isOne (restoreBit true) (restoreBit false))

private def clear : Code := .loop 1 Option.isSome (.pop 1)

private theorem save_run (w : List Bool) (n : ℕ) (c d : Cells) :
    Exec save (bank (w.map some) (unary n) c d)
      (bank [] (unary (n + w.length)) c ((w.map some).reverse ++ d)) (7*w.length+1) := by
  induction w generalizing n d with
  | nil => simpa [save] using (Exec.done (j := 0) (test := Option.isSome)
      (f := .branch 0 isOne (saveBit true) (saveBit false))
      (s := bank [] (unary n) c d) rfl)
  | cons x w ih =>
    have body : Exec (.branch 0 isOne (saveBit true) (saveBit false))
        (bank (some x :: w.map some) (unary n) c d)
        (bank (w.map some) (unary (n+1)) c (some x :: d)) 6 := by
      simp only [unary, List.replicate_succ]
      cases x
      · exact .no rfl (.seq (d0 ..) (.seq (p3 ..) (p1 ..)))
      · exact .yes rfl (.seq (d0 ..) (.seq (p3 ..) (p1 ..)))
    have h := Exec.more (j := 0) (test := Option.isSome) rfl body (ih (n+1) (some x :: d))
    simpa only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons, show n + 1 + w.length = n + (w.length + 1) by omega,
      show 6 + (7*w.length+1) + 1 = 7*(w.length+1)+1 by omega] using! h

private theorem rewind_run (w : List Bool) (a b c : Cells) :
    Exec rewind (bank a b c (w.map some))
      (bank ((w.map some).reverse ++ a) b c []) (5*w.length+1) := by
  induction w generalizing a with
  | nil => simpa [rewind] using (Exec.done (j := 3) (test := Option.isSome)
      (f := .branch 3 isOne (rewindBit true) (rewindBit false))
      (s := bank a b c []) rfl)
  | cons x w ih =>
    have body : Exec (.branch 3 isOne (rewindBit true) (rewindBit false))
        (bank a b c (some x :: w.map some))
        (bank (some x :: a) b c (w.map some)) 4 := by
      cases x
      · exact .no rfl (.seq (d3 ..) (p0 ..))
      · exact .yes rfl (.seq (d3 ..) (p0 ..))
    have h := Exec.more (j := 3) (test := Option.isSome) rfl body (ih (some x :: a))
    simpa only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons, show 4 + (5*w.length+1) + 1 = 5*(w.length+1)+1 by omega] using! h

private theorem flip_run (w : List Bool) (a b c : Cells) :
    Exec flipWord (bank a b c (w.map some))
      (bank a ((w.map some).reverse ++ b) c []) (5*w.length+1) := by
  induction w generalizing b with
  | nil => simpa [flipWord] using (Exec.done (j := 3) (test := Option.isSome)
      (f := .branch 3 isOne (flipBit true) (flipBit false))
      (s := bank a b c []) rfl)
  | cons x w ih =>
    have body : Exec (.branch 3 isOne (flipBit true) (flipBit false))
        (bank a b c (some x :: w.map some))
        (bank a (some x :: b) c (w.map some)) 4 := by
      cases x
      · exact .no rfl (.seq (d3 ..) (p1 ..))
      · exact .yes rfl (.seq (d3 ..) (p1 ..))
    have h := Exec.more (j := 3) (test := Option.isSome) rfl body (ih (some x :: b))
    simpa only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons, show 4 + (5*w.length+1) + 1 = 5*(w.length+1)+1 by omega] using! h

private theorem restore_run (w : List Bool) (a c d : Cells) :
    Exec restore (bank a (w.map some) c d)
      (bank ((w.map some).reverse ++ a) [] c d) (5*w.length+1) := by
  induction w generalizing a with
  | nil => simpa [restore] using (Exec.done (j := 1) (test := Option.isSome)
      (f := .branch 1 isOne (restoreBit true) (restoreBit false))
      (s := bank a [] c d) rfl)
  | cons x w ih =>
    have body : Exec (.branch 1 isOne (restoreBit true) (restoreBit false))
        (bank a (some x :: w.map some) c d)
        (bank (some x :: a) (w.map some) c d) 4 := by
      cases x
      · exact .no rfl (.seq (d1 ..) (p0 ..))
      · exact .yes rfl (.seq (d1 ..) (p0 ..))
    have h := Exec.more (j := 1) (test := Option.isSome) rfl body (ih (some x :: a))
    simpa only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons, show 4 + (5*w.length+1) + 1 = 5*(w.length+1)+1 by omega] using! h

private theorem clear_run (a c d : Cells) (n : ℕ) :
    Exec clear (bank a (unary n) c d) (bank a [] c d) (2*n+1) := by
  induction n with
  | zero => exact .done rfl
  | succ n ih =>
    rw [show 2*(n+1)+1 = 1+(2*n+1)+1 by omega]
    simp only [unary, List.replicate_succ]
    exact .more rfl (d1 ..) ih
private def sweep : Code := .loop 0 isOne (.seq (.pop 0) (.push 1 (some false)))
private def unroll : Code := .loop 1 Option.isSome (.seq (.pop 1) (.push 0 (some false)))
private def bump : Code := .seq sweep (.seq (.seq (.pop 0) (.push 0 (some true))) unroll)
private def convert : Code := .loop 2 Option.isSome (.seq (.pop 2) bump)

private theorem carry (n : ℕ) :
    ∃ (q : ℕ) (v : List Bool), n.bits = List.replicate q true ++ v ∧
      v.head? ≠ some true ∧ (n+1).bits = List.replicate q false ++ true :: v.tail ∧
      q + (n+1).bits.count true = n.bits.count true + 1 := by
  induction n using Nat.binaryRec' with
  | zero => exact ⟨0,[], by simp⟩
  | bit b n nz ih =>
    cases b
    · have hn : n ≠ 0 := fun e => by have := nz e; contradiction
      refine ⟨0, false :: n.bits, ?_⟩
      simp [Nat.bit, Nat.bit0_bits _ hn]
    · obtain ⟨q,v,old,head,new,cost⟩ := ih
      refine ⟨q+1,v,?_⟩
      have h : 2*n+1+1 = 2*(n+1) := by omega
      change (2*n+1).bits = _ ∧ _ ∧ (2*n+1+1).bits = _ ∧ _
      simp only [h, Nat.bit1_bits, Nat.bit0_bits _ (Nat.succ_ne_zero n)]
      refine ⟨by simp [old, List.replicate_succ],head,by simp [new, List.replicate_succ],?_⟩
      simp [Nat.bit, h, Nat.bit0_bits _ (Nat.succ_ne_zero n)]
      omega

private theorem sweep_run (q n : ℕ) (v : List Bool) (c d : Cells) (hv : v.head? ≠ some true) :
    Exec sweep (bank ((List.replicate q true ++ v).map some) (unary n) c d)
      (bank (v.map some) (unary (n+q)) c d) (4*q+1) := by
  induction q generalizing n with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, Nat.add_zero, Nat.mul_zero]
    apply Exec.done
    cases v with
    | nil => rfl
    | cons x xs => cases x <;> first | rfl | exact (hv rfl).elim
  | succ q ih =>
    rw [show 4*(q+1)+1 = 3+(4*q+1)+1 by omega,
      show n+(q+1) = n+1+q by omega, List.replicate_succ]
    apply Exec.more rfl (.seq (d0 ..) (p1 ..))
    simpa only [unary, List.replicate_succ] using! ih (n+1)

private theorem unroll_run (q : ℕ) (a c d : Cells) :
    Exec unroll (bank a (unary q) c d) (bank (unary q ++ a) [] c d) (4*q+1) := by
  induction q generalizing a with
  | zero => exact .done rfl
  | succ q ih =>
    rw [show 4*(q+1)+1 = 3+(4*q+1)+1 by omega]
    have h : unary (q+1) = unary q ++ [some false] := List.replicate_succ'
    rw [h, List.append_assoc, List.singleton_append, show unary q ++ [some false] =
      some false :: unary q from h.symm.trans (List.replicate_succ ..)]
    exact .more rfl (.seq (d1 ..) (p0 ..)) (ih _)

private theorem bump_run (n : ℕ) (c d : Cells) :
    ∃ t, Exec bump (bank (n.bits.map some) [] c d) (bank ((n+1).bits.map some) [] c d) t ∧
      t + 8 * (n+1).bits.count true = 15 + 8 * n.bits.count true := by
  obtain ⟨q,v,old,head,new,cost⟩ := carry n
  refine ⟨(4*q+1) + (3+(4*q+1)+1) + 1, ?_, by omega⟩
  have h := sweep_run q 0 v c d head
  rw [Nat.zero_add] at h
  rw [new,List.map_append,List.map_replicate,List.map_cons,List.map_tail,old]
  exact .seq h
    (.seq (.seq (d0 ..) (p0 ..)) (unroll_run q _ c d))

private theorem convert_run (n m : ℕ) (d : Cells) :
    ∃ t, Exec convert (bank (n.bits.map some) [] (unary m) d)
      (bank ((n+m).bits.map some) [] [] d) t ∧
      t + 8 * (n+m).bits.count true = 18*m+1 + 8 * n.bits.count true := by
  induction m generalizing n with
  | zero => exact ⟨1, .done rfl, by simp⟩
  | succ m ih =>
    obtain ⟨t,step,ht⟩ := bump_run n (unary m) d
    obtain ⟨u,rest,hu⟩ := ih (n+1)
    rw [show n+(m+1) = n+1+m by omega]
    refine ⟨1+t+1+u+1,?_,by omega⟩
    simp only [unary, List.replicate_succ]
    exact .more rfl (.seq (d2 ..) step) rest

end RawWindow

open RawWindow in
/-- The physical tape stores the bottom of stack 0 at its left end. Save
the reversed raw word, compute the deadline, convert it using an amortized
binary counter, then prepend the separator and the word in input order. -/
theorem prepare (H : Polynomial ℕ)
    (h : ∃ (p : Code) (c : ℕ), ∀ (s : Stacks) (n : ℕ),
      s 1 = unary n → (∀ j : Fin 10, 2 ≤ j.val → s j = []) →
      ∃ t ≤ c*(n+2+H.eval n), Exec p s (Function.update s 2 (unary (H.eval n))) t) :
    ∃ (p : Code) (c : ℕ), ∀ w : List Bool, ∃ t ≤ c*(w.length+2+H.eval w.length),
      Exec p (input (w.reverse.map some))
        (input (PEJ5WindowMachineTime.windowInput w (H.eval w.length))) t := by
  obtain ⟨p,c,run⟩ := h
  refine ⟨.seq (.seq save rewind) (.seq (.seq p save) (.seq clear (.seq convert
    (.seq (.push 0 none) (.seq flipWord restore))))), c+33, fun w => ?_⟩
  have hs := save_run w.reverse 0 [] []
  simp only [List.length_reverse, Nat.zero_add, List.map_reverse, List.reverse_reverse,
    List.append_nil] at hs
  have hw := rewind_run w [] (unary w.length) []
  rw [List.append_nil] at hw
  have clean : ∀ j : Fin 10, 2 ≤ j.val →
      bank (w.map some).reverse (unary w.length) [] [] j = [] := by
    intro j hj
    fin_cases j <;> first | rfl | exact ((by decide : ¬ 2 ≤ 0) hj).elim | exact ((by decide : ¬ 2 ≤ 1) hj).elim
  obtain ⟨t,ht,hp⟩ := run _ w.length rfl clean
  rw [u2] at hp
  have hs' := save_run w.reverse w.length (unary (H.eval w.length)) []
  simp only [List.length_reverse, List.map_reverse, List.reverse_reverse, List.append_nil] at hs'
  have hc := clear_run [] (unary (H.eval w.length)) (w.map some) (w.length+w.length)
  obtain ⟨u,hu,hcost⟩ := convert_run 0 (H.eval w.length) (w.map some)
  simp only [Nat.zero_add, Nat.zero_bits, List.map_nil, List.count_nil, Nat.mul_zero,
    Nat.add_zero] at hu hcost
  let bs := (H.eval w.length).bits.map some
  have hd := p0 bs [] [] (w.map some) none
  have hf := flip_run w (none :: bs) [] []
  rw [List.append_nil] at hf
  have hr := restore_run w.reverse (none :: bs) [] []
  simp only [List.length_reverse, List.map_reverse, List.reverse_reverse] at hr
  have e := Exec.seq (.seq hs hw) (.seq (.seq hp hs') (.seq hc (.seq hu (.seq hd (.seq hf hr)))))
  rw [input_eq, input_eq, List.map_reverse, PEJ5WindowMachineTime.windowInput,
    List.append_assoc, List.singleton_append]
  refine ⟨_,?_,e⟩
  rw [Nat.add_mul c 33]
  omega

end CoconutDecember.PET2Polytime.Prep

namespace CoconutDecember.PET2Polytime.Tracks

abbrev Cell := Option Bool
abbrev Bank (K : Type) := K → List Cell

inductive Op (K Q : Type) where
  | jump (q : Q)
  | push (j : K) (x : Cell) (q : Q)
  | read (j : K) (pop : Bool) (next : Option Cell → Q)
  | finish (j : K)

variable {K Q : Type} [DecidableEq K]

def Op.move (q₀ : Q) (s : Bank K) : Op K Q → Q × Bank K
  | .jump q => (q,s)
  | .push j x q => (q,Function.update s j (x :: s j))
  | .read j pop next =>
      (next (s j).head?, if pop then Function.update s j (s j).tail else s)
  | .finish _ => (q₀,s)

inductive Trace (code : Q → Op K Q) : Q → Bank K → Q → Bank K → ℕ → Prop where
  | refl (q s) : Trace code q s q s 0
  | step {q s r t} (live : ∀ j, code q ≠ .finish j)
      (exec : (code q).move q s = (r,t)) : Trace code q s r t 1
  | trans {q s r t p u n m} (a : Trace code q s r t n) (b : Trace code r t p u m) :
      Trace code q s p u (n+m)

end CoconutDecember.PET2Polytime.Tracks

namespace CoconutDecember.PET2Polytime.Tracks

namespace PrepareControl
open Prep

/-- A fixed program has one control state per node of its syntax tree. -/
def Node : Code → Type
  | .skip | .push _ _ | .pop _ => Unit
  | .seq f g | .branch _ _ f g => Option (Node f ⊕ Node g)
  | .loop _ _ f => Option (Node f)

@[instance_reducible] def nodeFin : (p : Code) → Fintype (Node p)
  | .skip | .push _ _ | .pop _ => inferInstanceAs (Fintype Unit)
  | .seq f g | .branch _ _ f g =>
      letI := nodeFin f
      letI := nodeFin g
      inferInstanceAs (Fintype (Option (Node f ⊕ Node g)))
  | .loop _ _ f =>
      letI := nodeFin f
      inferInstanceAs (Fintype (Option (Node f)))

def start : (p : Code) → Node p
  | .skip | .push _ _ | .pop _ => ()
  | .seq _ _ | .branch _ _ _ _ | .loop _ _ _ => none

/-- The continuation of the body of a loop is its own test node. -/
def emit {Q : Type} : (p : Code) → (Node p → Q) → Q → Node p → Op (Fin 10) Q
  | .skip, _, out, _ => .jump out
  | .push j b, _, out, _ => .push j b out
  | .pop j, _, out, _ => .read j true (fun _ => out)
  | .seq f g, i, out, pc =>
      match (pc : Option (Node f ⊕ Node g)) with
      | none => .jump (i (some (.inl (start f))))
      | some (.inl x) => emit f (fun x => i (some (.inl x))) (i (some (.inr (start g)))) x
      | some (.inr x) => emit g (fun x => i (some (.inr x))) out x
  | .branch j test f g, i, out, pc =>
      match (pc : Option (Node f ⊕ Node g)) with
      | none => .read j false (fun a =>
          if test a then i (some (.inl (start f))) else i (some (.inr (start g))))
      | some (.inl x) => emit f (fun x => i (some (.inl x))) out x
      | some (.inr x) => emit g (fun x => i (some (.inr x))) out x
  | .loop j test f, i, out, pc =>
      match (pc : Option (Node f)) with
      | none => .read j false (fun a => if test a then i (some (start f)) else out)
      | some x => emit f (fun x => i (some x)) (i none) x

theorem correct {Q : Type} (prog : Q → Op (Fin 10) Q) {p : Code} {s t : Stacks} {n : ℕ}
    (h : Exec p s t n) (i : Node p → Q) (out : Q)
    (link : ∀ x, prog (i x) = emit p i out x) :
    Trace prog (i (start p)) s out t n := by
  induction h generalizing out with
  | skip s | push s _ _ | pop s _ =>
    exact .step (by intro j; rw [link]; simp [emit]) (by rw [link]; rfl)
  | @seq f g s t u n m _ _ ihf ihg =>
    have a := ihf (fun x => i (some (.inl x))) (i (some (.inr (start g))))
      (fun x => link (some (.inl x)))
    have b := ihg (fun x => i (some (.inr x))) out (fun x => link (some (.inr x)))
    rw [Nat.add_comm (n+m) 1]
    exact .trans (.step (by intro j; rw [link]; simp [emit, start]) (by rw [link]; rfl))
      (.trans a b)
  | @yes j test f g s t n cond _ ih =>
    have a := ih (fun x => i (some (.inl x))) out (fun x => link (some (.inl x)))
    rw [Nat.add_comm n 1]
    exact .trans (.step (by intro k; rw [link]; simp [emit, start])
      (by rw [link]; simp [start, emit, Op.move, cond])) a
  | @no j test f g s t n cond _ ih =>
    have b := ih (fun x => i (some (.inr x))) out (fun x => link (some (.inr x)))
    rw [Nat.add_comm n 1]
    exact .trans (.step (by intro k; rw [link]; simp [emit, start])
      (by rw [link]; simp [start, emit, Op.move, cond])) b
  | done cond =>
    exact .step (by intro k; rw [link]; simp [emit, start])
      (by rw [link]; simp [start, emit, Op.move, cond])
  | @more j test f s t u n m cond _ _ ihf ihloop =>
    have a := ihf (fun x => i (some x)) (i none) (fun x => link (some x))
    have b := ihloop i out link
    rw [Nat.add_comm (n+m) 1]
    exact .trans (.step (by intro k; rw [link]; simp [emit, start])
      (by rw [link]; simp [start, emit, Op.move, cond])) (.trans a b)

end PrepareControl

open PrepareControl in
theorem prep_compile (p : Prep.Code) :
    ∃ (Q : Type) (_ : Fintype Q) (prog : Q → Op (Fin 10) (Option Q)) (entry : Q),
      ∀ s t n, Prep.Exec p s t n →
        Trace (fun q : Option Q => match q with
          | some i => prog i | none => .finish 0) (some entry) s none t n := by
  refine ⟨Node p, nodeFin p, emit p some none, start p, ?_⟩
  intro s t n h
  exact correct _ h some none (fun _ => rfl)

end CoconutDecember.PET2Polytime.Tracks

namespace CoconutDecember.PET2Polytime.Tracks

namespace StackCompiler
open Turing.TM2

variable {K Λ σ : Type}

/-- One address per syntactic node. The two parameters of `emit` link
local addresses and jumps to the surrounding finite control, respectively. -/
structure Block (K Λ σ : Type) where
  Addr : Type
  enum : Fintype Addr
  entry : Addr
  bound : ℕ
  emit {Q : Type} : (Addr → σ → Q) → (Option Λ → σ → Q) → Addr → σ → Op K Q

attribute [local instance] Block.enum

def terminal (exit : σ → Option Λ) : Block K Λ σ where
  Addr := Unit
  enum := inferInstance
  entry := ()
  bound := 1
  emit _ d _ v := .jump (d (exit v) v)

def prepend (op : (Q : Type) → (σ → Q) → σ → Op K Q) (b : Block K Λ σ) : Block K Λ σ where
  Addr := Option b.Addr
  enum := inferInstance
  entry := none
  bound := 1 + b.bound
  emit a d i v := match i with
    | none => op _ (a (some b.entry)) v
    | some j => b.emit (fun x => a (some x)) d j v

def fork (test : σ → Bool) (b c : Block K Λ σ) : Block K Λ σ where
  Addr := Option (b.Addr ⊕ c.Addr)
  enum := inferInstance
  entry := none
  bound := 1 + max b.bound c.bound
  emit a d i v := match i with
    | none => .jump (cond (test v) (a (some (.inl b.entry)) v) (a (some (.inr c.entry)) v))
    | some (.inl j) => b.emit (fun x => a (some (.inl x))) d j v
    | some (.inr j) => c.emit (fun x => a (some (.inr x))) d j v

abbrev Instr (K Λ σ : Type) := Stmt (fun _ : K => Cell) Λ σ

def compile : Instr K Λ σ → Block K Λ σ
  | .push k f u => prepend (fun _ next v => .push k (f v) (next v)) (compile u)
  | .peek k f u => prepend (fun _ next v => .read k false (fun x => next (f v x))) (compile u)
  | .pop k f u => prepend (fun _ next v => .read k true (fun x => next (f v x))) (compile u)
  | .load f u => prepend (fun _ next v => .jump (next (f v))) (compile u)
  | .branch f u w => fork f (compile u) (compile w)
  | .goto f => terminal (fun v => some (f v))
  | .halt => terminal (fun _ => none)

variable [DecidableEq K]

def Correct (b : Block K Λ σ) (u : Instr K Λ σ) : Prop :=
  ∀ {Q : Type} (code : Q → Op K Q) (a : b.Addr → σ → Q) (d : Option Λ → σ → Q),
    (∀ j v, code (a j v) = b.emit a d j v) →
    ∀ (v : σ) (s : Bank K), ∃ n ≤ b.bound,
      Trace code (a b.entry v) s (d (stepAux u v s).l (stepAux u v s).var)
        (stepAux u v s).stk n

theorem terminal_correct (exit : σ → Option Λ) (u : Instr K Λ σ)
    (h : ∀ v s, stepAux u v s = ⟨exit v,v,s⟩) : Correct (terminal exit) u := by
  intro Q code a d eq v s
  rw [h]
  exact ⟨1, le_rfl, .step (by rw [eq]; intro j; nofun) (by rw [eq]; rfl)⟩

theorem prepend_correct (op : (Q : Type) → (σ → Q) → σ → Op K Q)
    {b : Block K Λ σ} {u : Instr K Λ σ} (ih : Correct b u) (u' : Instr K Λ σ)
    (live : ∀ Q next v j, op Q next v ≠ .finish j)
    (one : ∀ Q next v q s, ∃ v' s', (op Q next v).move q s = (next v',s') ∧
      stepAux u' v s = stepAux u v' s') :
    Correct (prepend op b) u' := by
  intro Q code a d eq v s
  obtain ⟨v',s',hm,he⟩ := one Q (a (some b.entry)) v (a none v) s
  rw [he]
  obtain ⟨n,hn,ht⟩ := ih code (fun x => a (some x)) d (fun j w => eq (some j) w) v' s'
  refine ⟨1+n, Nat.add_le_add_left hn 1, .trans ?_ ht⟩
  exact .step (by rw [eq]; exact live Q _ v) (by rw [eq]; exact hm)

theorem fork_correct (f : σ → Bool) {b c : Block K Λ σ} {u w : Instr K Λ σ}
    (hb : Correct b u) (hc : Correct c w) : Correct (fork f b c) (.branch f u w) := by
  intro Q code a d eq v s
  cases h : f v with
  | true =>
    rw [stepAux,h,cond_true]
    obtain ⟨n,hn,ht⟩ := hb code (fun x => a (some (.inl x))) d
      (fun j z => eq (some (.inl j)) z) v s
    refine ⟨1+n,Nat.add_le_add_left (le_max_of_le_left hn) 1,.trans ?_ ht⟩
    exact .step (by rw [eq]; intro j; nofun) (by rw [eq]; simp [fork,h,Op.move])
  | false =>
    rw [stepAux,h,cond_false]
    obtain ⟨n,hn,ht⟩ := hc code (fun x => a (some (.inr x))) d
      (fun j z => eq (some (.inr j)) z) v s
    refine ⟨1+n,Nat.add_le_add_left (le_max_of_le_right hn) 1,.trans ?_ ht⟩
    exact .step (by rw [eq]; intro j; nofun) (by rw [eq]; simp [fork,h,Op.move])

theorem compile_correct (u : Instr K Λ σ) : Correct (compile u) u := by
  induction u with
  | goto f | halt => exact terminal_correct _ _ (by intros; rfl)
  | branch f u w hu hw => exact fork_correct f hu hw
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih =>
    apply prepend_correct _ ih
    · intros; nofun
    · intros; exact ⟨_,_,rfl,rfl⟩

end StackCompiler

open StackCompiler in
/-- Every TM2 step costs one dispatch plus at most the height of the
deepest instruction tree. The bound is uniform over all stack contents. -/
theorem tm_compile (K Λ σ : Type) [Fintype Λ] [Fintype σ] [DecidableEq K]
    (M : Λ → Turing.TM2.Stmt (fun _ : K => Cell) Λ σ) (out : K) :
    ∃ (Q : Type) (_ : Fintype Q) (code : Q → Op K Q) (dispatch : Option Λ → σ → Q)
      (c : ℕ), (∀ v, code (dispatch none v) = .finish out) ∧
      ∀ x y, Turing.TM2.step M x = some y → ∃ n ≤ c,
        Trace code (dispatch x.l x.var) x.stk (dispatch y.l y.var) y.stk n := by
  let B := fun l => compile (M l)
  let _ : ∀ l, Fintype (B l).Addr := fun l => (B l).enum
  let Q := (Option Λ ⊕ (Σ l, (B l).Addr)) × σ
  let d : Option Λ → σ → Q := fun l v => (.inl l,v)
  let a : (l : Λ) → (B l).Addr → σ → Q := fun l i v => (.inr ⟨l,i⟩,v)
  let code : Q → Op K Q := fun z => match z.1 with
    | .inl none => .finish out
    | .inl (some l) => .jump (a l (B l).entry z.2)
    | .inr ⟨l,i⟩ => (B l).emit (a l) d i z.2
  refine ⟨Q, inferInstanceAs (Fintype ((Option Λ ⊕ (Σ l, (B l).Addr)) × σ)), code, d,
    1 + Finset.univ.sup (fun l => (B l).bound), fun _ => rfl, ?_⟩
  rintro ⟨_ | l,v,s⟩ y h
  · contradiction
  simp only [Turing.TM2.step,Option.some.injEq] at h
  subst y
  obtain ⟨n,hn,ht⟩ := compile_correct (M l) code (a l) d (fun _ _ => rfl) v s
  have hbound := Finset.le_sup (f := fun j => (B j).bound) (Finset.mem_univ l)
  refine ⟨1+n,Nat.add_le_add_left (hn.trans hbound) 1,.trans ?_ ht⟩
  exact .step (by intro j; nofun) rfl

end CoconutDecember.PET2Polytime.Tracks

namespace CoconutDecember.PET2Polytime.Tracks

variable {K K' Q Q' : Type}

/-- Relabel the ports and the continuations without executing any extra instructions. -/
def Op.rename (f : K → K') (g : Q → Q') : Op K Q → Op K' Q'
  | .jump q => .jump (g q)
  | .push j x q => .push (f j) x (g q)
  | .read j b next => .read (f j) b (fun x => g (next x))
  | .finish j => .finish (f j)

/-- Logical embedding of a bank into a larger bank, with unused tracks empty. -/
noncomputable def expand (f : K → K') (s : Bank K) : Bank K' :=
  Function.extend f s (fun _ => [])

variable {f : K → K'}

theorem expand_apply (hf : Function.Injective f) (s : Bank K) (j : K) :
    expand f s (f j) = s j :=
  hf.extend_apply s (fun _ => []) j

theorem expand_empty (s : Bank K) (i : K') (hi : ¬ ∃ j, f j = i) :
    expand f s i = [] := by
  simp [expand,Function.extend,hi]

theorem expand_bound (hf : Function.Injective f) {s : Bank K} {m : ℕ}
    (h : ∀ j, (s j).length ≤ m) : ∀ i, (expand f s i).length ≤ m := by
  intro i
  by_cases hi : ∃ j, f j = i
  · obtain ⟨j,rfl⟩ := hi
    rw [expand_apply hf]
    exact h j
  · rw [expand_empty s i hi]
    exact Nat.zero_le _

variable [DecidableEq K] [DecidableEq K']

theorem expand_update (hf : Function.Injective f) (s : Bank K) (j : K) (w : List Cell) :
    expand f (Function.update s j w) = Function.update (expand f s) (f j) w := by
  funext i
  by_cases hi : ∃ k, f k = i
  · obtain ⟨k,rfl⟩ := hi
    rw [expand_apply hf]
    by_cases hk : k = j
    · subst k
      rw [Function.update_self,Function.update_self]
    · rw [Function.update_of_ne hk,Function.update_of_ne (hf.ne hk),expand_apply hf]
  · rw [Function.update_of_ne (fun h => hi ⟨j,h.symm⟩),
      expand_empty _ _ hi,expand_empty _ _ hi]

theorem expand_single (hf : Function.Injective f) (j : K) (w : List Cell) :
    expand f (Function.update (fun _ => []) j w) = Function.update (fun _ => []) (f j) w := by
  have hempty : expand f (fun _ => []) = fun _ => [] := by
    funext i
    by_cases hi : ∃ k, f k = i
    · obtain ⟨k,rfl⟩ := hi
      exact expand_apply hf _ k
    · exact expand_empty _ _ hi
  rw [expand_update hf,hempty]

theorem rename_move (hf : Function.Injective f) (g : Q → Q') (op : Op K Q)
    (q : Q) (s : Bank K) :
    (op.rename f g).move (g q) (expand f s) =
      Prod.map g (expand f) (op.move q s) := by
  cases op with
  | read j pop next =>
    cases pop <;> simp [Op.rename,Op.move,expand_apply hf,expand_update hf]
  | push j x r => simp [Op.rename,Op.move,expand_apply hf,expand_update hf]
  | jump | finish => rfl

theorem rename_trace (hf : Function.Injective f) (g : Q → Q')
    {code : Q → Op K Q} {code' : Q' → Op K' Q'}
    (h : ∀ q, (∀ j, code q ≠ .finish j) → code' (g q) = (code q).rename f g)
    {q s r t n} (tr : Trace code q s r t n) :
    Trace code' (g q) (expand f s) (g r) (expand f t) n := by
  induction tr with
  | refl => exact .refl _ _
  | @step q s r t live exec =>
    refine .step ?_ ?_
    · rw [h q live]
      cases e : code q with
      | finish j => exact (live j e).elim
      | _ => intro j; nofun
    · rw [h q live,rename_move hf,exec]
      rfl
  | trans _ _ ha hb => exact .trans ha hb

end CoconutDecember.PET2Polytime.Tracks

namespace CoconutDecember.PET2Polytime.Tracks
open PEFixedMachine

namespace Renumber

variable {A B : Type} {q k : ℕ} (e : A ≃ Fin q) (b : B ≃ Fin k)

/-- State and symbol names are fixed before the input word is supplied. -/
def machine (M : Machine A B) : Machine (Fin q) (Fin k) where
  initial := e M.initial
  accepting := M.accepting.map e.toEmbedding
  blank := b M.blank
  bit x := b (M.bit x)
  bits_ne := b.injective.ne M.bits_ne
  transition i j := (M.transition (e.symm i) (b.symm j)).map
    (fun a => ⟨e a.next, b a.write, a.move⟩)

def config (z : TapeConfig A B) : TapeConfig (Fin q) (Fin k) :=
  ⟨e z.state, z.head, fun i => b (z.tape i)⟩

theorem step (M : Machine A B) (z : TapeConfig A B) :
    (machine e b M).step (config e b z) = config e b (M.step z) := by
  simp only [Machine.step, machine, config, Equiv.symm_apply_apply]
  cases M.transition z.state (z.tape z.head) with
  | none => rfl
  | some a =>
    refine TapeConfig.ext rfl rfl ?_
    funext i
    by_cases h : i = z.head
    · subst i
      simp
    · simp [Function.update_of_ne h]

theorem start (M : Machine A B) (w : List Bool) :
    (machine e b M).start w.get = config e b (M.start w.get) := by
  refine TapeConfig.ext rfl rfl ?_
  funext i
  cases i with
  | negSucc n => rfl
  | ofNat n =>
    change (List.ofFn fun i : Fin w.length => b (M.bit (w.get i))).getD n (b M.blank) =
      b ((List.ofFn fun i : Fin w.length => M.bit (w.get i)).getD n M.blank)
    by_cases h : n < w.length <;> simp [List.getD, h]

end Renumber

theorem relabel {A B : Type} [Fintype A] [Fintype B] (M : Machine A B)
    (bits : ∀ b, M.bit b ≠ M.blank)
    (halt : ∀ s ∈ M.accepting, ∀ a, M.transition s a = none) :
    ∃ (q k : ℕ) (N : Machine (Fin q) (Fin k))
        (f : TapeConfig A B → TapeConfig (Fin q) (Fin k)),
      (∀ b, N.bit b ≠ N.blank) ∧
      (∀ s ∈ N.accepting, ∀ a, N.transition s a = none) ∧
      (∀ w : List Bool, N.start w.get = f (M.start w.get)) ∧
      (∀ z n, N.run (f z) n = f (M.run z n)) ∧
      ∀ z, M.transition z.state (z.tape z.head) = none →
        N.transition (f z).state ((f z).tape (f z).head) = none ∧
        ((f z).state ∈ N.accepting ↔ z.state ∈ M.accepting) := by
  let e := Fintype.equivFin A
  let b := Fintype.equivFin B
  refine ⟨_, _, Renumber.machine e b M, Renumber.config e b, fun x => b.injective.ne (bits x),
    ?_, Renumber.start e b M, ?_, ?_⟩
  · intro s hs a
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hs
    simp [Renumber.machine, halt i hi]
  · intro z n
    induction n with
    | zero => rfl
    | succ n ih => rw [Machine.run, Machine.run, ih, Renumber.step]
  · intro z hz
    simp [Renumber.machine, Renumber.config, hz]

end CoconutDecember.PET2Polytime.Tracks

namespace CoconutDecember.PET2Polytime.Tracks
open PEFixedMachine

variable {K Q : Type} [DecidableEq K]

abbrev Column (K : Type) := K → Option Cell
abbrev Letter (K : Type) := Option (Column K)
abbrev Tape (K : Type) := ℤ → Letter K
abbrev Ctrl (Q : Type) := Q × Fin 9

def column (s : Bank K) (i : ℕ) : Column K := fun j => (s j).reverse[i]?

def Represents (s : Bank K) (t : Tape K) : Prop :=
  t (-1) = none ∧ ∀ i : ℕ, t i = some (column s i)

def raw (k : K) (b : Bool) : Letter K :=
  some (fun j => if j = k then some (some b) else none)

def blank : Letter K := some (fun _ => none)

def put (j : K) (x : Option Cell) (l : Letter K) : Letter K :=
  l.map (fun f => Function.update f j x)

def get (j : K) (l : Letter K) : Option Cell := l.bind (fun f => f j)

def port (k : K) : Op K Q → K
  | .jump _ => k
  | .push j _ _ | .read j _ _ | .finish j => j

/-- Phases 0 and 1 put the left boundary immediately before the raw word.
Phase 2 dispatches, 3 seeks the first unused cell on the selected track,
4 inspects the preceding cell, 5 returns left, and 6 reads the answer.
Phases 7 and 8 halt with opposite answers. -/
def action (k : K) (code : Q → Op K Q) (q : Q) (l : Letter K) :
    Fin 9 → Option (Action (Ctrl Q) (Letter K))
  | 0 => some ⟨(q,1),l,.left⟩
  | 1 => some ⟨(q,2),none,.stay⟩
  | 2 => match code q with
    | .jump r => some ⟨(r,2),l,.stay⟩
    | .finish _ => some ⟨(q,6),l,.right⟩
    | _ => some ⟨(q,3),l,.right⟩
  | 3 =>
    if (get (port k (code q)) l).isSome then some ⟨(q,3),l,.right⟩
    else match code q with
      | .push j x r => some ⟨(r,5),put j (some x) l,.left⟩
      | _ => some ⟨(q,4),l,.left⟩
  | 4 => match code q with
    | .read j pop next => some ⟨(next (get j l),5),if pop then put j none l else l,.stay⟩
    | _ => none
  | 5 => if l.isSome then some ⟨(q,5),l,.left⟩ else some ⟨(q,2),l,.stay⟩
  | 6 => some ⟨(q, if get (port k (code q)) l = some (some true) then 7 else 8),l,.stay⟩
  | _ => none

def driver [Fintype Q] (k : K) (code : Q → Op K Q) (entry : Q) :
    Machine (Ctrl Q) (Letter K) where
  initial := (entry,0)
  accepting := Finset.univ ×ˢ ({7} : Finset (Fin 9))
  blank := blank
  bit := raw k
  bits_ne := by
    intro h
    have hh := congrArg (get k) h
    simp [get,raw] at hh
  transition q l := action k code q.1 l q.2

def cfg (q : Q) (p : Fin 9) (i : ℤ) (t : Tape K) : TapeConfig (Ctrl Q) (Letter K) :=
  ⟨(q,p),i,t⟩

omit [DecidableEq K] in
private theorem at_end (s : Bank K) (t : Tape K) (hs : Represents s t) (j : K) :
    get j (t (↑(s j).length : ℤ)) = none := by
  simp [hs.2, get, column]

omit [DecidableEq K] in
private theorem at_top (s : Bank K) (t : Tape K) (hs : Represents s t) (j : K) :
    get j (t (↑(s j).length - 1)) = (s j).head? := by
  cases h : s j with
  | nil => simpa [get] using congrArg (get j) hs.1
  | cons a l =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, hs.2]
    simp [get,column,h]

private theorem insert_track {s : Bank K} {t : Tape K} (hs : Represents s t) (j : K) (x : Cell) :
    Represents (Function.update s j (x :: s j))
      (Function.update t (↑(s j).length) (put j (some x) (t ↑(s j).length))) := by
  constructor
  · rw [Function.update_of_ne (by omega : (-1 : ℤ) ≠ ↑(s j).length)]
    exact hs.1
  intro i
  by_cases hi : i = (s j).length
  · subst i
    rw [Function.update_self, hs.2]
    simp only [put,Option.map_some,Option.some.injEq]
    funext k
    by_cases hk : k = j
    · subst k
      simp [column]
    · simp [column, Function.update_of_ne hk]
  · rw [Function.update_of_ne (by omega : (i : ℤ) ≠ ↑(s j).length),hs.2]
    congr 1
    funext k
    by_cases hk : k = j
    · subst k
      simp only [column, Function.update_self, List.reverse_cons]
      by_cases lt : i < (s j).length
      · rw [List.getElem?_append_left (by simpa)]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    · simp [column, Function.update_of_ne hk]

private theorem delete_track {s : Bank K} {t : Tape K} (hs : Represents s t) (j : K) :
    Represents (Function.update s j (s j).tail)
      (Function.update t (↑(s j).length-1) (put j none (t (↑(s j).length-1)))) := by
  cases h : s j with
  | nil =>
    have eq : Function.update s j [] = s := by rw [← h,Function.update_eq_self]
    simp only [List.tail_nil,eq,List.length_nil,Nat.cast_zero,zero_sub]
    have id : put j none (t (-1)) = t (-1) := by rw [hs.1]; rfl
    rwa [id,Function.update_eq_self]
  | cons a l =>
    simp only [List.tail_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    constructor
    · rw [Function.update_of_ne (by omega : (-1 : ℤ) ≠ ↑l.length)]
      exact hs.1
    intro i
    by_cases hi : i = l.length
    · subst i
      rw [Function.update_self,hs.2]
      simp only [put,Option.map_some,Option.some.injEq]
      funext k
      by_cases hk : k = j
      · subst k
        simp [column]
      · simp [column, Function.update_of_ne hk]
    · rw [Function.update_of_ne (by omega : (i : ℤ) ≠ ↑l.length),hs.2]
      congr 1
      funext k
      by_cases hk : k = j
      · subst k
        simp only [column,Function.update_self,h,List.reverse_cons]
        by_cases lt : i < l.length
        · rw [List.getElem?_append_left (by simpa)]
        · rw [List.getElem?_eq_none (by simp; omega),List.getElem?_eq_none (by simp; omega)]
      · simp [column,Function.update_of_ne hk]


theorem split_run {A B : Type} (M : Machine A B) (x : TapeConfig A B)
    (i j : ℕ) : M.run x (i+j) = M.run (M.run x i) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [← Nat.add_assoc, Machine.run, ih, Machine.run]

variable [Fintype Q] (k : K) (code : Q → Op K Q) (entry : Q)
local notation "T" => driver k code entry

theorem write_step {q r : Q} {p p' : Fin 9} {i : ℤ} {t : Tape K}
    {l : Letter K} {d : Move} (h : action k code q (t i) p = some ⟨(r,p'),l,d⟩) :
    (T).step (cfg q p i t) = cfg r p' (i+d.displacement) (Function.update t i l) := by
  simp only [Machine.step,driver,cfg,h]

theorem keep_step {q r : Q} {p p' : Fin 9} {i : ℤ} {t : Tape K}
    {d : Move} (h : action k code q (t i) p = some ⟨(r,p'),t i,d⟩) :
    (T).step (cfg q p i t) = cfg r p' (i+d.displacement) t := by
  rw [write_step k code entry h,Function.update_eq_self]

theorem seek {s : Bank K} {t : Tape K} (hs : Represents s t) (q : Q)
    (n : ℕ) (hn : n ≤ (s (port k (code q))).length) :
    (T).run (cfg q 3 0 t) n = cfg q 3 ↑n t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ht : (get (port k (code q)) (t ↑n)).isSome = true := by
      simp [hs.2,get,column,show n < (s (port k (code q))).length from hn]
    rw [Machine.run,ih (by omega),Nat.cast_succ]
    exact keep_step k code entry (d := .right) (by simp [action,ht])

theorem back {s : Bank K} {t : Tape K} (hs : Represents s t) (q : Q) (n : ℕ) :
    (T).run (cfg q 5 (↑n-1) t) (n+1) = cfg q 2 (-1) t := by
  induction n with
  | zero =>
    change (T).step (cfg q 5 (-1) t) = _
    exact keep_step k code entry (d := .stay) (by simp [action,hs.1])
  | succ n ih =>
    rw [Nat.cast_succ,add_sub_cancel_right,Nat.add_comm (n+1) 1,split_run]
    have h : (T).step (cfg q 5 ↑n t) = cfg q 5 (↑n-1) t :=
      keep_step k code entry (d := .left) (by simp [action,hs.2])
    change (T).run ((T).step (cfg q 5 ↑n t)) (n+1) = _
    rw [h]
    exact ih

private theorem to_end {s : Bank K} {t : Tape K} (hs : Represents s t) (q : Q) (j : K)
    (port_eq : port k (code q) = j)
    (go : action k code q (t (-1)) 2 = some ⟨(q,3),t (-1),.right⟩) :
    (T).run (cfg q 2 (-1) t) (1+(s j).length) = cfg q 3 ↑(s j).length t := by
  rw [split_run]
  have h : (T).run (cfg q 2 (-1) t) 1 = cfg q 3 0 t :=
    keep_step k code entry go
  rw [h]
  exact seek k code entry hs q _ (by rw [port_eq])

private theorem succ_run {A B : Type} (M : Machine A B) (x : TapeConfig A B)
    (i : ℕ) : M.run x (i+1) = M.step (M.run x i) := rfl

theorem one_op {q r : Q} {s u : Bank K} {t : Tape K} {m : ℕ}
    (hs : Represents s t) (bound : ∀ j, (s j).length ≤ m)
    (live : ∀ j, code q ≠ .finish j) (exec : (code q).move q s = (r,u)) :
    ∃ n ≤ 2*m+5, ∃ t', Represents u t' ∧
      (T).run (cfg q 2 (-1) t) n = cfg r 2 (-1) t' := by
  cases e : code q with
  | finish j => exact (live j e).elim
  | jump r' =>
    rw [e, Op.move] at exec
    cases exec
    exact ⟨1,by omega,t,hs,keep_step k code entry (d := .stay) (by simp [action,e])⟩
  | push j x r' =>
    rw [e, Op.move] at exec
    cases exec
    have he := to_end k code entry hs q j (by rw [e]; rfl) (by simp [action,e])
    have h : (T).step (cfg q 3 ↑(s j).length t) =
        cfg r 5 (↑(s j).length-1) (Function.update t ↑(s j).length
          (put j (some x) (t ↑(s j).length))) :=
      write_step k code entry (d := .left) (by simp [action,e,port,at_end s t hs])
    refine ⟨1+(s j).length+1+((s j).length+1),by have := bound j; omega,
      _,insert_track hs j x,?_⟩
    rw [split_run,succ_run _ (cfg q 2 (-1) t),he,h,back k code entry (insert_track hs j x)]
  | read j pop next =>
    rw [e, Op.move] at exec
    cases exec
    have he := to_end k code entry hs q j (by rw [e]; rfl) (by simp [action,e])
    have h : (T).step (cfg q 3 ↑(s j).length t) = cfg q 4 (↑(s j).length-1) t :=
      keep_step k code entry (d := .left) (by simp [action,e,port,at_end s t hs])
    refine ⟨1+(s j).length+1+1+((s j).length+1),by have := bound j; omega,?_⟩
    cases pop
    · refine ⟨t,hs,?_⟩
      have hr : (T).step (cfg q 4 (↑(s j).length-1) t) = cfg (next (s j).head?) 5 (↑(s j).length-1) t :=
        by simpa only [Move.displacement,add_zero] using
            keep_step k code entry (d := .stay) (p := 4) (q := q) (t := t)
              (i := ↑(s j).length-1) (p' := 5) (r := next (s j).head?) (by simp [action,e,at_top s t hs])
      rw [split_run,succ_run _ (cfg q 2 (-1) t),succ_run _ (cfg q 2 (-1) t),he,h,hr,back k code entry hs]
    · refine ⟨_,delete_track hs j,?_⟩
      have hr : (T).step (cfg q 4 (↑(s j).length-1) t) = cfg (next (s j).head?) 5 (↑(s j).length-1)
          (Function.update t (↑(s j).length-1) (put j none (t (↑(s j).length-1)))) :=
        by simpa only [Move.displacement,add_zero] using
            write_step k code entry (l := put j none (t (↑(s j).length-1))) (d := .stay) (p := 4) (q := q) (t := t)
              (i := ↑(s j).length-1) (p' := 5) (r := next (s j).head?) (by simp [action,e,at_top s t hs])
      rw [split_run,succ_run _ (cfg q 2 (-1) t),succ_run _ (cfg q 2 (-1) t),he,h,hr,back k code entry (delete_track hs j)]

omit [Fintype Q] in
private theorem growth (q : Q) (s : Bank K) (op : Op K Q) (j : K) :
    ((op.move q s).2 j).length ≤ (s j).length+1 := by
  cases op with
  | jump | finish => exact Nat.le_succ _
  | push i x _ =>
    by_cases h : j = i
    · subst j; simp [Op.move]
    · simp [Op.move, Function.update_of_ne h]
  | read i pop next =>
    cases pop
    · exact Nat.le_succ _
    by_cases h : j = i
    · subst j; simp [Op.move]; omega
    · simp [Op.move, Function.update_of_ne h]

theorem trace_run {q r : Q} {s u : Bank K} {n : ℕ}
    (tr : Trace code q s r u n) {t : Tape K} {m : ℕ}
    (hs : Represents s t) (bound : ∀ j, (s j).length ≤ m) :
    (∀ j, (u j).length ≤ m+n) ∧
    ∃ v ≤ n*(2*(m+n)+5), ∃ t', Represents u t' ∧
      (T).run (cfg q 2 (-1) t) v = cfg r 2 (-1) t' := by
  induction tr generalizing t m with
  | refl => exact ⟨bound,0,Nat.zero_le _,t,hs,rfl⟩
  | @step q s r u live exec =>
    obtain ⟨v,hv,z,hz,run⟩ := one_op k code entry hs bound live exec
    refine ⟨fun j => ?_,v,by omega,z,hz,run⟩
    have hg := growth q s (code q) j
    rw [exec] at hg
    exact hg.trans (Nat.add_le_add_right (bound j) _)
  | @trans q s r u p w i j _ _ ih jh =>
    obtain ⟨b₁,v,hv,z,hz,run⟩ := ih hs bound
    obtain ⟨b₂,y,hy,z',hz',run'⟩ := jh hz b₁
    refine ⟨by rwa [← Nat.add_assoc],v+y,?_,z',hz',by rw [split_run,run,run']⟩
    rw [Nat.add_mul,← Nat.add_assoc m]
    exact Nat.add_le_add (hv.trans (Nat.mul_le_mul_left _ (by omega))) hy

theorem driver_wf :
    (∀ b, (T).bit b ≠ (T).blank) ∧
      (∀ s ∈ (T).accepting, ∀ a, (T).transition s a = none) := by
  constructor
  · intro b h
    have hh := congrArg (get k) h
    simp [driver,get,raw,blank] at hh
  · rintro ⟨q,p⟩ h a
    have hp : 7 = p := by simpa [driver] using h
    subst p
    rfl

theorem read_result {q : Q} {s : Bank K} {t : Tape K} {j : K} {b : Bool}
    (hs : Represents s t) (out : code q = .finish j) (bit : s j = [some b]) :
    let z := (T).run (cfg q 2 (-1) t) 2
    (T).transition z.state (z.tape z.head) = none ∧ (z.state ∈ (T).accepting ↔ b = true) := by
  have first : (T).step (cfg q 2 (-1) t) = cfg q 6 0 t :=
    keep_step k code entry (d := .right) (by simp [action,out])
  have cell : get j (t 0) = some (some b) := by
    simpa [get,column,bit] using congrArg (get j) (hs.2 0)
  have last : (T).step (cfg q 6 0 t) = cfg q (if b then 7 else 8) 0 t :=
    keep_step k code entry (d := .stay) (by simp [action,out,port,cell])
  dsimp only [Machine.run]
  rw [first,last]
  cases b <;> exact ⟨rfl,by simp [driver,cfg]⟩

theorem boot (w : List Bool) :
    ∃ t, Represents (Function.update (fun _ => []) k (w.reverse.map some)) t ∧
      (T).run ((T).start w.get) 2 = cfg entry 2 (-1) t := by
  let z := contents (blank : Letter K) [] (List.ofFn (fun i => raw k (w.get i)))
  refine ⟨Function.update z (-1) none, ⟨Function.update_self ..,?_⟩,?_⟩
  · intro i
    have el : List.ofFn (fun i => raw k (w.get i)) = w.map (raw k) := by
      rw [← Function.comp_def (raw k) w.get, ← List.map_ofFn, List.ofFn_get]
    rw [Function.update_of_ne (by omega : (i : ℤ) ≠ -1)]
    change (List.ofFn (fun j => raw k (w.get j))).getD i blank = _
    rw [el]
    simp only [List.getD, List.getElem?_map]
    cases e : w[i]? with
    | none =>
      change some (fun _ => none) = _
      congr 1
      funext j
      by_cases h : j = k
      · subst j; simp [column,← List.map_reverse,e]
      · simp [column,Function.update_of_ne h]
    | some b =>
      change raw k b = _
      unfold raw
      congr 1
      funext j
      by_cases h : j = k
      · subst j; simp [column,← List.map_reverse,e]
      · simp [column,h]
  · have h : (T).step (cfg entry 0 0 z) = cfg entry 1 (-1) z :=
      keep_step k code entry (d := .left) rfl
    change (T).step ((T).step (cfg entry 0 0 z)) = _
    rw [h]
    exact write_step k code entry (d := .stay) rfl

end CoconutDecember.PET2Polytime.Tracks

namespace CoconutDecember.PET2Polytime.Tracks

open PEFixedMachine PEJ5WindowMachineTime Turing

variable {K : Type} [DecidableEq K]

def connected (input : K) (i : K) : Fin 10 ⊕ K :=
  if i = input then .inl 0 else .inr i

theorem connected_inj (input : K) : Function.Injective (connected input) := by
  intro i j
  by_cases hi : i = input <;> by_cases hj : j = input <;> simp [connected,hi,hj]

def allowance (b c : ℕ) := 2 + b*(2*(1+b)+5) + c*(2*(1+c)+5)

theorem init_bound {J n b u v : ℕ} (c : ℕ)
    (hj : 1 ≤ J) (hn : n ≤ J) (h : u ≤ b*J) (cost : v ≤ u*(2*(n+u)+5)) :
    2+v ≤ allowance b c * J^2 := by
  have width : 2*(n+u)+5 ≤ (2*(1+b)+5)*J := by
    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_mul, Nat.one_mul]
    omega
  have hv := cost.trans (Nat.mul_le_mul h width)
  rw [show b*J*((2*(1+b)+5)*J) = b*(2*(1+b)+5)*J^2 by ring] at hv
  unfold allowance
  rw [Nat.add_mul, Nat.add_mul]
  have := Nat.le_pow (a := J) (b := 2) (by decide)
  omega

theorem step_bound {c m u v : ℕ} (b : ℕ)
    (h : u ≤ c) (cost : v ≤ u*(2*(m+u)+5)) :
    v ≤ allowance b c * (m+1) := by
  have width : 2*(m+u)+5 ≤ (2*(1+c)+5)*(m+1) := by
    rw [Nat.mul_add _ m 1, Nat.mul_one,Nat.add_mul, Nat.mul_assoc, Nat.add_mul, Nat.one_mul]
    omega
  rw [allowance, Nat.add_mul, Nat.mul_assoc c]
  exact (cost.trans (Nat.mul_le_mul h width)).trans (Nat.le_add_left _ _)

/-- The prologue and evaluator have a common input track. The prologue
clears all of its other tracks before transferring control to main. -/
theorem compile_bank (K Λ σ : Type) [DecidableEq K] [Fintype K] [Fintype Λ] [Fintype σ]
    (M : Λ → TM2.Stmt (fun _ : K => Cell) Λ σ) (input out : K)
    (main : Λ) (v₀ : σ) (H : Polynomial ℕ) :
    ∃ (q k : ℕ) (N : Machine (Fin q) (Fin k))
      (rep : Option Λ → σ → Bank K → TapeConfig (Fin q) (Fin k) → Prop) (a : ℕ),
    (∀ b, N.bit b ≠ N.blank) ∧
    (∀ z ∈ N.accepting, ∀ l, N.transition z l = none) ∧
    (∀ w : List Bool, ∃ n ≤ a*(w.length+2+H.eval w.length)^2,
        rep (some main) v₀ (Function.update (fun _ => []) input (windowInput w (H.eval w.length)))
          (N.run (N.start w.get) n)) ∧
    (∀ x y z m, TM2.step M x = some y → rep x.l x.var x.stk z → (∀ j, (x.stk j).length ≤ m) →
      ∃ n ≤ a*(m+1), rep y.l y.var y.stk (N.run z n)) ∧
    (∀ (b : Bool) v (s : Bank K) z, s out = [some b] → rep none v s z →
      ∃ n ≤ a, let u := N.run z n
               N.transition u.state (u.tape u.head) = none ∧ (u.state ∈ N.accepting ↔ b = true)) := by
  obtain ⟨p,B,ready⟩ := Prep.prepare H (Prep.unary_program H)
  obtain ⟨P,finP,prologue,start,hp⟩ := prep_compile p
  obtain ⟨Q,finQ,prog,dispatch,C,exit,compiled⟩ := tm_compile K Λ σ M out
  let pin : Fin 10 → Fin 10 ⊕ K := Sum.inl
  let wire := connected input
  have hw : Function.Injective wire := connected_inj input
  have hi : Function.Injective pin := fun _ _ h => Sum.inl.inj h
  let link : Option P → P ⊕ Q
    | some i => .inl i
    | none => .inr (dispatch (some main) v₀)
  let code : P ⊕ Q → Op (Fin 10 ⊕ K) (P ⊕ Q)
    | .inl i => (prologue i).rename pin link
    | .inr i => (prog i).rename wire Sum.inr
  let entry : P ⊕ Q := .inl start
  let A := driver (pin 0) code entry
  have wf := driver_wf (pin 0) code entry
  obtain ⟨q,k,N,f,nb,na,raw_start,f_run,f_halt⟩ := relabel A wf.1 wf.2
  let rep := fun (l : Option Λ) (v : σ) (s : Bank K) (z : TapeConfig (Fin q) (Fin k)) =>
    ∃ t, Represents (expand wire s) t ∧ z = f (cfg (Sum.inr (dispatch l v)) 2 (-1) t)
  refine ⟨q,k,N,rep,allowance B C,nb,na,?_,?_,?_⟩
  · intro w
    obtain ⟨u,hu,tr⟩ := ready w
    have init := hp _ _ _ tr
    have rel := rename_trace hi link (code' := code) (by
      rintro (_|i) live
      · exact (live 0 rfl).elim
      · rfl) init
    simp only [Prep.input,expand_single hi] at rel
    obtain ⟨t,ht,hboot⟩ := boot (pin 0) code entry w
    have small : ∀ j, ((Function.update (fun _ => []) (pin 0) (w.reverse.map some)) j).length
        ≤ w.length := by
      intro j
      by_cases e : j = pin 0
      · subst j; simp
      · simp [Function.update_of_ne e]
    obtain ⟨_,v,hv,t',ht',hr⟩ := trace_run (pin 0) code entry rel ht small
    refine ⟨2+v,init_bound C (by omega) (by omega) hu hv,t',?_,?_⟩
    · rw [expand_single hw,show wire input = pin 0 by simp [wire,connected,pin]]
      exact ht'
    · rw [raw_start,f_run,split_run,hboot]
      exact congrArg f hr
  · rintro x y z m step ⟨t,ht,rfl⟩ small
    obtain ⟨u,hu,tr⟩ := compiled x y step
    have rel := rename_trace hw Sum.inr (code' := code) (fun _ _ => rfl) tr
    obtain ⟨_,v,hv,t',ht',hr⟩ :=
      trace_run (pin 0) code entry rel ht (expand_bound hw small)
    exact ⟨v,step_bound B hu hv,t',ht',by rw [f_run,hr]⟩
  · rintro b v s z ans ⟨t,ht,rfl⟩
    have done : code (.inr (dispatch none v)) = .finish (wire out) := by
      simp only [code,exit,Op.rename]
    have read := read_result (pin 0) code entry (q := .inr (dispatch none v)) (j := wire out)
      (b := b) ht done ((expand_apply hw s out).trans ans)
    obtain ⟨halt,flag⟩ := f_halt _ read.1
    refine ⟨2,by unfold allowance; omega,?_⟩
    rw [f_run]
    exact ⟨halt,flag.trans read.2⟩

end CoconutDecember.PET2Polytime.Tracks

namespace CoconutDecember.PET2Polytime

open Polynomial PEFixedMachine PET1LinearRecognition
open PEJ5WindowMachineTime Turing MachineCost

/-- The local compiler has no row-execution premise. It accepts the actual
finite host table, computes the polynomial deadline from the raw word,
and observes the output stack only after that table has halted. -/
theorem tapeCompilation : TapeCompilation := by
  intro power R H
  let _ := R.tm.kDecidableEq
  let _ := R.tm.kFin
  let _ := R.tm.ΛFin
  let _ := R.tm.σFin
  obtain ⟨q,k,N,rep,a,hbit,hstop,boot,step,done⟩ :=
    Tracks.compile_bank R.tm.K R.tm.Λ R.tm.σ R.tm.m R.tm.k₀ R.tm.k₁
      R.tm.main R.tm.initialState H
  refine ⟨q,k,N,fun x => rep x.l x.var x.stk,a,⟨hbit,hstop⟩,?_,step,?_⟩
  · intro w
    let W := windowInput w (H.eval w.length)
    have he : (initList R.tm W).stk =
        Function.update (fun _ => []) R.tm.k₀ W := by
      funext j
      by_cases h : j = R.tm.k₀
      · subst j
        dsimp only [initList]
        rw [dif_pos rfl,Function.update_self]
        rfl
      · dsimp only [initList]
        rw [dif_neg h,Function.update_of_ne h]
        rfl
    obtain ⟨v,hv,run⟩ := boot w
    refine ⟨v,hv,?_⟩
    exact (congrArg (fun s : Tracks.Bank R.tm.K =>
      rep (some R.tm.main) R.tm.initialState s (N.run (N.start w.get) v)) he.symm).mp run
  · intro b z hr
    refine done b _ _ z ?_ hr
    dsimp only [haltList]
    rw [dif_pos rfl]
    rfl

variable {d l : ℕ} {net : Fin l → I4.LayerWeights d}

/-- Direct entry from a fixed host with the two terms of the p.139
clock. The witness includes its terminating TM2 trace. This route does
not require a particular decomposition of the host into row phases. -/
theorem decider_of_bit_runs (D : Decoder net) (H : ℕ[X]) {L : Language}
    (lang : RecognizesBy D L H) {power : ℕ} (R : HostFor power) (C : ℕ)
    (runs : ∀ w : Word, let h := H.eval w.length
      let J := windowLength w h
      let b := bits D w h
      Nonempty (TM2OutputsInTime R.tm (windowInput w h)
        (some [some (finiteWindowHit D.windowConfig w h)]) (C * (J^2*b^5 + J^4*b^4)))) :
    ∃ (q k : ℕ) (M : Machine (Fin q) (Fin k)) (b : ℕ),
      Decides M L (fun n => b*(n+2+H.eval n)^16) := by
  obtain ⟨q,k,M,rep,a,sim⟩ := tapeCompilation R H
  let A := bitFactor D.coefficient
  refine ⟨q,k,M,_,decide_runs D H lang R (C*(A^5+A^4)) ?_ M rep a sim⟩
  intro w
  let h := H.eval w.length
  let J := windowLength w h
  let b := bits D w h
  obtain ⟨r⟩ := runs w
  have hj : 1 ≤ J := by unfold J windowLength eosRow; omega
  have hw : J^2*b^5 + J^4*b^4 ≤ (A^5+A^4)*J^8 := by
    rw [show J^2*b^5 + J^4*b^4 = J*rowWork J b by unfold rowWork; ring]
    exact window_width hj (bits_linear D w h)
  refine ⟨⟨⟨r.steps,r.evals_in_steps⟩,?_⟩⟩
  rw [Nat.mul_assoc C]
  exact r.steps_le_m.trans (Nat.mul_le_mul_left C hw)

/-- The row interface for one decoder and one fixed horizon polynomial.
Only the continuation starting at readyBank is external. -/
theorem decider_of_rows (D : Decoder net) (H : ℕ[X]) {L : Language}
    (lang : RecognizesBy D L H) (R : Host) (c : ℕ) (installed : Installed R D.coefficient)
    (rows : ∀ w : Word, RowExecution R D c w (H.eval w.length)) :
    ∃ (q k : ℕ) (M : Machine (Fin q) (Fin k)) (b : ℕ),
      Decides M L (fun n => b*(n+2+H.eval n)^16) := by
  obtain ⟨q,k,M,rep,a,sim⟩ := tapeCompilation R H
  exact ⟨q,k,M,_,decide_window D H lang R c installed rows M rep a sim⟩

theorem window_decider {eps : ℚ} (windows : WindowSupply eps)
    (D : Decoder net) (hd : D.eps = eps) (H : ℕ[X]) {L : Language} (lang : RecognizesBy D L H) :
    ∃ (q k : ℕ) (M : Machine (Fin q) (Fin k)) (b : ℕ),
      Decides M L (fun n => b*(n+2+H.eval n)^16) := by
  obtain ⟨R,c,install,rows⟩ := windows D hd
  exact decider_of_rows D H lang R c install (fun w => rows w _)

def singleTime (t : ℕ → ℝ) (n : ℕ) := ((n : ℝ)+t n)^16

theorem clock_within {t : ℕ → ℝ} (ht : PositiveTail t) {H : ℕ[X]}
    (hH : Within H.eval t) (b : ℕ) :
    Within (fun n => b*(n+2+H.eval n)^16) (singleTime t) := by
  obtain ⟨N,positive⟩ := ht
  obtain ⟨C,N',h⟩ := hH
  refine ⟨b*(C+3)^16, N+N'+2, ?_⟩
  intro n hn
  have h2 : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hpos := positive n (by omega)
  have hc : (↑(H.eval n) : ℝ) ≤ C * t n := h n (by omega)
  have hj : (n:ℝ)+2+↑(H.eval n) ≤ (C+3 : ℝ)*(n+t n) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg C : (0:ℝ) ≤ C) (Nat.cast_nonneg n)]
  have scale := pow_le_pow_left₀ (by positivity) hj 16
  unfold singleTime
  push_cast
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left scale (Nat.cast_nonneg _)

/-- Upper inclusion conditional only on the residual J.5 row implementation. -/
theorem geom_subset_time1_pow16 {eps : ℚ} (windows : WindowSupply eps)
    {t : ℕ → ℝ} (ht : PositiveTail t)
    {L : Language} (h : Geom eps t L) : Time1 (singleTime t) L := by
  obtain ⟨_,_,_,D,H,hd,lang,hH⟩ := h
  obtain ⟨q,k,M,b,dec⟩ := window_decider windows D hd H lang
  exact ⟨q,k,M,_,dec,clock_within ht hH b⟩

theorem geom_eq_P (eps : ℚ) (heps : 0 < eps) (fields : LinearSimulation eps heps)
    (windows : WindowSupply eps) :
    GeomPoly eps = P := by
  funext L
  apply propext
  refine ⟨?_, P_subset_geom eps heps fields⟩
  rintro ⟨_,_,_,D,H,hd,lang⟩
  obtain ⟨q,k,M,b,dec⟩ := window_decider windows D hd H lang
  refine ⟨q,k,M,C b * (X + C 2 + H)^16, ?_⟩
  have evalClock : (C b * (X + C 2 + H)^16).eval = fun n => b*(n+2+H.eval n)^16 := by
    funext n
    simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X]
  rw [evalClock]
  exact dec

/-- The actual rational linear-precision simulation of §4. The coefficient
is chosen from the machine and ε alone, before any word or deadline. -/
theorem linearSimulation (eps : ℚ) (heps : 0 < eps) : LinearSimulation eps heps :=
  fun M _ => Forward.simulation M (Equiv.refl _) (Equiv.refl _) eps heps

/-- The deadline majorant covers all input lengths, including length zero.
The readout at time zero is the stored EOS vector. -/
theorem time1_subset_geom_linear (eps : ℚ) (heps : 0 < eps)
    (p : ℝ[X]) (hp : PositiveTail (realTime p)) {L : Language} (h : Time1 (realTime p) L) :
    Geom eps (realTime p) L :=
  time1_subset_geom eps heps (linearSimulation eps heps) p hp h

theorem P_subset_geom_linear (eps : ℚ) (heps : 0 < eps) {L : Language} (h : P L) :
    GeomPoly eps L :=
  P_subset_geom eps heps (linearSimulation eps heps) h

/-- Only the upper inclusion uses a bounded implementation of the host
row continuation, with the same table for all words and deadlines. -/
theorem theorem2_inclusions (eps : ℚ) (heps : 0 < eps) (windows : WindowSupply eps)
    (p : ℝ[X]) (hp : PositiveTail (realTime p)) (L : Language) :
    (Time1 (realTime p) L → Geom eps (realTime p) L) ∧
    (Geom eps (realTime p) L → Time1 (singleTime (realTime p)) L) :=
  ⟨time1_subset_geom_linear eps heps p hp, geom_subset_time1_pow16 windows hp⟩

theorem geom_eq_P_of_windows (eps : ℚ) (heps : 0 < eps) (windows : WindowSupply eps) :
    GeomPoly eps = P :=
  geom_eq_P eps heps (linearSimulation eps heps) windows

end CoconutDecember.PET2Polytime
