import Coconut.NoPEStandardWindowRun
import Coconut.T7FirstLog

/-!
# Theorem 7, NoPE, on the standard stored run

145-page manuscript e882d36c, §§2.1–2.3, 6.3 and Appendices I, J.5, L.2.
Both directions use (2.6), with qᵢ = a (N⁸ + i) at absolute position i.
The alternative logarithmic precision schedule on p.26 is separate.
-/

namespace Coconut.T7StandardFirst
open T7FirstLower
noncomputable section

/-- Fixed parameters, including the observation port. Each head already
has a common positive width for its Q, K and V maps in `AffineHead`.
Different heads may have different widths. The deadline is external. -/
structure Model (ι : Type) [Fintype ι] (eps : ℚ) where
  tokens : Reached.Alphabet ι
  blocks : List (Layer ι)
  a : ℕ
  a_pos : 0 < a
  dmax : ℕ
  shape : NoPEStandardWindowRun.Shape blocks eps dmax
  no_bias : ∀ B ∈ blocks, B.bO = 0
  coord : ι
  low : ℚ
  high : ℚ

variable {ι : Type} [Fintype ι] {eps : ℚ}

namespace Model
variable (M : Model ι eps)

/-- The J.5 storage guard is computed before seeing the word. -/
def g : ℕ := NoPEStandardWindowRun.guard M.tokens M.blocks M.dmax

open NoPEStandardWindowRun (Cev noPERadius peakM)

/-- The actual guard satisfies the dimensional storage inequality on p.136,
including the vacuous case of a stack with no persistent writes. -/
theorem guard_bound :
    2 * Real.sqrt M.dmax * (Cev M.tokens M.blocks : ℝ) *
      (peakM (noPERadius M.tokens) M.blocks : ℝ) ≤ (2 : ℝ) ^ M.g := by
  let C := Cev M.tokens M.blocks
  let m := peakM (noPERadius M.tokens) M.blocks
  have hc : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  by_cases h : M.blocks = []
  · rw [h, peakM]
    simp only [Rat.cast_zero, mul_zero]
    positivity
  · have hm : 0 < m := by
      unfold m
      cases hb : M.blocks with
      | nil => exact (h hb).elim
      | cons B bs =>
        rw [peakM]
        exact (show (0:ℚ) < 3 by norm_num).trans_le
          ((NoPEStandardWindowRun.M_lower (NoPEStandardWindowRun.initial_nonneg M.tokens) B).trans
            (le_max_left _ _))
    have hg := NoPEStandardWindowRun.vectorBits_spec M.dmax (1/(C*m)) (by positivity)
    change Real.sqrt M.dmax / (2:ℝ)^M.g ≤ ((1/(C*m) : ℚ) : ℝ) / 2 at hg
    push_cast at hg
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul] at hg
    change 2 * Real.sqrt M.dmax * (C : ℝ) * (m : ℝ) ≤ _
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hg

theorem head_shape {B : Layer ι} (h : B ∈ M.blocks) (j : Fin B.H) :
    B.eps = eps ∧ B.bO = 0 ∧ 0 < B.width j ∧ B.width j ≤ M.dmax :=
  ⟨M.shape.uniform B h, M.no_bias B h, (B.heads j).width_pos, M.shape.heads B h j⟩

variable [Nonempty ι]

def run (w : List Bool) : Reached.Run M.tokens M.blocks M.a M.g w :=
  NoPEStandardWindowRun.run M.tokens M.blocks M.a M.dmax M.shape w

/-- At s = 0 this is EOS. The very same vector supplies the next input. -/
def stored (w : List Bool) (s : ℕ) : ℚ :=
  (M.run w).output (w.length + 1 + s) M.coord

theorem feedback (w : List Bool) (s : ℕ) :
    (M.run w).input (w.length + 1 + s + 1) = (M.run w).output (w.length + 1 + s) :=
  NoPEStandardWindowRun.stored_feedback M.tokens M.blocks M.a M.dmax M.shape w s

def read : Readout := Reached.readout M.run M.coord

theorem read_stored (w : List Bool) (s : ℕ) : M.read w s = (M.stored w s : ℝ) := rfl

def bit (w : List Bool) (s : ℕ) : Bool :=
  NoPEStandardWindowRun.readAt M.tokens M.shape M.a M.coord M.high w s

def window (w : List Bool) (H : ℕ) : Bool :=
  NoPEStandardWindowRun.windowBit M.tokens M.shape M.a M.coord M.high w H

theorem bit_iff (w : List Bool) (s : ℕ) :
    M.bit w s = true ↔ M.high ≤ M.stored w s := by
  change decide (M.high ≤ M.stored w s) = true ↔ _
  exact decide_eq_true_iff

theorem bit_read (w : List Bool) (s : ℕ) :
    M.bit w s = true ↔ (M.high : ℝ) ≤ M.read w s := by
  rw [M.bit_iff, M.read_stored]
  exact_mod_cast Iff.rfl

theorem window_iff (w : List Bool) (H : ℕ) :
    M.window w H = true ↔ ∃ s ≤ H, M.bit w s = true := by
  simp only [M.bit_iff]
  exact NoPEStandardWindowRun.windowBit_iff M.tokens M.shape M.a M.coord M.high w H

theorem eos (w : List Bool) :
    M.window w 0 = true ↔ M.high ≤ (M.run w).output (w.length + 1) M.coord := by
  simp only [M.window_iff, Nat.le_zero, M.bit_iff, stored, Nat.add_zero, exists_eq_left]

theorem at_threshold (w : List Bool) (s : ℕ) (h : M.stored w s = M.high) :
    M.bit w s = true ∧ M.window w s = true := by
  have b := (M.bit_iff w s).mpr h.ge
  exact ⟨b, (M.window_iff w s).mpr ⟨s, le_rfl, b⟩⟩

/-- The fixed gap includes a low bound on every observed negative sample. -/
def Recognizes (D : Option (ℕ → ℕ)) : Prop :=
  RecognizesFIRST M.read D M.low M.high

theorem recognizes_iff (D : Option (ℕ → ℕ)) :
    M.Recognizes D ↔ M.low < M.high ∧
      (∀ w, FIRST w → ∃ s, Observed D w.length s ∧ M.bit w s = true) ∧
      (∀ w, ¬ FIRST w → ∀ s, Observed D w.length s → M.stored w s ≤ M.low) := by
  simp only [M.bit_read]
  constructor
  · intro h
    refine ⟨by exact_mod_cast h.gap, h.positive, ?_⟩
    intro w hw s hs
    have hn := h.negative w hw s hs
    rw [M.read_stored] at hn
    exact_mod_cast hn
  · rintro ⟨gap, pos, neg⟩
    refine ⟨by exact_mod_cast gap, pos, ?_⟩
    intro w hw s hs
    rw [M.read_stored]
    exact_mod_cast neg w hw s hs

/-- This equivalence includes s = 0 and the test exactly at the deadline. -/
theorem firstHit_iff (D : Option (ℕ → ℕ)) (w : List Bool) (s : ℕ) :
    FirstHit M.read D M.high w s ↔
      Observed D w.length s ∧ M.bit w s = true ∧ ∀ t < s, M.bit w t = false := by
  simp only [FirstHit, Bool.eq_false_iff, ne_eq, M.bit_read, not_le]

theorem firstHit_window (D : Option (ℕ → ℕ)) (w : List Bool) (s : ℕ) :
    FirstHit M.read D M.high w s ↔
      Observed D w.length s ∧ ∀ H, M.window w H = true ↔ s ≤ H := by
  rw [M.firstHit_iff]
  constructor
  · rintro ⟨obs, hit, before⟩
    refine ⟨obs, fun H => (M.window_iff w H).trans ⟨?_, fun h => ⟨s, h, hit⟩⟩⟩
    rintro ⟨t, ht, hb⟩
    by_contra! h
    rw [before t (ht.trans_lt h)] at hb
    contradiction
  · rintro ⟨obs, windows⟩
    have earlier : ∀ t < s, M.bit w t = false := by
      intro t ht
      apply Bool.eq_false_iff.mpr
      intro b
      exact (not_le_of_gt ht) ((windows t).mp ((M.window_iff w t).mpr ⟨t, le_rfl, b⟩))
    obtain ⟨t, ht, b⟩ := (M.window_iff w s).mp ((windows s).mpr le_rfl)
    rcases ht.eq_or_lt with h | h
    · exact ⟨obs, h ▸ b, earlier⟩
    · rw [earlier t h] at b
      contradiction

theorem decision (H : ℕ → ℕ) (h : M.Recognizes (some H)) (w : List Bool) :
    M.window w (H w.length) = true ↔ FIRST w := by
  rw [M.window_iff]
  obtain ⟨gap, pos, neg⟩ := (M.recognizes_iff _).mp h
  refine ⟨?_, pos w⟩
  rintro ⟨s, hs, hit⟩
  by_contra hn
  exact (not_le_of_gt gap) (((M.bit_iff w s).mp hit).trans (neg w hn s hs))

end Model

/-- The stored width is 18, including both halves. The two heads of
each block have width 9. The feed-forward scratch width is not persistent. -/
theorem shape18 (c : T7FirstLog.Config) :
    NoPEStandardWindowRun.Shape (T7FirstLog.layers c) c.eps 18 := by
  refine ⟨c.pos, ?_, ?_, ?_⟩
  · intro B h
    simp [T7FirstLog.layers] at h
    rcases h with rfl | rfl <;> rfl
  · simp [T7FirstLog.I, Fintype.card_sum]
  · intro B h
    simp [T7FirstLog.layers] at h
    rcases h with rfl | rfl <;> intro j <;> exact (show 9 ≤ 18 by decide)

/-- One two-block recognizer. The word and deadline are absent from
the choice of the two layers, a, storage guard, coordinate and gap. -/
def witness (c : T7FirstLog.Config) (a : ℕ) (ha : 0 < a) : Model T7FirstLog.I c.eps where
  tokens := T7FirstLog.alphabet
  blocks := T7FirstLog.layers c
  a := a
  a_pos := ha
  dmax := 18
  shape := shape18 c
  no_bias := by
    intro B h
    simp [T7FirstLog.layers] at h
    rcases h with rfl | rfl <;> rfl
  coord := .inl 1
  low := 1/4
  high := 1/2

theorem witness_blocks (c : T7FirstLog.Config) (a : ℕ) (ha : 0 < a) :
    let M := witness c a ha
    M.blocks.length = 2 ∧
      (∀ B ∈ M.blocks, B.H = 2 ∧ ∀ j, B.width j = 9) ∧
      M.g = NoPEStandardWindowRun.guard T7FirstLog.alphabet (T7FirstLog.layers c) 18 := by
  intro M
  refine ⟨rfl, ?_, rfl⟩
  intro B h
  change B ∈ T7FirstLog.layers c at h
  simp [T7FirstLog.layers] at h
  rcases h with rfl | rfl <;> exact ⟨rfl, fun _ => rfl⟩

variable [Nonempty ι]

/-- One fixed recognizer, including the very same first time under
the two observation conventions. Every prefix window uses that run. -/
structure Upper (M : Model ι eps) : Prop where
  unrestricted : M.Recognizes none
  closed : M.Recognizes (some (fun n => n+4))
  decision : ∀ w, M.window w (w.length+4) = true ↔ FIRST w
  negative : ∀ w, ¬ FIRST w → ∀ s, M.stored w s ≤ M.low
  empty : ∀ s, M.stored [] s ≤ M.low
  positive : ∀ u : List Bool, ∃ s, s ≤ Nat.clog 2 (8*((true :: u).length+2)) ∧
    FirstHit M.read none M.high (true :: u) s ∧
    FirstHit M.read (some (fun n => n+4)) M.high (true :: u) s ∧
    ∀ H, M.window (true :: u) H = true ↔ s ≤ H

/-- Instantiate L.2 on the standard run itself. No comparison between
two implementations of the evaluator is needed. -/
theorem upper (c : T7FirstLog.Config) :
    ∃ (a₀ : ℕ) (h₀ : 16 ≤ a₀), ∀ (a : ℕ) (ha : a₀ ≤ a),
      Upper (witness c a (lt_of_lt_of_le (by decide : 0 < 16) (h₀.trans ha))) := by
  obtain ⟨a₀, h₀, all⟩ := T7FirstLog.reached_first_log c
  refine ⟨a₀, h₀, ?_⟩
  intro a ha
  let M := witness c a (by omega)
  have log : T7FirstLog.logSpec M.read := all a ha M.g M.run
  have lo : (M.low : ℝ) = 1/4 := by change ((1/4 : ℚ) : ℝ) = _; norm_num
  have hi : (M.high : ℝ) = 1/2 := by change ((1/2 : ℚ) : ℝ) = _; norm_num
  have hr : M.Recognizes none := by
    unfold Model.Recognizes
    rw [lo, hi]
    exact log.1
  have hd : M.Recognizes (some (fun n => n+4)) := by
    unfold Model.Recognizes
    rw [lo, hi]
    exact log.2.1
  have neg : ∀ w, ¬ FIRST w → ∀ s, M.stored w s ≤ M.low :=
    fun w hw s => ((M.recognizes_iff none).mp hr).2.2 w hw s trivial
  refine ⟨hr, hd, M.decision _ hd, neg, neg [] (by simp [FIRST]), ?_⟩
  intro u
  obtain ⟨s, hs, hit⟩ := log.2.2 (true :: u) rfl
  rw [← hi] at hit
  exact ⟨s, hs, hit, ⟨hs.trans (T7FirstLog.deadline (true :: u).length), hit.2⟩,
    ((M.firstHit_window none _ s).mp hit).2⟩

/-- The constant and cutoff are uniform over all suffixes. The observed
hit is the first actual stored comparison, also for a finite deadline. -/
def Lower (M : Model ι eps) (D : Option (ℕ → ℕ)) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ u : List Bool, n₀ ≤ u.length + 1 →
    ∃ s, FirstHit M.read D M.high (true :: u) s ∧
      (∀ H, M.window (true :: u) H = true ↔ s ≤ H) ∧
      c * Real.log (((u.length + 1 : ℕ) : ℝ) + 2) ≤ (s : ℝ)

theorem lower (M : Model ι eps) (D : Option (ℕ → ℕ)) (h : M.Recognizes D) :
    Lower M D := by
  obtain ⟨c, hc, n₀, all⟩ := Reached.first_lower M.a_pos M.run M.coord h
  refine ⟨c, hc, n₀, ?_⟩
  intro u hu
  obtain ⟨s, hit, bound⟩ := all u hu
  exact ⟨s, hit, ((M.firstHit_window D _ s).mp hit).2, bound⟩

/-- Theorem 7, both NoPE directions for the same positive rational ε.
The upper witness fixes a and g once. The lower direction allows any
fixed positive a, any hidden dimension and any length-based deadline. -/
theorem theorem7_nope (eps : ℚ) (he : 0 < eps) :
    (∃ (a : ℕ) (ha : 0 < a), Upper (witness ⟨eps, he⟩ a ha)) ∧
    (∀ {κ : Type} [Fintype κ] [Nonempty κ] (M : Model κ eps)
      (D : Option (ℕ → ℕ)), M.Recognizes D → Lower M D) := by
  obtain ⟨a₀, h₀, all⟩ := upper ⟨eps, he⟩
  have ha : 0 < a₀ := by omega
  exact ⟨⟨a₀, ha, all a₀ le_rfl⟩, fun M D h => lower M D h⟩

end
end Coconut.T7StandardFirst
