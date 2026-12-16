import Coconut.CaptureQuery

/-! Rational scale coefficients and the actual raw caller's H range.
The coefficient bounds concern the full two-LN rows, before any new L2
observation. H's upper bound is inherited from the genuine WAIT execution. -/
namespace Coconut.CaptureCoefficients

open SeedSlots SeedBudget ScaleProfile CaptureScale

set_option maxHeartbeats 800000

theorem fixed_coefficients {p : ℕ} (L : Layout p) (theta eps : ℚ) (heps : 0 < eps) :
    0 ≤ b eps (gain L theta eps) ∧ b eps (gain L theta eps) ≤ 1/4 ∧
    0 ≤ beta eps (gain L theta eps) ∧ beta eps (gain L theta eps) ≤ 1/4 := by
  have hk : BosBounds.GainBudget eps (gain L theta eps) := ScaleBudget.reader_budget (bound_one L theta) heps
  have hk2 : 0 < gain L theta eps ^ 2 := sq_pos_of_pos hk.1
  unfold b beta
  refine ⟨div_nonneg heps.le hk2.le,?_,div_nonneg (sq_nonneg _) hk2.le,?_⟩
  · rw [div_le_iff₀ hk2]; linarith [hk.2.2.1]
  · rw [div_le_iff₀ hk2]; linarith [hk.2.2.2.1]

theorem alpha_envelope (p : ℕ) (eps K : ℚ) (hp : 0 < p)
    (hb : 0 ≤ b eps K ∧ b eps K ≤ 1/4) (hβ : 0 ≤ beta eps K ∧ beta eps K ≤ 1/4)
    (ds : List (ℚ × ℚ)) :
    0 ≤ (coefficients p eps K ds).1 ∧
      (coefficients p eps K ds).1 ≤ (2/(p : ℚ))*(1-beta eps K^ds.length) := by
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp
  have hf : (1+b eps K)/(p : ℚ) ≤ (2/(p : ℚ))*(1-beta eps K) := by
    rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right hp']
    linarith [hb.2,hβ.2]
  induction ds with
  | nil => simp [coefficients]
  | cons d ds ih =>
    have hpow := pow_nonneg hβ.1 ds.length
    have hm := mul_le_mul_of_nonneg_left hf hpow
    constructor
    · exact add_nonneg ih.1 (div_nonneg (mul_nonneg hpow (by linarith [hb.1])) hp'.le)
    · change (coefficients p eps K ds).1 + beta eps K^ds.length*(1+b eps K)/(p : ℚ) ≤ _
      calc
        _ = (coefficients p eps K ds).1 + beta eps K^ds.length*((1+b eps K)/(p : ℚ)) := by ring
        _ ≤ (2/(p : ℚ))*(1-beta eps K^ds.length) + beta eps K^ds.length*((2/(p : ℚ))*(1-beta eps K)) := add_le_add ih.2 hm
        _ = _ := by simp only [List.length_cons,pow_succ]; ring

theorem alpha_range (p : ℕ) (eps K : ℚ) (hp : 0 < p)
    (hb : 0 ≤ b eps K ∧ b eps K ≤ 1/4) (hβ : 0 ≤ beta eps K ∧ beta eps K ≤ 1/4)
    (ds : List (ℚ × ℚ)) (hne : ds ≠ []) :
    1/(p : ℚ) ≤ (coefficients p eps K ds).1 ∧ (coefficients p eps K ds).1 ≤ 2/(p : ℚ) := by
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp
  constructor
  · induction ds with
    | nil => exact False.elim (hne rfl)
    | cons d ds ih =>
      cases ds with
      | nil => simpa [coefficients] using div_le_div_of_nonneg_right (show (1 : ℚ) ≤ 1+b eps K by linarith) hp'.le
      | cons e es =>
        have hh := ih (by simp)
        change 1/(p : ℚ) ≤ (coefficients p eps K (e::es)).1 + beta eps K^(e::es).length*(1+b eps K)/(p : ℚ)
        exact hh.trans (le_add_of_nonneg_right (div_nonneg (mul_nonneg (pow_nonneg hβ.1 _) (by linarith [hb.1])) hp'.le))
  · have ha := (alpha_envelope p eps K hp hb hβ ds).2
    have hm := mul_le_mul_of_nonneg_left (show 1-beta eps K^ds.length ≤ 1 by linarith [pow_nonneg hβ.1 ds.length])
      (by positivity : (0 : ℚ) ≤ 2/(p : ℚ))
    simpa using ha.trans hm

theorem rows_nonnegative (N m : ℕ) :
    ∀ d ∈ SeedNorm.rows N m, 0 ≤ d.1 ∧ 0 ≤ d.2 := by
  intro d hd
  have hi : 0 ≤ WaitProfile.initialOffset m := sq_nonneg _
  have h12 : 0 ≤ WaitProfile.clock12Offset m := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hv : 0 ≤ WaitProfile.clockVOffset m := add_nonneg h12 (sq_nonneg _)
  have hf : 0 ≤ WaitProfile.finalOffset m := sq_nonneg _
  simp only [SeedNorm.rows,SeedNorm.tailRows,List.mem_append,List.mem_cons,List.mem_replicate,List.not_mem_nil,or_false] at hd
  rcases hd with (rfl|rfl) | ((rfl|rfl)|⟨_,rfl⟩)|rfl <;> simp_all

theorem read_rows_nonnegative (N m : ℕ) :
    ∀ d ∈ readRows N m, 0 ≤ d.1 ∧ 0 ≤ d.2 := by
  have hrun (k : ℕ) : ∀ d ∈ SeedScale.runRows N m k, 0 ≤ d.1 ∧ 0 ≤ d.2 := by
    induction k with
    | zero => simp [SeedScale.runRows]
    | succ k ih =>
      intro d hd
      rcases List.mem_append.mp hd with h|h
      · exact ih d h
      · exact rows_nonnegative N (m-k) d h
  intro d hd
  rcases List.mem_append.mp hd with h|h
  · exact hrun _ d h
  · simp only [List.mem_singleton] at h; subst d; norm_num

theorem gamma_nonnegative (p : ℕ) (eps K : ℚ) (hb : 0 ≤ b eps K) (hβ : 0 ≤ beta eps K)
    (ds : List (ℚ × ℚ)) (hd : ∀ d ∈ ds, 0 ≤ d.1 ∧ 0 ≤ d.2) : 0 ≤ (coefficients p eps K ds).2 := by
  induction ds with
  | nil => simp [coefficients]
  | cons d ds ih =>
    have hh := hd d (by simp)
    have ht := ih (fun e he => hd e (by simp [he]))
    exact add_nonneg ht (div_nonneg (mul_nonneg (pow_nonneg hβ _) (add_nonneg hh.2 (mul_nonneg hb hh.1))) (Nat.cast_nonneg p))

theorem alpha {p : ℕ} (L : Layout p) (theta eps : ℚ) (heps : 0 < eps) (m : ℕ) :
    1/(p : ℝ) ≤ (CaptureEntry.coeff L eps (gain L theta eps) theta m).1 ∧
      ((CaptureEntry.coeff L eps (gain L theta eps) theta m).1 : ℝ) ≤ 2/(p : ℝ) := by
  have hc := fixed_coefficients L theta eps heps
  have h := alpha_range p eps (gain L theta eps) (by have := (nl L).base.room; omega)
    ⟨hc.1,hc.2.1⟩ hc.2.2 (readRows (SeedNorm.body L theta).length m) (by simp [readRows])
  constructor
  · simpa [CaptureEntry.coeff] using (Rat.cast_le (K := ℝ)).mpr h.1
  · simpa [CaptureEntry.coeff] using (Rat.cast_le (K := ℝ)).mpr h.2

noncomputable def H {p : ℕ} (L : Layout p) (eps K theta : ℚ) (m : ℕ) (v : Vec p) : ℝ :=
  (CaptureEntry.coeff L eps K theta m).1*(4+WaitNorm.saved (rl L) v)+(CaptureEntry.coeff L eps K theta m).2

theorem H_lower {p : ℕ} (L : Layout p) (theta eps : ℚ) (heps : 0 < eps) (m : ℕ) (v : Vec p) :
    1/(p : ℝ) ≤ H L eps (gain L theta eps) theta m v := by
  have ha := (alpha L theta eps heps m).1
  have hc := fixed_coefficients L theta eps heps
  have hg : (0 : ℝ) ≤ (CaptureEntry.coeff L eps (gain L theta eps) theta m).2 := by
    exact_mod_cast gamma_nonnegative p eps (gain L theta eps) hc.1 hc.2.2.1 _ (read_rows_nonnegative _ m)
  have hs : 0 ≤ WaitNorm.saved (rl L) v := Finset.sum_nonneg (fun i _ => by split_ifs <;> positivity)
  have hp : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by have := (nl L).base.room; omega)
  have ha0 : (0 : ℝ) ≤ (CaptureEntry.coeff L eps (gain L theta eps) theta m).1 := (by positivity : (0 : ℝ) ≤ 1/p).trans ha
  unfold H
  nlinarith [mul_nonneg ha0 hs]

theorem read_inverse_upper {p m : ℕ} (L : Layout p) (theta eps : ℚ) (heps : 0 < eps)
    (v : Vec p) (hv : ReadyNetwork.Prepared (rl L) m v) {a : ℝ}
    (ha : ScaleBounds.Invariant p (bound L theta : ℝ) a) (ha2 : a⁻¹^2 ≤ 2) :
    (readScale L eps (gain L theta eps) theta a v m)⁻¹^2 ≤ 2 := by
  have hw := ReadyNetwork.prepared_waiting (rl L) m v hv
  have hi := (WaitBudget.run_budget L theta eps heps _ hw ha ha2 (m+1) (le_refl _)).1
  have ht := WaitFeedback.run_terminal (sl L) m _ hw
  let g : Groups.Group p 0 := ⟨1,0,0⟩
  have hb : ScaleBounds.Bounded (bound L theta : ℝ) (WaitFeedback.run (sl L) (ReadyReset.reset (rl L) v) (m+1)) := by
    simpa using! prefix_bound L theta _ ht.box 0
  have hz := ScaleBudget.inverse_bound (by have := (nl L).base.room; omega) (bound_one L theta) heps g _ hb hi.1 hi.2.2
  have hE := ScaleBounds.energy_bound (by have := (nl L).base.room; omega) (R := 1) (by norm_num) _ (fun i => abs_le.mpr (ht.box i))
  simp only [g,nextScale,Groups.eval,BosProtocol.source_identity] at hz
  change (readScale L eps (gain L theta eps) theta a v m)⁻¹^2 ≤ _ at hz
  norm_num only [one_pow] at hE
  linarith

theorem raw_H_range {p n : ℕ} (L : Layout p) (eps c : ℚ) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    1/(p : ℝ) ≤ H L eps (gain L (23/100) eps) (23/100) (SeedCounter.rounds p 0) (SeedEntry.endpoint L c n) ∧
      H L eps (gain L (23/100) eps) (23/100) (SeedCounter.rounds p 0) (SeedEntry.endpoint L c n) ≤ 2 := by
  refine ⟨H_lower L (23/100) eps heps _ _,?_⟩
  obtain ⟨a,ha,ha2,_,_⟩ := CaptureBudget.raw_commit L eps c heps hc hn seed bits
  obtain ⟨_,_,_,_,hv,_⟩ := SeedPreparation.prepared_bound L eps c heps hc hn seed bits
  have hu := read_inverse_upper L (23/100) eps heps _ hv ha ha2
  rw [read_inverse L eps (gain L (23/100) eps) (23/100) heps (gain_pos L (23/100) eps heps) _ hv ha.1] at hu
  have he := CaptureEntry.paper_decomposition L eps (gain L (23/100) eps) (23/100) (SeedCounter.rounds p 0) (SeedEntry.endpoint L c n) a
  have hr := CaptureEntry.residual_positive L eps (gain L (23/100) eps) heps (gain_pos L (23/100) eps heps) (SeedCounter.rounds p 0) a
  rw [CaptureQuery.endpoint_query] at he
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero,add_zero] at he
  change CaptureEntry.denominator L eps (gain L (23/100) eps) (23/100) (SeedCounter.rounds p 0) (SeedEntry.endpoint L c n) a ≤ 2 at hu
  rw [he] at hu
  change H L eps (gain L (23/100) eps) (23/100) (SeedCounter.rounds p 0) (SeedEntry.endpoint L c n) + _ ≤ 2 at hu
  linarith

end Coconut.CaptureCoefficients
