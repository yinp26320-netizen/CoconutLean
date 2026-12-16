import Coconut.DispatchMergeQuery
import Coconut.SoftmaxEstimate

/-! Uniform value and observation bounds for the actual merged-network
history, using its new fixed rational gain. Every generated zero value
remains in the inclusive attention sum. The raw observation theorem derives
its positive EOS boost from the executed zero-query caller. -/
namespace Coconut.DispatchMergeRange

open ReturnSlots DispatchMergeBudget DispatchMergeHistory DispatchMergeMarkers

theorem kappa_bound {p : ℕ} (L : Layout p) (theta eps : ℚ) (q : Fin 15)
    (heps : 0 < eps) (j : ℕ) :
    0 ≤ BosBounds.kappa p eps (gain L theta eps q) j ∧
      BosBounds.kappa p eps (gain L theta eps q) j ≤ (p : ℝ)/2 := by
  have hp : (2 : ℝ) ≤ p := by
    exact_mod_cast (show 2 ≤ p by have := (nl L).base.room; omega)
  have hk := DispatchMergeBudget.reader_budget L theta eps q heps
  have h := BosBounds.kappa_interval (nl L).base.reader.base heps hk j
  exact ⟨by linarith [h.1],h.2.trans (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩)⟩

theorem bit_bound {p n : ℕ} (L : Layout p) (eps c theta : ℚ) (q : Fin 15) (heps : 0 < eps)
    (seed : Phys p) (bits : Fin n → Bool) (j : ℕ) :
    0 ≤ inputs L eps (gain L theta eps q) c theta q heps seed (BootSampleInput.prompt bits) j
      (EosRead.pos (nl L).base.reader 3) ∧
      inputs L eps (gain L theta eps q) c theta q heps seed (BootSampleInput.prompt bits) j
        (EosRead.pos (nl L).base.reader 3) ≤ (p : ℝ)/2 := by
  by_cases hj : j < n+2
  · rw [raw_bit L eps (gain L theta eps q) c theta q heps (gain_pos L theta eps q heps)
      seed _ (BootSampleInput.prompt_bos bits) ⟨j,hj⟩]
    split_ifs
    · exact kappa_bound L theta eps q heps j
    · constructor <;> positivity
  · rw [generated_coordinate L eps (gain L theta eps q) c theta q heps (gain_pos L theta eps q heps)
      seed _ j (by omega) 3 (by decide)]
    constructor <;> positivity

theorem bos_bound {p n : ℕ} (L : Layout p) (eps c theta : ℚ) (q : Fin 15) (heps : 0 < eps)
    (seed : Phys p) (bits : Fin n → Bool) (j : ℕ) :
    0 ≤ inputs L eps (gain L theta eps q) c theta q heps seed (BootSampleInput.prompt bits) j
      (EosRead.pos (nl L).base.reader 1) ∧
      inputs L eps (gain L theta eps q) c theta q heps seed (BootSampleInput.prompt bits) j
        (EosRead.pos (nl L).base.reader 1) ≤ (p : ℝ)/2 := by
  rw [bos_coordinate L eps (gain L theta eps q) c theta q heps (gain_pos L theta eps q heps)
    seed _ (BootSampleInput.prompt_bos bits)]
  split_ifs
  · exact kappa_bound L theta eps q heps 0
  · constructor <;> positivity

theorem values {p n : ℕ} (L : Layout p) (eps c theta : ℚ) (q : Fin 15) (heps : 0 < eps)
    (seed : Phys p) (bits : Fin n → Bool) (k : ℕ) :
    (∀ j, 0 ≤ EosProtocol.valueA (nl L).base.reader
        (inputs L eps (gain L theta eps q) c theta q heps seed (BootSampleInput.prompt bits)) (n+2+k) j ∧
      EosProtocol.valueA (nl L).base.reader
        (inputs L eps (gain L theta eps q) c theta q heps seed (BootSampleInput.prompt bits)) (n+2+k) j ≤ 1/4) ∧
    (∀ j, 0 ≤ EosProtocol.valueB (nl L).base.reader
        (inputs L eps (gain L theta eps q) c theta q heps seed (BootSampleInput.prompt bits)) (n+2+k) j ∧
      EosProtocol.valueB (nl L).base.reader
        (inputs L eps (gain L theta eps q) c theta q heps seed (BootSampleInput.prompt bits)) (n+2+k) j ≤ 1/2) := by
  have hp : (0 : ℝ) < p := by
    exact_mod_cast (show 0 < p by have := (nl L).base.room; omega)
  constructor
  · intro j
    have h := bit_bound L eps c theta q heps seed bits j.val
    refine ⟨div_nonneg h.1 (by positivity),?_⟩
    change _/(2*(p : ℝ)) ≤ 1/4
    rw [div_le_iff₀ (by positivity)]
    linarith [h.2]
  · intro j
    have h := bos_bound L eps c theta q heps seed bits j.val
    refine ⟨div_nonneg h.1 hp.le,?_⟩
    change _/(p : ℝ) ≤ 1/2
    rw [div_le_iff₀ hp]
    linarith [h.2]

theorem observed_range {p n : ℕ} (L : Layout p) (eps c : ℚ) (q : Fin 15) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    let o := DispatchMergeObservation.observed L eps (gain L (23/100) eps q) c (23/100) q heps
      (DispatchMergeReadEntry.terminal L eps (gain L (23/100) eps q) c q heps seed bits)
    (0 ≤ o (reg L 15) ∧ o (reg L 15) ≤ 1/4) ∧
      (0 ≤ o (reg L 16) ∧ o (reg L 16) ≤ 1/2) := by
  have hp : (0 : ℝ) < p := by
    exact_mod_cast (show 0 < p by have := (nl L).base.room; omega)
  have hK := gain_pos L (23/100) eps q heps
  have hd := lt_of_lt_of_le (by positivity : (0 : ℝ) < 1/(2*p))
    (DispatchMergeQuery.boost_lower L eps c q heps hc hn seed bits)
  have hv := values L eps c (23/100) q heps seed bits (DispatchMergeReadEntry.steps p)
  have he := eos_values L eps (gain L (23/100) eps q) c (23/100) q heps hK seed _
    (BootSampleInput.prompt_bos bits) (Fin.last (n+1)) (by simp [BootSampleInput.prompt_eos])
  have ha := SoftmaxEstimate.difference_interval
    (EosProtocol.baseScores (nl L).base.reader
      (inputs L eps (gain L (23/100) eps q) c (23/100) q heps seed (BootSampleInput.prompt bits))
      (n+2+DispatchMergeReadEntry.steps p)) _
    (eosIndex (Fin.last (n+1)) (DispatchMergeReadEntry.steps p)) hd hv.1
    (show EosProtocol.valueA (nl L).base.reader _ _
        (eosIndex (Fin.last (n+1)) (DispatchMergeReadEntry.steps p)) = 0 by
      simpa [EosProtocol.valueA,eosIndex] using congrArg (fun z : ℝ => z/(2*p)) he.1)
  have hb := SoftmaxEstimate.difference_interval
    (EosProtocol.baseScores (nl L).base.reader
      (inputs L eps (gain L (23/100) eps q) c (23/100) q heps seed (BootSampleInput.prompt bits))
      (n+2+DispatchMergeReadEntry.steps p)) _
    (eosIndex (Fin.last (n+1)) (DispatchMergeReadEntry.steps p)) hd hv.2
    (show EosProtocol.valueB (nl L).base.reader _ _
        (eosIndex (Fin.last (n+1)) (DispatchMergeReadEntry.steps p)) = 0 by
      simpa [EosProtocol.valueB,eosIndex] using congrArg (fun z : ℝ => z/p) he.2)
  dsimp only
  rw [DispatchMergeQuery.observed_formula L eps (gain L (23/100) eps q) c q heps hK seed bits]
  simpa [EosProtocol.observationVector,EosProtocol.observationA,EosProtocol.observationB,BosRead.unit,
    EosRead.slot,reg,SeedSlots.reg,SampleSlots.reg,Initialization.slot,Fin.ext_iff,Fin.coe_ofNat_eq_mod]
    using And.intro ha hb

end Coconut.DispatchMergeRange
