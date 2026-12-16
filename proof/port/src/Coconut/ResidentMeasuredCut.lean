import Coconut.ResidentRowDischarge
import Coconut.G5MeasuredReads

/-! Charge the F.3 prefix and the F.4 continuation using the same receipt
and the same observed cut, without a second physical trajectory. -/
namespace Coconut.ExecutedPrice.RealClock.ResidentFront
open F3CoefficientRun
open F3CoefficientRun.FrontSpace (Host)
open C7R9Tap (base)
open GeneratedLoaderMomentRecords (records)
open F4UniformMomentRun
open G5SharpLoadTime
open DecodePrecisionSchedule (queryBits)
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000

theorem measured_cut {D p m σ A j u b k l : ℕ} {eps K : ℚ}
    {U : Host D} {x : Scan.Cfg D} {r : Fin (m+1)}
    (g : Receipt U x p eps K m σ r A j)
    {neg : Bool} {bits count : ProductCell.Word}
    (ready :
      (F3RowChain.drive p eps K)^[l]
        (F3RowChain.call p eps K (Supply.accFrame p (m+1)) (row₀ p eps K m σ r g.cells)
          false [] []) =
        F3RowChain.ready p (m+1) eps K (ReadDepth.tally r) neg bits count)
    (short : l+u < g.t+padTicks (slots p (m+1)) g.raw.length)
    (words : b ≤ 12*(r.val+(3+Nat.clog 2 (m+1))+queryBits p (m+1)+1)^2)
    (pulses : k+2 ≤ rootTerms p (m+1)*(rootBits p (m+1)+1)*(20*((m+1)+2))) :
    PackedExit.call (FrontSpace.exit D) (g.trace g.len)
      (List.replicate (slots p (m+1)) false) bits count neg ∧
      G5MeasuredReads.Charges p σ eps K r A j g.len u b k := by
  obtain ⟨out,lo,hi⟩ := g.cut l neg bits count ready
  exact ⟨out,g.ts,g.d,g.i,g.t,g.raw.length,l,g.τ,g.w,
    g.seg,g.fee,g.origin,g.marks,lo,hi,g.time,g.native,short,words,pulses⟩

/-- Apply the continuation returned by Mounted.to_return to the
unique digital trace in this receipt. The continuation may neither
replace the start nor choose a different clock or a different sign. -/
theorem call_cut {D p m σ A j l : ℕ} {eps K : ℚ}
    {U : Host D} {x : Scan.Cfg D} {r : Fin (m+1)}
    (g : Receipt U x p eps K m σ r A j)
    {sign : Bool} {bits count : ProductCell.Word} {Outcome : ℕ → Prop}
    (ready :
      (F3RowChain.drive p eps K)^[l]
        (F3RowChain.call p eps K (Supply.accFrame p (m+1)) (row₀ p eps K m σ r g.cells)
          false [] []) =
        F3RowChain.ready p (m+1) eps K (ReadDepth.tally r) sign bits count)
    (resume : ∀ {len : ℕ} {trace : ℕ → Scan.Cfg D}, trace 0=x →
      ParallelStore.Walk U trace len →
      (∀ i < len, ∀ z, (trace i).pc ≠ (FrontSpace.exit D).tag z) →
      PackedExit.call (FrontSpace.exit D) (trace len)
        (List.replicate (slots p (m+1)) false) bits count sign → Outcome len) :
    Outcome g.len :=
  resume g.start g.walk g.early (g.cut l sign bits count ready).1


/-- Remove the physical trace argument from the F.4 return and attach the
G.5 charge. The observation is demanded only after its actual RESET has
been priced and its position is known to lie within the budget. -/
theorem measured_from_return {D p m σ A j V : ℕ} {eps K : ℚ}
    {U : Host D} {x : Scan.Cfg D} {r : Fin (m+1)}
    (g : Receipt U x p eps K m σ r A j) (Seen : ℕ → Prop)
    (installed : ∃ l sign bits count u,
      (F3RowChain.drive p eps K)^[l]
        (F3RowChain.call p eps K (Supply.accFrame p (m+1)) (row₀ p eps K m σ r g.cells)
          false [] []) =
        F3RowChain.ready p (m+1) eps K (ReadDepth.tally r) sign bits count ∧
      l+u < g.t+padTicks (slots p (m+1)) g.raw.length ∧
      ∀ {len : ℕ} {trace : ℕ → Scan.Cfg D}, trace 0=x →
        ParallelStore.Walk U trace len →
        (∀ i < len, ∀ z, (trace i).pc ≠ (FrontSpace.exit D).tag z) →
        PackedExit.call (FrontSpace.exit D) (trace len)
          (List.replicate (slots p (m+1)) false) bits count sign →
        ∃ b k, b ≤ 12*(r.val+(3+Nat.clog 2 (m+1))+queryBits p (m+1)+1)^2 ∧
          k+2 ≤ rootTerms p (m+1)*(rootBits p (m+1)+1)*(20*((m+1)+2)) ∧
          (let reset := G5MeasuredReads.resetAt j len u b k
           (m+1)+2+(reset+(waitCount p (m+1)+1)) ≤ V → Seen reset)) :
    ∃ u b k, G5MeasuredReads.Charges p σ eps K r A j g.len u b k ∧
      (let reset := G5MeasuredReads.resetAt j g.len u b k
       (m+1)+2+(reset+(waitCount p (m+1)+1)) ≤ V → Seen reset) := by
  obtain ⟨l,sign,bits,count,u,ready,limit,resume⟩ := installed
  obtain ⟨b,k,word,pulses,seen⟩ := call_cut g ready resume
  exact ⟨u,b,k,(measured_cut g ready limit word pulses).2,seen⟩


end Coconut.ExecutedPrice.RealClock.ResidentFront
