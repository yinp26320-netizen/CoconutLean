import Coconut.WaitNorm

/-! Canonical READY/WAIT profiles and their rational clock-only offsets.
The common real part contains the actual saved caller fields and query. -/
namespace Coconut.WaitProfile

open WaitNorm ReadySlots SampleSlots WaitClock

def tick (m : ℕ) : ℚ := (1 / 2) ^ (m + 2)
def z (m : ℕ) : ℚ := if m = 0 then 1 else 0
def output (m : ℕ) : ℚ := if m = 0 then 0 else 2 * tick m
def initialOffset (m : ℕ) : ℚ := tick m ^ 2
def clock12Offset (m : ℕ) : ℚ := tick m ^ 2 + z m ^ 2
def clockVOffset (m : ℕ) : ℚ := clock12Offset m + output m ^ 2
def finalOffset (m : ℕ) : ℚ := output m ^ 2

@[simp] theorem tick_cast (m : ℕ) : (tick m : ℝ) = seed m := by simp [tick, seed]
@[simp] theorem z_cast (m : ℕ) : (z m : ℝ) = if m = 0 then 1 else 0 := by cases m <;> simp [z]
theorem clock_values {p m : ℕ} (L : SampleSlots.Layout p) (v : Vec p) (hv : WaitState.Waiting L m v) :
    z1 L v = (z m : ℝ) ∧ z2 L v = 0 ∧ next L v = (output m : ℝ) := by
  cases m with
  | zero => simpa [z, output] using terminating L v hv.waiting hv.clock
  | succ m =>
    obtain ⟨h1,h2,hn⟩ := advancing L v m hv.waiting hv.clock
    refine ⟨by simpa [z] using h1,h2,?_⟩
    rw [hn]; simp only [output, Nat.succ_ne_zero, ite_false, Rat.cast_mul, Rat.cast_ofNat, tick_cast, seed_succ]
    ring

theorem block_norms {p m : ℕ} (L : SampleSlots.Layout p) (v : Vec p) (hv : WaitState.Waiting L m v)
    (X : ℝ) (hn : squareSum v = X + (initialOffset m : ℝ)) :
    squareSum (BootTransition.clock12 L.base v) = X + (clock12Offset m : ℝ) ∧
    squareSum (clocked L v) = X + (clockVOffset m : ℝ) ∧
    squareSum (step L v) = X + (finalOffset m : ℝ) := by
  obtain ⟨h1,h2,hv'⟩ := clock_values L v hv
  refine ⟨?_,?_,?_⟩
  · rw [clock12_squareSum L v hv.z1_zero hv.z2_zero,hn,h1,h2]
    simp [initialOffset,clock12Offset,add_assoc]
  · rw [clocked_squareSum L v hv.z1_zero hv.z2_zero hv.v_zero,hn,h1,h2,hv']
    simp [initialOffset,clock12Offset,clockVOffset,add_assoc]
  · rw [step_squareSum L v hv,hn,hv.clock,hv']
    simp [initialOffset,finalOffset]

theorem run_norm {p m : ℕ} (L : ReadySlots.Layout p) (v : Vec p) (hv : ReadyNetwork.Prepared L m v)
    (k : ℕ) (hk : k ≤ m) :
    squareSum (WaitFeedback.run L.base (ReadyReset.reset L v) k) = base L v + seed (m - k) ^ 2 := by
  induction k with
  | zero => simpa [WaitFeedback.run,hv.seed] using reset_squareSum L v hv.carrier
  | succ k ih =>
    have hw : WaitState.Waiting L.base (m - k) (WaitFeedback.run L.base (ReadyReset.reset L v) k) :=
      WaitFeedback.run_wait L.base (m-k) k _ (by rw [Nat.sub_add_cancel (by omega : k ≤ m)]; exact ReadyNetwork.prepared_waiting L m v hv)
    have hidx : m-k = (m-(k+1))+1 := by omega
    have hn := (advancing L.base _ (m-(k+1)) hw.waiting (by rw [hw.clock,hidx])).2.2
    rw [WaitFeedback.run,step_squareSum L.base _ hw,ih (by omega),hw.clock,hn]
    ring

theorem terminal_norm {p m : ℕ} (L : ReadySlots.Layout p) (v : Vec p) (hv : ReadyNetwork.Prepared L m v) :
    squareSum (WaitFeedback.run L.base (ReadyReset.reset L v) (m + 1)) = base L v := by
  have hw := WaitFeedback.run_wait L.base 0 m _ (by simpa using ReadyNetwork.prepared_waiting L m v hv)
  have hn := (terminating L.base _ hw.waiting hw.clock).2.2
  rw [WaitFeedback.run,step_squareSum L.base _ hw,run_norm L v hv m (le_refl _),hw.clock,hn]
  simp

theorem query_preserved {p : ℕ} (L : ReadySlots.Layout p) (v : Vec p) (k : ℕ) :
    WaitFeedback.run L.base (ReadyReset.reset L v) k (reg L.base 8) = -v (qprep L) := by
  induction k with
  | zero => simp [WaitFeedback.run,ReadyReset.reset_reg]
  | succ k ih => simpa only [WaitFeedback.run,step_reg,Fin.reduceEq,ite_false,false_or] using ih

theorem terminal_offsets : initialOffset 0 = 1/16 ∧ clock12Offset 0 = 17/16 ∧
    clockVOffset 0 = 17/16 ∧ finalOffset 0 = 0 := by norm_num [initialOffset,clock12Offset,clockVOffset,finalOffset,tick,z,output]

theorem advancing_offsets (m : ℕ) : clock12Offset (m+1) = tick (m+1)^2 ∧
    clockVOffset (m+1) = 5 * tick (m+1)^2 ∧ finalOffset (m+1) = 4 * tick (m+1)^2 := by
  simp [clock12Offset,clockVOffset,finalOffset,z,output]
  constructor <;> ring

end Coconut.WaitProfile
