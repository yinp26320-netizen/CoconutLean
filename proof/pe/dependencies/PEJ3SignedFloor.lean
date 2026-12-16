import CertifiedHead
import PEJ3LongDivision

/-! Sign handling for bit-serial floor division. The adjustment executes
on the quotient and remainder bit lists. The sign-magnitude integer
interpretation and the scan counter are specifications of this path. -/
namespace CoconutDecember.PEJ3SignedFloor

open PEJ3BitSubtract

/-- The remainder scan visits the tail before combining the current bit. -/
def hasNonzero : List Bool → Bool
  | [] => false
  | bit :: rest => hasNonzero rest || bit

/-- One visit per incoming remainder cell. The counter is an audit of
the Boolean path. -/
def nonzeroScan (bits : List Bool) : Bool × ℕ := (hasNonzero bits, bits.length)

/-- Add a one-bit carry to a little-endian word, writing one output cell
per input cell. At overflow, write one additional high cell. -/
def rippleBits (carry : Bool) : List Bool → List Bool
  | [] => if carry then [true] else []
  | bit :: rest => Bool.xor bit carry :: rippleBits (bit && carry) rest

def ripple (carry : Bool) (bits : List Bool) : List Bool × ℕ :=
  let out := rippleBits carry bits
  (out, out.length)

theorem nonzeroScan_spec (bits : List Bool) :
    ((nonzeroScan bits).1 = true ↔ 0 < value bits) ∧ (nonzeroScan bits).2 = bits.length := by
  refine ⟨?_, rfl⟩
  change hasNonzero bits = true ↔ 0 < value bits
  induction bits with
  | nil => simp [hasNonzero, value]
  | cons bit rest ih =>
    cases bit <;> simp [hasNonzero, value, digit, ih]

theorem ripple_spec (carry : Bool) (bits : List Bool) :
    value (ripple carry bits).1 = value bits + digit carry ∧
      (ripple carry bits).2 = (ripple carry bits).1.length ∧
      (ripple carry bits).1.length ≤ bits.length + 1 := by
  induction bits generalizing carry with
  | nil => cases carry <;> simp [ripple, rippleBits, value, digit]
  | cons bit rest ih =>
    have hv (c : Bool) := (ih c).1
    have hl (c : Bool) := (ih c).2.2
    simp only [ripple] at hv hl ⊢
    cases bit <;> cases carry <;> simp [rippleBits, value, digit, Bool.xor, hv, hl] <;> omega

structure FloorRun where
  negative : Bool
  magnitude : List Bool
  scans : ℕ

def FloorRun.value (result : FloorRun) : ℤ :=
  if result.negative then -(PEJ3BitSubtract.value result.magnitude : ℤ)
  else (PEJ3BitSubtract.value result.magnitude : ℤ)

/-- On a negative dividend with nonzero remainder, rounding toward
minus infinity adds one to the magnitude. One additional tick accounts
for sign and carry selection. -/
def adjust (negative : Bool) (quotient remainder : List Bool) : FloorRun :=
  let carry := nonzeroScan remainder
  let output := ripple (carry.1 && negative) quotient
  ⟨negative, output.1, carry.2 + output.2 + 1⟩

/-- The unmetered data path. It carries only bits, including the sign. -/
def adjustBits (negative : Bool) (quotient remainder : List Bool) : Bool × List Bool :=
  (negative, rippleBits (hasNonzero remainder && negative) quotient)

theorem adjust_spec (negative : Bool) (quotient remainder : List Bool) :
    let out := adjust negative quotient remainder
    out.negative = negative ∧
      value out.magnitude = value quotient + digit (negative && decide (0 < value remainder)) ∧
      out.scans = remainder.length + out.magnitude.length + 1 ∧
      out.scans ≤ remainder.length + quotient.length + 2 := by
  dsimp only [adjust]
  have hn := nonzeroScan_spec remainder
  have hdec : (nonzeroScan remainder).1 = decide (0 < value remainder) := by
    apply Bool.eq_iff_iff.2
    simpa only [decide_eq_true_eq] using hn.1
  obtain ⟨hv, hc, hl⟩ := ripple_spec ((nonzeroScan remainder).1 && negative) quotient
  refine ⟨rfl, hv.trans (by rw [hdec, Bool.and_comm]), ?_, ?_⟩
  · rw [hn.2, hc]
  · rw [hn.2, hc]
    omega

/-- The signed floor identity follows from the Euclidean invariant of
the unsigned run. Division in this statement is semantic only. -/
theorem floor_of_euclidean (negative : Bool) (N D Q R : ℕ)
    (hD : 0 < D) (hN : N = Q*D + R) (hR : R < D) :
    (if negative then -((Q + digit (negative && decide (0 < R)) : ℕ) : ℤ)
      else ((Q + digit (negative && decide (0 < R)) : ℕ) : ℤ)) =
      ⌊(if negative then -(N:ℚ) else (N:ℚ)) / (D:ℚ)⌋ := by
  have hd : 0 < (D : ℚ) := by exact_mod_cast hD
  have hn : (N : ℚ) = (Q : ℚ)*(D : ℚ)+(R : ℚ) := by exact_mod_cast hN
  have hr : (R : ℚ) < (D : ℚ) := by exact_mod_cast hR
  have hr0 : 0 ≤ (R : ℚ) := by positivity
  cases negative
  · simp only [Bool.false_and, digit, Nat.add_zero, Bool.false_eq_true, if_false]
    symm
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor
    · apply (le_div_iff₀ hd).mpr
      linarith only [hn, hr0]
    · apply (div_lt_iff₀ hd).mpr
      linarith only [hn, hr]
  · by_cases hz : R = 0
    · have hzQ : (R : ℚ) = 0 := by exact_mod_cast hz
      simp only [hz, lt_self_iff_false, decide_false, Bool.true_and, digit,
        Nat.add_zero, if_true]
      symm
      apply Int.floor_eq_iff.mpr
      push_cast
      constructor
      · apply (le_div_iff₀ hd).mpr
        linarith only [hn, hzQ]
      · apply (div_lt_iff₀ hd).mpr
        linarith only [hn, hzQ, hd]
    · have hzN := Nat.pos_of_ne_zero hz
      have hzQ : 0 < (R : ℚ) := by exact_mod_cast hzN
      have hb : decide (0 < R) = true := decide_eq_true_eq.mpr hzN
      simp only [Bool.true_and, hb, digit, if_true]
      symm
      apply Int.floor_eq_iff.mpr
      push_cast
      constructor
      · apply (le_div_iff₀ hd).mpr
        linarith only [hn, hr]
      · apply (div_lt_iff₀ hd).mpr
        linarith only [hn, hzQ]

open PEJ3LongDivision

/-- Restoring division followed by bit-serial signed floor adjustment.
The scans field records the local wire-cell visits of these two stages. -/
def floorDivide (negative : Bool) (numeratorMSB denominatorLE : List Bool) : FloorRun :=
  let division := unsigned numeratorMSB denominatorLE
  let rounded := adjust negative division.quotient division.remainder
  { rounded with scans := division.scans + rounded.scans }

/-- Executable sign-magnitude data path without instrumentation counters. -/
def floorBits (negative : Bool) (numeratorMSB denominatorLE : List Bool) : Bool × List Bool :=
  let division := unsignedBits numeratorMSB denominatorLE
  adjustBits negative division.1 division.2

theorem floorBits_eq (negative : Bool) (numeratorMSB denominatorLE : List Bool) :
    let run := floorDivide negative numeratorMSB denominatorLE
    floorBits negative numeratorMSB denominatorLE = (run.negative, run.magnitude) := rfl

theorem floorDivide_value (negative : Bool) (numeratorMSB denominatorLE : List Bool)
    (hD : 0 < value denominatorLE) :
    (floorDivide negative numeratorMSB denominatorLE).value =
      ⌊(if negative then -(valueMSB numeratorMSB : ℚ) else (valueMSB numeratorMSB : ℚ)) /
        (value denominatorLE : ℚ)⌋ := by
  let division := unsigned numeratorMSB denominatorLE
  obtain ⟨hQ, hR, _, _, _⟩ := unsigned_spec numeratorMSB denominatorLE hD
  obtain ⟨hneg, hmag, _, _⟩ := adjust_spec negative division.quotient division.remainder
  change (adjust negative division.quotient division.remainder).value = _
  change value division.quotient = _ at hQ
  change value division.remainder = _ at hR
  unfold FloorRun.value
  rw [hneg, hmag, hQ, hR]
  apply floor_of_euclidean negative _ _ _ _ hD
  · symm
    simpa only [Nat.mul_comm] using Nat.div_add_mod
      (valueMSB numeratorMSB) (value denominatorLE)
  · exact Nat.mod_lt _ hD

theorem floorBits_value (negative : Bool) (numeratorMSB denominatorLE : List Bool)
    (hD : 0 < value denominatorLE) :
    let out := floorBits negative numeratorMSB denominatorLE
    (if out.1 then -(value out.2 : ℤ) else (value out.2 : ℤ)) =
      ⌊(if negative then -(valueMSB numeratorMSB : ℚ) else (valueMSB numeratorMSB : ℚ)) /
        (value denominatorLE : ℚ)⌋ := by
  dsimp only
  rw [floorBits_eq]
  exact floorDivide_value negative numeratorMSB denominatorLE hD

/-- Include the full remainder scan and result write. A possible high
overflow bit uses one extra visit. -/
theorem floorDivide_scan_spec (negative : Bool) (numeratorMSB denominatorLE : List Bool)
    (hD : 0 < value denominatorLE) :
    let out := floorDivide negative numeratorMSB denominatorLE
    let P := numeratorMSB.length
    let D := denominatorLE.length
    out.scans = 2*D+1 + P*(2*(D+1)+5) + (D + out.magnitude.length + 1) ∧
      out.scans ≤ 2*D+1 + P*(2*(D+1)+5) + (D+P+2) := by
  dsimp only
  let division := unsigned numeratorMSB denominatorLE
  obtain ⟨_, _, hQ, hR, hscans⟩ := unsigned_spec numeratorMSB denominatorLE hD
  change division.quotient.length = _ at hQ
  change division.remainder.length = _ at hR
  change division.scans = _ at hscans
  obtain ⟨_, _, ha, hb⟩ := adjust_spec negative division.quotient division.remainder
  change division.scans + (adjust negative division.quotient division.remainder).scans = _ ∧
    division.scans + (adjust negative division.quotient division.remainder).scans ≤ _
  rw [hscans]
  constructor
  · rw [ha, hR]
    rfl
  · rw [hQ, hR] at hb
    exact Nat.add_le_add_left hb _

theorem floorDivide_scans (negative : Bool) (numeratorMSB denominatorLE : List Bool)
    (hD : 0 < value denominatorLE) :
    let P := numeratorMSB.length
    let D := denominatorLE.length
    (floorDivide negative numeratorMSB denominatorLE).scans ≤
      2*D+1 + P*(2*(D+1)+5) + (D+P+2) :=
  (floorDivide_scan_spec negative numeratorMSB denominatorLE hD).2

#print axioms nonzeroScan_spec
#print axioms ripple_spec
#print axioms adjust_spec
#print axioms floor_of_euclidean
#print axioms floorBits_eq
#print axioms floorDivide_value
#print axioms floorBits_value
#print axioms floorDivide_scan_spec
#print axioms floorDivide_scans

end CoconutDecember.PEJ3SignedFloor
