import PEJ5DeployedWindow
import PET1T2PaperSimulation
import T5DriverReduction

/-!
# Fixed-window consequences of the installed row program

145-page manuscript, §§4–6 and J.6.  The runtime inputs to the uniform
decision machine are a raw word and an independent binary deadline.
The language inclusions instead charge for evaluating the fixed deadline
polynomial on the word length.  Both use the same construction of the host.
-/

namespace CoconutDecember.PaperWindowClosure

open Polynomial PET2Polytime PEJ5WindowMachineTime T5UniformSingleTape
open PET1T2PaperSimulation (PaperGeom PaperGeomPoly)

attribute [local instance] T5DriverReduction.Program.eqA T5DriverReduction.Program.finA
  T5DriverReduction.Program.finX T5DriverReduction.Program.finS

/-- The alphabet, states, layout and cost are fixed before either input.
Only the invariant witnessing the execution varies with the window. -/
theorem construction (eps : ℚ) : T5DriverReduction.Construction eps := by
  intro d l net cfg ok
  obtain ⟨e, he, ha, hk, valid, hd, _, _⟩ := ok
  obtain ⟨A, X, S, eqA, finA, finX, finS, r, c, free, rows⟩ :=
    PEJ5DeployedWindow.Circuit.construction cfg valid hk ha (by rw [e]; exact he) hd
  exact ⟨@T5DriverReduction.Program.mk A X S eqA finA finX finS r c, free, rows⟩

variable {eps : ℚ} {d l : ℕ} {net : Fin l → I4.LayerWeights d}

/-- Recover the original continuation contract for the very same program.
The 40 extra units pay for the loop around the installed row code. -/
theorem replay_continuations (cfg : Recognizer net) (ok : Admissible cfg eps) :
    ∃ p : T5DriverReduction.Program, T5DriverReduction.Realizes cfg p ∧
      ∀ w H,
        let r := p.layout
        Replay.Continuations cfg w r.slots r.event r.out r.initial r.caches r.order
          (Sum.inl (0 : Fin 6) : Schedule145.Driver.Loop p.X) r.loop (40 + p.cost) H := by
  obtain ⟨p, free, rows⟩ := construction eps cfg ok
  refine ⟨p, ⟨free, rows⟩, ?_⟩
  intro w H
  obtain ⟨inv, run⟩ := rows w H
  obtain ⟨path, start, moves, done⟩ :=
    Schedule145.Driver.continuations cfg p.layout w H inv ok.2.2.2.2.1 free run
  rw [T5DriverReduction.same_answer cfg ok.2.2.2.2.1] at done
  exact ⟨path, start, moves, done⟩

/-- Theorem 5, with the two multitape clocks and the cleaned single-tape
answer.  The bit clock and the eighth-power bound refer to the same host.
The first observation is at EOS and the last at EOS + H, inclusively. -/
theorem theorem5_timed (cfg : Recognizer net) (ok : Admissible cfg eps) :
    ∃ (R : Host) (c : ℕ), BitRuns cfg R c ∧ EighthRuns cfg R (eighthFactor cfg.a c) ∧
      ∃ (q k : ℕ) (M : PEFixedMachine.Machine (Fin q) (Fin k)) (b : ℕ), WellFormed M ∧
        ∀ (w : List Bool) (H : ℕ),
          ∃ m ≤ b * ((w.length + 2)^Schedule145.exponent cfg.encoding + H)^16,
            CleanHalt M (pairWord w H) m (windowBit cfg w H) ∧
              (windowBit cfg w H = true ↔ ∃ s ≤ H, Observed cfg w s) := by
  obtain ⟨p, free, rows⟩ := construction eps cfg ok
  have bits := T5DriverReduction.bit_runs cfg p.layout ok.2.2.2.2.1 ok.2.2.1 free rows
  have eight := eighth_runs cfg _ _ bits
  obtain ⟨q, k, M, b, wf, run⟩ := single_of_eighth cfg _ _ eight
  refine ⟨_, _, bits, eight, q, k, M, b, wf, ?_⟩
  intro w H
  obtain ⟨m, bound, halt⟩ := run w H
  exact ⟨m, bound, halt, windowBit_iff cfg w H⟩

/-- The uniform single-tape interface for either positional encoding. -/
theorem theorem5 (cfg : Recognizer net) (ok : Admissible cfg eps) :
    UniformDecision cfg :=
  T5DriverReduction.theorem5_of_construction (construction eps) cfg ok

/-- Theorem 2 at fixed positive rational epsilon.  Use the paper's head
and guard restrictions for the forward witness and forget them only on
entry to the more general evaluator. -/
theorem theorem2_inclusions (eps : ℚ) (he : 0 < eps) (p : ℝ[X])
    (hp : PositiveTail (realTime p)) (L : Language) :
    (Time1 (realTime p) L → PaperGeom eps (realTime p) L) ∧
    (PaperGeom eps (realTime p) L → Time1 (singleTime (realTime p)) L) :=
  ⟨PET1T2PaperSimulation.time1_subset_geom eps he p hp, fun h =>
    T5DriverReduction.geometric_reverse (construction eps) hp
      (PET1T2PaperSimulation.to_geom h)⟩

theorem paperGeomPoly_eq_P (eps : ℚ) (he : 0 < eps) : PaperGeomPoly eps = P := by
  funext L
  apply propext
  refine ⟨fun h => ?_, PET1T2PaperSimulation.P_subset_geom eps he⟩
  rw [← T5DriverReduction.theorem2_of_construction he (construction eps)]
  exact PET1T2PaperSimulation.to_geomPoly h

/-- Theorem 4, upper inclusion, with h(n) = t(n) + (n+1)^8.
The admissibility of the NoPE witness already includes positivity of eps. -/
theorem theorem4_reverse {t : ℕ → ℝ} (ht : PositiveTail t) {L : Language}
    (h : NoPE eps (augmented t) L) : Time1 (fun n => (augmented t n)^16) L :=
  T5DriverReduction.nope_reverse (construction eps) ht h

theorem nopePoly_subset_P {L : Language} (h : NoPEPoly eps L) : P L :=
  T5DriverReduction.nope_poly_reverse (construction eps) h

end CoconutDecember.PaperWindowClosure
