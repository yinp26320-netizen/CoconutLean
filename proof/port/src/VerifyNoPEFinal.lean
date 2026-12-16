import GenericFinishV3
import Coconut.T7StandardFirst

open Coconut Coconut.NoPEFamily145 Coconut.NoPEInstalledFamily145
set_option maxRecDepth 45000
set_option maxHeartbeats 3000000
set_option quotPrecheck false
set_option pp.maxSteps 300

-- These two applications are checked without any Inputs/Reads/
-- Measured/LocalReads/Completes assumption in their context.
#check (uniform (Coconut.NoPEInstalledFamily145.spec Coconut.NoPEInstalledFamily145.pair 2 0) (installed_implementation 2 0 (by decide)))
#check (raw_result (Coconut.NoPEInstalledFamily145.spec Coconut.NoPEInstalledFamily145.pair 2 0) (installed_implementation 2 0 (by decide)))
#print axioms Coconut.NoPEInstalledFamily145.installed_implementation
#print axioms Coconut.NoPEFamily145.uniform
#print axioms Coconut.NoPEFamily145.raw_result
#print axioms Coconut.T7StandardFirst.theorem7_nope
