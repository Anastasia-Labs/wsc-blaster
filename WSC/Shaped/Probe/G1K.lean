-- ⚠️ SUPERSEDED BYTECODE. This module targets a wsc-poc revision PREDATING main @ 2306678 (PR #112). Its measurements are kept as a record; do NOT quote them as statements about the current production validators. See `docs/RESULTS.md` §7.
/- Z2 exploration probe: exact CEK step count K of the concrete SHAPE G1 instance. -/
import WSC.Shaped.Probe.G1Witness
import Blaster

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace WSC.Z2Probe.G1K


open PlutusCore.ByteString (ByteString)

def isHalt : PlutusCore.UPLC.CekMachine.State → Bool
  | .Halt _ => true
  | _ => false

/-- Smallest `n` in `[lo, hi]` at which the run halts (binary search). -/
partial def findK (lo hi : Nat) : Nat :=
  if lo >= hi then hi
  else
    let mid := (lo + hi) / 2
    if isHalt (PlutusCore.UPLC.CekMachine.cekExecuteProgram programmableLogicGlobal1600.script
                 (WSC.globalInputs1600 (ByteString.mk "PARAMS") WSC.Z2Probe.G1W.ctx) mid)
    then findK lo mid else findK (mid + 1) hi

#eval findK 600 1600

end WSC.Z2Probe.G1K
