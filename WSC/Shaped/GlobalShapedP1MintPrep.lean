-- ✅ CURRENT: prepped from wsc-poc main @ 2306678 (PR #112), which widened the transfer redeemer to five fields. Re-run green against that bytecode. See `docs/RESULTS.md` §7.
/-
WSC/Shaped/GlobalShapedP1MintPrep.lean — the SHAPED `#prep_uplc` over **SHAPE
T2** (SHAPE T1 plus a nonzero symbolic mint of unconstrained sign, `Member`
proof) at CEK step budget **4400**.  See
WSC/Shaped/GlobalShapedP1Prep.lean for the budget justification.
-/
import WSC.Shaped.GlobalShapedP1
import WSC.Prep.GlobalImport
import Blaster

set_option maxHeartbeats 0

namespace WSC

#prep_uplc appliedGlobalShapedT2 programmableLogicGlobal1600 p1ShapedMintInputs 4400

end WSC
