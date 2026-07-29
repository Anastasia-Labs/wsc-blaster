-- ✅ CURRENT: prepped from wsc-poc main @ 2306678 (PR #112), which widened the transfer redeemer to five fields. Re-run green against that bytecode. See `docs/RESULTS.md` §7.
/-
WSC/Shaped/GlobalShapedRPrep.lean — the SHAPED `#prep_uplc` of the production
transfer validator over the NODE-REALIZABLE re-cut **SHAPE G1R (P5, NonMember mint-side claim)**
at CEK step budget **1600**.

The shape and the reason it exists: WSC/Shaped/GlobalShapedR.lean's header.
The budget is the one the pre-re-cut shape was stated at, so the before/after
comparison is at equal budget; the witness K is pinned in the corresponding
`Props/Shaped/*` module.
-/
import WSC.Shaped.GlobalShapedR
import WSC.Prep.GlobalImport
import Blaster

set_option maxHeartbeats 0

namespace WSC

#prep_uplc appliedGlobalShapedG1R programmableLogicGlobal1600 globalRShapedInputs 1600

end WSC
