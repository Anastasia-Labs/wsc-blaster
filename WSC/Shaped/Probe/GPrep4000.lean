-- ⚠️ SUPERSEDED BYTECODE. This module targets a wsc-poc revision PREDATING main @ 2306678 (PR #112). Its measurements are kept as a record; do NOT quote them as statements about the current production validators. See `docs/RESULTS.md` §7.
/- Z2 prep-ceiling probe: SHAPED global prep at budget 4000. -/
import WSC.Shaped.GlobalShaped
import Blaster
set_option maxHeartbeats 0
namespace WSC
#prep_uplc appliedGlobalShaped4000 programmableLogicGlobal1600 globalShapedInputs 4000
end WSC
