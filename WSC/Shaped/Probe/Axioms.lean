-- ⚠️ PRE-#112 (PARTIAL): part of this module is about wsc-poc bytecode SUPERSEDED by PR #112 (main @ 2306678). Read `docs/RESULTS.md` §7 for the split before quoting anything here.
/- Z2: what do the shaped theorems actually rest on? -/
import WSC.Props.Shaped.P4Shaped
import WSC.Props.Shaped.P4ShapedIdx
import WSC.Props.Shaped.P5Shaped
import WSC.Props.P3_Base
#print axioms WSC.P3_base_requires_global_or_seize
#print axioms WSC.P4a_shaped_mint_runs_minting_logic
#print axioms WSC.P4_burn_only_shaped
#print axioms WSC.P4a_shapedIdx_mint_runs_minting_logic
#print axioms WSC.P5_shaped_indexed
#print axioms WSC.P5_shaped_exists
#print axioms WSC.P5_shaped_groundtruth
#print axioms WSC.P5.nthFrom_mem
#print axioms WSC.P5ShapedWitness.exec_accepts_at_1600
#print axioms WSC.P5ShapedWitness.K_is_1541
#print axioms WSC.P4ShapedWitness.exec_rejects_positive_mint
