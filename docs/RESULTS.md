# RESULTS — what is proved, and how much of it the bytecode carries

Companion documents: [`METHOD.md`](METHOD.md) is how the machinery works,
[`LIMITATIONS.md`](LIMITATIONS.md) is what none of this establishes. Every number below is
at wsc-poc `main` @ **`2306678`** (PR #112).

---

## 1. Per-property status

All six are **PROVED at UPLC against the production bytecode**, over the **re-cut** shapes.
Pre-re-cut theorems are retained in the tree, still `✅ Valid`, but they range over classes
proved empty and **must not be quoted** — this includes `P4_local_noEscape_shapedIdx`
(SHAPE L2), superseded by `P4_local_noEscape_RIdx` (SHAPE L2R).

| # | Status | Theorem(s) | Budget / shape | Witness K | Realizability |
|---|---|---|---|---|---|
| **P1** | PROVED, **path A and path C** (B reached, not isolable) | `P1R_T1/T2/T6/T7/T8` (`P1ShapedR.lean`); `P1BC_T3R`, `P1BC_T4R` (`P1ShapedBC.lean`) | 4400 / T1R, T2R, T6R, T7R, T8R, T3R, T4R | 2343 / 2567 / 2777 / 2567 / 2288 / 1936 + 2228 / 2696 — all pinned two-sided | `t1R…t8R_realizable`, `t3R_realizable`, `t3R_realizable_pathC`, `t4R_realizable` |
| **P2** | PROVED — P2b unchanged; **P2a restated** for #112's ada top-up | `P2a_R_structure`, `P2b_R_containment`, `P2a_R_ada_only_tops_up` (`P2ShapedR.lean`) | 3800 / S1R | 2301 (accept) / 2412 | `s1r_realizable(Exact)` |
| **P2b, generalized** | PROVED over values and a mint field carrying **two token names**, which removes the "one token name" caveat the P2 row used to carry | `P2b_R2_containment` (`P2ShapedR2.lean`) | 3800 / **S1R2** | 2739 (accept) / 2738 | `ctxResidual2_realizable` |
| **P3** | PROVED, **shaped** (regressed at #112) | `P3_base_requires_global_or_seize_run_B1RG` / `_B1RS` (`P3_BaseRun.lean`), `P3_B1W_run` (`P3_BaseWdrl.lean`) | 600 / B1RG, B1RS, B1W | golden 194 | `b1RG_realizable`, `b1RS_realizable`, `b1W_realizable` |
| **P4** | PROVED, all four arms | `P4_disjunction_at_{L1R,DT1R,DS1R}`, `P4_burnonly_arm_R`, `P4_local_noEscape_RIdx` | 900 / M1R, M2R; 2500 / L1R, L2R, DT1R, DS1R | 784 / 784 / 1681 / 1681 / 1257 / 1466 | `m1r,m2r,l1r,dt1r,ds1r_realizable`; L2R via `L2RWitness.ctx_realizable` |
| **P4a** | PROVED | `P4a_R_*`, `P4a_RIdx_*`, `P4a_local_R` | as P4 | as P4 | as P4 |
| **P5** | PROVED | `P5R_shaped_indexed/_exists/_groundtruth` (`P5ShapedR.lean`) | 1600 / G1R | 1402 | `g1R_realizable` |
| **P6** | PROVED | `P6R_shaped_member_adds_to_requirement`, `_mint_stays_at_base`, `_noBaseInputs` | 3300 / G6R | 2196 | `g6R_realizable` |

**All 16 re-cut shapes meet the full four-point bar** — T1R, T2R, T3R, T4R, T6R, T7R, T8R,
G1R, G6R, M1R, M2R, L1R, L2R, DT1R, DS1R, S1R. There is no 2/4 or 3/4 row.

**Scope caveats per property are in [`../README.md`](../README.md) and are binding.** Two
of them are worth restating with their evidence here, because they are the ones a reader is
most likely to over-read.

**T8R makes PR #112's new index EARN its theorem.** SHAPE T8R is the only shape reaching
the line #112 was written to add (`ownerWdrlIdxs`). Its witness is accepted by the real
compiled `programmableLogicGlobal` through the *same* applied term `P1R_T8` quantifies over
— sameness proved twice by `rfl`, at class level (`p1SOwnInputs_eq_globalInputs`, every
leaf assignment) and at point level (`ctxSOwn_is_the_exec_argument`) — at **K = 2288 pinned
two-sided, 55 steps BELOW T1R's 2343** at otherwise identical leaves, i.e. the indexed owner
lookup is cheaper than the signature check beside it despite one more withdrawal entry. Two
rejecting siblings differ from the accepted witness in the **single** leaf `sOwn`, are both
`validRewardingContext` **and** `redeemersExactAllPlutus`, and are refused by the real
bytecode: `exec_rejects_T8R_misindexed_owner` and `…_unwitnessed_owner`. The first is the
sharp one — its owner's stake script *is* invoked, at withdrawal entry 1, while the redeemer
names entry 2, which is exactly what the pre-#112 membership scan accepted.

**L2R strictly strengthens L1R, at a price.** SHAPE L2R is L1R with the `Local` arm's
registration reference-input index left symbolic, and **definitionally contains** L1R
(`localRCtxIdx_at_one`, by `rfl`). ~~Two riders travel with any citation of
`P4_local_noEscape_RIdx`: the headline is *derived* from `P4_local_RIdx_negative_control`
(`✅ Valid` at a 300 s cap) via `halt_not_error`, because the direct goal is
`⚠️ Undetermined`; and **C1 at L2R is `⚠️ Undetermined` and is not asserted**.~~
**BOTH RIDERS ARE NOW RETIRED** — see §1.1 immediately below. The derivation via
`halt_not_error` remains in the tree and remains strictly stronger (`isSuccessful` and
`isUnsuccessful` are `True` on disjoint `State` constructors), but the direct statements
are now proved as well, so a reviewer no longer has to follow the indirection. The
loosened index is demonstrably live: `L2RWitness.ctxIdx0` at `regIdx = 0` is ledger-valid,
redeemer-covered, satisfies `noEscape`, and is **rejected** by the real bytecode.

### 1.1 Two obligations closed by a pinned Z3 random seed

`WSC/Props/Shaped/P4LocalShapedRDirect.lean` proves, as real `theorem`s closed by the
`blaster` **tactic** (so an `⚠️ Undetermined` hard-fails the build rather than warning):

| theorem | statement | at the default seed |
|---|---|---|
| `L2R_noEscape_direct` | SHAPE L2R's `noEscape` headline, **directly** | `⚠️ Undetermined` @ 300 s |
| `L2R_C1_direct` | C1 at L2R — an accepted `Local` mint runs the minting-logic script | `⚠️ Undetermined` @ 300 s |

The **only** difference from `WSC/Shaped/Probe/L2RProbe.lean` is `(random-seed: 7)`. Both
are shipped with `L2R_vacuity_seed7` and `L2R_tightness_seed7`, `✅ Expected Falsified` at
the same seed — mandatory, because a `Valid` is an `unsat` on the negated goal and an
inconsistent encoding would produce one too. Hit rates over `smt.random-seed` 0–99 driven
at the dumped query: **94/100** for C1, **56/100** for the headline; Z3's default seed is 0
and is in the failing set for both. Rules for using this — in particular **never set a seed
globally**, since seed 17 was measured *breaking* a currently-passing proof — are in
[`METHOD.md`](METHOD.md) §2.3.

### 1.2 P3 and P4a, over the UNSHAPED preps, at literal redeemer indices

A **second and incomparable** class family, landed alongside the shaped results, never
instead of them. No prep shape at all: these run against `WSC.appliedBase` @ 600 and
`WSC.appliedMinting900` @ 900 — the same unshaped terms recorded elsewhere as
`⚠️ Undetermined` — under one hypothesis pinning the redeemer's index to a **literal**.
Every list length in the context, and all five dimensions `Coverage.family_invariants`
freezes, stay symbolic. Neither the `validSpendingContext` nor the `validMintingContext`
hypothesis is assumed, so these are strictly stronger than the corresponding shaped
statements on that axis.

| theorem(s) | module | prep | rungs | measured |
|---|---|---|---|---|
| `P3_idx_T0` | `WSC/Props/P3_BaseIdx.lean` | `appliedBase` @ 600, **unshaped** | index 0, constructor tag **symbolic** — **both redeemer arms in one theorem** | ✅ Valid, 1.8 s |
| `P3_idx_gm1/g0/g1/g2/g3/g5/g10`, `P3_idx_s0` | same | same | i = −1, 0, 1, 2, 3, 5, 10; seize arm at 0 | ✅ Valid, 1.6–2.5 s each |
| `P3_idx_g15` | `WSC/Props/P3_BaseIdx15.lean` | same | i = 15, the top rung | ✅ Valid, 88 s |
| `P4a_idx_burn0/burn1/burn10` | `WSC/Props/P4_MintingIdx.lean` | `appliedMinting900` @ 900, **unshaped** | `BurnOnly` i = 0, 1, 10 | ✅ Valid, 1.0–2.3 s each |

**`P4a_idx_burn0` retires the headline `⚠️ Undetermined` of this project.**
`P4a_mint_runs_minting_logic` (`WSC/Props/P4_Minting.lean`) is the obligation that
returned three identical no-verdicts at 296 s, 1,748 s and 3,208 s of Z3, and that
[`METHOD.md`](METHOD.md) §2 used as its motivating example for prep-shaping. The same
obligation, same prep, same budget, closes in 1.9 s at a literal burn index. METHOD.md §2
now says so plainly rather than substituting a different example.

Every rung ships with a vacuity probe (`✅ Expected Falsified` — accepting contexts of the
class exist inside the budget) and with **witness-membership lemmas** proved by
`native_decide`: the library's own certified accepting contexts — `P3Witness.ctx` and
`ctxS` (ledger-valid, Conway-redeemer-exact, K = 194 pinned two-sided) and `P4Witness.ctx`
(the `mint.burnonly` golden, K = 784) — are **inside** these classes, so each rung
inherits the existing four-point-bar evidence instead of needing new witnesses.

**Do not read this as "P3 is unshaped again".** It is not. The `Data`-skeleton residual is
*traded* for a one-dimensional, ledger-expressible redeemer-index residual. The trade, the
measured wall (i = 20 is `⚠️ Undetermined` at 600 s; `BurnOnly 25` at 900 s) and the proof
that the ladder cannot be collapsed are in [`LIMITATIONS.md`](LIMITATIONS.md) §1.1.

---

## 2. Composition — the accounting that matters

Four `LeafSet` terms exist. They are not interchangeable, and the table is the whole point.

| term | class | class empty? | bytecode leaf | acceptance hypothesis used? | open leaf hyps | project axioms at the top |
|---|---|---|---|---|---|---|
| `ShapeRealizability.t1VacuousLeaves` | SHAPE T1 (pre-re-cut) | **PROVED EMPTY** | `absurd` | — | — | worth nothing; `t1_no_honest_step` proves no step can fire |
| `Composition.containedLeaves` | `ContainedTx` (inert accounting) | no | **none** | **NO** — 5 linter warnings say so | 0 | **25** |
| `RealizableLeaves.realizableLeavesNS` | `T1RShapeNS` (re-cut, realizable) | **no — certified inhabitant** | `p1` = `WSC.P1R_T1` | **YES** | **0** | **28** = 25 + 3 |
| `RealizableLeaves.realizableLeavesS1R` | `S1RShape` (re-cut, realizable) | **no — 2 of 3 conjuncts certified** | `p2` = `WSC.P2b_R_containment` | **YES** | **0** | **28** = 25 + 3 |

### The ratio, not the count

| composed result | class | `p1` | `p2` | `p4` | `nopre` |
|---|---|---|---|---|---|
| `containment_on_realizable_class` | `T1RShapeNS` (transfer) | **BYTECODE** — `WSC.P1R_T1`, `programmableLogicGlobal` @ 4400, acceptance hypothesis **used** | shape + ledger rule | shape | shape |
| `containment_on_seize_class` | `S1RShape` (seize) | shape + ledger rule | **BYTECODE** — `WSC.P2b_R_containment`, `programmableSeize` @ 3800, acceptance hypothesis **used** | shape | shape |

**One of four leaves is the bytecode on each side; three of four are the shape.** Closing
the last leaf hypothesis cost **zero axioms** — the axiom set of the hypothesis-free result
is *set-equal* to that of the earlier result that assumed `p2`. It removed an assumption by
**restricting the class**, not by proving more about the code. **Quoting "N = 0" without
this table is an overclaim**, and both module docstrings and `WSC.lean`'s stanza say so.

### How the shape leaves are discharged — a real ledger argument, not hand-waving

`NoSeizeWdrl hp ctx := credentialInWithdrawals hp.seizeLogicCred …txInfoWdrl = false` makes
the `p2` leaf's *hypotheses contradictory* through `validScriptInfo`'s `RewardingScript`
clause (`CardanoLedgerApi/V3/Contexts.lean`, transcribing Conway rewarding `scriptsNeeded`,
`Alonzo/UTxO.hs:375-384`): a rewarding script runs only for a credential the transaction
actually withdraws at. `WSC.NodeAcceptsSeize` is bound as `_hacc`, and `p2_of_noSeizeWdrl`
carries **no `sorryAx` and no `native_decide`** — machine-checkable evidence that no
seize-validator result is reachable from it. `NoGlobalWdrl` / `p1_of_noGlobalWdrl` is the
mirror image on the seize side.

### Three restrictions that must travel with the "N = 0"

* `T1RShapeNS` is strictly **smaller** than `T1RShape` — it excludes transfers whose second
  script withdrawal *is* the seize script. That exclusion is the entire content of
  "discharged by the shape".
* `S1RShape`'s `SeizeWithinBudget` conjunct is about the **opaque** `WSC.nodeStepsSeize` and
  therefore **cannot be checked at the witness**. The class is certified inhabited for two
  of its three conjuncts, and the module says so rather than asserting inhabitation of the
  full class.
* `S1RShape`'s `mlCS = key` / `mCS = key` conjuncts restrict to the **seized** policy.
  `P2b_R_containment` is about that policy alone while `LeafSet.p2` demands containment for
  *every* policy; without those conjuncts `p2` is **false** on seize acceptance alone, for
  a positive mint of a non-seized policy sent off-base. Nothing the seize validator checks
  constrains another policy's mint — that is `p4`'s job.

### And one restriction on the reduction itself

`top_claim` carries a hypothesis `WdrlPairShaped Shape`: *every transaction of the class has
a two-entry, both-script withdrawal map.* PR #112 made the base validator index into
`txInfoWdrl` instead of scanning it, and a symbolic index into a symbolic-**length** list
does not close. Both composed classes satisfy the hypothesis by `rfl`, so nothing was lost
at the instantiation — but the reduction is narrower than it was, and the narrowing is in
the type.

**The honest limit on "non-empty":** `WSC.OnChain` is an opaque axiom, so no term in this
library can prove any concrete context genuinely on-chain, and `HonestTx` requires that. For
SHAPE T1 emptiness is a *theorem*; for the re-cut shapes there is no emptiness proof and the
one obstruction that emptied their predecessors is machine-checked absent. That is weaker
than "provably inhabited on-chain", and the difference must not be elided.

---

## 3. Dispatch paths — P1's containment, after the re-cut

`poutputsContainExpectedValueAtCred` has three dispatch paths, and each must independently
imply the aggregate bound.

| path | what it is | status at UPLC over a node-realizable class |
|---|---|---|
| **A** — single-asset accumulate-scan | taken iff the expected value is one currency symbol with one token name | **PROVED**: `P1R_T1/T2/T6/T7/T8` over SHAPES T1R/T2R/T6R/T7R/T8R |
| **B** — wholesale `Data` equality | at the first mini-ledger output, `equalsData` of its non-ada map against the expected map | **REACHED, NOT ISOLABLE BY SEMANTICS.** On ledger-valid contexts with node-representable quantities **B ⟹ C**, so no accept/reject test can distinguish them — B is a pure performance fast path. Its condition is evaluated in ground-truth vocabulary (`T3R_pathB_condition`) and its execution separated by cost: `K_T3R_B_is_1936` vs `K_T3R_C_is_2228`, both two-sided, over two contexts differing in one integer leaf by one. The one known separator is a `punionValue` overflow inside `accumulateOutputsAtCred`, which CLAB's `validTxOutValue` permits and a node's 64-bit CDDL bound does not; it is recorded in `P1ShapedBC.lean`'s header and deliberately not exploited |
| **C** — CIP-153 builtin `pvalueContains` | reached when B's equality fails, or when no mini-ledger output is found | **PROVED EXECUTED AND TRUE** at `P1BCShapedWitness.ctxC` (`T3R_pathC_is_taken`), by a two-witness argument assuming nothing about the validator beyond "the expected value does not read `txInfoOutputs`" and `pvalueContains`'s own specification |

Plus: `T3R_not_path_A` **proves** the SHAPE-T3R runs are on the B/C arm — two rejections,
one short on `tn0` with `tn1` whole and its mirror, which no single-asset scan can both
produce. And the INPUT side is closed by SHAPE T4R: `P1BC_T4R` is P1 with `inAtBase`
produced by `pvalueFromCred`'s **phase 3** builtin accumulation (`punValueData` /
`punionValue` / `pinsertCoin` / `pvalueData`) rather than phase 2's positional ada-drop.

**How to quote this:** *"2 of 3 dispatch paths verified at UPLC over realizable classes with
certified witnesses (A and C); the third (B) is reached and measured but is semantically
subsumed by C, so no theorem can separate it."* Anything stronger is an overclaim.

---

## 4. Bridges and budgets

* `WSC/ShapeBridge.lean` proves the bridge for **16** shapes, all at `exec` level by
  kernel-checked `rfl` (no `sorryAx`; `inputs_M1` depends on **no axioms at all**). **None
  of those 16 is consumed by anything** — they are all at pre-re-cut shapes.
* **Two bridges ARE consumed:** `exec_T1R`/`bridge_T1R` and `exec_S1R`/`bridge_S1R`, the
  latter applied in `p2_on_S1RShape`. Both `exec_*` are kernel-checked `rfl` with **0
  axioms**; both `bridge_*` are `blaster`, `✅ Valid`, 0 project axioms. The other re-cut
  shapes have no `ShapeBridge` entry; writing them is mechanical, consuming them is not.
* **Budget bridges: 3 of 7 published instantiations are exercised.** `LR_BUDGET_base` at
  `K_base = 600` (in `p3_lifted`); `LR_BUDGET_global` at `K_global = 4400` (in
  `shapedGlobalContainment_T1R`), whose non-vacuity side condition is *discharged* by
  `NonVacuity.globalNonVacuous_at_4400` (`native_decide` on the real CEK), not assumed; and
  `LR_BUDGET_seize` at `K_seize = 3800` (in `p2_on_S1RShape`). **`LR_BUDGET_minting` is
  applied by nothing.**

---

## 5. Axiom sets, per theorem

Counting convention: the names `#print axioms` prints, **minus** the six that are not
project axioms (`propext`, `sorryAx`, `Classical.choice`, `Lean.ofReduceBool`,
`Lean.trustCompiler`, `Quot.sound`). Every row below was re-measured **by name** from a
clean-room build log with a parser that reads across newlines and handles both output
forms; the one exception is flagged in the table itself.

| theorem | project axioms | flags |
|---|---|---|
| `RealizableLeaves.containment_on_realizable_class` | **28**, **no leaf hypothesis** | `sorryAx`, `native_decide` |
| `RealizableLeaves.containment_on_seize_class` | **28**, **no leaf hypothesis** | `sorryAx`, `native_decide` |
| `RealizableLeaves.no_tokens_outside_mini_ledger_on_{realizable,seize}_class` | 28 each, identical sets | |
| `Composition.containment_on_contained_class` / `no_escape_on_contained_class` / `top_claim` | **25** | |
| `Composition.containedLeaves` | 11 | **no `sorryAx`, no `native_decide`, no `blaster` verdict** — exactly how you can tell no bytecode result is used |
| `RealizableLeaves.realizableLeavesNS` | 12 | |
| `RealizableLeaves.realizableLeavesS1R` | 13 | |
| `RealizableLeaves.p2_of_noSeizeWdrl` / `p1_of_noGlobalWdrl` (the closed shape leaves) | 7 each | **no `sorryAx`, no `native_decide`** — no bytecode result is reachable |
| `RealizableLeaves.p2_on_S1RShape` (bytecode leaf, seize) | 10 | |
| `RealizableLeaves.shapedGlobalContainment_T1RNS` (bytecode leaf, transfer) | 7 | |
| `RealizableLeaves.exec_T1R`, `exec_S1R` | **0 — kernel-checked `rfl`** | |
| `RealizableLeaves.realizable_inhabitant`, `_NS`, `_S1R` | **0** — the classes are non-empty and node-realizable **on no assumption** | |
| `Coverage.not_covers_at_T1R_size`, `_size'`, `_with_three_reference_inputs` | **0 — no project axiom, no `sorryAx`** | `native_decide` |
| `Coverage.family_invariants`, `ctxOk_in_family`, `wdrl_range_char`, `wdrlPair_char` | **0** | no solver |
| `P1R_T1/T2/T6/T7`, `P5R_shaped_indexed/_exists`, `P6R_*`, `P4*_R*`, `P2a_R_*`, `P2b_R_containment` | **0** | `sorryAx` |
| `P5R_shaped_groundtruth` | 3 — `Deployed`, `OnChain`, `TS3` per its own module docstring. ⚠ **This one is not printed by a `#print axioms` line in the build**, so unlike every other row it is not measured from the log; add the line before quoting it | |
| `NonVacuity.*`, every concrete CEK witness (`K_T1R_is_2343`, `K_is_784`, …) | **0** | `native_decide` |

**The measured set differences** — the single most informative pair of numbers here:

```
axioms(containment_on_realizable_class) ∖ axioms(containment_on_contained_class)
      =  {WSC.LR_BUDGET_global, WSC.TS3, WSC.LR_CTX}
axioms(containment_on_seize_class)      ∖ axioms(containment_on_contained_class)
      =  {WSC.LR_BUDGET_seize, WSC.nodeStepsSeize, WSC.LR_CTX}
```

The three-axiom delta is the price of making the bytecode load-bearing. The cheaper result
says nothing about the validators; each of the other two costs three more axioms and says
something about one validator. (An earlier revision published **26** for
`containment_on_contained_class` and a two-axiom delta. That was an enumeration error —
the list included `LR_CTX`, which `#print axioms` does not report for that theorem.
`#print axioms` is the instrument; the 28s were always right.) See
[`LIMITATIONS.md`](LIMITATIONS.md) §"Axiom census" for why 25/28 is a **floor**.

---

## 6. Build census

Clean-room, `rm -rf .lake/build` first, `lake build WSC WSC.ShapeBridge`:

| measurement | value |
|---|---|
| exit status / jobs | 0 — 446 |
| solver verdicts | **175** = **110 `✅ Valid`** + **65 `✅ Expected Falsified`** |
| `⚠️ Undetermined` / `❌` / `error:` | 0 / 0 / 0 |
| `declaration uses 'sorry'` | 20 — 19 blaster `admit` in `ShapeBridge`, 1 pre-existing in PlutusCoreBlaster's `CekMachine.lean` |
| `unused variable` | 5, all at `WSC/Composition.lean:2442-2446` |
| WSC modules elaborated | 106 |
| `axiom` declarations under `WSC/` | 45 |
| `axiom` declarations under `WSC/Prep`, `WSC/Shaped`, `WSC/Props/Shaped` | **0** |
| peak RSS | ≈ 4.35 GB, almost all in `WSC.Prep.Global1600` |

Every verdict reconciles to the source line that produced it — a totals match can be
produced by two compensating errors, a per-verdict map cannot. The recipe, including the
two grep traps that make a naive census wrong, is in [`REPRODUCE.md`](REPRODUCE.md).

CI (`.github/workflows/ci.yml`) gates the `✅ Valid` and `✅ Expected Falsified` counts
**exactly, in both directions**, plus zero `⚠️`/`❌`/`error:`, plus "the shaped layer
declares no axiom", plus the `.flat` sha256s.

---

## 7. What wsc-poc PR #112 changed, and what it cost

PR #112 ("Seize path: per-pair value delta via CIP-153 builtins, witnessed base
delegation") is a **semantic** change to three of the four validators. Everything was
re-fetched, re-hashed and re-proved from scratch rather than relabelled.

| validator | sha256 of `cborHex`, `f918ec6` → `2306678` | |
|---|---|---|
| `programmableLogicBase` | `1881821b7a2c…` → `a9e7364b519a…` | **CHANGED** — new redeemer TYPE (`BaseSpendRedeemer`), withdrawal-map scan → index |
| `programmableLogicGlobal` | `ddd6f7df4278…` → `eed62d595f56…` | **CHANGED** — `PTransferAct` gained `plgrOwnerWdrlIdxs` |
| `programmableSeize` | `289e9e8d18b8…` → `350b58d7b322…` | **CHANGED** — per-pair delta via CIP-153 builtins |
| `programmableTokenMinting` | `7274240514ff…` → `7274240514ff…` | **byte-identical** |

Five consequences a reader should know:

1. **The minting policy is a control, and it behaved like one.** Its bytecode did not
   change, and all four of its golden step counts are **unchanged to the step** even though
   the goldens' contexts, script parameters and two of the redeemers all moved underneath.
   That is the strongest single piece of evidence that the K measurement is sound.
2. **One earlier result turned out to be FALSE of the new code, and that is the system
   behaving as intended.** #112 deliberately legalises an ada top-up on the seize path's
   continuing output. P2's structure conjunct as previously stated ("every non-seized policy
   equal, ada included") is now false of production; it was restated over
   `seizeStructurePreservedAdaTopUp`, and the relaxation proved one-directional
   (`P2a_R_ada_only_tops_up`: acceptance forces `i0Ada ≤ o0Ada`). The pre-#112 P2 module was
   **deleted**, not relabelled.
3. **The keystone got harder and had to be narrowed.** P3 used to hold for every
   ledger-normalized context, with no shape at all. The indexed withdrawal lookup leaves the
   unshaped goal `⚠️ Undetermined` at a 2400 s cap. Measured boundary: withdrawal maps of
   length 1 and 2 close, length 3 returns no verdict at 900 s
   (`WSC/Shaped/Probe/P3WdrlLadder.lean`). The restriction is now visible in `top_claim`'s
   type.
4. **Everything got cheaper, which is what an optimisation PR should do** — K falls 6.5 % to
   43 %, seize most of all (−23 %, −43 %, −26 %) — with **one honest exception**: the base
   validator's K falls 208 → 194 but its ledger CPU **rises 2.0 %**. Fewer, more expensive
   steps: the new body does `dropList` plus an indexed lookup where the old one walked a
   2-entry withdrawal map. That is not evidence against #112 — **it is evidence that the
   goldens do not cover the case #112 optimises.** A golden with a large withdrawal map
   would settle it; none exists.
5. **The count of assumptions did not move** (28 under each strongest result) and neither
   did the one-quarter-code / three-quarters-narrowness ratio.
