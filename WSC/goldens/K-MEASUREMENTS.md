# K-MEASUREMENTS — true CEK step counts of the WSC golden runs

**Current at wsc-poc `main` @ `2306678` (PR #112, "Seize path: per-pair value delta
via CIP-153 builtins, witnessed base delegation").** §3's before/after deltas are
against the pre-#112 export at `f918ec6`.

**Headline.** All **13 of 13** goldens are measured, each with K pinned two-sided.
PlutusCoreBlaster `3fdd3fb` adds the missing CIP-153 builtin `ScaleValue` (flat tag
100), so the post-#112 `programmableSeize` script decodes, runs and pins K like every
other golden (§7.1). Every golden got cheaper — K falls by 6.5 % to 43 % — which is
what an optimisation PR should do, and the three seize rows are the biggest winners
(−23 %, −43 %, −26 %).

Fixing that exposed a SECOND, pre-existing defect that only the seize rows could
expose: PCB's `unValueData` and `valueData` cost entries carried
plutus-core **1.57** coefficients while the rest of its table is **1.63**, the
version wsc-poc pins. The four `programmableLogicGlobal` goldens reference both
builtins but never evaluate them on the paths their contexts take, so no golden
had ever exercised the wrong numbers. With the fix, PCB's metered CEK reproduces
the Haskell ledger `ExBudget` **exactly, to the unit, on all NINE accepting
goldens** — previously 7 of 9. §7.2 records the whole diagnosis.

---

## 1. Method (unchanged)

`K` = the minimal CEK step budget at which the run's outcome appears, which for
a halting program is exactly its step count. Measured by
`WSC/goldens/KMeasure.lean.disabled` run from a `cp -a` of PlutusCoreBlaster
(branch `cip153-value-builtins` @ `9f9ca8c`), over the fully-applied programs in
`WSC/goldens/applied/*.flat` (prod script + params + golden `ScriptContext` all
baked in as `Data` constants, so `initialState body` starts exactly the
computation the ledger ran).

Every K below is pinned **TWO-SIDED**, as required: `runSteps @ K` reaches the
terminal state and `runSteps @ K-1` does not (`Error`, i.e. budget starvation),
and `runSteps @ 10·K` is re-classified to show the outcome is stable at 10×
budget rather than an artefact of a tight budget. The runner reports all three
per golden; the raw log is quoted in §6.

## 2. The goldens, post-#112

| golden | accepts | outcome @K | **K** | @K−1 | @10K | ExBudget CPU | ExBudget mem | PCB budget = ledger? |
|---|---|---|---|---|---|---|---|---|
| programmableLogicBase.base-spend-transfer-tx | yes | Halt | **194** | Error | Halt | 4,617,501 | 10,724 | **exact** |
| programmableLogicBase.base-spend-no-global-or-seize-invoked-REJECT | no | Error | 193 | Error | Error | — | — | n/a |
| programmableTokenMinting.mint-burnonly | yes | Halt | **784** | Error | Halt | 14,213,355 | 43,421 | **exact** |
| programmableTokenMinting.mint-delegate-transfer-topup | yes | Halt | **1,257** | Error | Halt | 26,453,981 | 69,372 | **exact** |
| programmableTokenMinting.mint-local-registered-by-ref | yes | Halt | **1,681** | Error | Halt | 34,116,362 | 92,870 | **exact** |
| programmableTokenMinting.mint-local-empty-withdrawals-REJECT | no | Error | 1,627 | Error | Error | — | — | n/a |
| programmableSeize.seize-1-input | yes | Halt | **2,305** | Error | Halt | 51,415,864 | 126,764 | **exact** |
| programmableSeize.seize-2-inputs-partial-with-noise | yes | Halt | **2,905** | Error | Halt | 72,531,075 | 159,980 | **exact** |
| programmableSeize.seize-1-input-missing-residual-output-REJECT | no | Error | 1,677 | Error | Error | — | — | n/a |
| programmableLogicGlobal.transfer-nonmember-covering-node | yes | Halt | **1,453** | Error | Halt | 27,817,781 | 80,469 | **exact** |
| programmableLogicGlobal.transfer-member-single-policy | yes | Halt | **2,782** | Error | Halt | 56,258,707 | 151,501 | **exact** |
| programmableLogicGlobal.transfer-mixed-many-policies | yes | Halt | **3,441** | Error | Halt | 74,010,662 | 188,987 | **exact** |
| programmableLogicGlobal.transfer-containment-violation-REJECT | no | Error | 2,370 | Error | Error | — | — | n/a |

`PCB budget = ledger` is an independent-implementation agreement check: PCB's
budget-metered CEK run of the applied program reproduces the ledger `ExBudget`
recorded in the golden JSON **exactly, to the unit**, for all 9 accepting
goldens (the ExBudget itself comes from Haskell
`PlutusLedgerApi.V3.evaluateScriptCounting` at PV11). The seize ExBudget column
is still populated — the ledger evaluator has no trouble with `ScaleValue`; it
is only PCB that cannot read the script.

## 3. DELTA vs pre-#112 — the point of the re-measurement

Baseline = the pre-#112 table (now §9 below), measured against wsc-poc
`f918ec6`.

| golden | K before | K after | ΔK | Δ% | ExBudget CPU before → after | Δ% |
|---|---|---|---|---|---|---|
| base-spend-transfer-tx | 208 | **194** | −14 | **−6.7 %** | 4,525,794 → 4,617,501 | **+2.0 %** ⚠ |
| base-…-REJECT | 286 | **193** | −93 | **−32.5 %** | — | — |
| mint-burnonly | 784 | **784** | 0 | 0 % | 14,215,312 → 14,213,355 | −0.01 % |
| mint-delegate-transfer-topup | 1,257 | **1,257** | 0 | 0 % | 26,455,938 → 26,453,981 | −0.01 % |
| mint-local-registered-by-ref | 1,681 | **1,681** | 0 | 0 % | 34,116,362 → 34,116,362 | 0 % |
| mint-local-empty-withdrawals-REJECT | 1,627 | **1,627** | 0 | 0 % | — | — |
| seize-1-input | 3,002 | **2,305** | −697 | **−23.2 %** | 60,231,630 → 51,415,864 | **−14.6 %** |
| seize-2-inputs-partial-with-noise | 5,079 | **2,905** | −2,174 | **−42.8 %** | 105,501,594 → 72,531,075 | **−31.3 %** |
| seize-…-REJECT | 2,261 | **1,677** | −584 | **−25.8 %** | — | — |
| transfer-nonmember-covering-node | 1,554 | **1,453** | −101 | **−6.5 %** | 29,160,036 → 27,817,781 | −4.6 % |
| transfer-member-single-policy | 3,262 | **2,782** | −480 | **−14.7 %** | 62,665,145 → 56,258,707 | −10.2 % |
| transfer-mixed-many-policies | 3,726 | **3,441** | −285 | **−7.6 %** | 78,031,424 → 74,010,662 | −5.2 % |
| transfer-containment-violation-REJECT | 2,737 | **2,370** | −367 | **−13.4 %** | — | — |

Reading of the deltas, with the caveats that matter:

* **Minting is a control, and it behaves like one.** The minting bytecode is
  byte-identical across `f918ec6 → 2306678` (cborHex sha256 `7274240514ff` both
  sides) and all four minting K's are UNCHANGED to the step. This is the
  strongest evidence that the measurement is sound: the goldens' contexts,
  script parameters and two of the redeemers all changed underneath (see
  MANIFEST.md), yet a validator whose bytecode did not change did not move by a
  single step. The ~0.01 % CPU wobble on two of them comes from the ctx change,
  not the script.
* **Global falls 6.5–14.7 %**, which is the `pownerWdrlIdxs` witness replacing a
  withdrawal-map scan doing exactly what #112 says it does.
* **Seize's ledger CPU falls 14.6 % on one input and 31.3 % on two** — the
  saving grows with the number of seized pairs, consistent with a per-pair
  scan being replaced by a per-pair builtin. Its K is unknown.
* ⚠ **Base is the one place a number ROSE, and it deserves to be flagged.** K
  falls 208 → 194, but ledger CPU RISES 4,525,794 → 4,617,501 (+2.0 %). Fewer,
  more expensive steps: the new body does `dropList 6` plus an indexed lookup
  where the old one walked a 2-entry withdrawal map, and on a map this small the
  hand-rolled walk was not the bottleneck. The in-source rationale
  (`ProgrammableLogicBase.hs:713-719`) claims the win at scale, and these
  goldens have 2- and 3-entry withdrawal maps, so they are simply not where the
  claimed ~4.2M saving lives. **This is not evidence against #112 — it is
  evidence that the goldens do not cover the case #112 optimises.** A golden
  with a large withdrawal map would settle it; none exists today.
* The base REJECT's −32.5 % is not an optimisation signal: the rejecting path
  now fails at the indexed credential comparison instead of after a full scan,
  so it exits earlier.

## 4. Per-validator K for `LR-BUDGET`

Same two numbers with the same two jobs as before (conflating them is the
easiest way to publish a vacuous theorem):

* **K_novac** = MIN over accepting goldens — a prep at budget ≥ K_novac provably
  admits an accepting run, so the mandatory vacuity probe will be Falsified.
* **K_cover** = MAX over accepting goldens × margin — what `LR-BUDGET_v` must
  quantify over to cover these transaction shapes.

| validator | K_novac (witness) | K_max (accepting goldens) | K_cover ×1.5 | K_cover ×2 | change vs pre-#112 |
|---|---|---|---|---|---|
| programmableLogicBase | **194** (base-spend-transfer-tx) | 194 | 291 | 388 | 208 → 194 (−6.7 %) |
| programmableTokenMinting | **784** (mint-burnonly) | 1,681 | 2,522 | 3,362 | unchanged |
| programmableSeize | **2,305** (seize-1-input) | 2,905 | 4,358 | 5,810 | 3,002 → 2,305 / 5,079 → 2,905 |
| programmableLogicGlobal | **1,453** (transfer-nonmember-covering-node) | 3,441 | 5,162 | 6,882 | 1,554 → 1,453 / 3,726 → 3,441 |

Caveat, unchanged and still binding: K_novac is an UPPER bound on the true
minimum accepting budget (a hand-minimised accepting ctx could halt in fewer
steps); it is exactly what a non-vacuity claim needs — a witness — not a lower
bound on the threshold. K_cover covers only transactions no bigger than these
goldens.

The seize row was `UNKNOWN` until PlutusCoreBlaster could read the post-#112 seize
script at all (§7.1). While it was unknown, no seize budget claim was backed and no
seize vacuity probe could be interpreted, because it was not known whether the chosen
budget was above or below the accepting floor. That is the shape of the hazard a
missing K creates, and it is why the two-sided pinning is a bar item.

## 5. Applied-flat fidelity re-verification

`WSC/goldens/KVerify.lean.disabled` + `WSC/goldens/verify-applied.py`, re-run on
the regenerated flats:

```
ALL-MATCH (of 13 decodable; 0 BLOCKED)
```

Each decodable applied program's `Apply` spine, after the script's own top-level
`Force`/let application (spine arg 0), carries exactly `paramsHex… ++
[scriptContextHex]` from the sibling JSON, byte-identical after re-serialisation
with PCB's `PlutusCore.Cbor.encodeData`. No file is a bare top-level lambda
(`KMeasure`'s `shape=Apply(applied)` column), so no measurement is
arity-vacuous. Polarity is preserved: the 7 measurable accepting goldens `Halt`,
the 3 measurable rejecting goldens `Error`, still `Error` at 10× the budget.

## 6. Raw runner output

⚠ **This log predates the `ScaleValue` fix of §7.1**, so it carries only the ten
goldens PlutusCoreBlaster could decode at the time. The three seize rows in §2 and
§3 were measured by the same runner after the fix; the ten rows below are unchanged
by it. It is kept as the verbatim record of the runner's output format.

Command:

```
cd <SCRATCH>/pcb-n2 && lake env lean KMeasureN2.lean
```

(`KMeasureN2.lean` = `WSC/goldens/KMeasure.lean.disabled` with the `applied/`
path rewritten to the scratch copy of this repo; PCB copy at
`cip153-value-builtins` @ `9f9ca8c`.)

```
programmableLogicBase.base-spend-transfer-tx: K=194 outcome=halt | runSteps@K=Halt @K-1=Error @10K=Halt | shape=Apply(applied) nodes=103 | pcbBudget[cpu=4617501,mem=10724]
programmableLogicBase.base-spend-no-global-or-seize-invoked-REJECT: K=193 outcome=error | runSteps@K=Error @K-1=Error @10K=Error | shape=Apply(applied) nodes=103 | pcbBudget[n/a(rejecting)]
programmableTokenMinting.mint-local-registered-by-ref: K=1681 outcome=halt | runSteps@K=Halt @K-1=Error @10K=Halt | shape=Apply(applied) nodes=1285 | pcbBudget[cpu=34116362,mem=92870]
programmableTokenMinting.mint-burnonly: K=784 outcome=halt | runSteps@K=Halt @K-1=Error @10K=Halt | shape=Apply(applied) nodes=1285 | pcbBudget[cpu=14213355,mem=43421]
programmableTokenMinting.mint-delegate-transfer-topup: K=1257 outcome=halt | runSteps@K=Halt @K-1=Error @10K=Halt | shape=Apply(applied) nodes=1285 | pcbBudget[cpu=26453981,mem=69372]
programmableTokenMinting.mint-local-empty-withdrawals-REJECT: K=1627 outcome=error | runSteps@K=Error @K-1=Error @10K=Error | shape=Apply(applied) nodes=1285 | pcbBudget[n/a(rejecting)]
programmableLogicGlobal.transfer-member-single-policy: K=2782 outcome=halt | runSteps@K=Halt @K-1=Error @10K=Halt | shape=Apply(applied) nodes=2789 | pcbBudget[cpu=56258707,mem=151501]
programmableLogicGlobal.transfer-nonmember-covering-node: K=1453 outcome=halt | runSteps@K=Halt @K-1=Error @10K=Halt | shape=Apply(applied) nodes=2789 | pcbBudget[cpu=27817781,mem=80469]
programmableLogicGlobal.transfer-mixed-many-policies: K=3441 outcome=halt | runSteps@K=Halt @K-1=Error @10K=Halt | shape=Apply(applied) nodes=2789 | pcbBudget[cpu=74010662,mem=188987]
programmableLogicGlobal.transfer-containment-violation-REJECT: K=2370 outcome=error | runSteps@K=Error @K-1=Error @10K=Error | shape=Apply(applied) nodes=2789 | pcbBudget[n/a(rejecting)]
```

Applied-program node counts are 103 (base), 1,285 (minting), 2,789 (global) —
constant within a validator family because each whole `Data` argument is a
single `Const` node.

## 7. The two substrate defects the seize rows exposed — both fixed

Recorded because both are fidelity evidence about the substrate, and because the
second is a good argument for keeping the `ExBudget` cross-check on every golden
rather than on a sample.

### 7.1 The seventh CIP-153 builtin

Post-#112 `programmableSeize` did not decode at all — PCB's flat importer reported
`Could not decode program!` on the applied flats *and* on the unapplied prod export,
while `programmableLogicGlobal` decoded fine. The cause was measured, not guessed, by
traversing the prod-exported UPLC terms and collecting every `Builtin` node:

| validator | builtins referenced |
|---|---|
| programmableLogicBase | EqualsInteger, IfThenElse, FstPair, SndPair, HeadList, TailList, UnConstrData, UnMapData, UnIData, EqualsData, DropList |
| programmableLogicGlobal | + AddInteger, LessThanEqualsInteger, EqualsByteString, LessThanByteString, ChooseList, MkCons, NullList, MapData, UnListData, UnBData, **InsertCoin, UnionValue, ValueContains, ValueData, UnValueData** |
| programmableSeize | AddInteger, EqualsInteger, LessThanInteger, LessThanEqualsInteger, EqualsByteString, LessThanByteString, IfThenElse, FstPair, SndPair, ChooseList, MkCons, HeadList, TailList, ListData, IData, UnConstrData, UnMapData, UnListData, UnIData, UnBData, EqualsData, MkPairData, DropList, UnionValue, ValueData, UnValueData, **ScaleValue** |

In seize but not global: `LessThanInteger, ListData, IData, MkPairData,` **`ScaleValue`**.
The first four are ordinary builtins PCB has had for a long time. `ScaleValue` is a
**seventh** CIP-153 `Value` builtin at plutus-core **flat tag 100** (decode
`PlutusCore/Default/Builtins.hs` `go 100 = pure ScaleValue`, encode `ScaleValue -> 100`,
meaning `scaleValue : integer → value → value`), and PCB's `builtinTable` stopped at
`(99, .UnValueData)`. `decodeBuiltinFun` reads a 7-bit tag, so 100 is read successfully
and then the table lookup returns `none`, failing the whole program decode — which is
why the error carries no tag.

**Blast radius:** anything importing the post-#112 seize bytecode into Lean, hence P2 and
every seize-side shape. Fixed in PlutusCoreBlaster `3fdd3fb`; the three seize rows in §2
and §3 are real two-sided measurements again. The tag was confirmed on **both** sides of
`instance Flat DefaultFun` in two independent plutus-core checkouts (1.57 and 1.63) rather
than inferred — guessing is unsafe, because tags 89–91 are present-but-commented upstream,
so "next free number" is wrong.

### 7.2 A cost-table bug only seize could expose

With `ScaleValue` costed correctly, `seize-1-input` still disagreed with the ledger by
**+1,725,250 CPU and −120 mem**. Cause: `unValueData` and `valueData` carried plutus-core
**1.57** coefficients in an otherwise-**1.63** table.

| builtin | PCB (1.57) | plutus 1.63 |
|---|---|---|
| `unValueData` CPU | `1000 + 204904·x + x²` | `1000 + 95933·x + x²` |
| `unValueData` MEM | `11 + 1·x` | `1 + 11·x` (intercept/slope **swapped**) |
| `valueData` CPU | `199604 + 39211·x` | `1000 + 38159·x` |

A full parameter diff of 1.57C against 1.63E shows exactly seven builtins moved between
the releases; PCB already had the 1.63 values for five of them, so only the two CIP-153
entries were stale.

**The arithmetic closes exactly, which is what makes this a diagnosis rather than a
guess.** `seize-1-input` calls `unValueData` twice and `valueData` once (`x = 1`), traced.
From the MEMORY discrepancy alone, `20 − 10·(n₁+n₂) = −120` gives `n₁+n₂ = 14`;
substituting into the CPU model predicts `108971·14 + 199656 = 1,725,250` — the observed
CPU discrepancy, to the unit.

**Why no golden caught it earlier:** the builtin census in §7.1 is a *static* scan of the
term. `programmableLogicGlobal` references `unValueData` and `valueData` but never
EXECUTES them on the paths its four golden contexts take, so its budgets agreed with the
ledger regardless. The post-#112 seize goldens are the first that run them.

## 8. Reproduce

```
# 1. regenerate the goldens from wsc-poc main (see WSC/goldens/MANIFEST.md)
cabal --project-dir=<wsc-poc-worktree> build golden-dump --extra-lib-dirs=/usr/local/lib
<worktree>/dist-newstyle/.../golden-dump generated/scripts/unapplied/prod \
    <CLAB>/WSC/goldens <CLAB>/WSC/goldens/applied

# 2. K
cp -a Anastasia-Labs/PlutusCoreBlaster <SCRATCH>/pcb-n2
sed 's|<REPO>/WSC/goldens/applied|<CLAB>/WSC/goldens/applied|g' \
    <CLAB>/WSC/goldens/KMeasure.lean.disabled > <SCRATCH>/pcb-n2/KMeasureN2.lean
cd <SCRATCH>/pcb-n2 && lake env lean KMeasureN2.lean

# 3. applied-flat fidelity
sed '…same path rewrite…' <CLAB>/WSC/goldens/KVerify.lean.disabled > <SCRATCH>/pcb-n2/KVerifyN2.lean
cd <SCRATCH>/pcb-n2 && lake env lean KVerifyN2.lean > kverify.log
python3 <CLAB>/WSC/goldens/verify-applied.py kverify.log <CLAB>/WSC/goldens

# 4. the builtin census behind §7 (scratch driver in the wsc-poc worktree)
cabal --project-dir=<worktree> build builtin-scan --extra-lib-dirs=/usr/local/lib
<worktree>/dist-newstyle/.../builtin-scan generated/scripts/unapplied/prod
```

---

## 9. The prep-cost wall — why the library is shaped

**This table is authoritative; anything measured with `lake env lean` is not.** That form
omits `--load-dynlib`, runs Blaster and PCB interpreted, and is 6–57× pessimistic. Each row
below is a **cold re-elaboration of exactly one module** with dependency oleans warm,
confirmed per row by lake's `Built WSC.Prep.<M> (Ns)` line (not `Replayed`):

```
rm -f .lake/build/lib/lean/WSC/Prep/<M>.olean .lake/build/lib/lean/WSC/Prep/<M>.ilean \
      .lake/build/lib/lean/WSC/Prep/<M>.trace .lake/build/lib/lean/WSC/Prep/<M>.*.hash
/usr/bin/time -f '%e %M' lake build WSC.Prep.<M>
```

| module | validator | budget | prep wall | max RSS |
|---|---|---|---|---|
| `WSC.Prep.Base` | programmableLogicBase | 600 | **1.35 s** | 1.20 GB |
| `WSC.Prep.Minting` | programmableTokenMinting | 600 | **1.15 s** | 1.21 GB |
| `WSC.Prep.Minting800` | programmableTokenMinting | 800 | **1.34 s** | 1.21 GB |
| `WSC.Prep.Minting900` | programmableTokenMinting | 900 | **1.53 s** | 1.21 GB |
| `WSC.Prep.Minting1300` | programmableTokenMinting | 1,300 | **5.31 s** | 1.28 GB |
| `WSC.Prep.Seize` | programmableSeize | 600 | **1.25 s** | 1.21 GB |
| `WSC.Prep.Global` | programmableLogicGlobal | 600 | **2.00 s** | 1.25 GB |
| `WSC.Prep.Global1600` | programmableLogicGlobal | 1,600 | **37.8 s** (pre-#112) | 1.66 GB |

⚠ `WSC.Prep.Global1600` is the outlier and has moved: against the **post-#112** global
bytecode it has been measured at **271 s and at 594 s on the same box**, at ≈4.2 GB RSS,
and it dominates the whole build. Treat its wall time as a distribution, not a number.

**Three structural facts that survive, and that are the reason for shaping:**

1. **Prep cost is driven by the BUDGET, not by script size.** At budget 600 the four
   validators are within 1.5× of each other despite being 1,285 / 1,976 / 3,448 nodes.
2. **The curve is exponential with a fixed floor, and the slope STEEPENS**, so every fit is
   optimistic. Global's slope goes from 0.00482/step (600→900) to 0.00696/step
   (900→1,600) — doubling every ≈100 budget steps. Minting @1,700 was predicted at 39–44 min
   by its own 600–1,200 fit and did **not finish in 48.6 min**. Seize is the extreme case:
   its 600→900 slope predicts @2,000 ≈ 5 min, and @2,000 never completed in **77 minutes**,
   ≥15× the fit. Somewhere between 900 and 2,000 the symbolic execution crosses into path
   explosion on symbolic `Data`. **Treat every extrapolation as a LOWER BOUND on cost.**
3. **Nothing above ≈2,000 has ever completed unshaped for any WSC validator.** Every
   non-completion in this record was a real timeout: minting @1,700 killed at 48.6 min,
   seize @2,000 at >77 min, seize @9,000 at >62 min, global @3,300 at >75 min. Whether they
   are affordable today on the current substrate is an **untested hypothesis, deliberately
   not asserted**.

The `.lean.disabled` probes under `WSC/goldens/prep-probes/` are the reproduction inputs
for the superseded, interpreted measurements this table replaced; they are kept as the
provenance of the figures in the "overstated by" column, not as something to run.

By contrast every SHAPED prep is essentially budget-independent: B1 0.71 s · M1 0.75 s ·
M2 0.81 s · G1 0.83 s · G6 1.1 s · L1/DT1/DS1 1.2 s · T1 1.0 s · T2 1.2 s · T6/T7 2.1 s ·
S1 3.5 s. That gap is the entire argument for shaping — see `docs/METHOD.md` §2.

**What this does NOT bear on:** the ledger↔meter bridges. `WSC/Runs.lean` states the four
`LR_BUDGET_*` axioms against `Runs.XRun K` — the imported flat under a `K`-step meter, a
plain Lean definition with **no `#prep_uplc` and hence no prep cost at any budget**. The
budgets this table once called out of reach (2500, 3300, 3800, 4400) all carry published
`K` constants with proved non-vacuity theorems. The prep wall binds the SHAPED preps the
P-theorems are stated over, and those are cheap.
