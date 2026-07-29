# wsc-blaster — UPLC-level verification of the CIP-113 programmable-token validators

[![Lean](https://img.shields.io/badge/Lean-v4.24.0-blue.svg)](https://github.com/leanprover/lean4)
[![License](https://img.shields.io/badge/license-Apache%202.0-blue.svg)](LICENSE)

A Lean 4 + [Blaster](https://github.com/Anastasia-Labs/Lean-blaster) formal
verification of the four **compiled production validators** of the Wyoming
Stable Token / CIP-113 programmable-token scheme, at the level of the deployed
UPLC bytecode rather than a re-implementation, a paraphrase or a specification
document.

---

## What this establishes — and what it does not

**The sentence the work is aimed at** is: *in an honest deployment, programmable
tokens cannot exist outside the mini-ledger — the `programmableLogicBase` payment
credential.* **That sentence is NOT proved here, and nothing in this repository
should be quoted as proving it.** What exists is two things. First, a
machine-checked **reduction** of the claim to four leaf obligations plus 25 named
assumptions (`WSC.Composition.top_claim`), discharged with no remaining leaf
hypothesis over two node-realizable transaction classes — in each of which
**exactly one of the four leaves is carried by the production bytecode and the
other three are true because the class is narrow enough that they cannot come
up**. Second, **six safety properties of the four production validators**, each
proved by exhaustive symbolic checking of the real compiled code, each bounded
*twice* — by a CEK step budget and by a fixed `Data` skeleton (a "shape"). Those
shapes **provably do not cover real traffic**: `WSC.Coverage.not_covers_at_T1R_size`
exhibits ledger-valid, Conway-redeemer-exact transactions that the deployed
bytecode accepts in exactly the certified witness's step count and that lie
outside every shape in the library. That is the binding limitation on the whole
exercise, it is a theorem rather than an admission, and it is stated here in the
first paragraph on purpose.

**Companion documents, in reading order.** [`WSC/EXEC-SUMMARY.md`](WSC/EXEC-SUMMARY.md)
is one page in plain English with no Lean identifiers.
[`WSC/AUDIT.md`](WSC/AUDIT.md) is **authoritative** and deliberately
self-critical; this README defers to it wherever they disagree.
[`WSC/STATUS.md`](WSC/STATUS.md) is the per-property table,
[`WSC/COVERAGE.md`](WSC/COVERAGE.md) the coverage question and its answer,
[`WSC/REPRODUCE.md`](WSC/REPRODUCE.md) the build recipe,
[`WSC/README.md`](WSC/README.md) the long-form reviewer-facing version of this
page. [`CONTRIBUTING.md`](CONTRIBUTING.md) is the bar a new result has to meet.

---

## The six properties

All six are proved at UPLC against the production bytecode of wsc-poc `main` @
**`2306678`** (PR #112), over **re-cut**, node-realizable shapes. "Witness K" is
the CEK step count of a concrete accepting transaction, pinned two-sided (it
halts at K and budget-errors at K−1).

| # | Property, in plain English | Budget / shapes | Witness K | where |
|---|---|---|---|---|
| **P1** | A transfer cannot move more programmable value out of the base credential than it brings in, plus what it mints (signed — the unsigned form is false for burns and is machine-refuted) | 4400 / T1R, T2R, T6R, T7R, T8R, T3R, T4R | 2343 / 2567 / 2777 / 2567 / 2288 / 1936 + 2228 / 2696 | `P1R_T1`…`P1R_T8` in `WSC/Props/Shaped/P1ShapedR.lean`; `P1BC_T3R`/`P1BC_T4R` in `…/P1ShapedBC.lean` |
| **P2** | Seizure preserves structure **modulo an ada top-up that PR #112 legalised**, and cannot reduce the base-credential total below inputs plus mint | 3800 / S1R | 2301 (accept), 2412 | `P2a_R_structure`, `P2a_R_ada_only_tops_up`, `P2b_R_containment` in `WSC/Props/Shaped/P2ShapedR.lean` |
| **P3** | Spending at the base credential forces the global **or** the seize validator to run — the keystone of the whole scheme | 600 / B1RG, B1RS, B1W | 194 | `P3_B1W_run` in `WSC/Props/P3_BaseWdrl.lean` (this is the one the composition consumes); `WSC/Props/Shaped/P3ShapedR.lean` |
| **P4** | Any accepted mint runs the minting-logic script; the four redeemer arms are exhaustive and each is constrained | 900 / M1R, M2R · 2500 / L1R, L2R, DT1R, DS1R | 784 / 784 / 1681 / 1681 / 1257 / 1466 | `P4a_R_mint_runs_minting_logic` in `…/P4ShapedR.lean`; `P4_local_noEscape_RIdx` in `…/P4LocalShapedR.lean`; `…/P4DelegateShapedR.lean` |
| **P5** | A non-member transfer cannot register a new policy in the directory | 1600 / G1R | 1402 | `P5R_shaped_indexed`, `P5R_shaped_groundtruth` in `WSC/Props/Shaped/P5ShapedR.lean` |
| **P6** | A directory member's transfer adds its transfer-logic script to the withdrawal requirement, and its mint stays at base | 3300 / G6R | 2196 | `P6R_shaped_member_adds_to_requirement`, `P6R_shaped_member_mint_stays_at_base` in `WSC/Props/Shaped/P6ShapedR.lean` |

**Scope caveats, one per property, and they are binding:**

* **P1** — dispatch paths A and C are proved; **path B is reached and measured
  (K 1936 vs 2228) but cannot be isolated by any accept/reject theorem**, because
  on ledger-valid contexts B implies C — it is a pure performance fast path.
  Quote `WSC/AUDIT.md` entry **H2**, not "all three paths verified".
* **P2** — the containment conjunct is **false in general** on a source-level
  model of the validator: two machine-checked counterexamples show
  `ptokenPairsContain` is unsound with duplicate token names or unsorted maps. It
  closes at SHAPE S1R *because* S1R gives every value exactly one policy and one
  token name, and that shape-dependence is **inherited by the composed seize
  result**. This is the sharpest doubt in the library.
* **P3** — used to be the one property proved with no shape at all. PR #112
  replaced a withdrawal-map scan with an indexed lookup and the unshaped goal now
  returns **no verdict** at a 2400 s Z3 cap. **No property here is proved
  unshaped any more.** P3's replacement class (`WSC.WdrlPair`: withdrawal map of
  length 2, both credentials script credentials) is the *only* class in the
  library with a complete, both-directions characterisation in ledger vocabulary
  (`WSC.Coverage.wdrlPair_char`).
* **P4** — the headline at SHAPE L2R is *derived* from a `✅ Valid` negative
  control because the direct goal is `⚠️ Undetermined` at a 300 s cap. The
  negative control is strictly stronger, so nothing is lost, but the C1 conjunct
  at L2R is `⚠️ Undetermined` and **is not asserted**.
* **P5** — exactly as strong as the `DirWF` / `DIRWF_L` assumption. Proving
  `mkDirectoryNodeMP` at UPLC is what would turn that from assumed into proven.
* **P6** — one shape (G6R). Its predecessor at budget 2500 was the campaign's one
  silently-vacuous theorem; see "vacuity probes" below.

---

## Proved / assumed / open

### Proved

* The six properties above, each meeting a **four-point bar**: the theorem is
  `✅ Valid`; a vacuity probe *at its own prep term and its own shape* returns
  `✅ Expected Falsified`; a concrete accepting CEK witness exists with K pinned
  two-sided; and the shape is realizable both at class level and at a point-level
  inhabitant satisfying `validXContext`, both halves of Conway's exact-redeemer
  rule, and real-CEK acceptance. (`CONTRIBUTING.md` spells the bar out.)
* The reduction of the top claim to four leaves plus 25 project axioms
  (`WSC.Composition.top_claim`), and that reduction completed with **no remaining
  leaf hypothesis** over two node-realizable classes —
  `WSC.RealizableLeaves.containment_on_realizable_class` (transfer, `T1RShapeNS`)
  and `…containment_on_seize_class` (seize, `S1RShape`), 28 project axioms each.
* **Coverage is FALSE** for the re-cut shape family at SHAPE T1R's own size
  (`WSC.Coverage.not_covers_at_T1R_size`, **0 project axioms, no `sorryAx`**).
* **Provenance**: the four `.flat` files are byte-identical to the `cborHex` of
  the named unapplied production scripts, re-verified 4/4 at every audit.
* Conway's redeemer-coverage rule as transcribed reproduces the real node's
  verdict on **13/13** golden transactions, and the shape re-cut is checked in
  **both** directions (all new witnesses pass it, all 5 retired witnesses
  provably fail it).

### Assumed — 28 named project axioms under each strongest result

25 are shared with the weaker inert-class result. `WSC/Honest.lean` (16):
`Deployed`, `OnChain`, `LR_CTX`, `NONNEG`, `LR_BUDGET_base`,
`LR_MINT_RUNS_POLICY`, `LR_SPEND_RUNS_VALIDATOR`, `LR_WDRL_RUNS_VALIDATOR`,
`NodeAccepts{Base,Global,Minting,Seize}`, `nodeSteps{Base,Global,Minting}`,
`mlhPolicyId`. `WSC/Composition.lean` (10): `LedgerStep`, `Genesis`,
`lr_utxo_semantics`, `lr_inputs_in_ledger`, `lr_registration_source`,
`LR_BALANCE_SLOT`, `NONNEG_L`, `DIRWF_L`, `ts_genesis`,
`ts_minting_identity_L`. The **+2** differ by side and are the price of making
the bytecode load-bearing: transfer adds `LR_BUDGET_global` (the ledger↔meter
bridge at K = 4400, whose non-vacuity side condition is *discharged*, not
assumed) and `TS3`; seize adds `LR_BUDGET_seize` (at K = 3800) and
`nodeStepsSeize`.

`WSC.OnChain` is **opaque**, so no term in this library can prove that any
concrete context is genuinely on chain — and `HonestTx` requires that. Fees,
witness-set agreement and the UTxO set are unmodelled.

### Open

1. **Shape coverage — CRITICAL, and known to be FALSE.** The binding constraint
   on the whole deliverable. Enumeration cannot close it: the smallest bound
   admitting a real transfer already contains ≈ 9.27 × 10⁹ `Data` skeletons
   ≈ **971 CPU-years** for a single property at the measured cost.
2. **`PropExecFaithful` (F8) — the `.prop` vs `.exec` gap.** Theorems are stated
   on the `.prop` form of a prepared term; witnesses and every measured K are on
   the `.exec` form; **the equality of the two is unproved and deliberately NOT
   axiomatized**. It binds all 12 re-cut shape groups and **both** composed
   results. The probe that records the failure to prove it is
   `WSC/Shaped/Probe/BridgeProbe2FAILS.lean` (they are not defeq).
3. **The axiom count is a FLOOR, not a ceiling.** 25/28 is what today's proof
   *consumes*; the library **declares 45** axioms under `WSC/`, and the ones no
   top-level theorem reaches are what a fuller bytecode discharge would add. A
   stronger result will consume more, not fewer. (Zero axioms are declared under
   `WSC/Prep/`, `WSC/Shaped/` or `WSC/Props/Shaped/` — the shaped layer adds no
   assumption, and that is machine-verified.)
4. **"`sorry`-free" is false.** 101 theorem-position results are closed by
   `blaster`'s `admit`, so every top-level theorem inherits `sorryAx`. The build
   log's `sorry` warning count is **not** a census — 38 modules suppress the
   warning — and a line-oriented grep of `#print axioms` undercounts `sorryAx` as
   17 when the true figure is 37. Use `#print axioms`, parsed across newlines.
5. **No unbounded statement about the seize path survives.** Task R1 deleted both
   source-model faithfulness axioms after machine-checking them FALSE (see
   below); P2 against production is `WSC/Props/Shaped/P2ShapedR.lean`, bounded by
   budget 3800 and SHAPE S1R. This is reported as a loss.
6. **The redeemer-coverage predicate is not the ledger's rule** — it is the
   all-Plutus specialisation. Conway's `hasExactSetOfRedeemers` skips needed
   scripts that are native timelocks, and `TxInfo` carries only script *hashes*,
   so that filter is **not expressible** in the PlutusV3 API. Used positively
   (witnesses, inhabitation) this is conservative; used **negatively** it asserts
   more than the ledger guarantees, and six emptiness results were downgraded
   accordingly, each carrying an explicit side condition in its *type*.
7. **`ValueAlgebra` / `LedgerCanon` are uninstantiated**, so `LR_BALANCE_SLOT`
   stays an axiom: `valueOf` is not additive over `merge` without canonicity, and
   there is a `native_decide` counterexample.

### Retracted, and why that matters

`WSC.Model.globalModel_faithful` and `WSC.SeizeModel.seizeModel_faithful` — two
axioms bridging hand-written source-level models to the compiled code — were
**machine-refuted and DELETED**, together with every declaration that rested on
them. The refutations are in the default build
(`WSC/Model/GlobalModelRefuted.lean`, `WSC/Model/SeizeModelRefuted.lean`) and
neither mentions the axiom it kills, so both survive the deletion. Measured cost
of the retraction: **zero** — identical verdict counts, identical axiom sets
under every composed result, because no composed result ever reached either
axiom. Full disposition: `WSC/AUDIT.md` entry **R1**.

---

## Why the method is trustworthy — what a skeptic should check

* **The proofs run against the actual production bytecode, with cryptographic
  provenance.** Not a model of it. `WSC/flats/*.flat` are byte-identical to the
  deployed scripts' `cborHex` (sha256, 4/4, re-verified at every audit; recipe in
  `WSC/flats/PROVENANCE.md`). Decoding is by PlutusCoreBlaster's flat decoder and
  evaluation by its CEK machine. The negative control is on the record: without
  the CIP-153 `Value` builtins on the pinned substrate branch,
  `programmableLogicGlobal.flat` **does not decode at all**
  (`WSC/Prep/Global.lean:10-13`).
* **Vacuity probes are mandatory, and one of them caught a worthless theorem.**
  A theorem whose accept-hypothesis is unsatisfiable is `Valid` and says nothing.
  P6 at SHAPE G6 / budget 2500 was exactly that, and only the probe revealed it;
  it is preserved as `WSC/Shaped/Probe/G6Vacuous2500.lean` rather than deleted.
  Since then every accept-hypothesis theorem is paired with a probe at its **own**
  term and **own** shape, verified by mechanical identifier extraction rather
  than by reading docstrings: 20 prep/run terms carry accept-hypothesis theorems
  and all 20 have a probe.
* **Ground-truth postconditions — no tautologies.** Every headline's
  postcondition is an independent structural recursion over the transaction's own
  lists (`Model.outSum`/`inSum`, `P2.sumOutAtBase`, `noEscape`) with **no
  validator function appearing in the postcondition**. The validator appears only
  in the hypothesis. Excluded cases are exhibited as real, *rejected*
  transactions: `P1RShapedWitness.ctxEscape_quantities` gives `outSum = 3 <
  inSum = 5` and the real CEK rejects it with 4400 steps available — a genuine
  refusal, not budget exhaustion.
* **Golden differential tests against real ledger-evaluated verdicts.** 13 golden
  transactions decoded into Lean `ScriptContext`s and checked against the ledger
  predicates. This is what caught a **CardanoLedgerApi ordering defect** that had
  silently made a whole class of theorems vacuous: `ScriptPurpose`s and
  `Credential`s were compared in the Plutus constructor order, the ledger emits
  them in a different order and does not re-sort, so *every programmable-token
  mint* failed `validRedeemerMap` and `validMintingContext` was unsatisfiable.
* **Lean's `unused variable` linter as an honesty instrument.** Five warnings, all
  at `Composition.lean:2442-2446` — the inert-class `LeafSet`, whose acceptance
  hypotheses genuinely do nothing. **Zero** in `RealizableLeaves.lean`,
  `RealizableLeavesS1R.lean` and `Coverage.lean`, because there the bytecode
  leaves really use their hypotheses. When this library says "the acceptance
  hypothesis is used", Lean agrees.
* **Per-verdict source reconciliation.** Every solver verdict in the build log is
  matched to the source line that produced it, rather than totals being compared
  — a totals match can be produced by two compensating errors; a per-verdict map
  cannot.
* **The campaign published its own critical defects.** Partway through, it found
  that *every* shape in the library was unrealizable — a one-entry redeemer map
  cannot coexist with two script withdrawals under Conway UTXOW — so six proved
  properties were, at that moment, statements about the empty set. It found this
  in its own audit, published it, sized it, repaired all 13 shapes and verified
  the repair in both directions with every witness K measured unchanged.

**What a skeptic should still refuse to take on trust:** that the shapes cover
anything (they provably do not); that `.prop` and `.exec` are the same term; that
any concrete witness is genuinely on-chain (`OnChain` is opaque); that "no
remaining leaf hypothesis" means the code does the work (it is one leaf in four);
and that "`sorry`-free" holds.

---

## How to build

```bash
git clone https://github.com/Anastasia-Labs/wsc-blaster
cd wsc-blaster
lake build WSC WSC.ShapeBridge          # WSC.ShapeBridge is NOT reachable from
                                        # WSC.lean and must be named separately
```

**Requirements.** Lean `v4.24.0` (elan will fetch it from `lean-toolchain`),
**Z3 4.15.2 on `PATH`**, and **≈ 5 GB of free RAM** — peak RSS is ≈ 4.34 GB, in
one module. All three Lean dependencies are pinned in `lakefile.lean` by full
commit SHA and are fetched by `lake`; there is nothing to edit.

**Expected clean-room result** (measured 2026-07-28 on a 32-core box, `rm -rf
.lake/build` first):

| | |
|---|---|
| exit status | 0 |
| solver verdicts | **175** = **110 `✅ Valid`** + **65 `✅ Expected Falsified`** |
| `⚠️ Undetermined` / `❌ Falsified` / `error:` | **0 / 0 / 0** |
| `declaration uses 'sorry'` | 20 (expected — `blaster` closes by `admit`) |
| `unused variable` | 5, all in `WSC/Composition.lean` |
| WSC modules | 107 |
| peak RSS | ≈ 4.35 GB (essentially all of it in one module, `WSC.Prep.Global1600`) |
| CPU / disk | 1244 s CPU at 178 % average parallelism; 531 MB of `.lake` output for the whole closure |
| wall clock | **highly variable — not an instrument.** `WSC.Prep.Global1600` alone has been measured at 271 s and at 594 s on the same box, and it dominates the total; observed end-to-end **4:29 warm-dependency, 11:35 fully cold** on a 32-core box |

That fits a GitHub-hosted `ubuntu-latest` runner (4 vCPU / 16 GB / 14 GB SSD /
6 h) with room: memory is the number that would have been fatal and it has ~3.7×
headroom. Expect roughly 18–30 min of wall clock there. `.github/workflows/ci.yml`
carries the measurement and a 90-minute timeout as a hang guard.

Census commands:

```bash
lake build WSC WSC.ShapeBridge 2>&1 | tee build.log
grep -oE '✅ [A-Za-z ]+' build.log | sort | uniq -c     # 110 Valid + 65 Expected Falsified
grep -cE '⚠️|❌' build.log ; grep -c 'error:' build.log  # 0 ; 0
grep -rnE '^axiom [A-Za-z_][A-Za-z_0-9]* *[:({]' --include='*.lean' WSC/ | wc -l   # 45
grep -rn  '^axiom ' --include='*.lean' WSC/Prep WSC/Shaped WSC/Props/Shaped | wc -l # 0
```

Two notes on reading that log. The build prints a `Name.append` **diagnostic**
from `CardanoLedgerApi/V3/Contexts.lean:1383` together with a long native stack
trace; it is emitted at `info:` level, it is pre-existing upstream behaviour and
it is **not** a build error — `grep -c 'error:'` is 0 with it present. And
**always time with `lake build`, never `lake env lean`**: the latter omits
`--load-dynlib`, runs the solver interpreted and is 15–50× slower. That artefact
is the entire content of audit finding F5 and it once caused a task to skip work
as "unaffordable".

Full third-party recipe, including the provenance and substrate checks:
[`WSC/REPRODUCE.md`](WSC/REPRODUCE.md).

---

## Repository layout

| path | what it is |
|---|---|
| `WSC.lean` | root module; imports the whole library, with a narrated import list |
| `WSC/Prep/` | `#prep_uplc` of the four production scripts at their budgets |
| `WSC/Shaped/` | the `Data`-skeleton shapes (`T1R`, `S1R`, `B1W`, …) and their realizability |
| `WSC/Props/`, `WSC/Props/Shaped/` | the six properties, shaped and unshaped |
| `WSC/Shaped/Probe/` | vacuity probes, ladders and **three modules that deliberately do not build** (`T3PrepFAILS`, `T4PrepFAILS`, `BridgeProbe2FAILS`); none is imported by `WSC.lean` except `Probe.S1K` |
| `WSC/Composition.lean` | the reduction of the top claim and its `LeafSet`s |
| `WSC/Coverage.lean` | the coverage question, stated in Lean and answered "no" |
| `WSC/Model/` | hand-written source-level models — **demoted**, no axiom and no bridge; see `WSC/STATUS.md` |
| `WSC/flats/`, `WSC/goldens/` | production bytecode + golden transaction vectors and their provenance |
| `WSC/*.md` | the audit, status, coverage, architecture and reproduction documents |
| `WSC/pr/` | write-ups of the defects found, as submissions to the four upstream repositories |
| `WSC/status-fragments/` | per-task records, superseded by `WSC/STATUS.md` where they disagree |

## License

Apache-2.0 — see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE). The `.flat`
bytecode and `.json` golden vectors are copies of artifacts generated by
[`input-output-hk/wsc-poc`](https://github.com/input-output-hk/wsc-poc)
(Apache-2.0); provenance in `WSC/flats/PROVENANCE.md`.
