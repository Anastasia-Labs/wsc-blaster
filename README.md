# wsc-blaster — UPLC-level verification of the CIP-113 programmable-token validators

[![Lean](https://img.shields.io/badge/Lean-v4.24.0-blue.svg)](https://github.com/leanprover/lean4)
[![License](https://img.shields.io/badge/license-Apache%202.0-blue.svg)](LICENSE)

A Lean 4 + [Blaster](https://github.com/Anastasia-Labs/Lean-blaster) verification of the
four **compiled production validators** of the Wyoming Stable Token / CIP-113
programmable-token scheme, at the level of the deployed UPLC bytecode rather than a
re-implementation, a paraphrase or a specification document.

---

## What this establishes — and what it does not

**The sentence the work is aimed at** is: *in an honest deployment, programmable tokens
cannot exist outside the mini-ledger — the `programmableLogicBase` payment credential.*

**That sentence is NOT proved here, and nothing in this repository should be quoted as
proving it.** What exists is two things.

1. A machine-checked **reduction** of the claim to four leaf obligations plus 25 named
   assumptions (`WSC.Composition.top_claim`), discharged with no remaining leaf
   hypothesis over two node-realizable transaction classes — in each of which **exactly
   one of the four leaves is carried by the production bytecode and the other three are
   true because the class is narrow enough that they cannot come up.** One quarter code,
   three quarters narrowness.
2. **Six safety properties of the four production validators**, each proved by exhaustive
   symbolic checking of the real compiled code, each bounded *twice* — by a CEK step
   budget and by a fixed `Data` skeleton (a "shape").

Those shapes **provably do not cover real traffic**. `WSC.Coverage.not_covers_at_T1R_size`
exhibits ledger-valid, Conway-redeemer-exact transactions that the deployed bytecode
accepts in exactly the certified witness's step count and that lie outside every shape in
the library. That is the binding limitation on the whole exercise, it is a theorem rather
than an admission, and it is stated here in the first screen on purpose.

Two further limitations belong next to it. **"`sorry`-free" is false** — every `by blaster`
theorem is closed by the solver's `admit` rather than by the Lean kernel, so every
top-level theorem carries `sorryAx`. And the **axiom count is a floor, not a ceiling** —
25/28 is what today's proof term consumes, and a stronger result will consume more, not
fewer.

[`docs/LIMITATIONS.md`](docs/LIMITATIONS.md) is the full register and is the document to
read before quoting anything from here.

---

## The six properties

All six are proved at UPLC against the production bytecode of wsc-poc `main` @
**`2306678`** (PR #112), over **re-cut**, node-realizable shapes. "Witness K" is the CEK
step count of a concrete accepting transaction, pinned two-sided (it halts at K and
budget-errors at K−1).

| # | Property, in plain English | Budget / shapes | Witness K | where |
|---|---|---|---|---|
| **P1** | A transfer cannot move more programmable value out of the base credential than it brings in, plus what it mints (signed — the unsigned form is false for burns and is machine-refuted) | 4400 / T1R, T2R, T6R, T7R, T8R, T3R, T4R | 2343 / 2567 / 2777 / 2567 / 2288 / 1936 + 2228 / 2696 | `P1R_T1`…`P1R_T8` in `WSC/Props/Shaped/P1ShapedR.lean`; `P1BC_T3R`/`P1BC_T4R` in `…/P1ShapedBC.lean` |
| **P2** | Seizure preserves structure **modulo an ada top-up that PR #112 legalised**, and cannot reduce the base-credential total below inputs plus mint | 3800 / S1R | 2301 (accept), 2412 | `P2a_R_structure`, `P2a_R_ada_only_tops_up`, `P2b_R_containment` in `WSC/Props/Shaped/P2ShapedR.lean` |
| **P3** | Spending at the base credential forces the global **or** the seize validator to run — the keystone of the whole scheme | 600 / B1RG, B1RS, B1W | 194 | `P3_B1W_run` in `WSC/Props/P3_BaseWdrl.lean` (this is the one the composition consumes); `WSC/Props/Shaped/P3ShapedR.lean` |
| **P4** | Any accepted mint runs the minting-logic script; the four redeemer arms are exhaustive and each is constrained | 900 / M1R, M2R · 2500 / L1R, L2R, DT1R, DS1R | 784 / 784 / 1681 / 1681 / 1257 / 1466 | `P4a_R_mint_runs_minting_logic` in `…/P4ShapedR.lean`; `P4_local_noEscape_RIdx` in `…/P4LocalShapedR.lean`; `…/P4DelegateShapedR.lean` |
| **P5** | A non-member transfer cannot register a new policy in the directory | 1600 / G1R | 1402 | `P5R_shaped_indexed`, `P5R_shaped_groundtruth` in `WSC/Props/Shaped/P5ShapedR.lean` |
| **P6** | A directory member's transfer adds its transfer-logic script to the withdrawal requirement, and its mint stays at base | 3300 / G6R | 2196 | `P6R_shaped_member_adds_to_requirement`, `P6R_shaped_member_mint_stays_at_base` in `WSC/Props/Shaped/P6ShapedR.lean` |

**Scope caveats, one per property, and they are binding:**

* **P1** — dispatch paths A and C are proved; **path B is reached and measured (K 1936 vs
  2228) but cannot be isolated by any accept/reject theorem**, because on ledger-valid
  contexts B implies C — it is a pure performance fast path. Quote "2 of 3 dispatch paths
  verified at UPLC over realizable classes with certified witnesses", never "all three".
* **P2** — the containment conjunct is **false in general** on a source-level model of the
  validator: two machine-checked counterexamples show `ptokenPairsContain` is unsound with
  duplicate token names or unsorted maps. It closes at SHAPE S1R *because* S1R gives every
  value exactly one policy and one token name, and that shape-dependence is **inherited by
  the composed seize result**. This is the sharpest doubt in the library.
* **P3** — used to be the one property proved with no shape at all. PR #112 replaced a
  withdrawal-map scan with an indexed lookup and the unshaped goal now returns **no
  verdict** at a 2400 s Z3 cap. **No property here is proved unshaped any more.** P3's
  replacement class (`WSC.WdrlPair`: withdrawal map of length 2, both credentials script
  credentials) is the *only* class in the library with a complete, both-directions
  characterisation in ledger vocabulary (`WSC.Coverage.wdrlPair_char`).
* **P4** — the headline at SHAPE L2R is *derived* from a `✅ Valid` negative control
  because the direct goal is `⚠️ Undetermined` at a 300 s cap. The negative control is
  strictly stronger, so nothing is lost, but the C1 conjunct at L2R is `⚠️ Undetermined`
  and **is not asserted**.
* **P5** — exactly as strong as the `DirWF` / `DIRWF_L` assumption. Proving
  `mkDirectoryNodeMP` at UPLC is what would turn that from assumed into proven.
* **P6** — one shape (G6R). Its predecessor at budget 2500 was the campaign's one
  silently-vacuous theorem, preserved in the tree as
  `WSC/Shaped/Probe/G6Vacuous2500.lean`.

---

## Proved / assumed / open

### Proved

* The six properties above, each meeting a **four-point bar**: the theorem is `✅ Valid`;
  a vacuity probe *at its own prep term and its own shape* returns `✅ Expected Falsified`;
  a concrete accepting CEK witness exists with K pinned two-sided; and the shape is
  realizable both at class level and at a point-level inhabitant satisfying
  `validXContext`, both halves of Conway's exact-redeemer rule, and real-CEK acceptance.
  All 16 re-cut shapes meet it in full. [`CONTRIBUTING.md`](CONTRIBUTING.md) spells the bar
  out with a worked example.
* The reduction of the top claim to four leaves plus 25 project axioms
  (`WSC.Composition.top_claim`), and that reduction completed with **no remaining leaf
  hypothesis** over two node-realizable classes —
  `WSC.RealizableLeaves.containment_on_realizable_class` (transfer, `T1RShapeNS`) and
  `…containment_on_seize_class` (seize, `S1RShape`), 28 project axioms each.
* **Coverage is FALSE** for the re-cut shape family at SHAPE T1R's own size
  (`WSC.Coverage.not_covers_at_T1R_size`, **0 project axioms, no `sorryAx`**).
* **Provenance**: the four `.flat` files are byte-identical to the `cborHex` of the named
  unapplied production scripts, re-verified 4/4 at every audit.
* Conway's redeemer-coverage rule as transcribed reproduces the real node's verdict on
  **13/13** golden transactions, and the shape re-cut is checked in **both** directions
  (all new witnesses pass it, all retired witnesses provably fail it).

### Assumed — 28 named project axioms under each strongest result

The 26 the two strongest results share with each other. `WSC/Honest.lean` (16): `Deployed`,
`OnChain`, `LR_CTX`, `NONNEG`, `LR_BUDGET_base`, `LR_MINT_RUNS_POLICY`,
`LR_SPEND_RUNS_VALIDATOR`, `LR_WDRL_RUNS_VALIDATOR`, `NodeAccepts{Base,Global,Minting,Seize}`,
`nodeSteps{Base,Global,Minting}`, `mlhPolicyId`. `WSC/Composition.lean` (10): `LedgerStep`,
`Genesis`, `lr_utxo_semantics`, `lr_inputs_in_ledger`, `lr_registration_source`,
`LR_BALANCE_SLOT`, `NONNEG_L`, `DIRWF_L`, `ts_genesis`, `ts_minting_identity_L`. The **+2**
differ by side and are the price of making the bytecode load-bearing: transfer adds
`LR_BUDGET_global` (the ledger↔meter bridge at K = 4400, whose non-vacuity side condition
is *discharged*, not assumed) and `TS3`; seize adds `LR_BUDGET_seize` (at K = 3800) and
`nodeStepsSeize`.

The weaker inert-class result (`containment_on_contained_class`, and `top_claim` with it)
reaches **25**: the 26 above less `LR_CTX`, which `#print axioms` does not report for it.
So the honest delta between "says nothing about the validators" and "one validator is
load-bearing" is **three axioms**, not two — an earlier published figure of 26 for the
inert result was an enumeration error and is corrected here.

`WSC.OnChain` is **opaque**, so no term in this library can prove that any concrete context
is genuinely on chain — and `HonestTx` requires that. Fees, witness-set agreement and the
UTxO set are unmodelled.

### Open

1. **Shape coverage — CRITICAL, and known to be FALSE.** Enumeration cannot close it: the
   smallest bound admitting a real transfer already contains ≈ 9.27 × 10⁹ `Data` skeletons
   ≈ **971 CPU-years** for a single property at the measured cost.
2. **`PropExecFaithful` — the `.prop` vs `.exec` gap.** Theorems are stated on the `.prop`
   form of a prepared term; witnesses and every measured K are on the `.exec` form; **the
   equality of the two is unproved and deliberately NOT axiomatized**. It binds every
   re-cut shape group and **both** composed results. The probe that records the failure to
   prove it is `WSC/Shaped/Probe/BridgeProbe2FAILS.lean` (they are not defeq).
3. **The axiom count is a FLOOR.** The library declares 45 axioms under `WSC/`; the ones no
   top-level theorem reaches are what a fuller bytecode discharge would add. (Zero axioms
   are declared under `WSC/Prep/`, `WSC/Shaped/` or `WSC/Props/Shaped/` — the shaped layer
   adds no assumption, and that is machine-verified in CI.)
4. **"`sorry`-free" is false.** Every `by blaster` theorem is closed by `admit`, so every
   top-level theorem inherits `sorryAx`. The build log's `sorry` warning count is **not** a
   census — 38 modules suppress the warning.
5. **No unbounded statement about the seize path survives.** Both source-model faithfulness
   axioms were machine-checked FALSE and deleted; P2 against production is bounded by
   budget 3800 and SHAPE S1R. This is reported as a loss.
6. **The redeemer-coverage predicate is not the ledger's rule** — it is the all-Plutus
   specialisation. Used positively (witnesses, inhabitation) it is conservative; used
   **negatively** it asserts more than the ledger guarantees, and six emptiness results
   were downgraded accordingly, each carrying an explicit side condition in its *type*.
7. **`ValueAlgebra` / `LedgerCanon` are uninstantiated**, so `LR_BALANCE_SLOT` stays an
   axiom: `valueOf` is not additive over `merge` without canonicity, and there is a
   `native_decide` counterexample.

---

## How to build

```bash
git clone https://github.com/Anastasia-Labs/wsc-blaster
cd wsc-blaster
lake build WSC WSC.ShapeBridge          # WSC.ShapeBridge is NOT reachable from
                                        # WSC.lean and must be named separately
```

**Requirements.** Lean `v4.24.0` (elan will fetch it from `lean-toolchain`), **Z3 4.15.2
on `PATH`**, and **≈ 5 GB of free RAM** — peak RSS is ≈ 4.35 GB, in one module. All three
Lean dependencies are pinned in `lakefile.lean` by full commit SHA and are fetched by
`lake`; there is nothing to edit.

**Expected clean-room result** (`rm -rf .lake/build` first):

| | |
|---|---|
| exit status | 0 — 446 jobs |
| solver verdicts | **175** = **110 `✅ Valid`** + **65 `✅ Expected Falsified`** |
| `⚠️ Undetermined` / `❌ Falsified` / `error:` | **0 / 0 / 0** |
| `declaration uses 'sorry'` | 20 (expected — `blaster` closes by `admit`) |
| `unused variable` | 5, all in `WSC/Composition.lean` |
| WSC modules elaborated | 106 |
| peak RSS | ≈ 4.35 GB (essentially all of it in one module, `WSC.Prep.Global1600`) |
| wall clock | **highly variable — not an instrument.** `WSC.Prep.Global1600` alone has been measured at 271 s and at 594 s on the same box, and it dominates the total; observed end-to-end **4:29 warm-dependency, 11:35 fully cold** on a 32-core box |

`.github/workflows/ci.yml` gates those verdict counts exactly, in both directions, and
fails the build if they move. Full recipe, censuses and provenance checks:
[`docs/REPRODUCE.md`](docs/REPRODUCE.md).

Two notes on reading the log. The build prints a `Name.append` **diagnostic** from
`CardanoLedgerApi/V3/Contexts.lean` together with a long native stack trace; it is emitted
at `info:` level, it is pre-existing upstream behaviour and it is **not** a build error.
And **always time with `lake build`, never `lake env lean`**: the latter omits
`--load-dynlib`, runs the solver interpreted and is 15–50× slower.

---

## Where to go next

| document | what is in it |
|---|---|
| [`docs/METHOD.md`](docs/METHOD.md) | how the proofs work — context shaping and why, the shape bridge, what a shape does and does not fix, realizability, the substrate |
| [`docs/RESULTS.md`](docs/RESULTS.md) | the per-property table, the composition accounting (which leaves the bytecode carries and which the shape does), the dispatch paths, the axiom sets |
| [`docs/LIMITATIONS.md`](docs/LIMITATIONS.md) | the honest register: what a reviewer should not believe, the coverage refutation, the `.prop`/`.exec` gap, the `admit` and axiom censuses, the open defects |
| [`docs/REPRODUCE.md`](docs/REPRODUCE.md) | build recipe, expected numbers, the censuses, provenance verification against wsc-poc |
| [`CONTRIBUTING.md`](CONTRIBUTING.md) | the four-point bar as the contribution protocol, the anti-tautology rule, the mandatory vacuity probe, house rules, good first issues |

## Repository layout

| path | what it is |
|---|---|
| `WSC.lean` | root module; imports the whole library, with a narrated import list |
| `WSC/Prep/` | `#prep_uplc` of the four production scripts at their budgets |
| `WSC/Shaped/` | the `Data`-skeleton shapes (`T1R`, `S1R`, `B1W`, …) and their realizability |
| `WSC/Props/`, `WSC/Props/Shaped/` | the six properties, shaped and unshaped |
| `WSC/Shaped/Probe/` | vacuity probes, ladders and **three modules that deliberately do not build**; see its own `README.md` |
| `WSC/Composition.lean` | the reduction of the top claim and its `LeafSet`s |
| `WSC/Coverage.lean` | the coverage question, stated in Lean and answered "no" |
| `WSC/Model/` | hand-written source-level models — **demoted**, no axiom and no bridge; kept for the ground-truth vocabulary and as the retraction certificates |
| `WSC/flats/` | the production bytecode and its provenance (`PROVENANCE.md`) |
| `WSC/goldens/` | golden transaction vectors, their manifest and the CEK step measurements |

## License

Apache-2.0 — see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE). The `.flat` bytecode and
`.json` golden vectors are copies of artifacts generated by
[`input-output-hk/wsc-poc`](https://github.com/input-output-hk/wsc-poc) (Apache-2.0);
provenance in [`WSC/flats/PROVENANCE.md`](WSC/flats/PROVENANCE.md).
