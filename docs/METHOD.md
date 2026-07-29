# METHOD — how the proofs work

This document explains the machinery: what is actually executed, what "shaping" is and
why the library is built on it, what a shape does and does not fix, how a shaped theorem
is connected back to a ledger-supplied `ScriptContext`, and what the three pinned
dependencies supply. [`docs/RESULTS.md`](RESULTS.md) is what was proved;
[`docs/LIMITATIONS.md`](LIMITATIONS.md) is what it does not establish.

---

## 1. The pipeline

```
 wsc-poc TextEnvelope JSON
   │  cborHex, verbatim              (WSC/flats/PROVENANCE.md — sha256, 4/4)
   ▼
 WSC/flats/*.flat  ──#import_uplc──▶  UPLC term      (PlutusCoreBlaster flat decoder)
   │
   │  #prep_uplc <name> <prog> <inputs-fn> K
   ▼
 <name>.exec  = fun leaves => cekExecuteProgram prog (inputs-fn leaves) K   -- computable
 <name>.prop  = (Optimize.main <name>.exec).run default                     -- noncomputable
   │
   ├── .exec  ──native_decide──▶  concrete witnesses, two-sided K measurements
   └── .prop  ──blaster/Z3────▶  the theorems
```

Four things follow from that diagram, and they are the shape of every caveat in this
repository.

**The step budget `K` is baked into the term.** `#prep_uplc … K` produces a run metered at
`K` CEK steps; exceeding it evaluates to `State.Error`, which makes `isSuccessful` false
and any `accept → POST` theorem vacuous past the bound. **No result covers unboundedly
large transactions.** `K` is chosen from measured golden step counts
(`WSC/goldens/K-MEASUREMENTS.md`) and every property's non-vacuity at its own `K` is a
theorem, not an assumption.

**The solver, not the kernel, closes the goals.** `blaster` translates the optimized term
to SMT, and on `Valid` closes the Lean goal by `admit`. What certifies a theorem is a
`✅ Valid` line in the build log. See [`LIMITATIONS.md`](LIMITATIONS.md) §"`sorry`-free is
false".

**`.prop` and `.exec` are different terms.** `Optimize.main` is an elaboration-time
`Expr → Expr` transformation, not a Lean function, so there is no congruence rule for it,
and `@X.prop = @X.exec := rfl` **fails in the kernel** — measured, and preserved as
`WSC/Shaped/Probe/BridgeProbe2FAILS.lean`. Theorems live on `.prop`; witnesses and every
measured `K` live on `.exec`. The equality (`PropExecFaithful`) is stated as a `def`, is
**not** an axiom, and is unproved.

**The inputs function is where a shape goes in.** That is the subject of the next section.

---

## 2. Shaping — what it is, and the measurement that forced it

A **shape** is a Lean function `σ : leaves → ScriptContext` whose entire `Data`
**skeleton** is closed — every list length, constructor tag, `Option` and nesting depth
fixed — while every **scalar leaf** (a `ByteString` or an `Integer`) is a free variable.
The prep's inputs function is `… :: purposeInputs (σ leaves)`, so `#prep_uplc` bakes the
skeleton in at elaboration time and the theorem quantifies over the leaves. Vocabulary and
doctrine live in `WSC/Shaped/Shape.lean`.

**Why it works.** Over a symbolic `Data` context every `unConstrData` / `unListData` /
`headList` / `chooseList` leaves a residual branch, and Z3 must reason about the
validator's whole branch structure. A closed skeleton collapses all of those at prep time;
what reaches the solver is a boolean combination of `equalsByteString` /
`lessThanByteString` / `equalsInteger` over the leaves.

**The measurement.** Shaping was not an aesthetic choice; it is the difference between a
verdict and no verdict.

| obligation | fully symbolic context | shaped context |
|---|---|---|
| P4a — an accepted mint runs the token's minting-logic script | `⚠️ Undetermined` at 296 s, 1,748 s and 3,208 s of Z3, all identical | **`✅ Valid` in ≈1 s** |
| P5 (escape-critical) — accept + `NonMember` ⟹ an authentic directory node covers `cs` | **killed at 5,241 s ≈ 87 min, no verdict** | **`✅ Valid` in ≈2 s** |

Same flats, same budgets, same postconditions, full control set. Nothing was weakened
except the class of transactions quantified over — and that class is published in full.

> ### ⚠ CORRECTION — the first row of that table is a BADLY CHOSEN EXAMPLE, and we are
> ### not quietly swapping in a different one
>
> **P4a now has an UNSHAPED proof, and it takes 1.9 s.**
> `WSC/Props/P4_MintingIdx.lean`'s `P4a_idx_burn0` proves exactly the obligation in row
> 1 — same flat, same UNSHAPED prep `WSC.appliedMinting900`, same budget 900, same
> postcondition, and *without* the `validMintingContext` hypothesis the original
> statement carries, so it is strictly stronger — by adding ONE hypothesis: the
> redeemer is the literal `BurnOnly 0`. Every list length in the context, including the
> withdrawal map's, stays symbolic. The class contains this library's own certified
> K = 784 accepting witness (`P4Idx.mctx_in_burn0`, kernel-checked).
>
> So the specific measurement chosen to motivate shaping had a cheaper route that we
> did not find until much later. That is a defect in the argument as presented, and it
> is recorded here rather than repaired by substituting a luckier example.
>
> **What survives, and it is the substance of the section:**
>
> * **Shaping is still necessary for the heavy validators, and that is now measured
>   rather than argued.** Row 2 (P5) is untouched — no unshaped route to it exists.
>   Against the *unshaped* P4a and P3 goals we swept `smt.random-seed` (0–31 and 0–23
>   respectively, plus 3/7/42/1337 at a **900 s** cap) and **eleven** distinct Z3
>   configurations (proofs off, `auto_config` on, `mbqi` off, no
>   `pull-nested-quantifiers`, `macro_finder` off, `qi.eager_threshold 100`,
>   `case_split 5`, `relevancy 0`, `arith.solver 2`, `threads 4`, baseline):
>   **0 hits, 11/11 timeout.** No seed and no Z3 configuration touches an unshaped
>   goal. The prep-cost half of the argument (below) is untouched by any of this.
> * **The SMT-level reason, which is a 2-second check on any new goal.** Dumping the
>   query Blaster emits (`only-smt-lib` + `dump-smt-lib`) shows term size is *not* the
>   predictor — every query is 200–310 KB — but the count of quantified
>   well-formedness axioms is: **3–4** `isList`/`isData` axioms for the shaped queries
>   against **14** for the unshaped ones, one per symbolic recursive `TxInfo`
>   structure that survives shaping. *That* is what prep-shaping buys, measured at the
>   SMT level.
> * **What P4a's cheap proof actually shows** is that pinning ONE `Data` field to a
>   LITERAL can drop a goal out of the 14-axiom class without freezing a single list —
>   for the base and issuance validators only, and only up to a measured index. It is
>   a second, incomparable technique, not a replacement. Its own residual is described
>   in [`LIMITATIONS.md`](LIMITATIONS.md).

### 2.1 Prior art, corrected: the entire upstream suite is unshaped

An earlier draft of this document contrasted upstream CLAB's `Governance` proofs
("over a symbolic context") with ours ("shaped"), which reads as a technique gap on our
side. **That contrast was wrong, and the corrected version is a stronger claim, not a
weaker one.**

`Governance`'s prep is `#prep_uplc appliedGovernance governance proposingInputs 9000`,
and `proposingInputs` (`CardanoLedgerApi/V3/Contexts.lean:741`) is

```lean
def proposingInputs (ctx : ScriptContext) : List Term :=
  match ctx.scriptContextScriptInfo with
  | .ProposingScript .. => [toTerm ctx]
  | _ => [Term.Error]
```

— a **purpose discriminator**, not a shape. It freezes no list length, no constructor
tag and no `Option` presence. It is the *same class of inputs function as our own*
`WSC.baseInputs` and `WSC.mintingPolicyInputs900`. The same is true of every other
inputs function upstream ships: `spendingInputs` (HelloWorld 10000, UnlockPIN 10000,
SellNFT 1800), `mintingPolicyInputs` (1200), `oracleInputs` (10000). **The entire
upstream test suite is unshaped, and upstream has never needed prep-shaping.** The real
finding is that **our validators are the first ones where unshaped does not scale.**

The mechanism that makes Governance close is in its *hypotheses*, not its prep:
`hasParamProposalWithValue` pins a `Data` **skeleton at the exact field the validator
navigates** — `proposal.ppGovernanceAction = Data.Constr 0 [_, Data.Map changes, _]`,
tag 0, exactly 3 fields, middle one a `Map` — while leaving the length of `changes`
free. That is a *value* equation the Lean-level optimizer can substitute. Ours would
have to pin a list **length**, which no hypothesis folds away. §"What does not work"
below has the controlled measurement.

One thing our bar has that theirs does not: **there is no vacuity probe anywhere in the
upstream Governance module.** If a `hasParamProposalWithValue` class were empty, the
corresponding theorem would be `Valid` and say nothing, and nothing upstream would
catch it.

Calibration on our hardware, so the comparison is not hypothetical: Governance prep at
fuel 9000 = **66.5 s**; its `Properties.lean`, 20/20 `✅ Valid` = **33 s**. The
technique reproduces.

### 2.2 What does NOT work — measured negatives, so nobody spends the weeks again

Every row here cost real time to establish. They are recorded with numbers because a
measured negative is the cheapest thing this project can hand the next person.

| attempted technique | what was measured | verdict |
|---|---|---|
| **Hypothesis-shaping as a REPLACEMENT for prep-shaping** (impose the shape as a `Bool` predicate over an unshaped prep, Governance-style) | The **same class** — a 2-entry withdrawal map — is `✅ Valid` in **4.6 s** when frozen in the prep (SHAPE B1W, `WSC/Props/P3_BaseWdrl.lean`) and `⚠️ Undetermined` at **608 s** when imposed as a hypothesis. The hypothesis *is* reaching the solver: its vacuity probe returns `✅ Expected Falsified` in 0.99 s. `wdrlLenLe2`, `wdrlLen3` and a redeemer-skeleton predicate all behave the same way. | **DEAD as a replacement.** A hypothesis helps only when it is an equation to a **closed term the Lean-level optimizer can substitute** — which is why Governance's `Data`-value hypothesis works and our list-length hypotheses do not. |
| **Collapsing the redeemer-index ladder with a bounded symbolic index** | `0 ≤ i ≤ 2` with `i` symbolic: `⚠️ Undetermined` at **608 s**. Each of i = 0, 1, 2 individually: `✅ Valid` in **1.8 s**. | **DEAD with the current stack.** This is the minimal reproducer for the one Blaster change that would generalise the index family: case-split a bounded symbolic index at the **Lean** level (substitute each literal and fold) instead of handing Z3 the disjunction. |
| **Closed-term extraction** — lift a helper (`poutputsContainExpectedValueAtCred`) to its own closed UPLC term and verify it standalone | At an identical budget of 800 the **4.5×-smaller** extracted helper (603 UPLC nodes vs 2,785) cost **152 s of prep against 2.40 s for the whole validator — a 63× REGRESSION**. Cause: with a symbolic `ScriptContext` the validator spends its first ~800 steps in deterministic decoding, whereas the helper's arguments **are** the list it walks, so symbolic branching starts at step ~0. And composition back is infeasible: only **20 of 603 nodes (3.3 %)** of the extracted term occur verbatim in the production validator (35 % under index-blind equality), because Plutarch hoists and inlines the helper differently in context — so no syntactic substitution lemma exists. | **DEAD as a tractability technique.** Extraction front-loads branching rather than removing it. It yields standalone lemmas that cannot be composed into end-to-end results. |
| **`unfold-depth`** (Blaster option, documented default 100) | `grep -rn unfoldDepth` over the whole pinned package returns exactly **two** hits: the field declaration (`Blaster/Command/Options.lean:29`) and the parser (`Blaster/Command/Syntax.lean:50`). It is **written and read nowhere**. There is no Blaster-side unfolding to bound: recursive Lean functions are emitted as SMT-LIB `define-fun-rec` (`Blaster/Smt/EmitCommand.lean:296-307`), so the unfolding is done by **Z3's recfun engine**, whose expansion budget Blaster does not expose at all. Confirmed empirically: `unfold-depth: 0` on a goal that *needs* recursion decided is still `✅ Valid`, and 0 / 100 / 5000 give per-phase timings of 0.611 / 0.601 / 0.593 s — noise. | **DEAD KNOB. Do not sweep it.** |
| **`max-depth`** (default 10) | Read only by `Blaster/StateMachine/StateMachine.lean:71,74`, consumed only by `StateMachine/{BMC,KInduction}.lean`, and reachable only through the separate `#bmc` / `#kind` command elaborators. `#blaster` never enters that module. | **DEAD KNOB on this code path.** |
| **More solver time** | P4a unshaped returns `⚠️ Undetermined` at 296 s, 1,748 s and 3,208 s — three *identical* verdicts. `z3 -st` on a comparable goal shows why: at a winning seed it is `unsat` in 0.28 s with 153 conflicts and 27.8 MB peak; at a losing one it times out having allocated 1.1 × 10¹¹ words. The behaviour is **bimodal, not slow**. | **DEAD.** If a goal returns identical `Undetermined` at 300 s and 3,000 s it will return it at 30,000 s. Give it one honest attempt with an explicit cap. |

The one knob that is **not** dead is `random-seed` — see §2.3.

### 2.3 `random-seed` — live, useful, and dangerous if used globally

`random-seed` reaches Z3 (`Blaster/Smt/Env.lean:614`, `(set-option :smt.random-seed n)`).
Note `Blaster/Command/Syntax.lean:101` maps **`0 → none`**, so `random-seed: 0` is the
*no-seed control*, not "seed zero"; Z3's own default seed **is** 0 and it is pathological
on some of our queries.

Pinning a measured seed per stanza closed **three obligations this library previously
recorded as `⚠️ Undetermined`**, two of which were open audit riders (F19):

| goal | at the default | at the pinned seed | hit rate over seeds 0–99 |
|---|---|---|---|
| SHAPE L2R, the `noEscape` headline, proved DIRECTLY | `⚠️ Undetermined` @ 300 s | **`✅ Valid`, seed 7** | 56 / 100 |
| SHAPE L2R, the C1 minting-logic conjunct | `⚠️ Undetermined` @ 300 s | **`✅ Valid`, seed 7** | 94 / 100 |
| SHAPE G3's P5 | `⚠️ Undetermined` @ 906 s | `✅ Valid`, seeds 8 and 32 | 2 / 80 |

**Rules, all of them measured:**

1. **Never set a seed globally.** Seed 17 turns `L2Probe.lean`'s `L2_noEscape` — `✅ Valid`
   at the default — into `⚠️ Undetermined`. Pin per stanza against a measured value.
2. **Always ship a guard that must be SAT at the same seed.** A `Valid` is an `unsat` on
   the negated goal, which an *inconsistent* encoding would also produce. The vacuity and
   tightness stanzas re-run at the same seed are the only cheap discriminator.
3. **Record the hit rate next to the seed.** 94 % and 2.5 % are very different maintenance
   stories: a 2.5 % seed will need re-hunting after any perturbation.
4. **The failure mode is safe.** `Undetermined` never admits — a re-rolled seed (a z3 bump,
   a re-prep, an edit to the statement) breaks the build loudly. It cannot manufacture a
   false proof. It is deterministic, not probabilistic: same seed + same query + same z3 ⟹
   same answer.
5. **Sweep against the dumped query, not through `lake build`.**
   `#blaster (only-smt-lib: 1) (dump-smt-lib: 1)` reconstructs the exact query in ~2 s;
   sweeping z3 directly costs ~0.5 s per point instead of one `lake build` per point
   (a 100-seed sweep is ~1 min instead of ~8 h), and reaches Z3 options Blaster does not
   expose.

**The prep-cost wall is the other half of the argument.** Unshaped `#prep_uplc` is
exponential in the budget with a steepening slope: `programmableLogicGlobal` at 600 is
2.0 s and at 1600 is ≈38 s, and at 3300 it has never completed (killed at >75 min);
`programmableTokenMinting` at 1300 is 5.3 s and at 1700 did not finish in 48.6 min;
`programmableSeize` at 2000 never completed in 77 min. Shaped preps are essentially
budget-independent: ≈1 s each, ≈3.5 s for the largest (S1R). Figures and method:
`WSC/goldens/K-MEASUREMENTS.md` §9 — and **always measure with `lake build`**, never
`lake env lean`, which omits `--load-dynlib`, runs the solver interpreted and is 15–50×
slower. An earlier prep-cost table taken that way was 6–57× pessimistic and caused a task
to skip work as unaffordable.

**What shaping must not do.** Security-relevant content stays symbolic. Every shape keeps
free exactly the objects its postcondition talks about; freezing one of those would make
the theorem true by construction. Each shape's fixed dimensions are listed in the header of
its prep module.

---

## 3. What a shape actually fixes

| kind | examples | can a shape parameterise over it? |
|---|---|---|
| **leaf scalars** | every `ByteString`, every `Integer` — hashes, quantities, ada amounts, fee, redeemer indices | **yes** — these are the shape's free leaves, and they are symbolic |
| **list lengths and constructor tags** — the `Data` skeleton | how many inputs / reference inputs / outputs / withdrawals / redeemer entries / signatories / certificates / datum witnesses / mint policies / token names per policy; `Credential` tag; staking-reference tag; datum tag; `Option` presence; validity-interval bound tags | **no.** Freezing them is precisely what makes `#prep_uplc` tractable. Escaping one needs a NEW SHAPE — a new prep, new theorems, a new vacuity probe |

The library has **16** re-cut shapes with **586 free leaves between them**, and that is the
entire symbolic surface of the work. Everything else about every context reasoned about
here is a constant. The roster, with the five list dimensions each pins:

| shape | builder | leaves | in | ref | out | wdrl | mint |
|---|---|---|---|---|---|---|---|
| G1R | `globalRShapedCtx` | 31 | 1 | 2 | 1 | 1 | 1 |
| G6R | `memberRShapedCtx` | 24 | 1 | 1 | 2 | 1 | 1 |
| T1R | `p1RShapedCtx` | 39 | 2 | 2 | 2 | 2 | 0 |
| T2R | `p1RShapedMintCtx` | 41 | 2 | 2 | 2 | 2 | 1 |
| T3R | `p1BCShapedCtx` | 44 | 2 | 2 | 2 | 2 | 0 |
| T4R | `p1AggRCtx` | 42 | 3 | 2 | 2 | 2 | 0 |
| T6R | `p1ROutCtx` | 41 | 2 | 2 | 3 | 2 | 0 |
| T7R | `p1ROutMintCtx` | 43 | 2 | 2 | 3 | 2 | 1 |
| T8R | `p1SOwnCtx` | 42 | 2 | 2 | 2 | 3 | 0 |
| M1R | `mintRCtx` | 18 | 1 | 0 | 1 | 1 | 1 |
| M2R | `mintRCtxIdx` | 19 | 1 | 0 | 1 | 1 | 1 |
| L1R | `localRCtx` | 36 | 1 | 2 | 2 | 1 | 1 |
| L2R | `localRCtxIdx` | 37 | 1 | 2 | 2 | 1 | 1 |
| DT1R | `dtRCtx` | 39 | 1 | 2 | 2 | 2 | 1 |
| DS1R | `dsRCtx` | 39 | 1 | 2 | 2 | 2 | 1 |
| S1R | `seizeRCtx` | 51 | 2 | 2 | 2 | 2 | 1 |

**Five dimensions every one of them freezes**, proved at every leaf assignment by
`WSC.Coverage.family_invariants` (no solver, no `native_decide`, no project axiom):

| field | what the shapes allow | what the ledger allows |
|---|---|---|
| `txInfoSignatories` | 0 or 1 | any sorted list of required signers |
| `txInfoReferenceInputs` | 0, 1 or 2 | any list |
| `txInfoValidRange` | a **finite** lower bound only | `NegInf` / `Finite` / `PosInf`, either closure |
| `txInfoTxCerts` | `[]` | any certificate list |
| `txInfoData` | `[]` | any sorted datum witness map |

The last two are dimensions **no shape in this library has ever populated** — 32/32 shaped
context builders assign `[]`, verified by grep in CI. Those five are also exactly where the
coverage refutation lands: see [`LIMITATIONS.md`](LIMITATIONS.md) §"Coverage".

---

## 4. The shape bridge

A shaped theorem is about `appliedXShaped.prop leaves`. The composition and the
`LR_BUDGET_*` axioms trade against `isSuccessful (appliedX.prop params ctx)` for a
ledger-supplied `ctx`. `WSC/ShapeBridge.lean` connects them, in three levels:

* **Level 1/2** — the shaped inputs list equals the unshaped inputs function applied to
  `σ leaves`. This is ordinary congruence at the `.exec` level and is **kernel-checked
  `rfl`**, 16 of them, zero axioms.
* **Level 3, Tier A** — the right-hand side is the *unshaped prep's* `.prop` at the same
  budget. Six shapes are bridged this way (`bridge_B1`, `M1`, `M2`, `G1`, `GIdx`, `GNIdx`),
  by `blaster`, `✅ Valid`. **Tier A does not depend on `PropExecFaithful`** — both sides
  are `.prop`.
* **Level 3, Tier B** — the right-hand side is the raw metered run `Runs.XRun K`. Ten
  shapes. This is the tier that carries the `.prop`/`.exec` residual.

Two bridges are actually **consumed** by a composed result: `exec_T1R`/`bridge_T1R`
(transfer) and `exec_S1R`/`bridge_S1R` (seize). The other fourteen are at pre-re-cut shapes
and nothing uses them; writing the remaining bridges is mechanical, consuming them is not.

**The residual, precisely.** `PropExecFaithful X : X.prop = X.exec`, stated as a
`Prop`-valued **`def`, not an axiom**. Evidence for it: every rewrite `Optimize.main`
applies has a proved equivalence lemma in Blaster. Evidence against taking it on faith:
defect D6 — `#prep_uplc` once emitted a kernel-**ill-typed** `Blaster.dite'` because the
condition and the branch binders were optimized independently, so the transformation is
demonstrably not unconditionally well-behaved. That is why the residual is written down
rather than assumed. The cleanest fix is upstream: have `#prep_uplc` emit a fourth
declaration `X.prop_eq_exec`, assembled from the per-rewrite equivalence lemmas the
optimizer already applies.

---

## 5. The four-point bar, and the two rules that make a verdict mean something

The contribution protocol is [`CONTRIBUTING.md`](../CONTRIBUTING.md); the short form is
that a UPLC result is not finished until (1) the theorem is `✅ Valid` at an explicit
solver timeout, (2) a **vacuity probe at its own prep term and own shape** returns
`✅ Expected Falsified`, (3) a concrete accepting CEK witness exists with **K pinned
two-sided**, and (4) the shape is **realizable** with a certified inhabitant. Two of those
deserve their rationale here.

**The vacuity probe is not decoration.** A theorem whose acceptance hypothesis is
unsatisfiable is `Valid` and says nothing, and neither the verdict, the axiom census nor
the marker table can tell. That happened: P6 at SHAPE G6, budget 2500, returned `✅ Valid`
over an accept-UNSAT class. Only the probe caught it. It is preserved rather than deleted,
as `WSC/Shaped/Probe/G6Vacuous2500.lean`. The standing invariant is that every prep/run
term carrying an accept-hypothesis theorem also carries a probe at that same term —
checked by mechanical identifier extraction, not by reading docstrings.

**The anti-tautology rule.** A postcondition is written in **ground-truth vocabulary** — an
independent structural recursion over the transaction's own lists (`Model.outSum`/`inSum`,
`P2.sumOutAtBase`, `noEscape`) — and **never mentions a validator function**. The validator
appears only in the hypothesis. `WSC/Model/Ground.lean` is the home of that vocabulary and
is deliberately not a model of any validator; it does not import the source-level
transcriptions and the separation is enforced by an explicit import note. Each headline is
also accompanied by a real *rejected* transaction of the same shape, so the excluded case
is exhibited rather than asserted: `P1RShapedWitness.ctxEscape_quantities` gives
`outSum = 3 < inSum = 5` and the real CEK rejects it with 4400 steps still available — a
genuine refusal, not budget exhaustion.

---

## 6. Realizability, and Conway's redeemer rule

**The single most important finding of this work was that every shape in the library was
unrealizable.** A tractable prep needs the redeemer map inside the frozen skeleton, so
every early shape baked a one-entry redeemer map — while every one of them baked a
two-entry withdrawal map whose entries are both script credentials. Conway UTXOW
(`MissingRedeemers` / `hasExactSetOfRedeemers`) demands one redeemer entry per script
witness, so those classes are **empty as classes of ledger transactions**, and six
already-proved properties were, at that moment, true statements about the empty set. The
emptiness proofs are in `WSC/Props/Shaped/ShapeRealizability.lean` and
`GlobalRealizability.lean`; for SHAPE T1 the proof needs no new assumption at all.

All shapes were re-cut to carry exactly the redeemer entries the rule demands, every
property re-proved over them, and the repair verified **in both directions** —
`RealizableShapes.all_recut_witnesses_redeemersExact` (new witnesses pass) and
`all_old_witnesses_fail_c3_coverage` (retired witnesses provably fail). Every witness K was
measured unchanged by the re-cut, which is evidence that the validators never dereference
`txInfoRedeemers`, except `DelegateSeize`.

So a new shape must come with a **certified inhabitant** satisfying `validXContext` for the
right purpose, **both halves** of `hasExactSetOfRedeemers` (every needed script has a
redeemer *and* every redeemer is needed — half of the rule is not the rule), and real-CEK
acceptance with K pinned.

**One caveat you must respect.** CLAB's predicate is the *all-Plutus specialisation* of the
ledger rule. Conway's `redeemersNeeded` keeps a needed `(purpose, hash)` pair only if the
script found is `not (isNativeScript script)`, and `isNativeScript` is a predicate on a
script **body** — `TxInfo` carries only script hashes and no language tags, so the filter
is **not expressible in the PlutusV3 API at all**. (The companion `scriptsProvided` filter
*is* a no-op, guaranteed by `babbageMissingScripts`, so dropping it costs nothing.) Used
**positively** the predicate is conservative and safe. Used **negatively** it asserts more
than the ledger guarantees: six emptiness results therefore carry an explicit
`¬ isNative w` side condition **in their type**, and the direction of the error is a pair
of theorems (`redeemerCoverageModNative_of_allPlutus` positive;
`coveredByNonNative_strictly_weaker` and `noExtra_not_conservative` negative, by explicit
counterexample) rather than a comment.

"Realizable" here means `validScriptContext` plus Conway's exact-redeemer rule, and
`WSC/Realizability.lean` is explicit that this is **necessary, not sufficient**: fees
against real protocol parameters, witness-set agreement and the UTxO set are unmodelled,
and `WSC.OnChain` is opaque.

---

## 7. Goldens — differential testing against real ledger verdicts

Thirteen golden transactions are dumped from wsc-poc's own on-chain benchmark catalogue,
each one verified by re-running the **actual compiled production script** on the dumped
context at PV11 through `PlutusLedgerApi.V3.evaluateScriptCounting`: 9 accepting, 4
rejecting. They are decoded into Lean `ScriptContext`s (`WSC/Goldens/`) and checked against
the ledger predicates. Manifest, provenance and the per-golden scenarios:
`WSC/goldens/MANIFEST.md`. Step counts, two-sided, and the `ExBudget` agreement check:
`WSC/goldens/K-MEASUREMENTS.md`.

What that suite is for, and what it found:

* **An independent-implementation agreement check.** PlutusCoreBlaster's metered CEK
  reproduces the Haskell ledger's `ExBudget` **exactly, to the unit, on all nine accepting
  goldens.** Getting there required fixing a PCB cost-table bug that only the post-#112
  seize goldens could expose (`unValueData`/`valueData` carried plutus-core 1.57
  coefficients in an otherwise-1.63 table); the arithmetic of the discrepancy closes to the
  unit, which is what makes it a diagnosis rather than a guess.
* **A CardanoLedgerApi ordering defect that had silently made a whole class of theorems
  vacuous.** `ScriptPurpose`s and `Credential`s were compared in the *Plutus constructor*
  order; `cardano-ledger` emits `txInfoRedeemers` in `ConwayPlutusPurpose AsIx` order and
  never re-sorts. Since every programmable-token mint carries both a spending and a minting
  redeemer, `validMintingContext` was **unsatisfiable on P4's entire target class**. Fixed
  upstream by adopting the ledger's order (and the ledger's `Credential` order with it),
  rather than by weakening the predicate.
* **A separation of harness artifacts from library defects, done mechanically.** Of the
  original 13/13 `validXContext` failures, three classes were context-generator bugs the
  real ledger independently forbids — zero `txInfoFee` (13/13), a descending
  script-credential withdrawal pair (3/13), lovelace-free outputs (2/13) — and one was the
  CLAB defect above. Telling them apart was done by machine
  (`Audit.order_violations_are_all_A2`, `order_failures_are_order_only`), not by argument,
  and in two of four cases the *builder*, not the library, turned out to be the cause. The
  pre-builder-fix vectors are kept under `WSC/goldens/pre-fix/` for exactly that reason: a
  correction you cannot re-check is not a correction. After the fixes, **all 9 accepting
  goldens satisfy CLAB's `validXContext`** and the 3 remaining failures are
  tamper-intrinsic.
* **What it does not establish.** These contexts are benchmark-harness-built, not captured
  from a node. `LR_CTX` — that every real invocation of these validators receives a context
  satisfying `validScriptContext` — remains an axiom, with every conjunct mapped to a cited
  Cardano ledger rule. Capturing contexts from a real ledger and putting them through the
  same audit is the highest-value fidelity work outstanding.

---

## 8. The substrate — what the three pinned dependencies supply

All three are `require … from git … @ "<full 40-hex sha>"`, which `lake` checks out by
object id. **Do not replace a SHA with a branch name**: `lake` does not enforce the `rev`
key on a `"type": "path"` entry, and until these branches were published the recorded
revisions were documentation rather than a lock.

| package | rev | why it is load-bearing |
|---|---|---|
| `Blaster` | `4d320dd` | the **D6** fix — `optimizeDITE` rebuilds both branch binder types from the *final* condition. Without it `WSC/Prep/Global1600.lean` and the shaped seize prep die with a kernel `application type mismatch`, so P1/P2/P5/P6 are **not even statable**. Verdict-neutral where it is not fatal: the eight `WSC/Props/Shaped/P4*` modules give byte-identical counts (42 Valid + 23 Expected Falsified) with and without it |
| `PlutusCore` | `3fdd3fb` | the seven CIP-153 `Value` builtins at flat tags **94–100** plus the cost-coefficient fix. Without them `programmableLogicGlobal.flat` **and** `programmableSeize.flat` do not DECODE at all — the recorded negative control is `WSC/Prep/Global.lean:10-13`, *"Could not decode program!"* |
| `CardanoLedgerApi` | `09383b6` | the ordering fix of §7 and the transcription of Conway UTXOW's `hasExactSetOfRedeemers` — prerequisites for every realizability result here |

**On the fidelity of the `Value` builtins**, since two production validators cannot be read
without them: the flat tags were read off `plutus-core`'s own
`instance Flat DefaultFun` (encode `InsertCoin -> 94` … `UnValueData -> 99`, `ScaleValue`
at 100) rather than guessed — guessing is unsafe, since tags 89–91 are present-but-commented
upstream, so "next free number" is wrong. Arities and signatures come from
`Builtins.hs`, the universe tag (13 → `TypeValue`) from `Universe.hs`, the semantics from a
full read of `Value.hs` (`maxKeyLen = 32`, `Quantity` bounds ±2^127, `insertCoin`
amount-0 → delete, `unionValue` overflow-fail and zero-drop, `valueContains` failing on
negatives in either argument, `unValueData`'s ascending/non-empty validation), and the cost
formulas plus size measures from `CostingFun/Core.hs` and `ExMemoryUsage.hs`. Six
deliberate deviations from `Value.hs` are documented in-code in PlutusCoreBlaster — all
short-circuits and error-ordering collapses that are observationally transparent for
normalized values. The negative control that the whole chain is doing real work: without
these builtins the global flat does not decode.

**Bytecode provenance.** Each `.flat` is byte-identical to the `cborHex` string of the
named **unapplied** production TextEnvelope JSON at wsc-poc `2306678`; the recipe and the
four sha256s are in [`WSC/flats/PROVENANCE.md`](../WSC/flats/PROVENANCE.md), re-verified
4/4 at every audit and gated in CI. "Unapplied" is confirmed by the same check — every
deployment parameter is still a lambda and is supplied Lean-side by the `*Inputs` functions
in `WSC/Prep/`, so no theorem can quietly be about a partially applied term.

---

## 9. Legacy label glossary

In-source docstrings cite labels from the design and campaign documents this repository
consolidated. The labels are kept because they are load-bearing in the Lean sources — they
name specific obligations, tiers and lemmas — and because rewriting a hundred docstrings
around them would risk changing what they say.

**Read a citation like `docs/METHOD.md §5.1` or `docs/METHOD.md §3-P1` as a label, not as a
heading of this file.** Where a cited section number does not match one of this document's
own headings (§1–§9), it is one of the design document's, and the table below is the key.

| label | meaning |
|---|---|
| **Tier 0.1 / 0.2** | ground-truth vocabulary (`ScriptContext` fields only, no validator function) / model-level positive witness |
| **Tier 3.1** | the requirement that each of the containment dispatch's three paths independently imply the aggregate bound — see [`RESULTS.md`](RESULTS.md) §3 |
| **Tier 3.3** | containment is asserted at the base **payment** credential, not at the full address |
| **Tier 5.1 / 5.3** | the composition's per-transaction stratum (one shared `TxInfo` per step) / non-circularity: a delegating arm only witnesses that a sibling validator runs |
| **§3** | the per-property statements — `outAtBase` / `inAtBase` and the six postconditions, in the sum form `WSC/Model/Ground.lean` supplies |
| **§3-P1 lemma `L1.x`** | the sub-lemmas of the P1 containment argument (`L1.3` = `pvalueFromCred` errors rather than skips on a malformed entry) |
| **§5.1** | the composition's inductive invariant `I(L)`, with `OutOfBase`, `R(L)`, `L-monotone` and `L-mint-needs-reg` — now `WSC/Composition.lean` |
| **§5.2** | the reduction of that invariant to per-transaction preservation, and its branch analysis — now `WSC/Composition.lean` |
| **§5.3** | the grouping and naming of the assumption base (`LR1`–`LR7`, `TS1`–`TS5`, `lr_scriptcontext_faithful` = `LR6`) — now `WSC/Honest.lean` |
| **`L2.5`** | P2 does not claim the directory node is authentic; that is P5's job |
| **ADDENDUM v3** | the binding review resolutions `E1`–`E11` below |
| **§2 route B3** | the source-model fallback route in the phase plan — **dead** (see `route B3` above) |
| **§2 layer F** | the tractability spike's layer F: the real CIP-153 `Value` denotations, three of whose four lemmas the solver could not close as written — the finding that forced blaster-friendly restatements upstream |
| **§3-P1 … §3-P6** | the per-property statements of §3, one per property (`§3-P1` = the transfer containment inequality, `§3-P2` = the seize structure/containment pair, and so on) |
| **`D3`** | the ground-truth gate: a postcondition may name `ScriptContext` fields and nothing else — the anti-tautology rule of §5 |
| **route B3** | the source-model route — **dead**, both faithfulness axioms refuted and deleted |
| **ADDENDUM E1** | bounded-transaction scope: every UPLC result is bounded by a CEK step budget, stated everywhere |
| **ADDENDUM E2 / E10** | the empirical tractability spike that gated P1/P2, and the relabelled PROVEN/ASSUMED/DEFERRED partition |
| **ADDENDUM E3 / E4** | P5's postcondition is the covering-node witness; `DirWF` strengthened to three conjuncts (a fourth, interval, was added later) |
| **ADDENDUM E5** | the `LR_CTX` axiom — every real invocation receives a `validScriptContext` |
| **ADDENDUM E6 / E7 / E8** | the non-negativity axiom; the flat-provenance gate; the golden-CBOR redeemer gate |
| **ADDENDUM E11** | substrate pins — now superseded by `lakefile.lean`'s git SHAs |
| **`LR1`–`LR7`, `TS1`–`TS5`** | the ledger-rule and token-scheme axiom families in `WSC/Honest.lean`; only a subset is reached by any top-level theorem (see [`LIMITATIONS.md`](LIMITATIONS.md) §"Axiom census") |
| **`D1`/`D2`** | the CardanoLedgerApi `ScriptPurpose` / `Credential` ordering defects — fixed upstream (§7) |
| **`D6`/`D8`** | the Blaster `dite'` binder-retyping defect and the global-prep kernel failure it caused — fixed upstream (§8) |
| **`D9`** | **retracted — there is no such defect.** It was an artifact of a bad workspace patch to Blaster; the two probe modules that bisected it (`WSC/Shaped/Probe/D9{Probe,Budget}.lean`) keep their names because they are load-bearing vacuity probes for SHAPES T1R and T8R. If an "expanding vector" SMT error reappears, check the Blaster pin before assuming a backend bug |
| **`F`n / stage codes (A3, C4, E5, G3, H1, H2, N1–N6, R1, R2)** | audit findings and campaign stages. The findings that are still open or still binding are all in [`LIMITATIONS.md`](LIMITATIONS.md); the stage narrative is not preserved |
