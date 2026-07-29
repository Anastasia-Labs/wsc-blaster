# LIMITATIONS — the honest register

This is the document to read before quoting anything from this repository. It is
deliberately self-critical and, where it disagrees with any other file here, it wins.

---

## 0. The plain statement

The target sentence is **"in an honest deployment, programmable tokens cannot exist
outside the mini-ledger."**

**It is not proved. It is not nearly proved. What exists is a reduction plus six bounded
facts about the real code.** Precisely:

1. The sentence is reduced, by machine, to **four leaf obligations plus 25–28 named
   assumptions**. The reduction is the durable asset: anyone who later discharges the four
   leaves over an unrestricted class gets the sentence. The count is a **floor, not a
   ceiling** — it is what today's proof term consumes, and a stronger result will consume
   more, not fewer.
2. **Six safety properties of the four production validators are proved against the real
   compiled bytecode**, whose byte-identity to the deployment is cryptographically
   re-verified 4/4 at every audit. These are genuine facts about the deployed programs.
3. All four leaf obligations are discharged, with no remaining hypothesis, over **two
   specific classes** — one transfer, one seize. **On each side, exactly one of the four
   leaves is carried by the bytecode; the other three are true because the class is too
   narrow for them to arise.** One quarter code, three quarters narrowness. That ratio has
   never improved.
4. **The classes provably do not cover real traffic** (§1).

So: the work establishes that the containment claim reduces cleanly to four checkable
obligations, that six specific safety behaviours of the deployed code hold within measured
bounds, and that **the technique used to prove them cannot be scaled to the full claim**.
The last of those is the most valuable thing here, and it is a negative result the project
produced about itself.

---

## 1. Coverage — CRITICAL, and PROVED FALSE

No argument exists that the shapes exhaust the transactions the claim is about, and that
absence has been replaced by a **machine-checked refutation**.

`WSC.Coverage.not_covers_at_T1R_size : ¬ Covers recutFamily ValidRewarding (SizeBound 2 2 2 2 0)`
— at SHAPE T1R's own size — exhibits three transactions that are

* `validRewardingContext ∧ redeemersExactAllPlutus` (ledger-valid and Conway-redeemer-exact),
* **accepted** by the real CEK running the production `programmableLogicGlobal`,
* costing **exactly 2,603 steps**, byte-identical to the certified inhabitant's own K,
* and outside **every** shape in the family.

Each differs from the certified inhabitant in exactly one `Data`-skeleton feature, with
every leaf scalar untouched: two signatories; a third reference input; an `always` validity
range. Two are **list-length** changes and one is a **constructor tag**. *No shape
parameterisation reaches any of them* — escaping one needs a new shape, a new prep, new
theorems and a new probe. **0 project axioms, no `sorryAx`.**

A transcription control rules out the trivial explanation: `Coverage.ctxOk_in_family` puts
the campaign's own certified inhabitant *inside* `rangeT1R`, so `¬ Covers` cannot be an
artefact of a mis-copied binder list.

**The enumeration route is priced out.** `native_decide`-checked skeleton counts:

| bound | `Data` skeletons | cost for ONE property at the measured 3.3 s/shape |
|---|---|---|
| SHAPE M1R's size | 995,328 | — |
| the smallest bound admitting a real transfer (1 input, **2** reference inputs, 1 output) | **9,269,489,664** | **≈ 971 CPU-years** |
| SHAPE T1R's own size | 305,258,198,870,016 | ≈ 3.2 × 10⁷ CPU-years |

Two reference inputs is not padding: the global validator cannot run without its params
reference input plus the directory node its redeemer indexes.

### Calibration — the difference between "not proved" and "false"

| statement | status |
|---|---|
| *"the re-cut shapes cover the ledger-valid rewarding contexts at `SizeBound 2 2 2 2 0`"* | **PROVED FALSE.** There is a Lean term for its negation, with no `sorryAx` and no project axiom, discharged by three independent witnesses |
| *"coverage is unachievable"* | **NOT PROVED, either way.** A larger family could cover a smaller bound. The 971-CPU-year figure is an *arithmetic* argument that it is unaffordable, and arithmetic is not a proof of impossibility. **No Lean artifact asserts it and this document does not claim it** |
| *"a property fails on the missed transactions"* | **NOT CLAIMED.** The validator accepts all three. Whether P1's postcondition holds on them is simply **not evaluated anywhere** — that is what the gap *is* |

**One bookkeeping caveat.** `Coverage.lean`'s family names twelve shapes and was not
extended with a `rangeL2R` disjunct when SHAPE L2R landed. This weakens nothing — the
result is *negative*, so a further disjunct could only make it harder to hold — but
`not_covers_at_T1R_size` does not mention L2R and must not be quoted as if it did. Adding
the disjunct is a small, purely mechanical job.

**Two cheap partial repairs exist and change nothing.** `txInfoTxCerts` and `txInfoData` are
`[]` in all 16 shapes and are ledger fields the validators never dereference; a shape
variant carrying one entry each would cost ≈1.3 s of prep per shape. It would not move any
coverage verdict, because the list-length axes remain. This is recorded only so that nobody
mistakes the counterexamples for a defect a small edit removes.

### 1.1 P3 and P4a have a SECOND residual, of a different and smaller kind

Everything above is about the **skeleton residual** — the shaped classes and what they
miss. For two obligations there is now also a **per-index residual**, and the two are
independent. This is an improvement, and it is described here rather than in the results
document because it is a limitation either way.

`WSC/Props/P3_BaseIdx.lean` and `WSC/Props/P4_MintingIdx.lean` prove P3 and P4a over the
**UNSHAPED** preps — nothing is frozen at elaboration time, every list length in the
context including the withdrawal map's is symbolic, and all five dimensions
`WSC.Coverage.family_invariants` freezes (signatories, reference inputs, validity range,
certificates, datum witnesses) are free — under ONE hypothesis: **the redeemer names a
LITERAL index.**

| | the SKELETON residual (shaped classes) | the PER-INDEX residual (this family) |
|---|---|---|
| what is unconstrained | the `Data` leaves | everything except one redeemer field |
| what is constrained | every list length, constructor tag, `Option` and nesting depth — **5+ independent dimensions** | the redeemer's index — **one dimension** |
| how big is the escape | 9.3 × 10⁹ `Data` skeletons at the smallest realistic bound, priced at **≈ 971 CPU-years** to enumerate | the integers outside the proved rungs |
| can you state it in ledger vocabulary? | not usefully — it is a statement about `Data` encodings | **yes**: *"the base-spend redeemer names withdrawal index `i`"* / *"the burn redeemer names index `i`"* |
| machine-checked boundary | none — the family is what it is | **yes, from both sides** (below) |

**The measured rungs, and the wall.** Statement identical at every rung; `✅ Valid` means
a theorem in the library, `⚠️` means a recorded no-verdict that is *not* landed:

| validator | prep | rungs proved | first failure |
|---|---|---|---|
| `programmableLogicBase` (P3) | `appliedBase` @ 600, unshaped | i = −1, 0, 1, 2, 3, 5, 10 (1.6–2.5 s each) and **15** (88 s), plus index 0 with the **constructor tag symbolic**, i.e. both redeemer arms in one theorem | i = 20 — `⚠️ Undetermined` at a 600 s cap; likewise 25 and 100 |
| `programmableTokenMinting` (P4a) | `appliedMinting900` @ 900, unshaped | `BurnOnly` i = 0, 1, 10 | `BurnOnly 25` — `⚠️ Undetermined` at a 900 s cap |

**Four things a reviewer must not over-read:**

1. **This does NOT restore P3 or P4a to "unshaped".** The skeleton residual is *traded*
   for the index residual, not removed. Neither family contains the other: the shaped
   cut SHAPE B1W covers every redeemer at a fixed withdrawal length; the index family
   covers every withdrawal length at fixed redeemer indices. They are **incomparable and
   jointly stronger**, and both are shipped.
2. **The union of the rungs is not all transactions.** A redeemer naming index 20 is a
   perfectly buildable transaction and no theorem here says anything about it.
3. **The ladder provably cannot be collapsed with the current stack.** `0 ≤ i ≤ 2` with
   `i` symbolic is `⚠️ Undetermined` at 608 s, while i = 0, 1 and 2 each close in 1.8 s.
   The win comes from the Lean-level optimizer folding a *literal*, not from the class
   being small. See [`METHOD.md`](METHOD.md) §2.2.
4. **There is no budget argument that bounds the index.** `DropList` is a single builtin
   in the base validator's builtin set, so one application skips an arbitrary index in
   ~constant CEK steps. The 600-step prep budget therefore does not bound the redeemer
   index, and there is no finite `N` after which "index > N ⟹ reject" is forced by the
   meter.

**One substrate question flagged, not answered.** The vacuity probe at rung −1 is
`Falsified`, i.e. the base validator **accepts** a redeemer naming index −1 (the
postcondition still holds there, so nothing is unsound). But *"`pdropList` at a negative
index behaves like index 0 under PlutusCoreBlaster"* has not been checked against
`plutus-core`'s own `dropList` semantics. If PCB and Plutus disagree there, that is a
substrate-fidelity issue in the same family as §5/§9, and rung −1 would have to be
withdrawn while every rung ≥ 0 stood.

---

## 2. What a reviewer should not believe

1. **Do not believe "the WSC containment property is proved."** It is (a) machine-checked
   as a *reduction* to four leaf obligations plus 25–28 project axioms, (b) discharged
   outright over one inert accounting class, and (c) discharged completely over two
   node-realizable shape classes — in each of which **the code does one quarter of the work
   and the shape does three quarters**. None of the three is the claim.
2. **Do not quote "N = 0" without the ratio.** Closing the last leaf hypothesis cost zero
   axioms and added zero bytecode content. It is a statement about bookkeeping honesty, not
   about the validators.
3. **Do not believe the shapes cover anything.** §1. Every result is "over this layout".
4. **Do not believe the shapes are unrealizable — and do not believe they are
   node-buildable either.** The blanket "every shape is empty" is obsolete; what replaced it
   is narrower than it sounds. Each re-cut shape has a concrete inhabitant satisfying CLAB's
   ledger predicate **and** both halves of the Conway redeemer rule, while `OnChain` remains
   an **opaque axiom**, so no term here proves any context genuinely on-chain. Fees,
   witness-set agreement and the UTxO set are unmodelled.
5. **Do not believe any UPLC result is universally quantified over transactions.** Every one
   is bounded by a CEK step budget **and** a fixed `Data` skeleton. Quote both bounds or
   quote neither. The library contains a theorem that provably does not generalise, and it
   is load-bearing in a composed result (§4).
6. **Do not believe "`sorry`-free".** §3.
7. **Do not believe the witnesses and the theorems are always about the same term.** §5.
8. **Do not believe the source-model and shaped routes are the same strength — and do not
   believe the source-model route is available at all.** Both faithfulness axioms the
   project wrote were machine-checked FALSE and deleted (§7).
9. **Do not quote SHAPE L2's theorem** `P4_local_noEscape_shapedIdx` — its class is proved
   empty. Quote `P4_local_noEscape_RIdx` (SHAPE L2R), and carry its two riders: the headline
   is derived from a `✅ Valid` negative control rather than from a direct verdict, and C1 at
   L2R is `⚠️ Undetermined` and is not asserted.
10. **Do not believe the prep-cost figures produced with `lake env lean`.** They are 6–57×
    pessimistic; the authoritative table is `WSC/goldens/K-MEASUREMENTS.md` §9. Measure
    with `lake build`.
11. **Do not believe `Coverage.lean`'s refutation extends to a family it does not name**
    (§1's bookkeeping caveat), and do not believe the shapes were chosen neutrally —
    `SizeBound`'s five dimensions are a modelling decision, and if an overclaim is hiding
    anywhere, it is there.
12. **Do believe, because it is machine-verified:** the four `.flat` files are
    byte-identical to the `cborHex` of the named unapplied production scripts at wsc-poc
    `2306678` (4/4, re-verified at every audit and gated in CI); the redeemer-coverage rule
    as transcribed reproduces the real node's verdict on **13/13** goldens; the shape re-cut
    cost zero CEK steps; and PlutusCoreBlaster's metered CEK reproduces the Haskell ledger's
    `ExBudget` to the unit on all nine accepting goldens.

---

## 3. "`sorry`-free" is false, and the warning count is not a census

`blaster` closes a `Valid` goal by `admit`. **Every `by blaster` theorem in the library is
therefore admit-closed** — on the order of a hundred theorem-position results — and **every
top-level theorem inherits `sorryAx`**, the older ones through P3, the two composed ones
through P3 *and* through `P1R_T1`/`bridge_T1R` or `P2b_R_containment`/`bridge_S1R`. The
kernel did **not** check them; their status is "checked modulo a `✅ Valid` Z3 verdict
recorded in the build log". This is a defensible engineering trade — it is what makes
analysing real compiled bytecode affordable — but it is not the same guarantee as a kernel
proof.

**The 20 `declaration uses 'sorry'` warnings are NOT the census.** 43 modules
`set_option warn.sorry false`, so the great majority of admit-closed theorems emit no
warning at all. Of the 20 that do, 19 are in `WSC/ShapeBridge.lean` and 1 is a pre-existing
warning in PlutusCoreBlaster's `CekMachine.lean`. Zero are defects.

**The authoritative instrument is `#print axioms` → `sorryAx`, and it has two parsing
traps, both of which have produced published errors here:**

* Its output **wraps across log lines**. A line-oriented `grep 'depends on axioms' | grep -c
  sorryAx` returns 17 where the true figure is 37. Parse across newlines.
* It has **two output forms**. Most results read `'NAME' depends on axioms: [ … ]`, but a
  genuinely axiom-free declaration prints `'NAME' does not depend on any axioms` — **no
  brackets**. A bracket-only parser silently drops those.

Both traps must be handled together. Measured at the current revision with a parser that
handles both, over a clean-room `lake build WSC WSC.ShapeBridge`:

| | |
|---|---|
| `#print axioms` results | **220** — 213 bracketed + **7** bracketless |
| carrying `sorryAx` | **53** |
| using `native_decide` | **93** |
| carrying **zero** project axioms | **171** |

A line-oriented `grep -c 'depends on axioms'` returns **214** and a bracket-only parser
returns 213, against a true 220 — both wrong, in the two different ways described above.
Read those figures as what the current build emits, not as a stable constant: they move
whenever a `#print axioms` line is added. The **load-bearing** numbers are the per-theorem
project-axiom counts in [`RESULTS.md`](RESULTS.md) §5, and those are measured by name.

---

## 4. Every result is doubly bounded

Every UPLC result is bounded by a CEK step budget **and** a fixed `Data` skeleton. P2's
containment conjunct is the one that is load-bearing in `containment_on_seize_class`, so
its bound is worth stating exactly: **SHAPE S1R** — one non-ada policy per value, one
minted policy, fixed input / output / reference-input list lengths, the DEFECT-D4 sharing
of the payment credential, non-ada policy and token name between input 0 and output 0, and
budget 3800. The composition's seize side is exactly as strong as that.

> **⚠️ CORRECTION — this section previously overstated the bound, and understated the
> result.** It read: "`ptokenPairsContain` is **unsound in general** — two machine-checked
> counterexamples show it accepting with duplicate token names or unsorted maps.
> `P2b_R_containment` closes at SHAPE S1R *because* S1R gives every value exactly one
> policy and one token name … This is the sharpest doubt in the library and it is not
> hedged anywhere."
>
> Two things are wrong with that.
>
> 1. **The counterexamples are values no ledger can produce.** Each carries a NEGATIVE
>    quantity; one also repeats a token name; one required list is unsorted. CLAB's
>    `[LEDGER-RULE]` predicate `validTxOutValue`
>    (`CardanoLedgerApi/V1/Contexts.lean:787-802`) demands ada first, strictly ascending
>    currency symbols, strictly ascending token names and every quantity `> 0`, and it is a
>    conjunct of the `validRewardingContext` hypothesis every P2 theorem already carries
>    (`validRewardingContext` → `validScriptContext` → `validTxInfo` →
>    `validInputs`/`validOutputs` → `validTxOutValue`). The `ScriptContext` is built by the
>    ledger from the transaction; the attacker-controlled parts are datums and redeemers,
>    not the values in resolved inputs and outputs. Under that rule `ptokenPairsContain`
>    **is** pointwise sound — `WSC.P2.tokensContain_sound` in `WSC/Props/P2_Seize.lean`
>    §4b, an ordinary Lean induction with no `blaster`, no `native_decide` and no axiom.
>    The proof needs only one conjunct of canonicity (non-negativity of the actual list),
>    and `WSC.P2.tokensForCS_nonneg` proves the ledger rule delivers it.
> 2. **The one-token-name restriction was never needed.**
>    `WSC/Props/Shaped/P2ShapedR2.lean` proves the containment conjunct over SHAPE S1R2 —
>    S1R with TWO token names under the non-ada policy of every value the conjunct reads
>    and TWO in the mint field — `✅ Valid` at the same budget 3800, with its own vacuity
>    probe (`✅ Expected Falsified`), its own two-sided CEK witness (K = 2739 / 2738) and
>    its own realizability certificate.
>
> What survives is an ordinary shape bound, stated above. What does not survive is
> "false in general" and "the sharpest doubt in the library".

**What remains genuinely open** on the containment ladder is obligation **B2**: given
canonical inputs and outputs, showing that the validator's own token-list combinators
(`ptokensForCurrencySymbol`, `ptokenPairsUnionFast`, `psubtractTokens`, `pnegateTokens`)
hand a non-negative list to the `ptokenPairsContain` call at
`checkBalanceInvariant`. `psubtractTokens` and `pnegateTokens` manifestly do not preserve
non-negativity in general, so this is a real obligation. It is what stops the source-model
ladder from closing; it does not affect the shaped UPLC results, which discharge the whole
ladder by symbolic execution.

---

## 5. `PropExecFaithful` — the `.prop` vs `.exec` gap

Theorems are stated on the `.prop` form of a prepared term (the optimizer's output);
witnesses, every measured K and every acceptance demonstration are on the `.exec` form.
**The equality of the two is unproved and deliberately NOT axiomatized.** It binds every
re-cut shape group and — since the leaves were closed — **both composed results**, through
`bridge_T1R` and `bridge_S1R`.

The two terms are **not definitionally equal**: `@X.prop = @X.exec := rfl` fails in the
kernel, and the failure is preserved as `WSC/Shaped/Probe/BridgeProbe2FAILS.lean`. Evidence
that it is nonetheless plausible: every rewrite the optimizer applies has a proved
equivalence lemma in Blaster. Evidence against taking it on faith: defect D6, where the
optimizer emitted a kernel-**ill-typed** term because the condition and the branch binders
were optimized independently — the transformation is demonstrably not unconditionally
well-behaved.

Until it is closed, the honest form of every headline needs the phrase "on the optimizer's
output". This is the cheapest remaining item with real reviewer value, and the clean fix is
upstream (have `#prep_uplc` emit a `X.prop_eq_exec` certificate).

---

## 6. Axiom census — read 25/28 as a floor

The library **declares 45** axioms under `WSC/`. Only 25–28 are *reached* by the composed
results. The ones no top-level theorem reaches — `LR1`–`LR7`, `LR_BUDGET_minting`, `DIRWF`,
`TS1`–`TS5` (less `TS3`), `TS_MINTING_IDENTITY`, `LR_REDEEMER_COVERAGE` — **are what a
fuller bytecode discharge of the leaves would add.** A stronger result consumes more
assumptions, not fewer. Quoting the count as if it were a ceiling inverts its meaning.

Two more facts about the count:

* **Zero axioms are declared under `WSC/Prep/`, `WSC/Shaped/` or `WSC/Props/Shaped/`.** The
  shaped layer adds no assumption, and CI checks it on every push.
* **The declaration count itself was once wrong.** A `grep -rn '^axiom '` reported 51 where
  the truth was 47, because five *prose* lines inside docstrings began with the word
  "axiom". Those lines were reworded, and CI now runs both the plain and the anchored grep
  and warns if they disagree. No claim ever depended on the figure — the load-bearing
  numbers come from `#print axioms`, not from grep — but it is exactly the kind of error
  this register exists to record.

Three of seven published budget instantiations are exercised (`LR_BUDGET_base` @600,
`LR_BUDGET_global` @4400, `LR_BUDGET_seize` @3800). **`LR_BUDGET_minting` is applied by
nothing.**

---

## 7. Retracted results — and the lesson that cost the most

**`WSC.Model.globalModel_faithful` and `WSC.SeizeModel.seizeModel_faithful` are FALSE and
have been DELETED**, together with every declaration that rested on them. A published proof
library must not carry an axiom known to be false: everything downstream of one is
worthless, and relabelling such a theorem rather than deleting it would be worse than
either.

The refutations are in the default build and neither mentions the axiom it kills, so both
survive its deletion:

* **Semantic** (`Model/GlobalModelRefuted.lean`, `global_model_and_bytecode_DISAGREE`): on
  `P1RShapedWitness.ctxSOwnMisindexed` the model **accepts** while the real compiled
  `programmableLogicGlobal` reaches `State.Error` at a 20,000-step meter — against the
  **2,288** its accepting sibling needs, so that is a refusal, not budget exhaustion. The
  model is **unsound**, not merely conservative, at exactly the line PR #112 added. Controls
  on both sides.
* **Budget** (`golden_shows_budget_gap`): the axiom's right-hand side was
  `appliedGlobal1600`, a run **metered at 1600 CEK steps**, while the model accepts a golden
  whose **K = 2,782, pinned two-sided**. **Any axiom of that shape is unsatisfiable at a
  finite prep budget** — that is the transferable lesson. Quantify the step count (`∃ n`) or
  do not write the axiom.
* For the seize axiom, `Model/SeizeModelRefuted.lean` adds `no_faithful_bridge`, an ordinary
  Lean theorem refuting the axiom's *proposition*, so the retraction cannot be undone by
  accident.
  > **Certificate strengthened.** The seize refutation's original witness,
  > `ctxAdaToppedUp`, was made by raising the continuing output's lovelace and changing
  > nothing else, so the transaction no longer balanced and
  > **`validRewardingContext ctxAdaToppedUp = false`** — checked by
  > `ada_topped_up_witness_is_NOT_ledger_legal`. Nothing was invalid about the refutation
  > (the retracted proposition quantifies over all `ScriptContext`s and carries no ledger
  > hypothesis), but a ledger-impossible witness is weak evidence that the model is
  > unfaithful on transactions a node would accept.
  > `seize_model_and_bytecode_DISAGREE_on_a_realizable_tx` now exhibits the same ada
  > top-up REBALANCED from the wallet input: `validRewardingContext = true`,
  > `redeemerCovered = true`, bytecode accepts at 20,000 steps, `seizeModel` rejects.
  > The global-model refutation never had this weakness — `ctxSOwnMisindexed_valid`
  > proves its witness ledger-legal.

**Measured cost of the retraction: zero.** Identical verdict counts, identical axiom sets
under every composed result, because no composed result ever reached either axiom.

**What is genuinely lost, said plainly:** the library no longer has any UNBOUNDED (neither
shape- nor budget-limited) statement about the seize path. `P2a_seizeModel_preserves_structure`
remains a true theorem about `seizeModel`, but the bridge that made it a statement about
production was false. That is reported as a loss.

**Two further lessons, both paid for:**

1. *"The trade is stated rather than hidden"* is **not** a safety property. A stated trade
   whose bridge is false is exactly as unsound as a hidden one; the only difference is that
   it is easier to retract.
2. **A green differential test over a suite that does not cover the delta is not evidence of
   fidelity.** `Model/SeizeDiff.lean`'s 13/13 differential test is *still green* against the
   post-#112 bytecode — because no golden in the suite carries an ada-unequal continuing
   pair. That 13/13 and `Model/GlobalGoldens.lean`'s 4/4 must never again be offered as
   fidelity evidence.

`WSC/Model/*` survives, **demoted**: no axiom, no bridge, no statement about production. It
is kept because live UPLC theorems consume its ground-truth *vocabulary*
(`Model/Ground.lean`'s `outSum`/`inSum`, the seize redeemer projections, `mintSigned`,
`coveringNodeExists`) and because two of its modules **are** the retraction certificates.
Every survivor is in exactly one of two categories, stated at the head of each file: *true
Lean facts about a stale model* (still true, simply not about the deployed script — do not
quote any of them as a property of production), and *specification vocabulary* (live,
`ScriptContext`-only, never a model verdict).

---

## 8. The redeemer-coverage predicate is not the ledger's rule

CLAB's predicate is the **all-Plutus specialisation** of Conway's `hasExactSetOfRedeemers`.
The faithful rule is **not expressible** in the PlutusV3 API, and that is now proved by
construction: `redeemersNeeded` keeps a needed `(purpose, hash)` pair only if the script
found is `not (isNativeScript script)`; `isNativeScript` is a predicate on a script **body**;
and `TxInfo` carries no script bodies and no language tags. **The missing information is
exactly one bit per needed script, and `TxInfo` does not contain it.** (The companion
`scriptsProvided` filter *is* recoverable — it is a no-op on any transaction that reaches
the rule, guaranteed by `babbageMissingScripts`.)

Used **positively** — witnesses, inhabitation, realizability — the predicate is
conservative and safe, and `redeemerCoverageModNative_of_allPlutus` proves ours implies the
true rule for *every* language assignment. Used **negatively** it asserts more than the
ledger guarantees, and the two negative directions are theorems with explicit
counterexamples (`coveredByNonNative_strictly_weaker`, `noExtra_not_conservative`), not
comments.

Every negative use was audited one by one: **6 unaffected** (all the spending-route
emptiness results — they use `LR_SPEND_RUNS_VALIDATOR` and `validScriptInfo`'s first
conjunct, never `scriptsNeeded`), **6 downgraded** to an explicit non-native side condition
now carried **in their type** via `RedeemerCoverageAt w`, and **1 measurement** whose
statement survives verbatim and whose *interpretation* as "unrealizable" is downgraded.
`g6_class_is_empty_nonNative` is the axiom-free true-rule form of the one negative result
that had been stated unconditionally.

**This weakens the library's self-criticism, never its claims.** Nothing positive changes —
no realizability inhabitant, no leaf, and neither composed containment theorem consumes any
`*_under_coverage` theorem. What is weaker is the *justification* for retiring the pre-re-cut
shapes: "empty" becomes "empty unless the uncovered withdrawal is witnessed by a native
timelock". "Unconditional" in the surviving docstrings means what it says only for the six
spending-route results.

---

## 9. Open defects, current ledger

| id | severity | status | summary |
|---|---|---|---|
| **coverage** | CRITICAL | **OPEN — PROVED FALSE** | §1. The binding constraint on the whole deliverable |
| **the ratio** | CRITICAL | **NARROWED, NOT CLOSED** | Both composed results have complete `LeafSet`s, but 1 of 4 leaves is the bytecode and 3 are the shape on each side. For the general class nothing is proved |
| **`PropExecFaithful`** | MEDIUM | OPEN, binding on **both** composed results | §5 |
| **`sorryAx`** | MEDIUM | OPEN by nature | §3 |
| **`Composition.SeizeWdrlOfScoped`** | MEDIUM | OPEN, newly tractable | `LR5` does **not** entail `seizeCred ∈ txInfoWdrl`. `validScriptInfo` constrains the purpose of the script *currently running*, whereas the `Rewarding seizeCred` redeemer entry belongs to a different script. The fact is still a real ledger rule — Conway UTXOW builds `scriptsNeeded` **from** the withdrawal map, so a rewarding redeemer entry cannot exist unless that reward account is withdrawn from — but it is a statement about the redeemer map as a whole and is **not entailed by `LR5` as written**. Isolated under its own name rather than papered over; the discharge is to strengthen `LR5` (or add `LR_REDEEMER_PURPOSES_REAL`) with an audit row citing `Conway/TxInfo.hs`'s `transTxRedeemers` and the UTXOW `scriptsNeeded` rule. The same rule *in the other direction* is what discharges the shape leaves in [`RESULTS.md`](RESULTS.md) §2 |
| **`ValueAlgebra` / `LedgerCanon`** | MEDIUM | OPEN, ~330 lines | Uninstantiated, so `LR_BALANCE_SLOT` stays an axiom. `valueOf` is **not additive over `merge`** without canonicity: `Composition.merge_not_additive_without_canonicity` is a `native_decide` counterexample (`merge`'s `cs_visit` is a *sorted* merge whose own comment assumes well-formedness; on `[("b",{t:1}),("a",{t:1})]` and `[("a",{t:1})]` it emits `"a"` twice and `valueOf` returns at the first key, reporting 1 instead of 2). Calling this derivation "mechanical" was wrong. What is proved: `valueOf_withoutLovelace` (unconditional for `cs ≠ adaSymbol` — this is where the fee drops out), the input/output split lemmas, and the assembly `LR_BALANCE_SLOT_of_valueAlgebra`. CLAB supplies **nothing** towards the residue; the analogous ~330-line development exists one layer down for PlutusCoreBlaster's `ValueRep` and is the template, but is not reusable |
| **`LR_BUDGET_minting`** | INFO | OPEN | Applied by nothing (§6) |
| **`Error:` in the log** | INFO | benign | The build prints two lines beginning `Error:` — a `panic!` from CLAB's `Recursor.all` macro at `V3/Contexts.lean`. The definition elaborates, the build exits 0. Recorded because the "zero errors" instrument is a line-anchored, case-**sensitive** grep and does not see them |
| **`bridge_GIdx` / `bridge_GNIdx`** | INFO | not load-bearing | Two `↔` bridges over terms with no vacuity probe and no reduction lemma. An `↔` between two unsatisfiable statements is true, so if those accept-classes were empty both bridges would hold vacuously and nothing in the build would say so. Nothing consumes them. The cheap fix is one `rfl` lemma inheriting `bridge_G1`'s witness |

**Two latent unsoundnesses caught and fixed in-code**, recorded here because they are the
kind of thing that is invisible once repaired:

* **The `DirWF` interval-partition conjunct must be over the PRE-STATE snapshot.** Stated
  over `dirCandidates` (reference inputs + inputs + **outputs**) it is FALSE for every
  directory INSERT: the insert produces a node keyed `cs` while the SPENT node it splits
  still shows `key < cs < next`. `WSC.dirPreState` (reference inputs + inputs only) is the
  consistent snapshot.
* **The ledger invariant `I(L)` is FALSE without `cs ≠ adaSymbol`.** The directory head
  sentinel is keyed with the empty `ByteString`, and `adaSymbol = ""`, so
  `RegisteredIn hp L adaSymbol` holds in every live deployment and the invariant as
  originally written would demand that no lovelace exists outside the mini-ledger.

**And one reported defect that was retracted:** "D9", an SMT "expanding vector" overflow,
was reported as a Blaster backend bug and both of its claims were wrong — it was an artifact
of a bad workspace patch to Blaster. Two careful bisections were run and both were right
about what D9 was *not*; neither tested the one variable that had changed underfoot, the
prover itself. The control that would have caught it immediately is re-running a set of
known-green modules with and without the patch. Nothing in the library ever depended on the
wrong fix: the failure mode was a hard SMT error and a hard build failure, never a
`✅ Valid`. The two probe modules keep their names (`WSC/Shaped/Probe/D9{Probe,Budget}.lean`)
because they are load-bearing vacuity probes.

---

## 10. What would move the needle, in order

1. **Invest in UNSHAPED prep/solve cost.** This is the only item that attacks the binding
   constraint rather than working around it — and it got **harder**, not easier. The
   existence proof that the unshaped route works is **gone**: P3 used to be proved with no
   shape at all, and PR #112's indexed lookup leaves it `⚠️ Undetermined` at a 2400 s cap.
   Not one property is now proved unshaped, so this is no longer "make the demonstrated
   route cheaper" but "make an undemonstrated route work". The one encouraging measurement
   is SHAPE B1W: freezing a **single ledger-level** dimension — the withdrawal map's length
   — closes P3 in ≈5 s with the redeemer and both script parameters fully symbolic. That
   suggests the tractable frontier is minimal *ledger-level* cuts, not `Data`-skeleton cuts.
2. **Close `PropExecFaithful`** (§5) — cheapest remaining item with real reviewer value.
3. **Change the RATIO, not N.** 1-of-4 → 2-of-4 needs `p4` at a minting shape and `nopre` at
   a registration shape, composed into the same class, i.e. a union `Shape` over several
   re-cut shapes.
4. **Bridge and consume the other re-cut shapes** (`exec_<S>R` by `rfl`, `bridge_<S>R` by
   `blaster`, ≈1 s each on the evidence of the two that exist).
5. **Instantiate `ValueAlgebra` + `LedgerCanon`**, removing `LR_BALANCE_SLOT`.
6. **Capture `ScriptContext`s from a real ledger** and put them through the same audit as
   the goldens. Until then `LR_CTX` rests on an argument about the ledger's sources rather
   than on node-produced evidence.
7. **`mkDirectoryNodeMP` at UPLC** — turns `DirWF`/`DIRWF_L` from assumed into proven, which
   is exactly the strength of P5.

**Explicitly NOT recommended.**

* **A shape-coverage programme.** §1's arithmetic. At ≈971 CPU-years for one property at the
  smallest realistic bound, enumeration is not an engineering option and no amount of care
  makes it one.
* **Further loosening rungs of the L2R kind.** L2R was worth doing because it retired a
  theorem quantified over a proved-empty class. But it cost a 300-second solver cap, left C1
  `⚠️ Undetermined`, and moved the code-to-shape ratio **not at all**. Loosening rungs buy
  narrowness, not coverage.
* **A source-model route with a stated faithfulness axiom.** §7. Both such axioms this
  project wrote were false, and one was unsatisfiable by construction. A source-model route
  is only worth attempting with a bridge that is PROVED, not asserted.

---

## 11. Process findings, kept because they are reusable

* **Every instrument this project owns measures work that EXISTS.** In one round a work unit
  delivered nothing and another left a completed fix outside the repository, so a known
  weakness stayed open despite having been solved — and the verdict counts, the axiom census
  and the marker table all looked perfectly healthy throughout. The blind spot cannot be
  closed by a better metric. It is closed by a **procedure**: (i) resolve each claim to a
  commit, a path, a declaration name and a *reading* of that declaration **before**
  measuring anything; (ii) reconcile deltas to source **lines**, never to totals — a totals
  match can be produced by two compensating errors; (iii) unfold and read the definitions
  the claim depends on rather than accepting that two numbers are "about the same term".
* **Blaster's default solver timeout is infinite.** An uncapped goal at a new shape ground
  for over 13 minutes with no diagnostic before it was killed. **Every solver call in a new
  shape carries an explicit `(timeout: n)`.** This is a hang guard, not a soundness hole: on
  `Undetermined` the tactic leaves the goal open rather than admitting, so the build
  hard-fails.
* **Counting stanzas is not source reconciliation.** Take each `file:line:col` verdict the
  log emits, read *that* source line out of the tree, and classify it. Six `blaster` tactic
  sites are written `:= by` with the tactic on the following line, and one of those carries
  an argument, so no single grep of the source finds them all.
* **A counterexample is only as strong as its witness is buildable — and this project got
  that wrong twice.** The error shape:

  > a `native_decide` "counterexample" whose witness is a value or a context that a CLAB
  > `[LEDGER-RULE]` predicate already excludes, cited as evidence about a property whose
  > scope assumes that predicate.

  Both instances are described above: the two `ptokenPairsContain` witnesses (§4) and the
  seize refutation's `ctxAdaToppedUp` (§7). Both cost the library a claim that was weaker
  than what it had actually proved. The sweep that found them is mechanical and is worth
  repeating on any library of this kind: extract every `native_decide` declaration whose
  statement or name carries a negative claim (`= false`, `≠`, `¬`, `*_REFUTED`,
  `*_DISAGREE`, `not_*`, `*_rejects*`) — 103 of them here — and classify each by what its
  witness is. 84 carried an explicit legality companion next to the witness
  (`ctx*_valid`, `*_realizable`), 12 were golden-driven, 4 were `Data`-encoding facts no
  ledger rule constrains, 1 (`merge_not_additive_without_canonicity`) is deliberately
  hypothesis-free and says so in its name, and 2 were the errors. Where legality followed
  from an argument rather than a computation it is now computed:
  `P3Witness.attack_witnesses_are_ledger_legal` does that for the three base-validator
  attack witnesses, which differ from the certified one in the redeemer alone.
  **The sweep does not cover solver-falsified vacuity probes**, whose model is not
  inspected here.
