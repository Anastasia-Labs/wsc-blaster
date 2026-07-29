# Contributing to wsc-blaster

This library's value is not the number of green verdicts. It is that **every
green verdict has been argued against.** A theorem here can be `✅ Valid`, cost
hours of solver time, and still say nothing at all — that has happened in this
repository, was caught by a control, and is preserved in the tree as a cautionary
tale. So the contribution protocol *is* the bar that catches those, and it is not
negotiable for a result that is going to be quoted.

Read [`docs/LIMITATIONS.md`](docs/LIMITATIONS.md) first; it is authoritative and it
is where the reasoning behind each rule below is recorded. [`docs/METHOD.md`](docs/METHOD.md)
explains the machinery the rules are about.

---

## 1. The four-point bar

**A UPLC result about the production bytecode is not finished until all four
points hold, and a PR that lands three of four must say which one is missing in
its own text.**

| # | requirement | what it stops |
|---|---|---|
| **1** | The theorem is `✅ Valid`, at an explicit solver timeout, in the default build. | Nothing — this is the easy part, and on its own it is worth very little. |
| **2** | A **vacuity probe at the theorem's OWN prep term and OWN shape** returns `✅ Expected Falsified`. | A theorem whose acceptance hypothesis is unsatisfiable. It is `Valid` and it is empty. |
| **3** | A **concrete accepting CEK witness** exists, evaluated by the real machine, with its step count **K pinned two-sided** — it halts at K and budget-errors at K−1. | "Accepted" that is really "ran out of budget", and budgets quietly too small to reach the interesting branch. |
| **4** | The shape is **realizable**: at class level, *and* at a point-level inhabitant satisfying `validXContext`, **both halves** of Conway's exact-redeemer rule, and real-CEK acceptance. | A theorem about a set of transactions no Cardano node can ever produce. |

### A worked example — SHAPE S1R, P2

Everything below is in one file,
[`WSC/Props/Shaped/P2ShapedR.lean`](WSC/Props/Shaped/P2ShapedR.lean). Follow its
layout for anything new.

1. **The theorems.** `P2a_R_structure`, `P2a_R_ada_only_tops_up`,
   `P2b_R_containment`, closed by `blaster` over the shaped applied term
   `appliedSeizeRShaped3800.prop`.
2. **The probe.** `P2_R_vacuity_probe` says *"no accepting SHAPE-S1R context
   exists within 3800 CEK steps"*, and is submitted with
   `#blaster (gen-cex: 0) (solve-result: 1)` — i.e. the expected verdict is
   **Falsified**. Note the two properties that make it a probe rather than
   decoration: it names **`appliedSeizeRShaped3800.prop`**, the same term the
   theorems quantify over, and it ranges over **the same binder list**, i.e. the
   same shape. A probe at a different term or a laxer shape proves nothing about
   these theorems.
3. **The witnesses.** `ctxAccept` and `ctxResidual` accept;
   `exec_accepts_at_3800` runs them on the real CEK machine, and
   `K_is_2301_and_2412` pins the step counts two-sided. `ctxEscape` and
   `ctxStolen` are ledger-legal, redeemer-covered transactions that **must be
   rejected**, and `exec_rejects_escape_and_theft` shows the machine rejects them
   *with budget left over*.
4. **Realizability.** `all_four_valid` (the ledger-normalization hypothesis),
   `all_four_covered` (Conway redeemer coverage), `ctxAccept_realizable` and
   `ctxResidual_realizable`.
5. **Tightness stanzas** (`P2a_R_tightness`, `P2b_R_tightness`) — the
   postcondition negated, expected `Falsified`. If negating the conclusion is
   *also* Valid, the hypotheses are contradictory.
6. **`#print axioms`** on every headline, at the bottom of the file, so the
   assumption set is in the build log and not in a docstring.

---

## 2. The anti-tautology rule

**A postcondition must be written in ground-truth vocabulary — an independent
structural recursion over the transaction's own lists — and must never mention
the validator's own accumulator, helper or decision function.**

The validator belongs in the *hypothesis* (`isSuccessful (applied….prop …)`) and
nowhere else. If the validator's own notion of "the total at the base credential"
appears on both sides, the theorem says "the code agrees with itself", which is
true of any code.

* **Do:** `Model.outSum` / `Model.inSum`, `P2.sumOutAtBase` / `sumInAtBase`,
  `noEscape`, `WSC.seizeStructurePreservedAdaTopUp` — plain recursions over
  `txInfoInputs` / `txInfoOutputs` / `txInfoMint`.
* **Do not:** anything named after a Plutarch helper the validator calls, or
  anything defined by projecting the prepared term.

`WSC/Model/Ground.lean` is the home of this vocabulary and is deliberately **not**
a model of any validator; it does not import the source-level transcriptions, and
that separation is enforced by an explicit import note. If you need a new
postcondition primitive, put it there and prove it agrees with the ledger-API
`valueOf` (there are two such theorems already).

**Exhibit the excluded case.** A postcondition is only as good as the
counterexample it rules out. Every headline should be accompanied by a real,
rejected transaction of the same shape:
`P1RShapedWitness.ctxEscape_quantities` gives `outSum = 3 < inSum = 5` and the
real CEK **rejects** it with 4400 steps still available — a genuine refusal, not
budget exhaustion.

---

## 3. The vacuity probe is mandatory — here is why

Task V3 stated P6 at SHAPE G6, budget 2500. The solver returned `✅ Valid`. It
was worthless: the class was accept-**UNSAT**, so the theorem was a statement
about the empty set, and *nothing in the verdict, the axiom census or the marker
table could tell*. Only the probe caught it. It is preserved in the tree as
[`WSC/Shaped/Probe/G6Vacuous2500.lean`](WSC/Shaped/Probe/G6Vacuous2500.lean)
rather than deleted, because a repository that hides its near-misses is teaching
the wrong lesson.

Since then the invariant is: **every prep/run term carrying an accept-hypothesis
theorem also carries a probe at that same term**, and that is checked by
mechanical extraction of the term identifiers, not by reading docstrings. If you
add a prep or run term with an accept hypothesis, you add its probe in the same
commit.

The probe must be at the theorem's **own term** and **own shape**. Two probes
have failed review here for being at a *laxer* shape than the theorem — which
makes them strictly easier to falsify and therefore evidence of nothing.

---

## 4. Realizability, and Conway's redeemer rule

**The single most important finding of this campaign was that every shape in the
library was unrealizable.** A one-entry redeemer map cannot coexist with two
script withdrawals under Conway UTXOW, so six already-proved properties were, at
that moment, true statements about the empty set. All 16 shapes were re-cut and
the repair verified in both directions.

So: a new shape must come with a **certified inhabitant**, and that inhabitant
must satisfy

* `validXContext` for the right purpose (`validRewardingContext`,
  `validSpendingContext`, `validMintingContext`);
* **both halves** of `hasExactSetOfRedeemers` — every needed script has a
  redeemer **and** every redeemer is needed. Half of the rule is not the rule:
  the direction that is easy to satisfy is the one that catches nothing. CLAB's
  transcription is read against `IntersectMBO/cardano-ledger` @ `cd8b7fab8` and
  reproduces the node's verdict on 13/13 golden transactions;
* real-CEK acceptance of the inhabitant, with K pinned.

Check it in **both** directions, as `RealizableShapes.all_recut_witnesses_redeemersExact`
and `RealizableShapes.all_old_witnesses_fail_c3_coverage` do: the new witnesses
must pass and the superseded ones must provably fail.

**One caveat you must respect.** CLAB's predicate is the *all-Plutus
specialisation* of the ledger rule: Conway skips needed scripts that are native
timelocks, and `TxInfo` carries only script hashes, so that filter is not
expressible in the PlutusV3 API at all. Used **positively** (witnesses,
inhabitation) the predicate is conservative and safe. Used **negatively** ("this
class is empty") it asserts more than the ledger guarantees — six such results
carry an explicit non-native side condition **in their type** for exactly this
reason. Do not add a seventh without the side condition.

---

## 5. House rules

* **Every solver call carries an explicit timeout.** Blaster's default is
  **infinite**, so a call without `(timeout: n)` can hang a CI job forever
  instead of failing. Write `by blaster (timeout: 900)` and
  `#blaster (timeout: 900) (gen-cex: 0) (solve-result: 1) [Name]`. (Not every
  pre-existing stanza has one; new ones must.)
* **The submission form is `#blaster`, not `#solve`.**
* **`Undetermined` does not admit.** The tactic hard-fails the build on
  `⚠️ Undetermined`; it does not silently accept. If a goal is genuinely
  undetermined, record it in a `WSC/Shaped/Probe/` module with its measured cap
  (see `L2RProbe.lean`) and **do not assert it**.
* **`declaration uses 'sorry'` is expected.** `blaster` closes a `Valid` goal by
  `admit`. Twenty such warnings are the baseline. **Never add a `sorry` of your
  own**, and never treat the warning count as a census — 43 modules suppress it.
  `#print axioms` is the census, and it must be parsed across newlines and in
  **both** output forms, including the unbracketed "does not depend on any
  axioms".
* **Time with `lake build`, never `lake env lean`.** The latter omits
  `--load-dynlib`, runs the solver interpreted and is 15–50× slower. That
  artefact once caused a task to skip work as "unaffordable"; it is audit finding
  F5.
* **No absolute local paths in tracked files.** Cite `<org>/<repo> @ <sha>` and a
  repository-relative path. The upstream sources this library cites are
  `input-output-hk/wsc-poc` (validators), `IntersectMBO/cardano-ledger` (ledger
  rules).
* **Never re-pin a dependency to a branch name.** `lakefile.lean` uses full
  40-hex SHAs, and that is the only thing making the substrate machine-enforced.
* **`WSC.ShapeBridge` is not reachable from `WSC.lean`.** Build
  `lake build WSC WSC.ShapeBridge` or you will not have checked it.

---

## 6. What a PR must contain

1. The four points of §1, or a statement of which is missing and why.
2. `#print axioms` output for every new headline, and — if the project-axiom
   count under `Composition.top_claim`,
   `RealizableLeaves.containment_on_realizable_class` or
   `…containment_on_seize_class` moves — an explanation. Those are **25 / 28 /
   28** today.
3. A clean-room verdict census (`rm -rf .lake/build` first): today's baseline is
   **110 `✅ Valid` + 65 `✅ Expected Falsified` = 175**, 0 `⚠️`, 0 `❌`, 0
   `error:`. **Reconcile every verdict delta to a source line**, not to a total —
   a totals match can be produced by two compensating errors.
4. If you delete or weaken a claim, say so in those words, in
   [`docs/LIMITATIONS.md`](docs/LIMITATIONS.md). The
   two `*_faithful` axioms were deleted rather than relabelled the moment they
   were refuted, and the loss that caused (no unbounded statement about the seize
   path survives) is reported as a loss in four separate documents. That is the
   standard.

---

## 7. Good first issues

These are the genuinely open items, in rough order of accessibility.

* **`T8R`-style witnesses for any shape that lacks one.** SHAPE T8R got its
  certified inhabitant late (task H1) and the pattern is now clear and
  self-contained: build the inhabitant, prove `validXContext`, prove both halves
  of the redeemer rule, run the real CEK machine, pin K two-sided. Each one is a
  bounded, checkable, high-value unit of work, and finding a shape whose
  inhabitant *cannot* be built is more valuable still.
* **P3 without a shape.** P3 — *spending at the base credential forces the global
  or the seize validator to run* — used to be the one property proved with no
  shape at all, and wsc-poc PR #112 took that away: the indexed withdrawal lookup
  the optimisation introduced leaves the unshaped goal `⚠️ Undetermined` at a
  2400 s cap. Its current class `WSC.WdrlPair` at least has a complete
  ledger-vocabulary characterisation (`Coverage.wdrlPair_char`). Getting the
  unshaped goal to close again — by a better encoding, a lemma about
  `pdropList`, or solver-side work — would restore the library's only
  shape-free property. The measured ladder (withdrawal maps of length 1 and 2
  close, 3 does not) is in `WSC/Shaped/Probe/P3WdrlLadder.lean`.
* **Dispatch-path coverage for P1 — now narrower than it was.** SHAPES **T3R**
  (two token names, so containment dispatch leaves path A) and **T4R** (two
  mini-ledger inputs, so `pvalueFromCred` enters its builtin accumulation phase)
  now exist, and P1 is proved over both. What remains is a *fact about the
  bytecode* rather than a re-cut: dispatch **path B is subsumed by path C on
  ledger-valid contexts**, so it can be measured (K 1936 vs 2228) but never
  separated by an accept/reject theorem. Either find a ledger-valid context that
  separates them, or prove that none exists.
* **`PropExecFaithful` — prove it.** Every theorem is on the `.prop` form of a
  prepared term; every witness and every measured K is on the `.exec` form; the
  two are **not defeq** (`WSC/Shaped/Probe/BridgeProbe2FAILS.lean`) and their
  equality is unproved and deliberately not axiomatized. It binds all 12 re-cut
  groups and both composed results. This is upstream work in PlutusCoreBlaster as
  much as here, and it is the highest-leverage single item on this list.
* **`mkDirectoryNodeMP` at UPLC.** P5 is exactly as strong as the `DirWF` /
  `DIRWF_L` assumption. Verifying the directory-node minting policy is what turns
  that from assumed into proven.
* **Instantiate `ValueAlgebra` / `LedgerCanon`.** `LR_BALANCE_SLOT` is an axiom
  only because `valueOf` is not additive over `merge` without canonicity — there
  is a `native_decide` counterexample in the tree. Canonicity plus the two
  existing `lookupDataOuter ≡ valueOf` theorems should discharge it.
* **Shape coverage.** Open, critical, and **known to be false** — see
  [`docs/LIMITATIONS.md`](docs/LIMITATIONS.md) §1. Brute force is not the route (≈ 9.27 × 10⁹ `Data` skeletons
  at the smallest realistic size ≈ 971 CPU-years for one property). Anything that
  makes a *symbolic, unshaped* obligation tractable attacks the real problem;
  another shape does not.

## 8. Code of conduct

Be accurate before being impressive. If a number in this repository is wrong,
open an issue with the measurement that shows it — several of the campaign's most
useful findings were exactly that, including a published axiom count that turned
out to be a grep artefact and a `sorryAx` count that was an artefact of grepping
line-wrapped output.
