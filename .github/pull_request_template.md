<!-- The contribution protocol is the four-point bar. CONTRIBUTING.md spells it
     out with a worked example; this template is the short form. -->

## What this changes, in one sentence

## Type

- [ ] New UPLC result about the production bytecode
- [ ] New shape / re-cut of an existing one
- [ ] Documentation, audit or measurement correction
- [ ] Substrate pin change (`lakefile.lean`)
- [ ] Other

## The four-point bar — for any new UPLC result

State which points hold. **A PR that lands three of four is fine; a PR that
claims four and lands three is not.**

- [ ] **1. Valid.** The theorem is `✅ Valid` in the default build, at an
      explicit `(timeout: n)`.
- [ ] **2. Vacuity probe.** A probe at *this theorem's own prep term and own
      shape* returns `✅ Expected Falsified`. Name it: `…`
- [ ] **3. Witness.** A concrete accepting CEK witness, K pinned two-sided
      (halts at K, budget-errors at K−1). K = `…`
- [ ] **4. Realizability.** The shape is inhabited, and the inhabitant satisfies
      `validXContext`, **both halves** of Conway's exact-redeemer rule, and real
      CEK acceptance.
- [ ] Postcondition is in **ground-truth vocabulary** — a structural recursion
      over the transaction's own lists — and **names no validator function**.
- [ ] The excluded case is exhibited as a real, *rejected* transaction of the
      same shape (rejected with budget left over, not by exhaustion).

If a point is missing, say which and why here:

## Census

Clean-room (`rm -rf .lake/build` first). Baseline is **110 `✅ Valid` + 65
`✅ Expected Falsified` = 175**, 0 `⚠️`, 0 `❌`, 0 `error:`, 20 `sorry`.

| | before | after |
|---|---|---|
| `✅ Valid` | 110 | |
| `✅ Expected Falsified` | 65 | |
| `⚠️` / `❌` / `error:` | 0 / 0 / 0 | |

**Reconcile every verdict delta to a SOURCE LINE, not to a total** — a totals
match can be produced by two compensating errors.

## Assumptions

- [ ] `#print axioms` output for each new headline is in the module, at the
      bottom, and in the build log.
- [ ] Project-axiom counts under `Composition.top_claim` (**25**),
      `RealizableLeaves.containment_on_realizable_class` (**28**) and
      `…containment_on_seize_class` (**28**) are unchanged — or the change is
      explained below.
- [ ] No axiom declared under `WSC/Prep`, `WSC/Shaped` or `WSC/Props/Shaped`.

## If this weakens or removes a claim

Say so in those words, here and in `docs/LIMITATIONS.md`. Deleting a refuted result is
better than relabelling it; both are better than leaving it.
