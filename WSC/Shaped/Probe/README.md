# `WSC/Shaped/Probe/` — controls, ladders, and three modules that DO NOT BUILD

These are not proofs. They are the instruments that decide whether a proof next
door is worth anything, plus the record of measurements that came out negative.

**None of them is imported by `WSC.lean` except `Probe.S1K`** (`WSC.lean:127`),
so `lake build WSC WSC.ShapeBridge` does not elaborate the rest. If you build a
module here by hand, read this file first.

## Three modules are EXPECTED to fail

| module | what it records |
|---|---|
| `T3PrepFAILS.lean` | the Blaster defect **D6** reproduction: `#prep_uplc` of the T3 shape emitted a kernel-ill-typed `Blaster.dite'` because the condition and the branch lambdas were optimized independently. It is the evidence behind the fix now pinned as `Anastasia-Labs/Lean-blaster` @ `4d320dd`. |
| `T4PrepFAILS.lean` | the second D6 reproduction, on a different normalisation. |
| `BridgeProbe2FAILS.lean` | the record that `.prop` and `.exec` are **not** definitionally equal — the `PropExecFaithful` gap (audit F8), which is open and deliberately not axiomatized. |

A repository whose failures are deleted teaches nothing. These are kept so that
the claims that depend on them can be checked rather than believed.

## The rest

* **Vacuity and tightness controls** — the second and fifth points of the
  four-point bar in [`CONTRIBUTING.md`](../../../CONTRIBUTING.md). The one to
  read is **`G6Vacuous2500.lean`**: a P6 theorem that was `✅ Valid`, cost real
  solver time, and was a statement about the empty set. Only the probe caught it.
  It is preserved rather than deleted for that reason.
* **Ladders** — the measured boundary of a cut, e.g. `P3WdrlLadder.lean`
  (withdrawal maps of length 1 and 2 close with credentials fully symbolic;
  length 3 returns no verdict at 900 s).
* **Undetermined records** — e.g. `L2RProbe.lean`, the record that C1 at SHAPE
  L2R is `⚠️ Undetermined` at a 300 s cap and is therefore **not asserted**
  anywhere.

Every solver call in this directory carries an explicit `(timeout: n)`: Blaster's
default timeout is infinite, and a probe is exactly the place where a goal is
expected not to close.
