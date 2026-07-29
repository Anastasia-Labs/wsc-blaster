# `WSC/goldens/pre-fix/` — superseded golden vectors, kept so a correction stays auditable

These are **not** stale duplicates of `WSC/goldens/*.json`, and they are **not**
inputs to anything you should reproduce. They are the *pre-builder-fix*
generation of the 13 golden transactions: produced before the wsc-poc
`ScriptContext` builder was corrected, so they carry a zero `txInfoFee`, two
script withdrawal credentials emitted descending, and a lovelace-free residual
output on the accepting seize vectors.

They are kept because several claims in this library were true **of these
vectors** and are false at the current revision, and a correction you cannot
re-check is not a correction. `WSC/Honest.lean` (§ "SUPERSEDED CLAIMS, kept so
the correction is auditable") names four of them and points here; their current
counterparts are theorems over the current vectors —
`no_order_violations_remain`, `order_failures_are_order_only`,
`no_purpose_kind_order_violation_remains`.

The separation also mattered for **attribution**. Telling a CardanoLedgerApi
ordering defect apart from a context-builder artifact was done mechanically
against these files rather than by argument, and in two of the four cases the
builder — not the library — turned out to be the cause. That is the kind of
distinction a deleted directory makes impossible to re-check.

Related, and a different thing: `WSC/goldens/pre-112/` holds the *valid* vectors
as they stood before wsc-poc PR #112 changed three of the four validators, kept
so the K-movements across #112 can be re-measured rather than taken on report.

Both are deliberately subdirectories: `WSC/Goldens/gen-vectors.py` globs
`WSC/goldens/*.json` and asserts exactly 13.
