# `WSC/pr/` — the defects this campaign found, written up for their upstream homes

Nothing in this directory is part of the verification. These are submission
drafts and root-cause write-ups for defects found in **other** repositories while
building this library, kept here because the fixes they describe are pinned
dependencies of this build and a reader is entitled to see what they are.

| file | subject |
|---|---|
| `00-PLAN.md` | the plan for unbundling the campaign's work into upstream submissions, including an audit (§4) of what should and should not ship in a public tree |
| `01-pcb-cip153-value-builtins.md` | PlutusCoreBlaster: the seven CIP-153 `Value` builtins, flat tags 94–100, and a cost-table correction |
| `02-…-d6-dite-motive.md`, `03-blaster-d6-FIX.md` | Blaster defect **D6** — `optimizeDITE` must re-type both branch binders from the final condition, or it emits a kernel-ill-typed term |
| `03-clab-ledger-api-fixes.md` | CardanoLedgerApiBlaster: `ScriptPurpose`/`Credential` compared in the ledger's order rather than the Plutus constructor order, and the transcription of Conway's `hasExactSetOfRedeemers` |
| `04-wsc-proof-library-placement.md` | where this library should live — the question this repository is the answer to |
| `05-blaster-issue-d9-bv-overflow.md` | **RETRACTED.** Kept as a correction: "D9" was reported as a defect and both of its claims were wrong. |
| `05-…-benchmark-arity-and-ctx-builder.md`, `06-…-nix-haskell-nix-bump.md` | wsc-poc: a benchmark that applied 2 of 3 arguments (so it measured a partially applied lambda), and an unrelated nix bump that had been stacked on the same branch |

Two of these are cited from shipped Lean sources
(`WSC/Shaped/Probe/D9Budget.lean`, `WSC/Shaped/Probe/D9Probe.lean`), which is why
the directory travels with the library.

`00-PLAN.md` §4 recommends dropping several directories from a public tree. That
recommendation was written for a pull request into a third party's repository.
This repository *is* the campaign's own, the directories in question are cited
from shipped files, and they are kept — with a header each. See `WSC/AUDIT.md`
revision **R2**.
