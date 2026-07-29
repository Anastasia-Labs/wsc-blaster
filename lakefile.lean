import Lake
open Lake DSL

/-!
# wsc-blaster — UPLC-level verification of the CIP-113 programmable-token validators

The library is `WSC` (root module `WSC.lean`).  It is proved against the **real
compiled production bytecode** of wsc-poc `main` @ `2306678`, carried in this
repository as four `.flat` files under `WSC/flats/` whose sha256 matches the
`cborHex` of the deployed unapplied scripts.  See `README.md` and `WSC/AUDIT.md`.

## SUBSTRATE PINS — machine-enforced

Every dependency below is `from git … @ "<full 40-hex sha>"`.  That is deliberate
and it is a change from how this library was developed: until the publication of
these three branches the requires were **absolute local paths**, and `lake` does
NOT enforce the `rev` key on a `"type": "path"` manifest entry, so the recorded
revisions were documentation rather than a lock.  With full SHAs on a git require
`lake` checks them out by object id, so the substrate is now pinned by the build
system for the first time.  Do not replace a SHA with a branch name.

Three branch pins, and **all three are load-bearing**:

* `Blaster` @ `4d320dd` (`wsc-d6-dite-branch-retype`) = public `59db213`
  + one commit — the **D6** fix (`Blaster.dite'` branch binders re-typed from the
  final condition).  Without it `WSC/Prep/Global1600.lean` and the shaped seize
  prep both die with a KERNEL `application type mismatch`, so P1/P2/P5/P6 are not
  even statable.  Verdict-neutral where it is not fatal: the eight
  `WSC/Props/Shaped/P4*` modules give byte-identical counts (42 Valid + 23
  Expected Falsified) with and without it.
* `PlutusCore` (PlutusCoreBlaster) @ `3fdd3fb` (`cip153-value-builtins`) — adds the
  seven CIP-153 `Value` builtins at flat tags 94–100 and fixes the
  `unValueData`/`valueData` cost coefficients to plutus 1.63.  Without it
  `WSC/flats/programmableLogicGlobal.flat` **and**
  `WSC/flats/programmableSeize.flat` do not DECODE at all
  (`Could not decode program!`) — the recorded negative control is
  `WSC/Prep/Global.lean:10-13`.
* `CardanoLedgerApi` (CardanoLedgerApiBlaster) @ the `wsc-containment-proofs`
  branch — carries the ledger-API ordering fix (`ScriptPurpose`/`Credential`
  compared in the ledger's order, not the Plutus constructor order) and the
  transcription of Conway UTXOW's `hasExactSetOfRedeemers`.  Both are prerequisites
  for every realizability result here; see `WSC/README.md` §5.1.

`Blaster` is required FIRST on purpose: `PlutusCore`'s own lakefile requires
`Blaster` from `input-output-hk/Lean-blaster` @ `"main"`, and lake resolves a
package name once, at first encounter.  Requiring our pinned `Blaster` before
`PlutusCore` is what keeps that transitive `@ "main"` from winning.

## HOUSE RULES for anyone timing this build

Time with `lake build`, never `lake env lean` — the latter omits `--load-dynlib`,
runs the solver interpreted and is 15–50× slower.  That artefact is the entire
content of audit finding F5 and it once caused a task to skip work as
"unaffordable".
-/

package «wsc-blaster» where
  moreGlobalServerArgs := #["--threads=4"]
  moreLeanArgs := #["--threads=4"]

require Blaster from git
  "https://github.com/Anastasia-Labs/Lean-blaster"
  @ "4d320dd5f70ac953945b5126f5cfd45128da8131"

require PlutusCore from git
  "https://github.com/Anastasia-Labs/PlutusCoreBlaster"
  @ "3fdd3fb5cb259f039b60cc584cd954de18c819dc"

require CardanoLedgerApi from git
  "https://github.com/Anastasia-Labs/CardanoLedgerApiBlaster"
  @ "09383b640c5c18dbae1c81d43818682ad2f92786"

/-- The WSC (CIP-113 programmable tokens) containment proofs.

Root module `WSC.lean`.  `lake build WSC WSC.ShapeBridge` is the full check —
`WSC.ShapeBridge` is NOT reachable from `WSC.lean` and must be named separately.
Expected clean-room result is in `README.md` §"How to build" and in
`WSC/REPRODUCE.md`. -/
@[default_target]
lean_lib «WSC» where
  -- srcDir is the package root: `WSC.lean` + the `WSC/` subtree.
  -- The `.flat` bytecode is loaded by paths RELATIVE TO THE PACKAGE ROOT
  -- (`"WSC/flats/programmableLogicGlobal.flat"` etc.), so the tree must keep
  -- this layout.
