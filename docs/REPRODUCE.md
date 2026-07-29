# REPRODUCE — build it, census it, check the provenance

**Read [`LIMITATIONS.md`](LIMITATIONS.md) before you read any number here.** Reproducing
the build does not reproduce the *claim* — it reproduces a set of solver verdicts and axiom
lists.

---

## 0. Environment

| | value |
|---|---|
| Lean toolchain | `leanprover/lean4:v4.24.0` — elan fetches it from `lean-toolchain` |
| Z3 | **4.15.2**, 64-bit, on `PATH` |
| RAM | peak RSS ≈ **4.35 GB** — plan for 5 GB free. Almost all of it is one module, `WSC.Prep.Global1600` |
| disk | ≈ 531 MB of `.lake` output for the whole closure |
| `maxHeartbeats` | `0`, set per-module in the sources — do not override |

All three dependencies are `require … from git … @ "<full 40-hex sha>"` in
`lakefile.lean`, which `lake` checks out by object id. **There is nothing to edit.** Do not
replace a SHA with a branch name: `lake` does not enforce the `rev` key on a `"type":
"path"` manifest entry, which is why the recorded revisions were documentation rather than
a lock until these branches were published.

| package | repository | rev |
|---|---|---|
| `Blaster` | `Anastasia-Labs/Lean-blaster` | `4d320dd5f70ac953945b5126f5cfd45128da8131` |
| `PlutusCore` | `Anastasia-Labs/PlutusCoreBlaster` | `3fdd3fb5cb259f039b60cc584cd954de18c819dc` |
| `CardanoLedgerApi` | `Anastasia-Labs/CardanoLedgerApiBlaster` | `09383b640c5c18dbae1c81d43818682ad2f92786` |

All three pins are load-bearing — at earlier revisions three of the six properties are not
merely unproved, they are **unstatable**. [`METHOD.md`](METHOD.md) §8 says what each one
supplies.

---

## 1. Build

```bash
git clone https://github.com/Anastasia-Labs/wsc-blaster
cd wsc-blaster
rm -rf .lake/build                       # clean room
lake build WSC WSC.ShapeBridge 2>&1 | tee build.log
```

`WSC.ShapeBridge` is **not reachable** from `WSC.lean` and must be named separately, or it
is not checked at all. `make check` does exactly the above plus the census.

### Expected

| measurement | expected |
|---|---|
| exit status | `0` — `Build completed successfully (446 jobs)` |
| solver verdicts | **175** = **110 `✅ Valid`** + **65 `✅ Expected Falsified`** |
| `⚠️ Undetermined` / `❌` | **0 / 0** (hard requirement) |
| `error:` lines | **0** (hard requirement) |
| `declaration uses 'sorry'` | **20** — 19 in `WSC/ShapeBridge.lean`, 1 pre-existing in `PlutusCore/UPLC/CekMachine.lean`. **NOT a census — see §4** |
| `unused variable` | **5**, all at `WSC/Composition.lean:2442-2446` |
| WSC modules elaborated | **106** |
| wall clock | **not an instrument.** `WSC.Prep.Global1600` alone has elaborated in 271 s and in 594 s on the same box and dominates the total; observed end-to-end 4:29 warm-dependency, 11:35 fully cold on a 32-core box. CI allows 90 minutes as a hang guard |

That fits a GitHub-hosted `ubuntu-latest` runner (4 vCPU / 16 GB / 14 GB SSD / 6 h) with
room; memory is the number that would have been fatal and it has ≈3.7× headroom. Expect
roughly 18–30 min of wall clock there.

---

## 2. Census

```bash
grep -o '✅ [A-Za-z ]*' build.log | sort | uniq -c    # 110 Valid, 65 Expected Falsified
grep -cE '⚠️|❌' build.log                            # 0
grep -c 'error:'  build.log                           # 0
grep -c 'unused variable' build.log                   # 5
grep -c "declaration uses 'sorry'" build.log          # 20

# axiom declarations — use the anchored form; it cannot drift onto prose
grep -rnE '^axiom [A-Za-z_][A-Za-z_0-9]* *[:({]' --include='*.lean' WSC/ | wc -l   # 45
grep -rn  '^axiom ' --include='*.lean' WSC/ | wc -l                               # 45
grep -rn  '^axiom ' --include='*.lean' WSC/Prep WSC/Shaped WSC/Props/Shaped | wc -l  # 0
grep -rl 'set_option warn.sorry false' --include='*.lean' WSC/ | wc -l            # 43
```

`make census` and `make axioms` wrap those. `.github/workflows/ci.yml` runs the same checks
and **fails the build** if the verdict counts move in either direction.

### Source reconciliation — the check that rules out a skipped stanza

**Do not count stanzas in the source and compare totals.** A totals match can be produced
by two compensating errors. Take each `file:line:col: ✅ …` marker the log emits, read *that
exact line* out of the tree, and classify it. Every verdict must land in one of three
buckets:

| source construct at the verdict's own line | verdict |
|---|---|
| `#blaster … (solve-result: 1)` command | `✅ Expected Falsified` |
| `#blaster … (solve-result: 0)` command | `✅ Valid` — there are exactly **2**, both deliberate vacuity assertions: `WSC/Prep/Global.lean` `global_vacuity_probe_600` and `WSC/Props/P4_Minting.lean` `minting600_is_vacuous`. Their `✅ Valid` markers are **records of vacuity, not proofs of safety** |
| `blaster` **tactic** in theorem position | `✅ Valid` |

Zero verdicts should be unclassified. **The grep trap:** six tactic sites are written
`:= by` with `blaster` on the *following* line, and one of those carries an argument
(`blaster (timeout: 300)`), so no single grep of the source finds them all. That is why the
recipe reads the line the *log* points at rather than grepping the source.

### Axiom census — two traps, both must be handled

`#print axioms` output **wraps across log lines**, and it has **two output forms** —
`'NAME' depends on axioms: [ … ]` and, for a genuinely axiom-free declaration,
`'NAME' does not depend on any axioms` with **no brackets**. A line-oriented grep and a
bracket-only parser are both wrong, in different directions. At the current revision a
two-form parser reading across newlines finds **220** results (213 bracketed + 7
bracketless), **53** carrying `sorryAx`, **93** using `native_decide`, **171** with zero
project axioms — where `grep -c 'depends on axioms'` reports 214.

The counts that matter, by name:

| theorem | project axioms |
|---|---|
| `Composition.top_claim` / `containment_on_contained_class` | **25** |
| `RealizableLeaves.containment_on_realizable_class` | **28** = 25 + `LR_BUDGET_global` + `TS3` + `LR_CTX` |
| `RealizableLeaves.containment_on_seize_class` | **28** = 25 + `LR_BUDGET_seize` + `nodeStepsSeize` + `LR_CTX` |
| `RealizableLeaves.realizable_inhabitant` / `_NS` / `_S1R` | **0**, and no `sorryAx` |
| `Coverage.not_covers_at_T1R_size` | **0**, and no `sorryAx` |

"Project axioms" = the names printed, minus `propext`, `sorryAx`, `Classical.choice`,
`Lean.ofReduceBool`, `Lean.trustCompiler`, `Quot.sound`.

### The re-cut, checked in both directions

```
RealizableShapes.all_recut_witnesses_redeemersExact     # new shapes pass
RealizableShapes.all_old_witnesses_fail_c3_coverage     # retired shapes provably fail
Goldens.Audit.every_golden_is_redeemer_covered          # 13/13 real vectors
```

---

## 3. Verify the bytecode provenance — independent of Lean

The four `.flat` files must be byte-identical to the `cborHex` of the named **unapplied**
production scripts on wsc-poc `main` at `2306678`.

```bash
git clone https://github.com/input-output-hk/wsc-poc /tmp/wsc-poc
W=/tmp/wsc-poc
REF=2306678fb03b615d4e58ae207e3eccf9b3676b9b     # == origin/main at extraction

sha256sum WSC/flats/*.flat

for n in programmableLogicBase programmableTokenMinting \
         programmableSeize programmableLogicGlobal; do
  git -C $W show $REF:generated/scripts/unapplied/prod/$n.json \
    | python3 -c "import sys,json;sys.stdout.write(json.load(sys.stdin)['cborHex'])" \
    | sha256sum
done
```

Every hash printed must appear in the table in
[`../WSC/flats/PROVENANCE.md`](../WSC/flats/PROVENANCE.md). Note the loop prints in the
order base, minting, seize, global while `sha256sum WSC/flats/*.flat` prints in filename
order. `make provenance` prints the local side; CI prints it on every push.

The `.flat` files carry **no trailing newline** — that is load-bearing, since the check
hashes the JSON field and the file and compares them.

---

## 4. Things that will mislead you if you skip them

1. **The `sorry` warning count is not a census.** 43 modules `set_option warn.sorry false`,
   so most `admit`-closed theorems emit no warning at all. The authoritative instrument is
   `#print axioms` → `sorryAx`, parsed as in §2. **Every top-level theorem carries
   `sorryAx`.**
2. **Always time with `lake build`, never `lake env lean`.** The latter omits
   `--load-dynlib`, runs the solver interpreted and is **15–50× slower**. A whole audit
   finding exists because a prep-cost table taken that way was 6–57× pessimistic and caused
   a task to skip work as unaffordable.
3. **`✅ Valid` is a Z3 verdict recorded in the log, not a kernel check.** Rebuilding from
   cached oleans **replays the log line without re-running the solver.** Only the clean-room
   delete in §1 re-runs them.
4. **A `✅ Valid` can be vacuous.** The project's own worst moment is preserved at
   `WSC/Shaped/Probe/G6Vacuous2500.lean`: a `✅ Valid` over an accept-UNSAT class, caught
   only by the mandatory probe. That is why every accept-hypothesis theorem is paired with a
   probe at its **own** term and **own** shape.
5. **Two lines beginning `Error:` do appear** — a `panic!` from CardanoLedgerApi's
   `Recursor.all` macro. The definition elaborates, the build exits 0, and
   `grep -c 'error:'` is 0 with them present because it is anchored and case-sensitive.
   Benign and pre-existing.

---

## 5. Optional: re-measure the prep-cost wall

```bash
for m in Base Minting900 Global1600; do
  rm -f .lake/build/lib/lean/WSC/Prep/$m.{olean,ilean,trace}
  /usr/bin/time -f "$m %e s" lake build WSC.Prep.$m > /dev/null
done          # expect ≈ 1.4 / 1.5 / 271-594 s
```

Confirm each row really re-elaborated by looking for lake's `Built WSC.Prep.<M> (Ns)` line,
not `Replayed`. The authoritative table is `WSC/goldens/K-MEASUREMENTS.md` §5.1a.

## 6. Optional: regenerate the goldens

The 13 golden vectors are dumped from wsc-poc's own benchmark catalogue and each is
verified by re-running the actual compiled production script on the dumped context at PV11.
The extraction commands, the driver's location and the per-golden scenarios are in
[`../WSC/goldens/MANIFEST.md`](../WSC/goldens/MANIFEST.md); the step counts and the
`ExBudget` agreement check are in
[`../WSC/goldens/K-MEASUREMENTS.md`](../WSC/goldens/K-MEASUREMENTS.md).

`WSC/Goldens/gen-vectors.py --check` verifies that the committed Lean vectors match the
committed JSONs; it globs `WSC/goldens/*.json` and asserts exactly 13, which is why the
superseded generations live in subdirectories (`pre-112/`, `pre-fix/`).
