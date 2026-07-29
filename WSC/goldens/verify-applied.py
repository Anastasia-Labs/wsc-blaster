#!/usr/bin/env python3
"""Diff the Data arguments baked into the APPLIED golden flats (as re-serialised
by PCB's CBOR encoder, output of KVerify.lean) against the golden JSONs'
paramsHex + scriptContextHex."""
import json, sys, os, collections

log = sys.argv[1]
# argv[2] lets the script run against a working COPY of the repo (task N2 ran it
# from a scratch clone); defaults to the canonical checkout.
gdir = sys.argv[2] if len(sys.argv) > 2 else os.path.dirname(os.path.abspath(__file__))

# Task N5: the N2 BLOCKED set is now EMPTY.  N2 had to exempt the three
# programmableSeize goldens because PCB @ 9f9ca8c could not decode the post-#112
# seize script (CIP-153 builtin `ScaleValue`, flat tag 100, absent from PCB's
# builtinTable).  N5 added `ScaleValue` to PCB, so KVerify now emits ARG lines
# for all 13 goldens and all 13 are checked.  The mechanism is kept (rather than
# deleted) so a future builtin gap is again reported as BLOCKED rather than
# silently MISSING — but an empty set means nothing is exempt today.
BLOCKED = set()

args = collections.defaultdict(dict)
for line in open(log):
    if line.startswith("ARG "):
        _, name, idx, hexv = line.rstrip("\n").split(" ", 3)
        args[name][int(idx)] = hexv

ok = True
for fn in sorted(os.listdir(gdir)):
    if not fn.endswith(".json"):
        continue
    j = json.load(open(os.path.join(gdir, fn)))
    name = fn[:-5]
    a = args.get(name)
    if a is None:
        if name in BLOCKED:
            print(f"BLOCKED {name}: PCB cannot decode ScaleValue (flat tag 100)")
        else:
            print(f"MISSING {name}"); ok = False
        continue
    params = j["paramsHex"] if isinstance(j["paramsHex"], list) else [j["paramsHex"]]
    expected = list(params) + [j["scriptContextHex"]]
    got = [a[i] for i in sorted(a)][1:]     # arg 0 = script-internal Force (let-binding)
    head = a[min(a)]
    status = "OK" if got == expected else "MISMATCH"
    if got != expected:
        ok = False
    print(f"{status} {name}: nargs_after_head={len(got)} expected={len(expected)} head0={head}")
    if got != expected:
        for i, (g, e) in enumerate(zip(got, expected)):
            if g != e:
                print(f"   arg{i+1} got={g[:80]}… exp={e[:80]}…")
        if len(got) != len(expected):
            print(f"   arity mismatch: got={len(got)} exp={len(expected)}")
print(("ALL-MATCH (of %d decodable; %d BLOCKED)" % (len(args), len(BLOCKED))) if ok else "SOME-MISMATCH")
