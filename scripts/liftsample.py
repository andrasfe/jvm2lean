#!/usr/bin/env python3
"""A deterministic sample of the lifted modules (Gen/Lift): the n whose names hash lowest
together with the seed.  Every module is in the sample of some seed, so the sample of a
commit differs from that of the previous one.

Usage: scripts/liftsample.py <n> <seed>     prints module names, one per line
"""
import hashlib
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
n, seed = int(sys.argv[1]), sys.argv[2]
mods = sorted(f[:-5] for f in os.listdir(os.path.join(ROOT, "Gen", "Lift")) if f.endswith(".lean"))
mods.sort(key=lambda m: hashlib.sha256((seed + ":" + m).encode()).hexdigest())
for m in mods[:n]:
    print("Gen.Lift." + m)
