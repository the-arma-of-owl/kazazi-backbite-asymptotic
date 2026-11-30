#!/usr/bin/env python3
# Validate rbc: count graphs (geng -c -d<d> n) having some anchor c with disconnected R_c.
import sys, subprocess
n = int(sys.argv[1]); d = int(sys.argv[2])
gs = subprocess.run(['geng', '-q', '-c', f'-d{d}', str(n)], capture_output=True, text=True).stdout.split()
inp = ''.join(f'{g} {c}\n' for g in gs for c in range(n))
out = subprocess.run(['./rbc'], input=inp, capture_output=True, text=True).stdout.split('\n')
bad = set(); pairs = 0
for line in out:
    p = line.split()
    if len(p) < 4: continue
    comps = int(p[3].split('=')[1])
    if comps > 1: bad.add(p[0]); pairs += 1
print(f"n={n} d>={d}: {len(gs)} graphs, {len(bad)} with a disconnected R_c ({pairs} pairs)")
