#!/usr/bin/env python3
"""Run pgood (mode 0, single anchor) on every line 'name<TAB>g6<TAB>b' of data/blowjobs.txt, 4 workers."""
import subprocess
from concurrent.futures import ThreadPoolExecutor
jobs = [l.rstrip('\n').split('\t') for l in open('../data/blowjobs.txt') if l.strip()]
def run(job):
    name, g, b = job
    r = subprocess.run(['./pgood', '0', b], input=g + '\n', capture_output=True, text=True)
    return f"{name} {g} b={b} :: {r.stdout.strip().splitlines()[0] if r.stdout.strip() else r.stderr.strip()}"
with open('../logs/blowjobs.log', 'w') as f, ThreadPoolExecutor(4) as ex:
    for line in ex.map(run, jobs):
        f.write(line + '\n'); f.flush()
    f.write('DONE\n')
