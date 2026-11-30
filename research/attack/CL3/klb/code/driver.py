"""Refinement driver: for each world file, try depth D1 (type-b RL steps); on FAIL refine all segments
(segsplit) and recurse up to MAXLEV levels; at the last level try depth D2.  One cprove process per world.
usage: driver.py tag maxlev d1 d2 timeout file1 [file2 ...]"""
import sys, os, subprocess, time
sys.path.insert(0, os.path.dirname(__file__))
import verify_cert2 as V
from assemble_segsplit import parse
from segsplit_children import cline
import itertools
B = '/home/user/matematik/kazazi/attack/CL3/klb'
tag, maxlev, d1, d2, tmo = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
files = sys.argv[6:]
os.makedirs(B + '/data/drv', exist_ok=True)
log = open(B + '/logs/drv_%s.log' % tag, 'a')
def run(path, depth):
    name = os.path.basename(path).replace('.txt', '')
    out = B + '/certs/drv_%s_%s_d%d.json' % (tag, name, depth)
    t0 = time.time()
    r = subprocess.run(['timeout', str(tmo), B + '/code/cprove4b', path, out, str(depth), '1', '0', '1', '0', '1', '12', '12', '20000'],
                       capture_output=True, text=True, env=dict(os.environ))
    ok = 'PROVED' in r.stderr
    log.write('%s d%d %s %.0fs %s\n' % (name, depth, 'PROVED' if ok else ('FAIL' if 'FAIL' in r.stderr else 'rc=%d' % r.returncode), time.time() - t0, r.stderr.strip().split('\n')[0][:100])); log.flush()
    return ok
def children(path):
    W = parse(open(path).read().strip()); name = os.path.basename(path).replace('.txt', '')
    segs = [i for i in range(len(W.k)) if W.k[i] == 'S']
    out = []
    for choice in itertools.product(range(3), repeat=len(segs)):
        W2 = W; track = list(segs)
        for c in choice:
            i = track[0]; rest = track[1:]
            W2, tr, _, _ = V.refine(W2, i, [['P'], ['P', 'P'], ['P', 'S', 'P']][c], tuple(rest), ())
            track = list(tr)
        fn = B + '/data/drv/%s_%s.txt' % (name, ''.join('12S'[c] for c in choice))
        open(fn, 'w').write(cline(W2) + '\n'); out.append(fn)
    return out
def solve(path, lev):
    if run(path, d1): return True
    W = parse(open(path).read().strip())
    if lev < maxlev and any(k == 'S' for k in W.k):
        return all([solve(c, lev + 1) for c in children(path)])
    return run(path, d2)
for f in files:
    res = solve(f, 0)
    log.write('ROOT %s %s\n' % (os.path.basename(f), 'CLOSED' if res else 'OPEN')); log.flush()
