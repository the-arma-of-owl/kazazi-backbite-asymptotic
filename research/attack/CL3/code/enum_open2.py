"""Enumerate all labelled patterns (up to rotation, reflection, class swap) in the OPEN case of (HD+):
N odd, |S| >= (N+1)/2, >= 4 transitions, every transition block of length >= 3 (non-transition T-blocks of any
length >= 1).  Prints patterns, one per line.  Usage: enum_open.py N"""
import sys, itertools
N = int(sys.argv[1]); h = (N + 1) // 2
taumax = N - h
def canon(p):
    best = None
    for r in range(len(p)):
        q = p[r:] + p[:r]
        for qq in (q, q[::-1]):
            for z in (qq, qq.translate(str.maketrans('AB', 'BA'))):
                if best is None or z < best: best = z
    return best
def comps(total, parts, minv=1):
    if parts == 0:
        if total == 0: yield ()
        return
    for v in range(minv, total - minv * (parts - 1) + 1):
        for rest in comps(total - v, parts - 1, minv): yield (v,) + rest
seen = set(); out = []
MINB = int(sys.argv[2]) if len(sys.argv) > 2 else 3
for tau in range(4 * MINB, taumax + 1):
    nS = N - tau
    for k in range(4, min(nS, tau) + 1):          # k runs, k T-blocks
        for cls in itertools.product('AB', repeat=k):
            if cls[0] != 'A': continue
            trans = [i for i in range(k) if cls[i] != cls[(i + 1) % k]]
            if len(trans) < 4: continue
            # T-block i sits between run i and run i+1; transition blocks need length >= 3
            nt = len(trans)
            if MINB * nt + (k - nt) > tau: continue
            for runs in comps(nS, k):
                # distribute tau into k blocks with mins
                mins = [MINB if i in trans else 1 for i in range(k)]
                extra = tau - sum(mins)
                for add in comps(extra + k, k):       # add_i >= 1, subtract 1 below
                    blocks = [mins[i] + add[i] - 1 for i in range(k)]
                    pat = ''.join(cls[i] * runs[i] + 'T' * blocks[i] for i in range(k))
                    c = canon(pat)
                    if c in seen: continue
                    seen.add(c); out.append(c)
for p in out: print(p)
print('# N', N, 'patterns', len(out), file=sys.stderr)
