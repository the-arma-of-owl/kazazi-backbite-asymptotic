"""Generate all segment-length refinements of a world (every segment -> (P), (P,P) or (P,S,P)), C format.
usage: segsplit_children.py world.txt outdir  -> writes outdir/<name>_<code>.txt and prints counts"""
import sys, os, itertools
sys.path.insert(0, os.path.dirname(__file__))
import verify_cert2 as V
from assemble_segsplit import parse
def cline(W):
    r = len(W.k)
    enc = [x if x >= 0 else -(~x)-1 for x in W.xp]
    E = sorted(W.E); N = sorted(W.N)
    s = '%d %s %s %d %s %d %s %d %s' % (r, ''.join(W.k), ' '.join(map(str, enc)), len(E), ' '.join('%d %d' % e for e in E),
                                     len(N), ' '.join('%d %d' % e for e in N), len(W.T0), ' '.join(map(str, sorted(W.T0))))
    if W.M0: s += ' M %d %s' % (len(W.M0), ' '.join(map(str, sorted(W.M0))))
    return ' '.join(s.split())
if __name__ == '__main__':
    W = parse(open(sys.argv[1]).read().strip()); out = sys.argv[2]; name = os.path.basename(sys.argv[1]).replace('.txt', '')
    os.makedirs(out, exist_ok=True)
    segs = [i for i in range(len(W.k)) if W.k[i] == 'S']
    nfin = 0; nall = 0
    for choice in itertools.product(range(3), repeat=len(segs)):
        W2 = W; track = list(segs)
        for c, _ in zip(choice, segs):
            i = track[0]; rest = track[1:]
            W2, tr, _, _ = V.refine(W2, i, [['P'], ['P', 'P'], ['P', 'S', 'P']][c], tuple(rest), ())
            track = list(tr)
        code = ''.join('12S'[c] for c in choice)
        fin = all(k == 'P' for k in W2.k) and len(W2.k) <= 12
        nfin += fin; nall += 1
        open(os.path.join(out, '%s_%s.txt' % (name, code)), 'w').write(cline(W2) + '\n')
    print(name, 'segments', len(segs), 'children', nall, 'finite', nfin)
