"""gen_children.py file...: write all segsplit children (every segment refined to (P), (P,P), (P,S,P)) of each world
file into data/drv/<name>_<choice>.txt and print their paths (same naming as driver.py)."""
import sys, os, itertools
sys.path.insert(0, os.path.dirname(__file__))
import verify_cert2 as V
from assemble_segsplit import parse
from segsplit_children import cline
B = '/home/user/matematik/kazazi/attack/CL3/klb'
for path in sys.argv[1:]:
    W = parse(open(path).read().strip()); name = os.path.basename(path).replace('.txt', '')
    segs = [i for i in range(len(W.k)) if W.k[i] == 'S']
    for choice in itertools.product(range(3), repeat=len(segs)):
        W2 = W; track = list(segs)
        for c in choice:
            i = track[0]; rest = track[1:]
            W2, tr, _, _ = V.refine(W2, i, [['P'], ['P', 'P'], ['P', 'S', 'P']][c], tuple(rest), ())
            track = list(tr)
        fn = B + '/data/drv/%s_%s.txt' % (name, ''.join('12S'[c] for c in choice))
        open(fn, 'w').write(cline(W2) + '\n'); print(fn)
