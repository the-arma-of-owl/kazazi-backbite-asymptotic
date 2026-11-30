#!/bin/sh
cd /home/user/matematik/kazazi/attack/B_certificates/code
python3 -c "
import pickle, sys
from klu import ku_worlds
from export_worlds import wline
prev = None
for N in range(12, 20):
    ws = ku_worlds(N)
    print('n<=%d: %d universal-anchor worlds' % (N, len(ws)), flush=True)
    srt = sorted(ws.values(), key=lambda t: (t[0].r, t[0].key()))
    open('../data/ku_n%d.txt' % N, 'w').write(''.join(wline(W) + '\n' for W, c in srt))
    if prev is not None and len(ws) == prev: print('stable', flush=True)
    prev = len(ws)
"
