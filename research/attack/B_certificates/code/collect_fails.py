"""collect_fails.py tag out.txt : world lines of all FAILed worlds of a chunked run (chunks_<tag>/c_*, logs/<tag>_c_*.log)"""
import sys, glob, os, re
B = '/home/user/matematik/kazazi/attack/B_certificates'
tag, out = sys.argv[1], sys.argv[2]
fails = []; done = 0; proved = 0
for cf in sorted(glob.glob(B + '/data/chunks_%s/c_*' % tag)):
    k = os.path.basename(cf); lg = B + '/logs/%s_%s.log' % (tag, k)
    if not os.path.exists(lg): continue
    txt = open(lg).read()
    if 'SUMMARY' not in txt: continue          # chunk not finished
    lines = [l for l in open(cf).read().splitlines() if l.strip()]
    for m in re.finditer(r'world (\d+): (PROVED|FAIL)', txt):
        done += 1
        if m.group(2) == 'FAIL': fails.append(lines[int(m.group(1))])
        else: proved += 1
open(out, 'w').write(''.join(l + '\n' for l in fails))
print(tag, 'finished worlds', done, 'proved', proved, 'failed', len(fails))
