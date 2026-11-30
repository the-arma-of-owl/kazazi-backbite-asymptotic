"""queue_add.py fails.txt queue_dir : add world lines not yet in the queue (as w_NNNN files, smaller worlds first)"""
import sys, os, glob
fails = [l.strip() for l in open(sys.argv[1]) if l.strip()]
Q = sys.argv[2]
have = {open(f).read().strip() for f in glob.glob(Q + '/w_*')}
new = sorted({l for l in fails if l not in have}, key=lambda l: int(l.split()[0]))
nxt = max([int(os.path.basename(f)[2:]) for f in glob.glob(Q + '/w_*')] + [-1]) + 1
for i, l in enumerate(new): open(Q + '/w_%04d' % (nxt + i), 'w').write(l + '\n')
print('added', len(new), 'from', len(fails), 'next index', nxt + len(new))
