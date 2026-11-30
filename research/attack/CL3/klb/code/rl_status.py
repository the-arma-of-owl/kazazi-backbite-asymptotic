"""Per-world status of the conditional (full-RL) package: a refinement child is closed if some run proved it
(RL_b lanes, fullc lanes, drivers, queue workers) or if all children of its refinement list are closed."""
import os, glob, re
proved = set()
def scan(pattern, rx):
    for f in glob.glob(pattern):
        for l in open(f, errors='ignore'):
            m = re.match(rx, l)
            if m: proved.add(m.group(1))
scan('logs/slb_summary.log', r'(\S+) .*world 0: PROVED')
scan('logs/seg3b_summary.log', r'(\S+) .*PROVED')
scan('logs/fullc_summary.log', r'(\S+) d\d+ rc=0 \d+s world 0: PROVED')
scan('logs/qw_summary.log', r'(\S+) d\d+ rc=0 \d+s world 0: PROVED')
scan('logs/drv_*.log', r'(\S+) d\d+ PROVED')
def closed(b, seen=()):
    if b in proved: return True
    lst = 'data/retry_%s.lst' % b
    if b in seen or not os.path.exists(lst): return False
    kids = [os.path.basename(x.strip())[:-4] for x in open(lst) if x.strip()]
    return bool(kids) and all(closed(k, seen + (b,)) for k in kids)
tot_open = 0
for w in ['w_0001', 'w_0004', 'w_0005', 'w_0006', 'w_0007', 'w_0008', 'w_0010', 'w_0011', 'w_0012']:
    ch = [os.path.basename(f)[:-4] for f in sorted(glob.glob('data/q_seg/%s_*.txt' % w))]
    op = [b for b in ch if not closed(b)]
    tot_open += len(op)
    print('%s children %d closed %d open %d %s' % (w, len(ch), len(ch) - len(op), len(op), ' '.join(op) if len(op) <= 6 else ''))
print('open children total', tot_open)
