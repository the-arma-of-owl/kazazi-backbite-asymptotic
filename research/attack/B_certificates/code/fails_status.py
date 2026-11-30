import pickle, re
from klb import klb_worlds
ws = sorted(klb_worlds(13).values(), key=lambda t: (t[0].r, t[0].key()))
need3 = pickle.load(open('../data/klb_needed3_keys.pkl', 'rb'))
need2 = pickle.load(open('../data/klb_needed2_keys.pkl', 'rb'))
fails = []
# first run 0..140
for line in open('../logs/klb_c_d3.log'):
    m = re.match(r'world (\d+): FAIL', line)
    if m and int(m.group(1)) <= 140: fails.append(int(m.group(1)))
for p in (0, 1):
    idx = [int(x) for x in open('../data/klb_need_rest_part%d.idx' % p).read().split()]
    for line in open('../logs/klb_need_rest_d3_part%d.log' % p):
        m = re.match(r'world (\d+): FAIL', line)
        if m: fails.append(idx[int(m.group(1))])
done = {}
for p in (0, 1):
    idx = [int(x) for x in open('../data/klb_need_rest_part%d.idx' % p).read().split()]
    for line in open('../logs/klb_need_rest_d3_part%d.log' % p):
        m = re.match(r'world (\d+): (PROVED|FAIL)', line)
        if m: done[idx[int(m.group(1))]] = m.group(2)
print('processed (>=141):', len(done))
for i in sorted(set(fails)):
    W, cfg = ws[i]
    print(i, cfg, 'need3' if W.key() in need3 else '-', 'need2' if W.key() in need2 else '-', W)
