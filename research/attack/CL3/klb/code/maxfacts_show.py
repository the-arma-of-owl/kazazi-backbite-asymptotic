import sys, pickle
import anch
from anch import World
per = pickle.load(open('../data/maxclauses_n13.pkl', 'rb'))
def parse_c_world(line):
    t = line.split(); r = int(t[0]); kinds = t[1]; xp = list(map(int, t[2:2+r])); p = 2+r
    ne = int(t[p]); p += 1; E = []
    for _ in range(ne): E.append((int(t[p]), int(t[p+1]))); p += 2
    nn = int(t[p]); p += 1; N = []
    for _ in range(nn): N.append((int(t[p]), int(t[p+1]))); p += 2
    nt = int(t[p]); p += 1; T0 = [int(x) for x in t[p:p+nt]]
    xp = [x if x >= 0 else ~(-x-1) if False else x for x in xp]
    # C format: negative numbers are ~i encoded as -(i+1)
    xp2 = []
    for x in xp: xp2.append(x if x >= 0 else ~(-x-1))
    return World(list(kinds), xp2, [tuple(sorted(e)) for e in E], [tuple(sorted(e)) for e in N], T0)
def known_ports(W):
    K = set()
    r = W.r
    for a, b in W.E: K.add(tuple(sorted(((a, 0), (b, 0)))))
    def outp(s):
        i = s if s >= 0 else ~s
        if W.kinds[i] == 'P': return (i, 0)
        return (i, 1) if s >= 0 else (i, 0)
    def inp(s):
        i = s if s >= 0 else ~s
        if W.kinds[i] == 'P': return (i, 0)
        return (i, 0) if s >= 0 else (i, 1)
    for seq in (tuple(range(r)), W.xp):
        for a, b in zip(seq, seq[1:]): K.add(tuple(sorted((outp(a), inp(b)))))
    return K
def nonedges(W):
    return set(tuple(sorted(((a, 0), (b, 0)))) for a, b in W.N)
def show(line, label):
    W = parse_c_world(line)
    k = W.key()
    if k not in per: print(label, 'NOT FOUND'); return
    lst = per[k]
    common = None
    for n, cfg, cl in lst:
        common = set(cl) if common is None else common & cl
    K = known_ports(W); NE = nonedges(W)
    print('==', label, 'r=%d' % W.r, W.kinds, W.xp, 'configs:', len(lst), sorted(set((n,)+tuple(c) for n, c, _ in lst))[:6])
    defin = set(); open_ = []
    for L1, L2 in sorted(common):
        if L1 in NE or L2 in NE: continue
        if L1 in K and L2 in K: print('   CONTRADICTION', L1, L2)
        elif L1 in K: defin.add(L2)
        elif L2 in K: defin.add(L1)
        else: open_.append((L1, L2))
    print('   definite non-edges:', sorted(defin))
    print('   open clauses:', open_)
if __name__ == '__main__':
    for fn, idxs, tag in (('/home/user/matematik/kazazi/attack/B_certificates/data/klb_cl_miss_1.txt', [0, 1], 'miss1'),):
        lines = open(fn).read().split('\n')
        for i in idxs: show(lines[i], '%s w%d' % (tag, i))
    import glob, os
    for f in sorted(glob.glob('/home/user/matematik/kazazi/attack/B_certificates/data/q_klb_d4/w_*')):
        show(open(f).read().strip(), os.path.basename(f))
