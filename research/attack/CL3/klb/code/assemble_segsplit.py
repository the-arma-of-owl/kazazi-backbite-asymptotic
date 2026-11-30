"""Assemble a certificate for a world W from certificates of its segment-length refinements.
usage: assemble_segsplit.py 'C-format world line' seg1,seg2,... out.json cert1.json [cert2.json ...]
The listed root-segment indices are split in order ((P), (P,P), (P,S,P)); for the (P,S,P) child the middle
segment is NOT split again.  Leaves of the plan must be roots of the given certificate files."""
import sys, json
sys.path.insert(0, __file__.rsplit('/', 1)[0])
import verify_cert2 as V
def parse(line):
    t = line.split(); r = int(t[0]); kinds = t[1]; xp = [int(x) for x in t[2:2+r]]; p = 2 + r
    ne = int(t[p]); p += 1; E = [(int(t[p+2*i]), int(t[p+2*i+1])) for i in range(ne)]; p += 2*ne
    nn = int(t[p]); p += 1; N = [(int(t[p+2*i]), int(t[p+2*i+1])) for i in range(nn)]; p += 2*nn
    nt = int(t[p]); p += 1; T0 = [int(x) for x in t[p:p+nt]]; p += nt
    M0 = []
    if p < len(t) and t[p] == 'M':
        nm = int(t[p+1]); M0 = [int(x) for x in t[p+2:p+2+nm]]; p += 2 + nm
    A0 = []
    if p < len(t) and t[p] == 'A':
        na = int(t[p+1]); A0 = [int(x) for x in t[p+2:p+2+na]]
    return V.Wd(list(kinds), xp, E, N, T0, M0, A0)
def jw(W):
    E = sorted(W.E); N = sorted(W.N)
    out = [''.join(W.k), list(W.xp), [list(e) for e in E], [list(e) for e in N], sorted(W.T0)]
    if W.M0 or W.A0: out.append(sorted(W.M0))
    if W.A0: out.append(sorted(W.A0))
    return out
if __name__ == '__main__':
    root = parse(sys.argv[1]); plan = [int(x) for x in sys.argv[2].split(',')]; outfn = sys.argv[3]
    certs = {}
    for fn in sys.argv[4:]:
        d = json.load(open(fn))
        for rt in d['roots']:
            rw = rt['world']
            R = V.Wd(rw[0], rw[1], [tuple(e) for e in rw[2]], [tuple(e) for e in rw[3]], rw[4], rw[5] if len(rw) > 5 else ())
            certs[R.key()] = rt['cert']
    missing = []
    def build(W, segs):
        if not segs:
            if W.key() in certs: return certs[W.key()]
            missing.append(W); return None
        i = segs[0]; rest = segs[1:]
        ch = []
        for parts in (['P'], ['P', 'P'], ['P', 'S', 'P']):
            W2, tr, _, ids = V.refine(W, i, parts, tuple(rest), ())
            ch.append(build(W2, list(tr)))
        return {'w': jw(W), 't': 'segsplit', 'seg': i, 'ch': ch}
    cert = build(root, plan)
    if missing:
        print('MISSING leaf certificates:', len(missing))
        for W in missing: print('  ', ''.join(W.k), W.xp)
        sys.exit(1)
    json.dump({'step_k': 1, 'si': None, 'roots': [{'idx': 0, 'world': jw(root), 'cert': cert}], 'fails': []}, open(outfn, 'w'))
    print('assembled', outfn)
