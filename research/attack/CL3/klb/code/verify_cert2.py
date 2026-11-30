"""verify_cert.py -- INDEPENDENT checker for anchored-calculus certificates (does not import anch.py,
prover.py or worldgen.py).  Written from the definitions:

World: items 0..r-1 with kinds 'P'/'S' (item i = i-th item of X; segments forward in X); X' a signed
sequence (i or ~i); E, N sets of point pairs; T0 a set of items (parts of the root common suffix).
Anchored: X'[-1] == r-1 (forward).  Claim: X ~ X' in R_b(F) for every model (F Dirac).

Rules checked:
 leaf   : chain X = Z0..Zm = X' of valid anchored arrangements, each step of junction distance <= step_k,
          or (si) distance <= step_k+1 with the suffix-induction condition.
 finite : all items points and r <= 12 (true by FE(r), exhaustive computation n <= 12).
 split  : Lemma 1 for ordering Y and c, c' (points or 'F'/'L'); every case world recomputed here must
          imply (same items, same X', E_child <= E_case, N_child <= N_case, same T0) some child, and
          every child is checked recursively.
"""
import sys, json

class Wd:
    def __init__(self, kinds, xp, E, N, T0, M0=(), A0=()):
        self.k = tuple(kinds); self.xp = tuple(xp)
        r = len(self.k)
        # normalise point signs
        self.xp = tuple((s if s >= 0 else ~s) if self.k[s if s >= 0 else ~s] == 'P' else s for s in self.xp)
        EE = set(tuple(sorted(e)) for e in E)
        for seq in (tuple(range(r)), self.xp):
            for a, b in zip(seq, seq[1:]):
                ia = a if a >= 0 else ~a; ib = b if b >= 0 else ~b
                if self.k[ia] == 'P' and self.k[ib] == 'P': EE.add(tuple(sorted((ia, ib))))
        self.E = frozenset(EE); self.N = frozenset(tuple(sorted(e)) for e in N); self.T0 = frozenset(T0)
        self.M0 = frozenset(M0); self.A0 = frozenset(A0)
    def key(self): return (self.k, self.xp, tuple(sorted(self.E)), tuple(sorted(self.N)), tuple(sorted(self.T0)),
                           tuple(sorted(self.M0)), tuple(sorted(self.A0)))

def it(s): return s if s >= 0 else ~s

def port(k, i, end):
    return (i, 0) if k[i] == 'P' else (i, end)

def in_port(k, s):   # first vertex of signed item s
    i = it(s); return port(k, i, 0 if s >= 0 else 1)
def out_port(k, s):
    i = it(s); return port(k, i, 1 if s >= 0 else 0)

def juncs(k, seq):
    out = set()
    for a, b in zip(seq, seq[1:]):
        p, q = out_port(k, a), in_port(k, b)
        out.add(frozenset((p, q)) if p != q else frozenset((p,)))
    return out

UNIVB = False   # KU worlds: b (anchor point) is adjacent to every vertex in every model
def known(W):
    K = set()
    r = len(W.k)
    if UNIVB and W.k[r-1] == 'P':
        for i in range(r-1):
            K.add(frozenset(((i, 0), (r-1, 0))))
            if W.k[i] == 'S': K.add(frozenset(((i, 1), (r-1, 0))))
    for a, b in W.E: K.add(frozenset(((a, 0), (b, 0))))
    r = len(W.k)
    K |= juncs(W.k, tuple(range(r))); K |= juncs(W.k, W.xp)
    return K

def norm(W, seq):
    return tuple((s if s >= 0 else ~s) if W.k[it(s)] == 'P' else s for s in seq)

def valid(W, Z, K):
    r = len(W.k)
    if sorted(it(s) for s in Z) != list(range(r)): return False
    if Z[-1] != r-1: return False
    for a, b in zip(Z, Z[1:]):
        if frozenset((out_port(W.k, a), in_port(W.k, b))) not in K: return False
    return True

def jdist(W, Z1, Z2):
    J1 = [frozenset((out_port(W.k, a), in_port(W.k, b))) for a, b in zip(Z1, Z1[1:])]
    J2 = set(frozenset((out_port(W.k, a), in_port(W.k, b))) for a, b in zip(Z2, Z2[1:]))
    return sum(1 for j in J1 if j not in J2)

def cycle_canon(W, Z):
    """if the anchor is a point and the prefix Z[:-1] closes into a known cycle, return its canonical form
    (minimum over rotations and reflections), else None.  Independent re-implementation."""
    r = len(W.k)
    if W.k[r-1] != 'P': return None
    pre = list(Z[:-1]); L = len(pre)
    if L < 3: return None
    K = known(W)
    if frozenset((out_port(W.k, pre[-1]), in_port(W.k, pre[0]))) not in K: return None
    def nrm(s): return (s if s >= 0 else ~s) if W.k[it(s)] == 'P' else s
    forms = []
    for seq in (pre, [~s for s in reversed(pre)]):
        seq = [nrm(s) for s in seq]
        for t in range(L): forms.append(tuple(seq[t:] + seq[:t]))
    return min(forms)

def si_cond(W, Z1, Z2, mode):
    if not W.T0: return False
    r = len(Z1); t = 1
    while t <= r and Z1[-t] == Z2[-t]: t += 1
    if t > r: return False
    Tp = set(it(s) for s in Z1[r-t+1:])
    if mode == 'si':
        if it(Z1[-t]) == it(Z2[-t]): return False
        extra = Tp - W.T0
        if any(W.k[i] == 'S' for i in extra): return False
        return len(extra) < len(W.T0 - Tp)
    if mode == 'cosi':
        return W.T0 < Tp
    return False

# ---------------- refinement (independent implementation) ----------------
def refine(W, seg, parts, track, seqs):
    """replace segment `seg` (X-direction) by `parts` (kinds); returns (W', track', seqs', newids)"""
    r = len(W.k); m = len(parts)
    def mp(i): return i if i < seg else i + m - 1
    nk = W.k[:seg] + tuple(parts) + W.k[seg+1:]
    ids = list(range(seg, seg + m))
    def trs(seq):
        out = []
        for s in seq:
            i = it(s)
            if i != seg: out.append(mp(i) if s >= 0 else ~mp(i)); continue
            if s >= 0: out += ids
            else: out += [j if nk[j] == 'P' else ~j for j in reversed(ids)]
        return tuple(out)
    E = [(mp(a), mp(b)) for a, b in W.E]; N = [(mp(a), mp(b)) for a, b in W.N]
    T0 = set()
    for i in W.T0:
        if i == seg: T0 |= set(ids)
        else: T0.add(mp(i))
    M0 = set()
    for i in W.M0:
        if i == seg: M0 |= set(ids)
        else: M0.add(mp(i))
    A0 = set()
    for i in W.A0:
        if i == seg: A0 |= set(ids)
        else: A0.add(mp(i))
    W2 = Wd(nk, trs(W.xp), E, N, T0, M0, A0)
    return W2, tuple(mp(t) for t in track), tuple(trs(s) for s in seqs), ids

def name_end(W, Y, pos, which, track):
    """name the Y-'first'/'last' vertex of item Y[pos]; yields (W', Y', track', point)"""
    s = Y[pos]; i = it(s)
    if W.k[i] == 'P':
        yield W, Y, track, i; return
    fwd = s >= 0
    # Y-direction parts
    for ydir in (['P'], ['P', 'S'] if which == 'first' else ['S', 'P']):
        xdir = ydir if fwd else ydir[::-1]
        W2, t2, (Y2,), ids = refine(W, i, xdir, track, (Y,))
        ids_y = ids if fwd else ids[::-1]
        yield W2, Y2, t2, (ids_y[0] if which == 'first' else ids_y[-1])

def inner(W, Y, pos, track):
    s = Y[pos]; i = it(s); fwd = s >= 0
    for ydir in (['P', 'P'], ['S', 'P', 'P'], ['P', 'P', 'S'], ['S', 'P', 'P', 'S']):
        xdir = ydir if fwd else ydir[::-1]
        W2, t2, (Y2,), ids = refine(W, i, xdir, track, (Y,))
        ids_y = ids if fwd else ids[::-1]
        a = ydir.index('P')
        yield W2, Y2, t2, ids_y[a], ids_y[a+1]

def addf(W, Ea=(), Na=()):
    return Wd(W.k, W.xp, list(W.E) + [tuple(sorted(e)) for e in Ea], list(W.N) + [tuple(sorted(e)) for e in Na], W.T0, W.M0, W.A0)

def consistent(W):
    return not (W.E & W.N) and all(a != b for a, b in W.E) and all(a != b for a, b in W.N)

def cases(W, Y, c, cp):
    res = []
    # step 0
    stage = [(W, tuple(Y), c, cp)]
    for tok, which, posf in (('F', 'first', lambda Y: 0), ('L', 'last', lambda Y: len(Y)-1)):
        nxt = []
        for (W1, Y1, a, b) in stage:
            if tok not in (a, b): nxt.append((W1, Y1, a, b)); continue
            tr = tuple(x for x in (a, b) if x not in ('F', 'L'))
            for W2, Y2, t2, p in name_end(W1, Y1, posf(Y1), which, tr):
                tt = list(t2)
                a2 = p if a == tok else (a if a in ('F', 'L') else tt.pop(0))
                b2 = p if b == tok else (b if b in ('F', 'L') else tt.pop(0))
                nxt.append((W2, Y2, a2, b2))
        stage = nxt
    for (W1, Y1, c1, cp1) in stage:
        n = len(Y1)
        # alpha
        if not (W1.k[it(Y1[0])] == 'P' and it(Y1[0]) == c1):
            for W2, Y2, (c2, cp2), p in name_end(W1, Y1, 0, 'first', (c1, cp1)):
                if p != c2: res.append(addf(W2, [(c2, p)]))
        # beta
        if not (W1.k[it(Y1[-1])] == 'P' and it(Y1[-1]) == cp1):
            for W2, Y2, (c2, cp2), p in name_end(W1, Y1, n-1, 'last', (c1, cp1)):
                if p != cp2: res.append(addf(W2, [(cp2, p)]))
        def gam(W2, Y2, c2, cp2, yi, yi1):
            if c2 == yi1 or cp2 == yi: return None
            Ea = [(c2, yi1), (cp2, yi)]; Na = []
            f = it(Y2[0]); l = it(Y2[-1])
            if W2.k[f] == 'P' and f != c2: Na.append((c2, f))
            if W2.k[l] == 'P' and l != cp2: Na.append((cp2, l))
            return addf(W2, Ea, Na)
        for t in range(n - 1):
            for W2, Y2, (c2, cp2), q in name_end(W1, Y1, t+1, 'first', (c1, cp1)):
                for W3, Y3, (c3, cp3, q3), p in name_end(W2, Y2, t, 'last', (c2, cp2, q)):
                    g = gam(W3, Y3, c3, cp3, p, q3)
                    if g is not None: res.append(g)
        for t in range(n):
            if W1.k[it(Y1[t])] == 'S':
                for W2, Y2, (c2, cp2), p, q in inner(W1, Y1, t, (c1, cp1)):
                    g = gam(W2, Y2, c2, cp2, p, q)
                    if g is not None: res.append(g)
    return [x for x in res if consistent(x)]

def implies(C, K):
    return C.k == K.k and C.xp == K.xp and K.E <= C.E and K.N <= C.N and C.T0 == K.T0 and C.M0 == K.M0 and C.A0 == K.A0

STATS = {'leaf': 0, 'finite': 0, 'split': 0, 'cases': 0, 'steps': 0}
TWIN_LEX = False # lexicographic IND (|B|, |A|)
TWIN_S1B = False # RL_b for any block + IND (smaller block) for C = one point
TWIN_B = False   # RL_b: the reversed run is followed directly by b (C empty)
TWIN_S1 = False  # RL_S1 variant: the part after the run is empty or a single vertex
TWIN_S = False   # RL_S variant: run followed by b or by a vertex known adjacent to b
TWIN = None   # None, 'a2o' (Reversal Lemma for any block) or 'ind' (blocks strictly inside the root block M0)
def twin_step(W, Z1, Z2):
    """Z1, Z2 valid arrangements; True if Z2 is Z1 with one contiguous run Z1[a..c] reversed (each item flipped),
    1 <= a <= c <= r-2 (something before the run, anchor not in it).  In 'ind' mode the run's items must form a
    proper subset of W.M0."""
    r = len(Z1)
    diff = [t for t in range(r) if Z1[t] != Z2[t]]
    if not diff: return False
    a, c = diff[0], diff[-1]
    if a < 1 or c > r - 2: return False
    def flip(s): return (~s) if W.k[it(s)] == 'S' else it(s)
    for t in range(a, c + 1):
        if Z2[t] != flip(Z1[a + c - t]): return False
    if TWIN_S and c < r - 2:
        # RL_S: the vertex right after the reversed run must be known adjacent to b
        if frozenset((in_port(W.k, Z1[c+1]), (r-1, 0))) not in known(W): return False
    if TWIN_S1 and not (c == r - 2 or (c == r - 3 and W.k[it(Z1[r-2])] == 'P')): return False
    if TWIN_B and c != r - 2: return False
    if TWIN_S1B:
        # RL_b (proved by hand for every block size, notes/RL_B_PROOF.md) or IND for RL_S1 with a smaller block
        if c == r - 2: return True
        if not (c == r - 3 and W.k[it(Z1[r-2])] == 'P'): return False
    if TWIN == 'ind':
        # strong induction on the number of vertices of the reversed block: the run must have fewer vertices than
        # the root block M0 in every model.  Certified by: items of the run outside M0 are points, and there are
        # fewer of them than items of M0 outside the run (every item has >= 1 vertex).
        run = set(it(Z1[t]) for t in range(a, c + 1))
        extra = run - W.M0; missing = W.M0 - run
        if all(W.k[i] == 'P' for i in extra) and len(extra) < len(missing): return True
        if TWIN_LEX and run == set(W.M0):
            # lexicographic step: the same block, a strictly shorter front part (in every model)
            front = set(it(Z1[t]) for t in range(0, a))
            ea = front - W.A0; ma = W.A0 - front
            if all(W.k[i] == 'P' for i in ea) and len(ea) < len(ma): return True
        return False
    return True
ROTB = False   # accept cycle-rotation steps (sound only assuming the Cycle Lemma CL, see REPORT)
def check(node, step_k, si_mode=None, finite_max=12):
    w = node['w']
    W = Wd(w[0], w[1], [tuple(e) for e in w[2]], [tuple(e) for e in w[3]], w[4], w[5] if len(w) > 5 else (), w[6] if len(w) > 6 else ())
    t = node['t']
    if t == 'finite':
        assert finite_max > 0, 'finite leaves not allowed in this run'
        assert all(x == 'P' for x in W.k) and len(W.k) <= finite_max, 'bad finite leaf'
        STATS['finite'] += 1; return W
    if t == 'leaf':
        K = known(W); ch = [norm(W, z) for z in node['chain']]
        r = len(W.k)
        assert ch[0] == tuple(range(r)), 'chain does not start at X'
        assert ch[-1] == W.xp, 'chain does not end at X\''
        for z in ch: assert valid(W, z, K), ('invalid arrangement', z)
        for z1, z2 in zip(ch, ch[1:]):
            d = jdist(W, z1, z2)
            ok = d <= step_k or (si_mode and d == step_k + 1 and si_cond(W, z1, z2, si_mode))
            if not ok and ROTB:
                c1 = cycle_canon(W, z1); c2 = cycle_canon(W, z2)
                ok = c1 is not None and c1 == c2
                if ok: STATS['rotb'] = STATS.get('rotb', 0) + 1
            if not ok and TWIN:
                ok = twin_step(W, z1, z2)
                if ok: STATS['twin'] = STATS.get('twin', 0) + 1
            assert ok, ('bad step', z1, z2, d)
            STATS['steps'] += 1
        STATS['leaf'] += 1; return W
    if t == 'segsplit':
        # pure case split on the length of one segment item: 1, 2 or >= 3 vertices
        # (children: the segment replaced by (P), (P,P), (P,S,P) in X-direction)
        i = node['seg']
        assert 0 <= i < len(W.k) and W.k[i] == 'S', 'segsplit on a non-segment'
        assert len(node['ch']) == 3, 'segsplit needs 3 children'
        for parts, ch in zip((['P'], ['P', 'P'], ['P', 'S', 'P']), node['ch']):
            Wc, _, _, _ = refine(W, i, parts, (), ())
            K = check(ch, step_k, si_mode, finite_max)
            assert Wc.key() == K.key(), 'segsplit child differs from the refinement'
        STATS['segsplit'] = STATS.get('segsplit', 0) + 1
        return W
    assert t == 'split'
    Y = node['Y']; c = node['c']; cp = node['cp']
    r = len(W.k)
    assert sorted(it(s) for s in Y) == list(range(r)), 'Y not an ordering'
    for tok in (c, cp):
        assert tok in ('F', 'L') or (isinstance(tok, int) and W.k[tok] == 'P'), 'bad c'
    kids = [check(k, step_k, si_mode, finite_max) for k in node['ch']]
    cs = cases(W, Y, c, cp)
    for C in cs:
        assert any(implies(C, K) for K in kids), 'case not covered'
        STATS['cases'] += 1
    STATS['split'] += 1
    return W

if __name__ == '__main__':
    # usage: verify_cert2.py certs.json step_k [si|cosi|rotb|univb] [a2o|ind] [nofinite]
    if sys.argv[1].endswith('.gz'):
        import gzip
        data = json.load(gzip.open(sys.argv[1], 'rt'))
    else:
        data = json.load(open(sys.argv[1]))
    step_k = int(sys.argv[2]); si = sys.argv[3] if len(sys.argv) > 3 else None
    for extra in sys.argv[4:]:
        if extra in ('a2o', 'ind'): TWIN = extra
        if extra in ('a2os', 'inds'): TWIN = extra[:-1]; TWIN_S = True
        if extra in ('a2os1', 'inds1'): TWIN = extra[:-2]; TWIN_S = True; TWIN_S1 = True
        if extra == 'indlex': TWIN = 'ind'; TWIN_LEX = True
        if extra in ('a2ob', 'indb'): TWIN = extra[:-1]; TWIN_B = True
        if extra == 'inds1b': TWIN = 'ind'; TWIN_S1B = True
    if si == 'rotb': ROTB = True; si = None
    if si == 'univb': ROTB = True; UNIVB = True; si = None
    fmax = 0 if 'nofinite' in sys.argv[4:] else 12
    if si == 'none': si = None
    nroot = 0
    for root in data['roots']:
        W = check(root['cert'], step_k, si, fmax)
        rw = root['world']
        R = Wd(rw[0], rw[1], [tuple(e) for e in rw[2]], [tuple(e) for e in rw[3]], rw[4], rw[5] if len(rw) > 5 else (), rw[6] if len(rw) > 6 else ())
        assert R.key() == W.key(), 'certificate root differs from the stated world'
        nroot += 1
    print('VERIFIED roots=%d' % nroot, STATS)
