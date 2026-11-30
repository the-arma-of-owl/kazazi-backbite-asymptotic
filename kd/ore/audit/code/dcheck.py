"""dcheck.py -- INDEPENDENT checker (attack D audit) for B's anchored-calculus certificates in the
universal-anchor (KU) setting.  Written from the semantics; imports nothing from B.

Semantics.  A world W = (kinds, xp, E, N): items 0..r-1 = the items of X in order (points 'P', segments
'S', segments traversed forward in X); xp = X' as signed items (s >= 0 forward, s < 0 means item -s-1
reversed); E / N = point pairs known adjacent / non-adjacent.  Item r-1 is the point b (the anchor).
A model: a graph F with delta(F) >= |F|/2 in which b is universal, an injective assignment of a vertex
to each point and of a non-empty vertex sequence to each segment, covering V(F), such that X and X'
are Hamiltonian paths of F (ending at b), E are edges, N non-edges.  Claim: X ~ X' in R_b(F).

Accepted rules:
  leaf  : chain X = Z_0, ..., Z_t = X' of valid arrangements (every junction known, anchor last);
          each step has item-junction distance <= 1 (then it is equality or one front backbite, (L1^b)),
          or (ROT) both prefixes are the same known cycle up to rotation/reflection (prefix >= 3 items;
          sound because b is universal: F_x -> B_{x+} -> F_{x+}).
  split : Lemma 1 (Flandrin-Li-Shu crossing; valid in F since d(c)+d(c') >= |F|) for an ordering Y of
          all items and c, c' in points U {'F','L'}; the cases are enumerated HERE (own code) and each
          must be implied by a child (same items and X', child facts a subset of the case facts).
  finite: optional (flag), all items points and r <= FMAX: needs FE(r) (external computation).
Known port pairs: E, all junctions of X and X', and (UNIVB) every port with the port of b.
"""
import sys, json
from collections import Counter

def item(s): return s if s >= 0 else -s - 1
def flip(s): return -s - 1

class World:
    __slots__ = ('k', 'xp', 'E', 'N', 'r', '_K')
    def __init__(self, k, xp, E, N):
        self.k = k; self.r = len(k)
        xp = tuple(item(s) if k[item(s)] == 'P' else s for s in xp)
        self.xp = xp
        E = {tuple(sorted(e)) for e in E}
        for seq in (tuple(range(self.r)), xp):
            for a, b in zip(seq, seq[1:]):
                ia, ib = item(a), item(b)
                if k[ia] == 'P' and k[ib] == 'P': E.add(tuple(sorted((ia, ib))))
        self.E = frozenset(E); self.N = frozenset(tuple(sorted(e)) for e in N); self._K = None
    def key(self): return (self.k, self.xp, tuple(sorted(self.E)), tuple(sorted(self.N)))
    def ok(self):
        if any(a == b for a, b in self.E) or any(a == b for a, b in self.N): return False
        return not (self.E & self.N)

# ports: (i, 0) = first vertex of item i in X-direction, (i, 1) = last; a point has only (i, 0)
def pin(W, s):
    i = item(s)
    if W.k[i] == 'P': return (i, 0)
    return (i, 0) if s >= 0 else (i, 1)
def pout(W, s):
    i = item(s)
    if W.k[i] == 'P': return (i, 0)
    return (i, 1) if s >= 0 else (i, 0)
def junc(W, a, b): return frozenset((pout(W, a), pin(W, b)))

def known(W, univb):
    if W._K is not None: return W._K
    K = set(frozenset(((a, 0), (b, 0))) for a, b in W.E)
    for seq in (tuple(range(W.r)), W.xp):
        for a, b in zip(seq, seq[1:]): K.add(junc(W, a, b))
    if univb:
        bb = W.r - 1
        assert W.k[bb] == 'P'
        for i in range(W.r - 1):
            K.add(frozenset(((i, 0), (bb, 0))))
            if W.k[i] == 'S': K.add(frozenset(((i, 1), (bb, 0))))
    W._K = frozenset(K); return W._K

def nrm(W, Z): return tuple(item(s) if W.k[item(s)] == 'P' else s for s in Z)

def is_valid(W, Z, K):
    if len(Z) != W.r or sorted(item(s) for s in Z) != list(range(W.r)): return False
    if Z[-1] != W.r - 1: return False
    return all(junc(W, a, b) in K for a, b in zip(Z, Z[1:]))

def jd(W, Z1, Z2):
    J2 = {junc(W, a, b) for a, b in zip(Z2, Z2[1:])}
    return sum(1 for a, b in zip(Z1, Z1[1:]) if junc(W, a, b) not in J2)

def cyc(W, Z, K):
    pre = list(Z[:-1]); L = len(pre)
    if W.k[W.r - 1] != 'P' or L < 3: return None
    if junc(W, pre[-1], pre[0]) not in K: return None
    best = None
    for seq in (pre, [flip(s) for s in reversed(pre)]):
        seq = list(nrm(W, seq))
        for t in range(L):
            f = tuple(seq[t:] + seq[:t])
            if best is None or f < best: best = f
    return best

# ---------------- refinement: replace segment `seg` by `parts` (kinds in X-direction) ----------------
def refine(W, seg, parts, Ys, pts):
    m = len(parts)
    sh = lambda i: i if i < seg else i + m - 1
    nk = W.k[:seg] + ''.join(parts) + W.k[seg+1:]
    new = list(range(seg, seg + m))
    def tr(Z):
        out = []
        for s in Z:
            i = item(s)
            if i != seg: out.append(sh(i) if s >= 0 else flip(sh(i)))
            elif s >= 0: out.extend(new)
            else: out.extend(j if nk[j] == 'P' else flip(j) for j in reversed(new))
        return tuple(out)
    W2 = World(nk, tr(W.xp), [(sh(a), sh(b)) for a, b in W.E], [(sh(a), sh(b)) for a, b in W.N])
    return W2, [tr(Y) for Y in Ys], [sh(p) if isinstance(p, int) else p for p in pts], new

def name_end(W, Y, pos, which, pts):
    """all ways to name the Y-first ('F') / Y-last ('L') vertex of item Y[pos]. yields (W', Y', pts', p)"""
    s = Y[pos]; i = item(s)
    if W.k[i] == 'P':
        yield W, Y, pts, i; return
    for ydir in (('P',), ('P', 'S') if which == 'F' else ('S', 'P')):
        xdir = ydir if s >= 0 else ydir[::-1]
        W2, (Y2,), pts2, new = refine(W, i, xdir, [Y], pts)
        ny = new if s >= 0 else new[::-1]
        yield W2, Y2, pts2, (ny[0] if which == 'F' else ny[-1])

def inner_pairs(W, Y, pos, pts):
    s = Y[pos]; i = item(s)
    for ydir in (('P', 'P'), ('S', 'P', 'P'), ('P', 'P', 'S'), ('S', 'P', 'P', 'S')):
        xdir = ydir if s >= 0 else ydir[::-1]
        W2, (Y2,), pts2, new = refine(W, i, xdir, [Y], pts)
        ny = new if s >= 0 else new[::-1]
        a = ydir.index('P')
        yield W2, Y2, pts2, ny[a], ny[a+1]

def facts(W, Ea, Na):
    return World(W.k, W.xp, list(W.E) + list(Ea), list(W.N) + list(Na))

ORE = False   # Rule S_O (Ore split): c != c' (tokens); per naming stage: reject c1 == c1' or a known edge
              # c1 ~ c1'; if c1 !~ c1' is known: Rule-S cases; else case (i) c1 ~ c1' and case (ii) Rule-S
              # cases plus the fact c1 !~ c1'.  Lemma 1' (degree sum >= n) holds for distinct non-adjacent pairs
              # in every model with sigma_2(F) >= n.
def lemma1_cases(W, Y, c, cp):
    """list of case worlds covering every model (Lemma 1: c~y1 or c'~yn or exists i: c~y_{i+1}, c'~y_i)"""
    out = []
    if ORE: assert c != cp, "Ore split needs two different tokens"
    # resolve 'F' / 'L' tokens by naming y_1 / y_n
    stage = [(W, Y, [c, cp])]
    for tok, which in (('F', 'F'), ('L', 'L')):
        nxt = []
        for (W1, Y1, pts) in stage:
            if tok not in pts: nxt.append((W1, Y1, pts)); continue
            others = [p for p in pts if p not in ('F', 'L')]
            pos = 0 if which == 'F' else len(Y1) - 1
            for W2, Y2, oth2, p in name_end(W1, Y1, pos, which, others):
                it_ = iter(oth2)
                pts2 = [p if x == tok else (x if x in ('F', 'L') else next(it_)) for x in pts]
                nxt.append((W2, Y2, pts2))
        stage = nxt
    for (W1, Y1, (c1, cq1)) in stage:
        n = len(Y1)
        needN = False
        if ORE:
            assert c1 != cq1, "Ore split: tokens name the same vertex in a stage"
            pr = tuple(sorted((c1, cq1)))
            assert pr not in W1.E, "Ore split on a known edge"
            if pr not in W1.N:
                needN = True
                out.append(facts(W1, [(c1, cq1)], []))          # case (i): c1 ~ c1'
                ST['ore_adjcase'] += 1
            else:
                ST['ore_knownN'] += 1
        def NN(c2, q2): return [(c2, q2)] if needN else []
        # (alpha) c ~ y_1
        if not (W1.k[item(Y1[0])] == 'P' and item(Y1[0]) == c1):
            for W2, Y2, (c2, q2), p in name_end(W1, Y1, 0, 'F', [c1, cq1]):
                if p != c2: out.append(facts(W2, [(c2, p)], NN(c2, q2)))
        # (beta) c' ~ y_n
        if not (W1.k[item(Y1[-1])] == 'P' and item(Y1[-1]) == cq1):
            for W2, Y2, (c2, q2), p in name_end(W1, Y1, n - 1, 'L', [c1, cq1]):
                if p != q2: out.append(facts(W2, [(q2, p)], NN(c2, q2)))
        # (gamma) crossing pair (y_i, y_{i+1}), with not-alpha / not-beta recorded when y_1 / y_n are points
        def gam(W2, Y2, c2, q2, yi, yi1):
            if c2 == yi1 or q2 == yi: return None
            Na = list(NN(c2, q2))
            f = item(Y2[0]); l = item(Y2[-1])
            if W2.k[f] == 'P' and f != c2: Na.append((c2, f))
            if W2.k[l] == 'P' and l != q2: Na.append((q2, l))
            return facts(W2, [(c2, yi1), (q2, yi)], Na)
        for t in range(n - 1):
            for W2, Y2, pts2, q in name_end(W1, Y1, t + 1, 'F', [c1, cq1]):
                for W3, Y3, pts3, p in name_end(W2, Y2, t, 'L', pts2 + [q]):
                    g = gam(W3, Y3, pts3[0], pts3[1], p, pts3[2])
                    if g is not None: out.append(g)
        for t in range(n):
            if W1.k[item(Y1[t])] == 'S':
                for W2, Y2, pts2, p, q in inner_pairs(W1, Y1, t, [c1, cq1]):
                    g = gam(W2, Y2, pts2[0], pts2[1], p, q)
                    if g is not None: out.append(g)
    return [C for C in out if C.ok()]

def implied(C, K):
    return C.k == K.k and C.xp == K.xp and K.E <= C.E and K.N <= C.N

ST = Counter()
def check(node, univb, fmax):
    w = node['w']
    assert not w[4], 'T0 (suffix induction) not supported'
    W = World(w[0], tuple(w[1]), [tuple(e) for e in w[2]], [tuple(e) for e in w[3]])
    t = node['t']
    if t == 'finite':
        assert fmax > 0 and all(x == 'P' for x in W.k) and W.r <= fmax, 'finite leaf not allowed'
        ST['finite'] += 1; ST['finite_r%d' % W.r] += 1; return W
    if t == 'leaf':
        K = known(W, univb)
        ch = [nrm(W, tuple(z)) for z in node['chain']]
        assert ch[0] == tuple(range(W.r)), 'chain does not start at X'
        assert ch[-1] == W.xp, "chain does not end at X'"
        for z in ch: assert is_valid(W, z, K), ('invalid arrangement', z)
        for z1, z2 in zip(ch, ch[1:]):
            d = jd(W, z1, z2)
            if d <= 1: ST['step_bb'] += 1; continue
            c1 = cyc(W, z1, K); c2 = cyc(W, z2, K)
            assert c1 is not None and c1 == c2, ('bad step', z1, z2, d)
            ST['step_rot'] += 1
        ST['leaf'] += 1; return W
    if t == 'name':
        # Rule N (pure naming split): segment `item`, end 'first'/'last' in X-direction.
        # Models: the segment has one vertex (-> point) or >= 2 (-> new point + non-empty rest).  Sound for every
        # model; no degree condition, no Lemma 1.  Each computed world must imply a supplied child.
        i = node['item']; end = node['end']
        assert isinstance(i, int) and 0 <= i < W.r and W.k[i] == 'S', 'Rule N: item is not a segment'
        assert end in ('first', 'last'), 'Rule N: bad end'
        W1, _, _, _ = refine(W, i, ('P',), [], [])
        W2, _, _, _ = refine(W, i, ('P', 'S') if end == 'first' else ('S', 'P'), [], [])
        kids = [check(k, univb, fmax) for k in node['ch']]
        for C in (W1, W2):
            if not C.ok(): continue
            assert any(implied(C, K) for K in kids), ('Rule N case not covered', C.key())
            ST['name_cases'] += 1
        ST['name'] += 1
        return W
    assert t == 'split', t
    Y = tuple(node['Y']); c = node['c']; cp = node['cp']
    assert sorted(item(s) for s in Y) == list(range(W.r)), 'Y is not an ordering of the items'
    for x in (c, cp): assert x in ('F', 'L') or (isinstance(x, int) and 0 <= x < W.r and W.k[x] == 'P'), 'bad c'
    kids = [check(k, univb, fmax) for k in node['ch']]
    for C in lemma1_cases(W, Y, c, cp):
        assert any(implied(C, K) for K in kids), ('case not covered', C.key())
        ST['cases'] += 1
    ST['split'] += 1
    return W

if __name__ == '__main__':
    # usage: dcheck.py [--univb] [--finite=12] cert.json ...
    univb = '--univb' in sys.argv
    ORE = '--ore' in sys.argv
    fmax = 0
    for a in sys.argv:
        if a.startswith('--finite='): fmax = int(a.split('=')[1])
    files = [a for a in sys.argv[1:] if not a.startswith('--')]
    allroots = []
    for fn in files:
        d = json.load(open(fn))
        nr = 0; nbad = 0
        for root in d['roots']:
            try:
                W = check(root['cert'], univb, fmax)
                rw = root['world']; R = World(rw[0], tuple(rw[1]), [tuple(e) for e in rw[2]], [tuple(e) for e in rw[3]])
                assert not rw[4]
                assert R.key() == W.key(), 'root world differs from certificate top world'
                allroots.append(R.key()); nr += 1
            except AssertionError as ex:
                nbad += 1; print('FAIL', fn, root.get('idx'), str(ex)[:300]); sys.stdout.flush()
        print('FILE', fn, 'roots_ok', nr, 'roots_bad', nbad, flush=True)
    print('TOTAL', dict(ST))
    if '--dump' in ' '.join(sys.argv):
        import pickle
        out = [a for a in sys.argv if a.startswith('--dump=')][0].split('=', 1)[1]
        pickle.dump(allroots, open(out, 'wb'))
