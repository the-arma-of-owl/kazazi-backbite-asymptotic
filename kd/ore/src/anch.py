"""anch.py -- anchored (fixed-endpoint) version of the world calculus.

CREDIT: the calculus of "worlds" (items = points / segments, models, Lemma-1 splits, derivations)
and the macro leaf rule (chains of valid arrangements with small junction distance) are due to
Estereg/math-results, kazazi-backbite-conjecture (proof/PROOF.md Sec. 5-6, research-k3/REPORT.md
Sec. 4, paper Sec. 6).  Lemma 1 (crossing lemma) is credited there to Flandrin-Li-Shu (2007).
This file is an independent re-implementation (no code of theirs was read or run), adapted to
the anchored setting: every arrangement ends with the anchor item (last vertex b), forward, and
only moves at the front are allowed.

World W = (kinds, xp, E, N)
  kinds : tuple of 'P'/'S'; item i is the i-th item of X (X fixes the direction of segments)
  xp    : tuple of signed items for X'; forward item i -> i, reversed segment i -> ~i.
          xp[-1] == r-1 (anchor item, forward)
  E     : frozenset of sorted point pairs known adjacent (contains all point-point junctions of
          X and X')
  N     : frozenset of sorted point pairs known non-adjacent
Ports: segment i has ports 2i (first, X-direction) and 2i+1 (last); a point i has the single
port 2i.
"""
import itertools, sys
from collections import deque

ANCHORED = True   # set False for the unanchored control (Estereg's setting: moves at both ends)

def is_pt(kinds, i): return kinds[i] == 'P'

def rev_arr(seq):
    """reversal of a signed arrangement (points keep sign +)"""
    return tuple(s if False else (~s) for s in reversed(seq))

def entry(kinds, s):
    if s >= 0: return 2*s
    i = ~s
    return 2*i if kinds[i] == 'P' else 2*i+1

def exitp(kinds, s):
    if s >= 0:
        return 2*s if kinds[s] == 'P' else 2*s+1
    return 2*(~s)

def item(s): return s if s >= 0 else ~s

def junctions(kinds, seq):
    out = []
    for a, b in zip(seq, seq[1:]):
        p, q = exitp(kinds, a), entry(kinds, b)
        out.append((p, q) if p < q else (q, p))
    return out

def norm_pair(a, b): return (a, b) if a < b else (b, a)

class World:
    __slots__ = ('kinds', 'xp', 'E', 'N', 'T0', '_key', '_known')
    def __init__(self, kinds, xp, E, N, T0=frozenset()):
        kinds = tuple(kinds); xp = tuple(xp)
        r = len(kinds)
        assert len(xp) == r and sorted(item(s) for s in xp) == list(range(r)), (kinds, xp)
        # normalise signs of points
        xp = tuple(item(s) if kinds[item(s)] == 'P' else s for s in xp)
        if ANCHORED: assert xp[-1] == r-1, "anchor must be last and forward in X'"
        E = set(E)
        # add point-point junctions of X and X'
        X = tuple(range(r))
        for seq in (X, xp):
            for a, b in zip(seq, seq[1:]):
                ia, ib = item(a), item(b)
                if kinds[ia] == 'P' and kinds[ib] == 'P':
                    E.add(norm_pair(ia, ib))
        self.kinds = kinds; self.xp = xp
        self.E = frozenset(E); self.N = frozenset(N); self.T0 = frozenset(T0)
        self._key = None; self._known = None
    @property
    def r(self): return len(self.kinds)
    def key(self):
        if self._key is None:
            self._key = (self.kinds, self.xp, tuple(sorted(self.E)), tuple(sorted(self.N)),
                         tuple(sorted(self.T0)))
        return self._key
    def __hash__(self): return hash(self.key())
    def __eq__(self, o): return self.key() == o.key()
    def consistent(self):
        if any(a == b for a, b in self.E): return False
        if self.E & self.N: return False
        if any(a == b for a, b in self.N): return False
        return True
    def known(self):
        """set of known port pairs"""
        if self._known is None:
            K = set()
            for a, b in self.E: K.add(norm_pair(2*a, 2*b))
            r = self.r
            K.update(junctions(self.kinds, tuple(range(r))))
            K.update(junctions(self.kinds, self.xp))
            self._known = frozenset(K)
        return self._known
    def __repr__(self):
        return 'W(%s | %s | E=%s | N=%s | T0=%s)' % (fmt_seq(self.kinds, tuple(range(self.r))),
                fmt_seq(self.kinds, self.xp), sorted(self.E), sorted(self.N), sorted(self.T0))

def fmt_seq(kinds, seq):
    out = []
    for s in seq:
        i = item(s)
        if kinds[i] == 'P': out.append('p%d' % i)
        else: out.append(('S%d' if s >= 0 else 'S%d~') % i)
    return ' '.join(out)

# ---------------------------------------------------------------- refinement
def refine(W, seg, parts_x, extra_seqs=()):
    """Replace segment `seg` by parts (kinds list in X-direction).  Returns (W', remap, newids,
    new_extra_seqs). remap(old_item)->new item id (old items other than seg).  newids: list of new
    ids of the parts in X-direction.  extra_seqs: signed sequences to transform as well."""
    kinds = W.kinds; r = len(kinds); m = len(parts_x)
    assert kinds[seg] == 'S'
    def remap(i):
        if i < seg: return i
        if i > seg: return i + m - 1
        raise ValueError('refined item')
    newids = list(range(seg, seg+m))
    nk = list(kinds[:seg]) + list(parts_x) + list(kinds[seg+1:])
    def tr(seq):
        out = []
        for s in seq:
            i = item(s)
            if i != seg:
                j = remap(i)
                out.append(j if s >= 0 else ~j)
            else:
                if s >= 0:
                    out.extend(newids)          # forward, points & segments forward
                else:
                    for j in reversed(newids):
                        out.append(j if nk[j] == 'P' else ~j)
        return tuple(out)
    nxp = tr(W.xp)
    E = {norm_pair(remap(a), remap(b)) for a, b in W.E}
    N = {norm_pair(remap(a), remap(b)) for a, b in W.N}
    T0 = set()
    for i in W.T0:
        if i == seg: T0.update(newids)
        else: T0.add(remap(i))
    W2 = World(nk, nxp, E, N, T0)
    return W2, remap, newids, tuple(tr(s) for s in extra_seqs)

def add_facts(W, E_add=(), N_add=()):
    E = set(W.E); N = set(W.N)
    for a, b in E_add: E.add(norm_pair(a, b))
    for a, b in N_add: N.add(norm_pair(a, b))
    return World(W.kinds, W.xp, E, N, W.T0)

def common_suffix_T0(kinds, xp):
    """items of the maximal common item-level suffix of X=(0..r-1) and xp"""
    r = len(kinds); T = set(); t = 1
    while t <= r and xp[-t] == r - t:
        T.add(r - t); t += 1
    return frozenset(T)

SI_MODE = 'si'   # 'si': induction on decreasing common-suffix length; 'cosi': on decreasing active part

def cosi_ok(W, Z, Zp):
    """co-suffix induction: the common item-level suffix of Z, Zp strictly contains the root common
    suffix (parts W.T0), so in every model mu(Z,Zp) > mu(X,X') (root suffix exact, see worldgen)."""
    if not W.T0: return False
    r = len(Z); t = 1
    while t <= r and Z[-t] == Zp[-t]: t += 1
    if t > r: return False
    Tp = {item(s) for s in Z[r-t+1:]}
    return W.T0 < Tp

def si_ok(W, Z, Zp):
    if SI_MODE == 'cosi': return cosi_ok(W, Z, Zp)
    return si_ok_suffix(W, Z, Zp)

def si_ok_suffix(W, Z, Zp):
    """suffix-induction condition: the vertex-level common suffix of Z, Zp is strictly shorter
    than the root common suffix (whose parts are W.T0) in every model."""
    if not W.T0: return False
    r = len(Z); t = 1
    while t <= r and Z[-t] == Zp[-t]: t += 1
    if t > r: return False            # identical
    if item(Z[-t]) == item(Zp[-t]): return False   # same item, different sign: unsafe
    Tp = {item(s) for s in Z[r-t+1:]}
    extra = Tp - W.T0
    if any(W.kinds[i] == 'S' for i in extra): return False
    missing = W.T0 - Tp
    return len(extra) < len(missing)

# naming helpers working on (W, Y, tracked) where tracked is a tuple of point ids to remap
def _refine_at(W, Y, pos, ydir_parts, tracked):
    """refine the segment at position pos of Y with parts given in Y-direction.
    returns W', Y', tracked', ids_in_Ydir"""
    s = Y[pos]; seg = item(s)
    parts_x = list(ydir_parts) if s >= 0 else list(reversed(ydir_parts))
    W2, remap, newids, (Y2,) = refine(W, seg, parts_x, (Y,))
    tr2 = tuple(remap(t) for t in tracked)
    ids_y = newids if s >= 0 else list(reversed(newids))
    return W2, Y2, tr2, ids_y

def name_yfirst(W, Y, pos, tracked):
    """name the Y-first vertex of the item at Y[pos]. yields (W', Y', tracked', point_id, newpos_shift)"""
    s = Y[pos]; i = item(s)
    if W.kinds[i] == 'P':
        yield W, Y, tracked, i
        return
    # single vertex
    W2, Y2, t2, ids = _refine_at(W, Y, pos, ['P'], tracked)
    yield W2, Y2, t2, ids[0]
    W2, Y2, t2, ids = _refine_at(W, Y, pos, ['P', 'S'], tracked)
    yield W2, Y2, t2, ids[0]

def name_ylast(W, Y, pos, tracked):
    s = Y[pos]; i = item(s)
    if W.kinds[i] == 'P':
        yield W, Y, tracked, i
        return
    W2, Y2, t2, ids = _refine_at(W, Y, pos, ['P'], tracked)
    yield W2, Y2, t2, ids[-1]
    W2, Y2, t2, ids = _refine_at(W, Y, pos, ['S', 'P'], tracked)
    yield W2, Y2, t2, ids[-1]

def inner_pairs(W, Y, pos, tracked):
    """consecutive pair strictly inside the segment Y[pos], in Y-direction (p, q)"""
    for pat in (['P', 'P'], ['S', 'P', 'P'], ['P', 'P', 'S'], ['S', 'P', 'P', 'S']):
        W2, Y2, t2, ids = _refine_at(W, Y, pos, pat, tracked)
        k = pat.index('P')
        yield W2, Y2, t2, ids[k], ids[k+1]

def y_first_point(W, Y):
    i = item(Y[0]); return i if W.kinds[i] == 'P' else None
def y_last_point(W, Y):
    i = item(Y[-1]); return i if W.kinds[i] == 'P' else None

def split_children(W, Y, c, cp):
    return list(split_children_iter(W, Y, c, cp))

def split_children_iter(W, Y, c, cp):
    """Lemma-1 split.  c, cp: point ids or 'F' / 'L' (first / last vertex of the ordering Y).
    Returns list of consistent child worlds (duplicates removed, order deterministic)."""
    branches = []
    # step 0: resolve tokens by naming the ends of Y
    start = [(W, tuple(Y), (c, cp))]
    def resolve(lst, tok, which):
        out = []
        for (W1, Y1, (a, b)) in lst:
            if tok not in (a, b):
                out.append((W1, Y1, (a, b))); continue
            tracked = tuple(x for x in (a, b) if x not in ('F', 'L'))
            gen = name_yfirst(W1, Y1, 0, tracked) if which == 'F' else name_ylast(W1, Y1, len(Y1)-1, tracked)
            for W2, Y2, t2, p in gen:
                it = iter(t2)
                a2 = p if a == tok else (a if a in ('F', 'L') else next(it))
                b2 = p if b == tok else (b if b in ('F', 'L') else next(it))
                out.append((W2, Y2, (a2, b2)))
        return out
    lst = resolve(start, 'F', 'F')
    lst = resolve(lst, 'L', 'L')
    seen = set()
    for (W1, Y1, (c1, cp1)) in lst:
        for ch in _lemma1_cases(W1, Y1, c1, cp1):
            if not ch.consistent(): continue
            k = ch.key()
            if k in seen: continue
            seen.add(k)
            yield ch

def _lemma1_cases(W, Y, c, cp):
    n_items = len(Y)
    # (alpha) c ~ y1
    if not (W.kinds[item(Y[0])] == 'P' and item(Y[0]) == c):
        for W2, Y2, (c2, cp2), p in name_yfirst(W, Y, 0, (c, cp)):
            if p == c2: continue
            yield add_facts(W2, E_add=[(c2, p)])
    # (beta) cp ~ yn
    if not (W.kinds[item(Y[-1])] == 'P' and item(Y[-1]) == cp):
        for W2, Y2, (c2, cp2), p in name_ylast(W, Y, len(Y)-1, (c, cp)):
            if p == cp2: continue
            yield add_facts(W2, E_add=[(cp2, p)])
    # (gamma) at junctions between items
    def gamma_child(W2, Y2, c2, cp2, yi, yi1):
        if c2 == yi1 or cp2 == yi: return None
        Eadd = [(c2, yi1), (cp2, yi)]
        Nadd = []
        f = y_first_point(W2, Y2); l = y_last_point(W2, Y2)
        if f is not None and f != c2: Nadd.append((c2, f))
        if l is not None and l != cp2: Nadd.append((cp2, l))
        return add_facts(W2, Eadd, Nadd)
    for t in range(n_items - 1):
        # name Y-first of Y[t+1] first (does not shift position t), then Y-last of Y[t]
        for W2, Y2, (c2, cp2), q in name_yfirst(W, Y, t+1, (c, cp)):
            for W3, Y3, (c3, cp3, q3), p in name_ylast(W2, Y2, t, (c2, cp2, q)):
                ch = gamma_child(W3, Y3, c3, cp3, p, q3)
                if ch is not None: yield ch
    for t in range(n_items):
        if W.kinds[item(Y[t])] == 'S':
            for W2, Y2, (c2, cp2), p, q in inner_pairs(W, Y, t, (c, cp)):
                ch = gamma_child(W2, Y2, c2, cp2, p, q)
                if ch is not None: yield ch

# ---------------------------------------------------------------- arrangements / leaves
def norm_arr(kinds, seq):
    """normalise signs of points"""
    return tuple(item(s) if kinds[item(s)] == 'P' else s for s in seq)

def canon_unanch(kinds, seq):
    a = norm_arr(kinds, seq); b = norm_arr(kinds, tuple(~s for s in reversed(seq)))
    return min(a, b)

def valid_arrangements_unanch(W, cap=200000):
    kinds = W.kinds; r = len(kinds)
    K = W.known()
    adj = {}
    for a, b in K:
        adj.setdefault(a, []).append(b); adj.setdefault(b, []).append(a)
    def item_with_entry(p):
        i = p // 2
        if kinds[i] == 'P': return i
        return i if p % 2 == 0 else ~i
    res = set(); used = [False]*r; seq = []; over = [False]
    def dfs(exit_port, cnt):
        if over[0]: return
        if cnt == r:
            res.add(canon_unanch(kinds, seq))
            if len(res) > cap: over[0] = True
            return
        for q in adj.get(exit_port, ()):
            s = item_with_entry(q); i = item(s)
            if used[i]: continue
            used[i] = True; seq.append(s)
            dfs(exitp(kinds, s), cnt+1)
            seq.pop(); used[i] = False
    for i in range(r):
        for s in ((i,) if kinds[i] == 'P' else (i, ~i)):
            used[i] = True; seq.append(s)
            dfs(exitp(kinds, s), 1)
            seq.pop(); used[i] = False
    if over[0]: return None
    return sorted(res)

def valid_arrangements(W, cap=200000):
    """all valid anchored arrangements (tuples of signed items).  Returns None if cap exceeded."""
    if not ANCHORED: return valid_arrangements_unanch(W, cap)
    kinds = W.kinds; r = len(kinds)
    K = W.known()
    adj = {}
    for a, b in K:
        adj.setdefault(a, []).append(b); adj.setdefault(b, []).append(a)
    # signed item whose exit port is p
    def item_with_exit(p):
        i = p // 2
        if kinds[i] == 'P': return i
        return i if p % 2 == 1 else ~i
    res = []
    used = [False]*r
    used[r-1] = True
    suffix = [r-1]
    over = [False]
    def dfs(front_port, cnt):
        if over[0]: return
        if cnt == r:
            res.append(tuple(reversed(suffix)))
            if len(res) > cap: over[0] = True
            return
        for q in adj.get(front_port, ()):
            s = item_with_exit(q); i = item(s)
            if used[i]: continue
            used[i] = True; suffix.append(s)
            dfs(entry(kinds, s), cnt+1)
            suffix.pop(); used[i] = False
    dfs(entry(kinds, r-1), 1)
    if over[0]: return None
    return res

def leaf_graph(W, k, cap=200000, si=False):
    """returns (arrs, comp_of_X, chain or None).  chain: list of arrangements from X to X'.
    Steps: junction distance <= k; if si, also distance <= k+1 when si_ok (suffix induction)."""
    arrs = valid_arrangements(W, cap)
    if arrs is None: return None, None, None
    kinds = W.kinds; r = len(kinds)
    X = tuple(range(r)); Xp = W.xp
    if not ANCHORED:
        X = canon_unanch(kinds, X); Xp = canon_unanch(kinds, Xp)
    idx = {a: t for t, a in enumerate(arrs)}
    assert X in idx and Xp in idx, (W, X in idx, Xp in idx)
    # bitmask of junctions
    K = sorted(W.known()); kid = {p: t for t, p in enumerate(K)}
    masks = []
    for a in arrs:
        m = 0
        for j in junctions(kinds, a): m |= 1 << kid[j]
        masks.append(m)
    sx, st = idx[X], idx[Xp]
    prev = {sx: None}
    dq = deque([sx])
    found = sx == st
    M = len(arrs)
    while dq and not found:
        u = dq.popleft(); mu = masks[u]
        for v in range(M):
            if v in prev: continue
            dd = bin(mu & ~masks[v]).count('1')
            if dd <= k or (si and dd == k+1 and si_ok(W, arrs[u], arrs[v])):
                prev[v] = u; dq.append(v)
                if v == st: found = True; break
    comp = [arrs[t] for t in prev]
    if not found: return arrs, comp, None
    chain = []; t = st
    while t is not None: chain.append(arrs[t]); t = prev[t]
    return arrs, comp, list(reversed(chain))

def component_of(W, k, start, arrs=None, si=False):
    if arrs is None: arrs = valid_arrangements(W)
    kinds = W.kinds
    K = sorted(W.known()); kid = {p: t for t, p in enumerate(K)}
    masks = []
    for a in arrs:
        m = 0
        for j in junctions(kinds, a): m |= 1 << kid[j]
        masks.append(m)
    idx = {a: t for t, a in enumerate(arrs)}
    if not ANCHORED: start = canon_unanch(kinds, start)
    s = idx[start]; seen = {s}; dq = deque([s])
    while dq:
        u = dq.popleft(); mu = masks[u]
        for v in range(len(arrs)):
            if v in seen: continue
            dd = bin(mu & ~masks[v]).count('1')
            if dd <= k or (si and dd == k+1 and si_ok(W, arrs[u], arrs[v])):
                seen.add(v); dq.append(v)
    return [arrs[t] for t in seen]
