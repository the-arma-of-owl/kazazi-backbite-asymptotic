"""prover.py -- search for derivations in the anchored macro calculus M_k^b.
A leaf of level k: chain X=Z0..Zr=X' of valid anchored arrangements, consecutive junction distance<=k.
A split: Lemma 1 (crossing lemma, Estereg / Flandrin-Li-Shu) for an ordering Y and c, c'.
Search strategy (iterative deepening over splits, Y from arrangements reachable from X or X')
follows the description of Estereg's prover2 (PROOF.md Sec. 6); own implementation."""
import sys, time, pickle, itertools
from anch import World, item, split_children, split_children_iter, leaf_graph, component_of, valid_arrangements

class Prover:
    def __init__(self, k, cap=20000, maxcand=None, verbose=0, ctoks=('F', 'L'), si=False, finite=0):
        self.k = k; self.cap = cap; self.memo = {}; self.verbose = verbose; self.si = si
        self.finite = finite   # point-only worlds with r <= finite are closed by FE(r) (computed)
        self.maxcand = maxcand; self.ctoks = ctoks
        self.stats = {'leafcalls': 0, 'splits_tried': 0}
    def leaf(self, W):
        key = ('leaf', W.key())
        if key in self.memo: return self.memo[key]
        self.stats['leafcalls'] += 1
        arrs, comp, chain = leaf_graph(W, self.k, self.cap, si=self.si)
        if chain is None and arrs is not None and self.finite and W.r <= self.finite and all(k == 'P' for k in W.kinds):
            chain = 'FINITE'
        res = (arrs, comp, chain)
        self.memo[key] = res
        return res
    def candidates(self, W, arrs, compX):
        r = W.r
        Ys = list(compX)
        if W.xp not in set(compX):
            compXp = component_of(W, self.k, W.xp, arrs, si=self.si)
            Ys += [y for y in compXp if y not in set(compX)]
        if getattr(self, 'allY', False):
            sY = set(Ys)
            Ys += [y for y in arrs if y not in sY]
        if getattr(self, 'shiftY', False):
            sY = set(Ys); extra = []
            for y in list(Ys):
                for t in range(1, len(y)):
                    z = y[t:] + y[:t]
                    if z not in sY: sY.add(z); extra.append(z)
            Ys += extra
        pts = [i for i in range(r) if W.kinds[i] == 'P']
        toks = list(self.ctoks) + pts
        pairs = []
        # heuristic order: (F,L), (F,F), (L,L)?, (F,p), (p,L), (p,p'), ...
        pref = [('F', 'L'), ('F', 'F'), ('L', 'F'), ('L', 'L')]
        for p in pref:
            if all(t in toks for t in p): pairs.append(p)
        for a in toks:
            for b in toks:
                if (a, b) not in pairs: pairs.append((a, b))
        for Y in Ys:
            for (c, cp) in pairs:
                yield (Y, c, cp)
    def prove(self, W, depth):
        key = ('prove', W.key())
        got = self.memo.get(key)
        if got is not None:
            d0, res = got
            if res is not None or d0 >= depth: return res
        arrs, comp, chain = self.leaf(W)
        if arrs is None:
            self.memo[key] = (depth, None); return None
        if chain is not None:
            res = ('leaf', W, chain); self.memo[key] = (depth, res); return res
        if depth == 0:
            self.memo[key] = (0, None); return None
        if depth >= 2 and getattr(self, 'bestfirst', False):
            res = self._prove_bestfirst(W, depth, arrs, comp)
            self.memo[key] = (depth, res); return res
        for cnt, (Y, c, cp) in enumerate(self.candidates(W, arrs, comp)):
            if self.maxcand and cnt >= self.maxcand: break
            self.stats['splits_tried'] += 1
            ok = True; subs = []
            pending = []
            wkey = W.key()
            for ch in split_children_iter(W, Y, c, cp):
                if ch.key() == wkey: ok = False; break      # vacuous split
                a2, c2, ch2 = self.leaf(ch)
                if a2 is None: ok = False; break
                if ch2 is not None: subs.append(('leaf', ch, ch2))
                else:
                    if depth == 1: ok = False; break
                    pending.append(ch)
            if not ok: continue
            for ch in pending:
                d = self.prove(ch, depth-1)
                if d is None: ok = False; break
                subs.append(d)
            if ok:
                res = ('split', W, (Y, c, cp), subs)
                self.memo[key] = (depth, res); return res
        self.memo[key] = (depth, None)
        return None

def _bf(self, W, depth, arrs, comp):
    wkey = W.key(); scored = []; seen = set()
    for (Y, c, cp) in self.candidates(W, arrs, comp):
        self.stats['splits_tried'] += 1
        kids = []; nf = 0; bad = False
        for ch in split_children_iter(W, Y, c, cp):
            if ch.key() == wkey: bad = True; break
            a2, c2, ch2 = self.leaf(ch)
            if a2 is None: bad = True; break
            kids.append((ch, ch2))
            if ch2 is None:
                nf += 1
                if nf > self.bf_maxfail: bad = True; break
        if bad: continue
        sig = frozenset(k.key() for k, _ in kids)
        if sig in seen: continue
        seen.add(sig)
        scored.append((nf, len(kids), len(scored), (Y, c, cp), kids))
    scored.sort(key=lambda t: (t[0], t[1], t[2]))
    for nf, nk, _, (Y, c, cp), kids in scored:
        subs = []; ok = True
        for ch, ch2 in kids:
            if ch2 is not None: subs.append(('leaf', ch, ch2)); continue
            d = self.prove(ch, depth - 1)
            if d is None: ok = False; break
            subs.append(d)
        if ok: return ('split', W, (Y, c, cp), subs)
    return None
Prover._prove_bestfirst = _bf
Prover.bf_maxfail = 6

def tree_stats(t):
    if t[0] == 'leaf':
        return {'leaves': 1, 'splits': 0, 'depth': 0, 'steps': (len(t[2])-1) if t[2] != 'FINITE' else 0,
                'finite': int(t[2] == 'FINITE')}
    s = {'leaves': 0, 'splits': 1, 'depth': 0, 'steps': 0, 'finite': 0}
    for c in t[3]:
        cs = tree_stats(c)
        s['leaves'] += cs['leaves']; s['splits'] += cs['splits']; s['steps'] += cs['steps']
        s['finite'] += cs['finite']
        s['depth'] = max(s['depth'], cs['depth'] + 1)
    return s

if __name__ == '__main__':
    from worldgen import pure_worlds
    level = int(sys.argv[1]); maxdepth = int(sys.argv[2])
    si = len(sys.argv) > 3 and sys.argv[3] in ('si', 'cosi')
    import anch
    if si: anch.SI_MODE = sys.argv[3]
    ws = pure_worlds(level)
    P = Prover(level - 1, si=si)
    t0 = time.time(); res = {}
    for i, W in enumerate(ws):
        d = None
        for dep in range(0, maxdepth+1):
            d = P.prove(W, dep)
            if d is not None: break
        res[W.key()] = d
        st = tree_stats(d) if d else None
        print(i, W, '->', st, '%.1fs' % (time.time()-t0), flush=True)
    nproved = sum(1 for v in res.values() if v is not None)
    print('proved', nproved, 'of', len(ws))

def to_json(t):
    """serialise a derivation tree.  world = [kinds, xp, E, N, T0]"""
    W = t[1]
    wj = [''.join(W.kinds), list(W.xp), [list(e) for e in sorted(W.E)], [list(e) for e in sorted(W.N)], sorted(W.T0)]
    if t[0] == 'leaf':
        if t[2] == 'FINITE': return {'w': wj, 't': 'finite'}
        return {'w': wj, 't': 'leaf', 'chain': [list(z) for z in t[2]]}
    Y, c, cp = t[2]
    return {'w': wj, 't': 'split', 'Y': list(Y), 'c': c, 'cp': cp, 'ch': [to_json(s) for s in t[3]]}
