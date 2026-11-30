# fam_kd.py -- structured candidate graphs for the Kazazi-deficient (KD) hunt.
# Odd n = 2h+1, delta >= h.  Prints "graph6 name" for graphs with delta == h whose set D of
# degree-h vertices is NOT a clique (otherwise Ore's condition holds and Estereg's Ore theorem applies),
# unless --all is given.
# usage: python3 fam_kd.py h reps seed [--all]
import sys, random, itertools
sys.path.insert(0, '/home/user/matematik/kazazi/conjecture/code')
from g6util import g6

def norm(E):
    return {(min(a, b), max(a, b)) for a, b in E if a != b}

def degs(n, E):
    d = [0]*n
    for a, b in E: d[a] += 1; d[b] += 1
    return d

def clique(vs): return list(itertools.combinations(list(vs), 2))
def bip(A, B): return [(a, b) for a in A for b in B]
def cycle(vs):
    vs = list(vs); return [(vs[i], vs[(i+1) % len(vs)]) for i in range(len(vs))] if len(vs) > 2 else ([(vs[0], vs[1])] if len(vs) == 2 else [])
def path(vs):
    vs = list(vs); return [(vs[i], vs[i+1]) for i in range(len(vs)-1)]
def matching(vs):
    vs = list(vs); return [(vs[i], vs[i+1]) for i in range(0, len(vs)-1, 2)]

def ore_ok(n, E, h):
    """True if D (degree-h vertices) is a clique -> Ore condition holds."""
    d = degs(n, E); D = [v for v in range(n) if d[v] == h]
    for a, b in itertools.combinations(D, 2):
        if (a, b) not in E: return False
    return True

def prune_to_min(n, E, h, rng, protect=()):
    """delete random edges while both ends have degree > h (edge-minimal w.r.t. delta >= h)"""
    E = set(E); d = degs(n, E); L = list(E); rng.shuffle(L)
    for e in L:
        if e in protect: continue
        a, b = e
        if d[a] > h and d[b] > h:
            E.discard(e); d[a] -= 1; d[b] -= 1
    return E

def fill_to(n, E, h, rng, allowed=None):
    """add random allowed edges until delta >= h; allowed(a,b) -> bool"""
    E = set(E); d = degs(n, E)
    for _ in range(10*n*n):
        low = [v for v in range(n) if d[v] < h]
        if not low: return E
        v = rng.choice(low)
        cand = [u for u in range(n) if u != v and (min(u, v), max(u, v)) not in E and (allowed is None or allowed(u, v))]
        if not cand: return None
        # prefer low-degree partners
        cand.sort(key=lambda u: d[u]); u = rng.choice(cand[:max(1, len(cand)//3)])
        E.add((min(u, v), max(u, v))); d[u] += 1; d[v] += 1
    return None

def gen(h, reps, rng):
    n = 2*h+1; out = []
    def add(E, name):
        if E is None: return
        E = norm(E)
        if min(degs(n, E)) >= h: out.append((E, name))
    A = list(range(h)); B = list(range(h, n))          # |A|=h, |B|=h+1
    KB = bip(A, B)
    # ---- 1. near-bipartite, big side B (h+1) carries a sparse graph, some A-B edges removed
    sparseB = [("mB", matching(B)), ("pB", path(B)), ("cB", cycle(B)), ("e", [(B[0], B[1])]),
               ("2e", [(B[0], B[1]), (B[2], B[3])]), ("tri", [(B[0], B[1]), (B[1], B[2]), (B[0], B[2])]),
               ("star", [(B[0], b) for b in B[1:4]]), ("P3", [(B[0], B[1]), (B[1], B[2])])]
    for nm, QB in sparseB:
        add(KB+QB, f"Kh,h+1+{nm}")
        add(KB+QB+matching(A), f"Kh,h+1+{nm}+mA")
        for r in range(reps):
            E = norm(KB+QB)
            if rng.random() < 0.5: E |= norm(rng.sample(clique(A), rng.randint(1, h)))
            E = prune_to_min(n, E, h, rng, protect=norm(QB))
            add(E, f"Kh,h+1+{nm}-rand{r}")
    for r in range(reps):   # random sparse graph inside B, then minimal
        QB = [e for e in clique(B) if rng.random() < rng.choice([0.1, 0.2, 0.3])]
        QA = [e for e in clique(A) if rng.random() < rng.choice([0.0, 0.2, 0.5])]
        E = prune_to_min(n, norm(KB+QB+QA), h, rng)
        add(E, f"nearbipB-rand{r}")
    # ---- 2. near-bipartite with independent side of size h: A2 (h+1) dense-ish, B2 (h) independent
    A2 = list(range(h+1)); B2 = list(range(h+1, n))
    for r in range(reps):
        E = set(bip(A2, B2))
        # remove up to one A2-neighbour per B2-vertex (B2 vertices keep degree >= h)
        for b in B2:
            if rng.random() < 0.8:
                a = rng.choice(A2); E.discard((a, b))
        E = fill_to(n, E, h, rng, allowed=lambda u, v: u in A2 and v in A2)
        if E is None: continue
        E = prune_to_min(n, E, h, rng)
        add(E, f"nearbipA-rand{r}")
    # ---- 3. two cliques K_h (X) and K_{h+1} (Y) + cross edges
    X = list(range(h)); Y = list(range(h, n))
    base = clique(X)+clique(Y)
    add(base+[(X[i], Y[i]) for i in range(h)], "2K+match")
    add(base+[(X[i], Y[i]) for i in range(h)]+[(X[0], Y[h])], "2K+match+1")
    add(base+[(X[i], Y[i % 2]) for i in range(h)], "2K+2stars")
    add(base+[(X[i], Y[i % 3]) for i in range(h)], "2K+3stars")
    for r in range(reps):
        k = rng.randint(1, 3)
        E = set(base)
        for x in X:
            for y in rng.sample(Y, rng.randint(1, k)): E.add((x, y))
        # optionally delete clique edges compensated by cross edges
        if rng.random() < 0.5:
            for _ in range(rng.randint(1, h)):
                e = rng.choice(clique(Y)); E.discard(e)
            E = fill_to(n, E, h, rng, allowed=lambda u, v: (u in X) != (v in X))
        if E is None: continue
        add(prune_to_min(n, E, h, rng), f"2K+cross-rand{r}")
    # ---- 4. hubs: S (s) joined to cliques; hubs adjacent or not; clique sizes >= h+1-s
    for s in range(1, h+1):
        rest = n - s
        for r_parts in range(2, s+2):
            lo = h+1-s
            if lo < 1: lo = 1
            if r_parts*lo > rest: continue
            # all compositions of rest into r_parts parts each >= lo (sorted, few)
            def comps(tot, k, mn):
                if k == 1:
                    if tot >= mn: yield (tot,)
                    return
                for a in range(mn, tot//k+1):
                    for c in comps(tot-a, k-1, a): yield (a,)+c
            for parts in comps(rest, r_parts, lo):
                S = list(range(s)); idx = s; cl = []
                for p in parts: cl.append(list(range(idx, idx+p))); idx += p
                E = [e for c in cl for e in clique(c)] + bip(S, range(s, n))
                for hubs_adj in (True, False):
                    EE = E + (clique(S) if hubs_adj else [])
                    add(EE, f"K{s}{'' if hubs_adj else 'bar'}v{parts}")
                    for rr in range(max(1, reps//4)):
                        add(prune_to_min(n, norm(EE), h, rng), f"K{s}{'' if hubs_adj else 'bar'}v{parts}-min{rr}")
                        # plus random cross edges between cliques, then minimal
                        E2 = norm(EE) | norm([(rng.choice(cl[0]), rng.choice(cl[1])) for _ in range(rng.randint(1, 3))])
                        add(prune_to_min(n, E2, h, rng), f"K{s}{'' if hubs_adj else 'bar'}v{parts}+x-min{rr}")
    # ---- 5. K_{h,h} (P,Q) + apex x with split neighbourhood (k in P, h-k in Q), + sparse extras
    P = list(range(h)); Q = list(range(h, 2*h)); x = 2*h
    for k in range(1, h):
        E = bip(P, Q) + [(x, p) for p in P[:k]] + [(x, q) for q in Q[:h-k]]
        add(E, f"Kh,h+apex{k}")
        for r in range(max(1, reps//3)):
            E2 = norm(E) | norm(rng.sample(clique(P), rng.randint(0, 2)) + rng.sample(clique(Q), rng.randint(0, 2)))
            add(prune_to_min(n, E2, h, rng, protect=norm([(x, p) for p in P[:k]] + [(x, q) for q in Q[:h-k]])), f"Kh,h+apex{k}-r{r}")
    # ---- 6. circulants (degree h needs h even)
    if h % 2 == 0:
        for Sg in itertools.combinations(range(1, h+1), h//2):
            E = [(v, (v+g) % n) for v in range(n) for g in Sg]
            add(E, "C%d(%s)" % (n, ",".join(map(str, Sg))))
    # ---- 7. random edge-minimal
    for r in range(4*reps):
        p = rng.uniform(0.5, 0.9)
        E = norm([(i, j) for i in range(n) for j in range(i+1, n) if rng.random() < p])
        E = fill_to(n, E, h, rng)
        if E is None: continue
        add(prune_to_min(n, E, h, rng), f"randmin{r}")
    # ---- 8. random (near-)regular via configuration pairing, then fill/prune
    for r in range(2*reps):
        for _ in range(50):
            stubs = [v for v in range(n) for _ in range(h)]
            if len(stubs) % 2: stubs.append(rng.randrange(n))
            rng.shuffle(stubs); E = set(); ok = True
            for i in range(0, len(stubs), 2):
                a, b = stubs[i], stubs[i+1]
                if a == b or (min(a, b), max(a, b)) in E: ok = False; break
                E.add((min(a, b), max(a, b)))
            if ok: break
        if not ok: continue
        E = fill_to(n, E, h, rng)
        if E is None: continue
        add(prune_to_min(n, E, h, rng), f"randreg{r}")
    # ---- 9. blow-ups of C5 / C7 with clique classes
    for cyc in (5, 7):
        for r in range(reps):
            # random class sizes summing to n
            sizes = [1]*cyc
            for _ in range(n-cyc): sizes[rng.randrange(cyc)] += 1
            cls = []; idx = 0
            for s_ in sizes: cls.append(list(range(idx, idx+s_))); idx += s_
            E = []
            for i in range(cyc):
                E += clique(cls[i]) + bip(cls[i], cls[(i+1) % cyc])
            E = norm(E)
            if min(degs(n, E)) < h:
                E = fill_to(n, E, h, rng)
                if E is None: continue
            add(prune_to_min(n, E, h, rng), f"C{cyc}blow{sizes}")
    # ---- 10. 2-cut / k-cut two-component structures: S (k) + C1 (p) + C2 (q), near-cliques
    for k in range(1, 4):
        for p in range(max(1, h+1-k), (n-k)//2+1):
            q = n-k-p
            S = list(range(k)); C1 = list(range(k, k+p)); C2 = list(range(k+p, n))
            for r in range(max(1, reps//2)):
                E = norm(clique(C1)+clique(C2)+bip(S, C1+C2)+(clique(S) if rng.random() < 0.5 else []))
                # remove some edges inside C2 and some S-C edges, refill only inside allowed pattern
                for _ in range(rng.randint(0, h)):
                    E.discard(rng.choice(clique(C2)))
                for _ in range(rng.randint(0, h)):
                    E.discard((rng.choice(S), rng.choice(C1+C2)))
                E = fill_to(n, E, h, rng, allowed=lambda u, v: not ((u in C1 and v in C2) or (u in C2 and v in C1)))
                if E is None: continue
                add(prune_to_min(n, E, h, rng), f"cut{k}({p},{q})-r{r}")
    return out

if __name__ == '__main__':
    h = int(sys.argv[1]); reps = int(sys.argv[2]); seed = int(sys.argv[3]); allg = '--all' in sys.argv
    rng = random.Random(seed); n = 2*h+1
    seen = set(); cnt = 0
    for E, name in gen(h, reps, rng):
        d = degs(n, E)
        if min(d) != h and not allg: continue
        if not allg and ore_ok(n, E, h): continue
        s = g6(n, E)
        if s in seen: continue
        seen.add(s); cnt += 1
        print(s, name.replace(' ', ''))
    print("generated", cnt, file=sys.stderr)
