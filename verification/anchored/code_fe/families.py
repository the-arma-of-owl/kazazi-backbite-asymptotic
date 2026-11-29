# families.py — structured candidate graphs with delta >= ceil(n/2) for the fixed-endpoint hunt.
# usage: python3 families.py NMIN NMAX [seed]  -> lines "graph6 name"
import sys, random, itertools
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from g6util import g6

def mindeg(n, E):
    d = [0]*n
    for a, b in E: d[a] += 1; d[b] += 1
    return min(d)

def norm(E):
    return sorted({(min(a, b), max(a, b)) for a, b in E if a != b})

def matching(vs):
    vs = list(vs); E = [(vs[i], vs[i+1]) for i in range(0, len(vs)-1, 2)]
    if len(vs) % 2: E.append((vs[-1], vs[0]))  # odd: last vertex joins first (path P3 piece)
    return E

def cycle(vs):
    vs = list(vs); return [(vs[i], vs[(i+1) % len(vs)]) for i in range(len(vs))] if len(vs) > 2 else []

def clique(vs):
    return list(itertools.combinations(vs, 2))

def biparts(A, B):
    return [(a, b) for a in A for b in B]

def fams(n, rng):
    out = []
    t = (n+1)//2  # required min degree ceil(n/2)
    # 1. near-bipartite: K_{a,c} (a<=c) + sparse graph inside the big side to lift degrees
    for a in range(t-2, t+1):
        c = n-a
        if a < 1 or c < a: continue
        A = range(a); B = range(a, n)
        need = t - a  # extra degree needed inside B
        base = biparts(A, B)
        if need <= 0:
            out.append((base, f"K{a},{c}"))
            continue
        if need == 1:
            out.append((base+matching(B), f"K{a},{c}+matchB"))
            out.append((base+cycle(B), f"K{a},{c}+cycB"))
        if need == 2:
            out.append((base+cycle(B), f"K{a},{c}+cycB"))
            Bl = list(B); out.append((base+[(Bl[i], Bl[(i+2) % c]) for i in range(c)]+cycle(B), f"K{a},{c}+C(1,2)B"))
        # small side also needs degree t: a vertex in A has degree c >= t fine
        # extra inside A as well (can create more structure)
        if need >= 1:
            out.append((base+cycle(B)+matching(A), f"K{a},{c}+cycB+matchA"))
    # 2. K_s join (K_a u K_b)
    for s in range(1, 5):
        for a in range(1, n-s):
            b = n-s-a
            if b < a: continue
            S = range(s); A = range(s, s+a); B = range(s+a, n)
            E = clique(S)+clique(A)+clique(B)+biparts(S, list(A)+list(B))
            if mindeg(n, E) >= t: out.append((E, f"K{s}v(K{a}uK{b})"))
            # plus a matching between A and B
            E2 = E+[(s+i, s+a+i) for i in range(min(a, b))]
            if mindeg(n, E2) >= t: out.append((E2, f"K{s}v(K{a}uK{b})+match"))
    # 3. two cliques plus a matching / plus a biregular bipartite
    for a in range(2, n-1):
        b = n-a
        if b < a: continue
        A = list(range(a)); B = list(range(a, n))
        for r in range(1, 4):
            E = clique(A)+clique(B)
            # bipartite between: each vertex of A gets >= ..., try circulant-like r-regular-ish
            for i in range(b):
                for j in range(r):
                    E.append((A[(i*a//b + j) % a], B[i]))
            for i in range(a):
                for j in range(r):
                    E.append((A[i], B[(i*b//a + j) % b]))
            E = norm(E)
            if mindeg(n, E) >= t: out.append((E, f"2K({a},{b})+bip{r}"))
    # 4. circulants
    half = n//2
    for k in range(1, half+1):
        for S in itertools.combinations(range(1, half+1), k):
            E = norm([(i, (i+d) % n) for i in range(n) for d in S])
            if mindeg(n, E) >= t: out.append((E, "C%d(%s)" % (n, ",".join(map(str, S)))))
    # 5. blow-ups: C5[K_t], C5 with mixed classes, complete multipartite
    if n % 5 == 0:
        q = n//5
        E = []
        for i in range(5):
            Vi = range(i*q, (i+1)*q); Vj = range(((i+1) % 5)*q, ((i+1) % 5+1)*q)
            E += clique(Vi)+biparts(Vi, Vj)
        E = norm(E)
        if mindeg(n, E) >= t: out.append((E, f"C5[K{q}]"))
    for parts in [(t,)+(1,)*(n-t), (t-1, n-t+1), (t-1, 2, n-t-1)]:
        if sum(parts) != n or min(parts) < 1: continue
        idx = []; c = 0
        for p in parts: idx.append(range(c, c+p)); c += p
        E = norm([e for i in range(len(parts)) for j in range(i+1, len(parts)) for e in biparts(idx[i], idx[j])])
        if mindeg(n, E) >= t: out.append((E, "Kmulti" + "-".join(map(str, parts))))
    # 6. apexes over bipartite regular graphs (generalised wheels): H = C_{2m} or K_{m,m}-minus-PM, plus k universal vertices
    for k in range(1, 5):
        h = n-k
        if h % 2: continue
        m = h//2
        Hs = [(cycle(range(h)), "C%d" % h)]
        Hs.append(([(i, m+j) for i in range(m) for j in range(m) if i != j], f"K{m},{m}-PM"))
        Hs.append(([(i, m+j) for i in range(m) for j in range(m)], f"K{m},{m}"))
        for EH, nm in Hs:
            E = norm(EH+clique(range(h, n))+biparts(range(h), range(h, n)))
            if mindeg(n, E) >= t: out.append((E, f"{nm}+{k}apex"))
    # 7. failing-type: K_m v (independent m+1) lifted: K_m v (matching on m+1), n=2m+1
    if n % 2 == 1:
        m = (n-1)//2
        A = range(m); B = range(m, n)
        for extra, nm in [(matching(B), "match"), (cycle(B), "cyc")]:
            E = norm(clique(A)+biparts(A, B)+extra)
            out.append((E, f"K{m}v({nm}_{m+1})"))
            E = norm(biparts(A, B)+extra+matching(A))
            if mindeg(n, E) >= t: out.append((E, f"K{m},{m+1}+{nm}B+matchA"))
    # 8. random graphs pushed down to delta = ceil(n/2)
    for rep in range(6):
        p = rng.choice([0.5, 0.55, 0.6, 0.7])
        S = {(i, j) for i in range(n) for j in range(i+1, n) if rng.random() < p}
        def deg(S):
            d = [0]*n
            for a, b in S: d[a] += 1; d[b] += 1
            return d
        d = deg(S)
        for v in range(n):
            while d[v] < t:
                u = rng.choice([u for u in range(n) if u != v and (min(u, v), max(u, v)) not in S])
                S.add((min(u, v), max(u, v))); d[u] += 1; d[v] += 1
        L = list(S); rng.shuffle(L)
        for (a, b) in L:
            if d[a] > t and d[b] > t:
                S.discard((a, b)); d[a] -= 1; d[b] -= 1
        out.append((sorted(S), f"rand{rep}p{p}"))
    return out

if __name__ == '__main__':
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    rng = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 1)
    for n in range(lo, hi+1):
        seen = set()
        for E, name in fams(n, rng):
            assert mindeg(n, E) >= (n+1)//2, (name, n)
            s = g6(n, E)
            if s in seen: continue
            seen.add(s); print(s, f"n{n}:{name}")
