"""Direct (non-SAT) checks on a configuration given as lab (string over A/B/T) and nb (dict of neighbour lists,
cycle edges included).  N = len(lab)."""

def joins_list(lab, nb, fam='J'):
    N = len(lab)
    S = [i for i in range(N) if lab[i] != 'T']
    adj = [set(nb[i]) | {(i - 1) % N, (i + 1) % N} for i in range(N)]
    out = []
    for x in S:
        for y in S:
            if x == y or y == (x + 1) % N:
                continue
            a = (x + 1) % N; c = (y - 1) % N
            u = y
            while u != x:
                up = (u + 1) % N
                if fam == 'B' and not (u == y or up == x):
                    u = up; continue
                if u in adj[c] and up in adj[a]:
                    out.append((x, y, u))
                u = up
    return out

def components(lab, nb, fam='J'):
    N = len(lab)
    S = [i for i in range(N) if lab[i] != 'T']
    par = {i: i for i in S}
    def f(v):
        while par[v] != v:
            par[v] = par[par[v]]; v = par[v]
        return v
    for i in S:
        if (i + 1) % N in par:
            par[f(i)] = f((i + 1) % N)
    for (x, y, u) in joins_list(lab, nb, fam):
        par[f(x)] = f(y)
    comps = {}
    for i in S:
        comps.setdefault(f(i), []).append(i)
    return list(comps.values())

def is_bad(lab, nb, fam='J'):
    """True iff no join crosses the A/B bipartition given by lab."""
    N = len(lab)
    for (x, y, u) in joins_list(lab, nb, fam):
        if lab[x] != lab[y]:
            return False
    for i in range(N):
        j = (i + 1) % N
        if lab[i] != 'T' and lab[j] != 'T' and lab[i] != lab[j]:
            return False
    return True

def star_ok(lab, nb, K=0):
    N = len(lab); tau = lab.count('T')
    return all(len(set(nb[i]) | {(i - 1) % N, (i + 1) % N}) >= tau + 1 + K for i in range(N) if lab[i] == 'T')
