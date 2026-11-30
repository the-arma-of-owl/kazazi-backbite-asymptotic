"""Exact Python port of test_cycle() from F_cyclelemma/code/hjtest.c (jmode=1, both orientations).
Input: N, S (set of positions on the cycle 0..N-1 adjacent to b), adjacency sets on positions."""
def hj_connected(N, inS, A):
    par = list(range(2 * N))
    def f(x):
        while par[x] != x:
            par[x] = par[par[x]]; x = par[x]
        return x
    def uni(a, b):
        a, b = f(a), f(b)
        if a != b: par[a] = b
    for i in range(N):
        if inS[i]: uni(2 * i, 2 * i + 1)
    for o in range(2):
        for xi in range(N):
            if not inS[xi]: continue
            for yi in range(N):
                if not inS[yi] or yi == xi: continue
                d = (yi - xi) % N if o == 0 else (xi - yi) % N
                Fx = 2 * xi if o == 0 else 2 * xi + 1
                By = 2 * yi + 1 if o == 0 else 2 * yi
                if d == 1:
                    uni(Fx, By); continue
                xp = (xi + 1) % N if o == 0 else (xi - 1) % N
                ym = (yi - 1) % N if o == 0 else (yi + 1) % N
                u = yi; found = False
                while u != xi:
                    up = (u + 1) % N if o == 0 else (u - 1) % N
                    if u in A[ym] and up in A[xp]:
                        found = True; break
                    u = up
                if found: uni(Fx, By)
    roots = set(f(2 * i) for i in range(N) if inS[i])
    return len(roots) == 1, roots
if __name__ == '__main__':
    import sys
    sys.path.insert(0, '.')
    pat = "AAAATTBBBBTTAAAATTBBBBTT"
    rows = {4:"...A.TB....TAAA.TT......",5:"...AT.B..........TBBBBT.",10:".........B.TA....TBBBBT.",
    11:"AAA.T....BT.A.........TT",16:"AAAAT..........A.TB....T",17:"....TTBBB.T....AT.B.....",
    22:"A....TB.BBTT.........B.T",23:"A..........TAAAAT....BT."}
    N = len(pat)
    A = {i: set() for i in range(N)}
    for t, row in rows.items():
        for j, ch in enumerate(row):
            if ch != '.': A[t].add(j); A[j].add(t)
    for i in range(N): A[i] |= {(i - 1) % N, (i + 1) % N}
    inS = [c != 'T' for c in pat]
    print(hj_connected(N, inS, A))
