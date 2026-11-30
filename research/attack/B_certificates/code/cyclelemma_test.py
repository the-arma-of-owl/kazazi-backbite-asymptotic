"""Test of a candidate 'cycle lemma' graph: G Dirac, b, C a Hamiltonian cycle of G-b.
H on N(b): x~y if y = x+ or x = y+ (consecutive on C), or x+ ~ y+, or x- ~ y- (chords).
Each H-edge gives F_x ~ F_y in R_b(G) by <= 3 explicit front backbites (see REPORT).
Report whether H is connected for all (G, b, C)."""
import sys, random, itertools
def parse(s):
    n = ord(s[0]) - 63; adj = [set() for _ in range(n)]; k = 0; bits = []
    for ch in s[1:]:
        v = ord(ch) - 63
        for t in range(5, -1, -1): bits.append((v >> t) & 1)
    for j in range(1, n):
        for i in range(j):
            if bits[k]: adj[i].add(j); adj[j].add(i)
            k += 1
    return n, adj
def ham_cycles(adj, verts, cap):
    verts = list(verts); s = verts[0]; out = []; vs = set(verts); m = len(verts)
    def dfs(p, used):
        if len(out) >= cap: return
        if len(p) == m:
            if s in adj[p[-1]] and p[1] < p[-1]: out.append(list(p))
            return
        for w in adj[p[-1]]:
            if w in vs and w not in used:
                used.add(w); p.append(w); dfs(p, used); p.pop(); used.discard(w)
    dfs([s], {s}); return out
def H_connected(adj, C, b):
    m = len(C); pos = {v: i for i, v in enumerate(C)}
    N = [v for v in C if v in adj[b]]
    nxt = lambda v: C[(pos[v] + 1) % m]; prv = lambda v: C[(pos[v] - 1) % m]
    par = {v: v for v in N}
    def f(v):
        while par[v] != v: par[v] = par[par[v]]; v = par[v]
        return v
    def un(a, c): par[f(a)] = f(c)
    Ns = set(N)
    for x in N:
        if nxt(x) in Ns: un(x, nxt(x))
        for y in N:
            if y != x and (nxt(y) in adj[nxt(x)] or prv(y) in adj[prv(x)]): un(x, y)
    return len({f(v) for v in N}) == 1
if __name__ == '__main__':
    cap = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
    graphs = 0; tested = 0; bad = 0
    for line in sys.stdin:
        line = line.strip()
        if not line: continue
        n, adj = parse(line); graphs += 1
        for b in range(n):
            for C in ham_cycles(adj, [v for v in range(n) if v != b], cap):
                tested += 1
                if not H_connected(adj, C, b):
                    bad += 1
                    if bad <= 5: print('H DISCONNECTED', line, 'b', b, 'C', C)
    print('graphs', graphs, '(G,b,C) tested', tested, 'H disconnected', bad)
