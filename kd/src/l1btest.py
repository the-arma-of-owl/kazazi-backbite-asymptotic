"""(L1^b) test: in EVERY graph, two Hamiltonian paths X, X' ending at b with |E(X) \\ E(X')| = 1 are related
by a single front backbite.  Exhaustive over all connected graphs on n vertices (graph6 on stdin)."""
import sys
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
def ham_ending(adj, n, b):
    out = []
    def dfs(p, used):
        if len(p) == n: out.append(tuple(reversed(p))); return
        for w in adj[p[-1]]:
            if not used >> w & 1: dfs(p + [w], used | 1 << w)
    dfs([b], 1 << b); return out
pairs = 0; bad = 0; graphs = 0
for line in sys.stdin:
    line = line.strip()
    if not line: continue
    n, adj = parse(line); graphs += 1
    for b in range(n):
        Ps = ham_ending(adj, n, b)
        E = {P: {frozenset(e) for e in zip(P, P[1:])} for P in Ps}
        S = set(Ps)
        for X in Ps:
            nb = set()
            for k in range(3, n + 1):
                if X[k-1] in adj[X[0]]: nb.add(tuple(list(X[:k-1])[::-1] + list(X[k-1:])))
            for Y in Ps:
                if Y != X and len(E[X] - E[Y]) == 1:
                    pairs += 1
                    if Y not in nb: bad += 1; print('COUNTEREXAMPLE', line, b, X, Y)
print('graphs', graphs, 'pairs at distance 1:', pairs, 'not a single front backbite:', bad)
