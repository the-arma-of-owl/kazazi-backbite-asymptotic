"""Does a high-degree T-deletion order exist? Configuration: graph on cycle 0..N-1 (adjacency sets), S.
Deleting t: remove t, add bridge between its current cycle neighbours. Condition at deletion: 2*d_cur(t) >= N_cur + 1.
Exhaustive DFS over orders (memo on remaining set)."""
import sys, itertools, random
sys.path.insert(0, '.')
from rbx import parse_g6, ham_paths_ending
def order_exists(adj0, cyc, S):
    T = [v for v in cyc if v not in S]
    memo = {}
    def rec(cycle, adj, Tleft):
        key = (tuple(cycle), frozenset(Tleft))
        if not Tleft: return True
        if key in memo: return memo[key]
        Ncur = len(cycle); res = False
        for t in list(Tleft):
            d = len(adj[t])
            if 2 * d >= Ncur + 1:
                i = cycle.index(t); p = cycle[i - 1]; q = cycle[(i + 1) % Ncur]
                adj2 = {v: set(adj[v]) - {t} for v in adj if v != t}
                if Ncur > 3:
                    adj2[p].add(q); adj2[q].add(p)
                cyc2 = cycle[:i] + cycle[i + 1:]
                if rec(cyc2, adj2, Tleft - {t}): res = True; break
        memo[key] = res; return res
    adj = {v: set(adj0[v]) for v in cyc}
    return rec(list(cyc), adj, frozenset(T))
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
if __name__ == '__main__':
    cap = int(sys.argv[1]) if len(sys.argv) > 1 else 50
    tot = 0; fail = 0; shown = 0
    for line in sys.stdin:
        line = line.strip()
        if not line: continue
        n, adjg = parse_g6(line)
        for b in range(n):
            S = adjg[b]; V = [v for v in range(n) if v != b]
            # G' adjacency restricted to V
            adj = {v: set(adjg[v]) - {b} for v in V}
            for C in ham_cycles(adj, V, cap):
                tot += 1
                if not order_exists(adj, C, S):
                    fail += 1
                    if shown < 5: shown += 1; print('NOORDER', line, 'b', b, 'C', C, 'S', sorted(S))
    print('configs', tot, 'no-order', fail)
