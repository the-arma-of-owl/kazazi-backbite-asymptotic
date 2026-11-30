"""Multi-piece join (MJ) search on a concrete configuration.
adjf(p, q) -> bool.  N = cycle length; inS list; lab string (A/B/T).  Returns a certificate for a cross pair
(x, y): list of (p_i, q_i, u_i) or None."""
def mj_cert(N, adjf, x, y, kmax=99):
    m = (y - x - 1) % N
    W = [(x + 1 + i) % N for i in range(m)]
    Pedges = [(y + i) % N for i in range(N - m - 1)]
    def elist(p, q): return [u for u in Pedges if adjf(q, u) and adjf(p, (u + 1) % N)]
    def sdr(lists):
        match = {}
        def tr(i, seen):
            for e in lists[i]:
                if e in seen: continue
                seen.add(e)
                if e not in match or tr(match[e], seen):
                    match[e] = i; return True
            return False
        for i in range(len(lists)):
            if not tr(i, set()): return None
        inv = {i: e for e, i in match.items()}
        return [inv[i] for i in range(len(lists))]
    res = [None]
    def dfs(start, lists, pieces):
        if start == m:
            a = sdr(lists)
            if a is not None: res[0] = [(p, q, u) for (p, q), u in zip(pieces, a)]; return True
            return False
        if len(pieces) >= kmax: return False
        for end in range(start, m):
            p, q = W[start], W[end]
            el = elist(p, q)
            if not el: continue
            lists.append(el); pieces.append((p, q))
            if sdr(lists) is not None and dfs(end + 1, lists, pieces): return True
            lists.pop(); pieces.pop()
        return False
    dfs(0, [], [])
    return res[0]
def cross_mj(N, adjf, lab, kmax=99, first_only=True):
    S = [i for i in range(N) if lab[i] != 'T']
    out = []
    for x in S:
        for y in S:
            if x == y or y == (x + 1) % N or lab[x] == lab[y]: continue
            c = mj_cert(N, adjf, x, y, kmax)
            if c is not None:
                out.append((x, y, c))
                if first_only: return out
    return out
