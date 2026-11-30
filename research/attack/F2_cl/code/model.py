"""Generic z3 model for bad bipartitions of S (no H_J edge across), cycle C = 0..N-1.
Variables: s[i] (i in S), A[i] (class A, meaningful on S), chords e(i,j).
WLOG no S-S chords (removing them keeps (STAR) and only removes joins).
Join families:
  'J'  : full Lemma J  (x,y in S, kappa(x)!=kappa(y), y != x+1, u in [y,x-1], y-1 ~ u, x+1 ~ u+1)
  'B'  : only u = y or u+1 = x
Restrictions of the crossing edge (u,u+1) can be given by a predicate on (s[u], s[u+1]).
"""
import z3

class Model:
    def __init__(self, N, ss_chords=False):
        self.N = N
        self.E = {}
        self.s = [z3.Bool('s_%d' % i) for i in range(N)]
        self.A = [z3.Bool('A_%d' % i) for i in range(N)]
        self.sol = z3.Solver()
        for i in range(N):
            for j in range(i + 1, N):
                self.adj(i, j)
        if not ss_chords:
            for (a, b), v in self.E.items():
                self.sol.add(z3.Implies(z3.And(self.s[a], self.s[b]), z3.Not(v)))

    def adj(self, p, q):
        N = self.N
        p %= N; q %= N
        if p == q:
            return z3.BoolVal(False)
        if (p - q) % N in (1, N - 1):
            return z3.BoolVal(True)
        a, b = min(p, q), max(p, q)
        if (a, b) not in self.E:
            self.E[(a, b)] = z3.Bool('e_%d_%d' % (a, b))
        return self.E[(a, b)]

    def nbrs(self, i):
        return [(self.adj(i, j), 1) for j in range(self.N) if j != i]

    def star(self, K=0, only=None, lowdeg=False, deficits=None):
        """(STAR): for t in T: d(t) + |S| >= N + 1 + K.  deficits: dict i -> extra K for vertex i."""
        N = self.N
        for i in range(N):
            if only is not None and i not in only:
                continue
            k = K + (deficits.get(i, 0) if deficits else 0)
            terms = self.nbrs(i) + [(self.s[j], 1) for j in range(N) if j != i]
            self.sol.add(z3.Or(self.s[i], z3.PbGe(terms, N + 1 + k)))
            if lowdeg:
                self.sol.add(z3.Or(self.s[i], z3.PbLe(self.nbrs(i), N // 2)))

    def runs_and_nontrivial(self, sym=True):
        N = self.N; s = self.s; A = self.A
        for i in range(N):
            self.sol.add(z3.Implies(z3.And(s[i], s[(i + 1) % N]), A[i] == A[(i + 1) % N]))
        self.sol.add(z3.Or([z3.And(s[i], A[i]) for i in range(N)]))
        self.sol.add(z3.Or([z3.And(s[i], z3.Not(A[i])) for i in range(N)]))
        if sym:
            self.sol.add(s[0], A[0])

    def joins(self, fam='J', edge_ok=None, guard=None):
        """Add 'no join across' constraints.  edge_ok(u) -> z3 bool or None (restrict crossing edges).
        guard(name) -> z3 Bool literal used as assumption for grouping (unsat cores)."""
        N = self.N; s = self.s; A = self.A
        for x in range(N):
            for y in range(N):
                if x == y or y == (x + 1) % N:
                    continue
                diff = z3.And(s[x], s[y], A[x] != A[y])
                u = y
                while u != x:
                    up = (u + 1) % N
                    if fam == 'B' and not (u == y or up == x):
                        u = up; continue
                    cond = [diff, self.adj(y - 1, u), self.adj(x + 1, up)]
                    if edge_ok is not None:
                        ok = edge_ok(u)
                        if ok is None:
                            u = up; continue
                        cond.append(ok)
                    c = z3.Not(z3.And(cond))
                    if guard is not None:
                        g = guard(x, y, u)
                        if g is not None:
                            c = z3.Implies(g, c)
                    self.sol.add(c)
                    u = up

    def decode(self, m):
        N = self.N
        lab = ''.join(('A' if z3.is_true(m.eval(self.A[i])) else 'B') if z3.is_true(m.eval(self.s[i])) else 'T'
                      for i in range(N))
        nb = {}
        for i in range(N):
            nb[i] = [j for j in range(N) if j != i and z3.is_true(m.eval(self.adj(i, j)))]
        return lab, nb

def show(lab, nb, out=print):
    N = len(lab)
    tau = lab.count('T')
    out('pattern %s  |S|=%d tau=%d' % (lab, N - tau, tau))
    out('        ' + ''.join(str(i % 10) for i in range(N)))
    for i in range(N):
        if lab[i] == 'T':
            row = ''.join(lab[j] if j in nb[i] else '.' for j in range(N))
            row = row[:i] + '*' + row[i + 1:]
            out('  T%3d  %s  d=%d (d-tau=%d)' % (i, row, len(nb[i]), len(nb[i]) - tau))
