"""For a fixed labelled pattern (A/B/T string) and a fixed T-T pair (t,t2) forced adjacent, find a minimal set of
T-vertices whose degree bounds d >= dmin already make the bad-configuration model UNSAT (Lemma J joins).
Usage: core_tt.py pattern dmin t t2"""
import sys, z3
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from joins import add_bad_constraints
def run(pat, dmin, t, t2, verbose=True):
    N = len(pat); S = [c != 'T' for c in pat]
    E = {}
    def adj(p, q):
        p %= N; q %= N
        if p == q: return z3.BoolVal(False)
        if (p - q) % N in (1, N - 1): return z3.BoolVal(True)
        a, b = min(p, q), max(p, q)
        if S[a] and S[b]: return z3.BoolVal(False)
        if (a, b) not in E: E[(a, b)] = z3.Bool('e_%d_%d' % (a, b))
        return E[(a, b)]
    sol = z3.Solver()
    add_bad_constraints(sol, pat, adj, 'J')
    sol.add(adj(t, t2))
    guards = {}
    for i in range(N):
        if not S[i]:
            g = z3.Bool('deg_%d' % i); guards[g] = i
            sol.add(z3.Implies(g, z3.PbGe([(adj(i, j), 1) for j in range(N) if j != i], dmin)))
    r = sol.check(list(guards))
    if r == z3.sat:
        return 'sat', None
    core = [guards[g] for g in sol.unsat_core()]
    # minimise
    cur = list(core)
    for v in list(cur):
        trial = [g for g in guards if guards[g] in cur and guards[g] != v]
        if sol.check(trial) == z3.unsat:
            cur.remove(v)
    return 'unsat', sorted(cur)
if __name__ == '__main__':
    pat = sys.argv[1]; dmin = int(sys.argv[2]); t = int(sys.argv[3]); t2 = int(sys.argv[4])
    print(run(pat, dmin, t, t2))
