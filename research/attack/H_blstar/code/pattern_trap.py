#!/usr/bin/env python3
"""Search for counterexamples to (BL-star) built from s OB-type traps.

A trap structure t is (C_t, X_t): X_t independent, N(C_t) subset of C_t u X_t, C_t nonempty.
Then T_t = {p(C_t)=0, p(X_t)<=1/2} is forward invariant, contains no typical state, and contains the
star base at every a with a notin N[C_t].  If every vertex is outside some N[C_t], every centre fails.

Vertex types: tau in {C,X,O}^s, at least one O (so that the triple intersection of N[C_t] is empty).
tau ~ tau' allowed iff for all t: {tau_t,tau'_t} != {C,O} and (tau_t,tau'_t) != (X,X).
Loop at tau (part is a clique) iff tau has no X.
MILP: choose support z, weights mu, maximise t with mu(N(tau)) >= t for every supported tau,
each C_t represented.  If the optimum is > 1/2, a blow-up is a counterexample family."""
import itertools, sys
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds

def types(s):
    return [t for t in itertools.product('CXO', repeat=s) if 'O' in t]

def adj(a, b):
    for x, y in zip(a, b):
        if {x, y} == {'C', 'O'}: return False
        if x == 'X' and y == 'X': return False
    return True

def solve(s, loops=True):
    T = types(s); n = len(T)
    A = np.array([[1.0 if (adj(T[i], T[j]) and (i != j or loops)) else 0.0 for j in range(n)] for i in range(n)])
    # variables: mu (n), z (n), t (1)
    nv = 2 * n + 1
    c = np.zeros(nv); c[-1] = -1.0
    rows = []; lo = []; hi = []
    # sum mu = 1
    r = np.zeros(nv); r[:n] = 1; rows.append(r); lo.append(1); hi.append(1)
    # mu_i <= z_i
    for i in range(n):
        r = np.zeros(nv); r[i] = 1; r[n + i] = -1; rows.append(r); lo.append(-np.inf); hi.append(0)
    # A mu - t >= -(1 - z_i)*2  ->  A mu - t - 2 z_i >= -2
    for i in range(n):
        r = np.zeros(nv); r[:n] = A[i]; r[-1] = -1; r[n + i] = -2; rows.append(r); lo.append(-2); hi.append(np.inf)
    # each C_t represented with positive weight: sum_{tau_t=C} mu >= 1e-3
    for t in range(s):
        r = np.zeros(nv)
        for i in range(n):
            if T[i][t] == 'C': r[i] = 1
        rows.append(r); lo.append(1e-3); hi.append(np.inf)
    integrality = np.zeros(nv); integrality[n:2 * n] = 1
    bounds = Bounds(np.r_[np.zeros(2 * n), -1], np.r_[np.ones(2 * n), 2])
    res = milp(c, constraints=LinearConstraint(np.array(rows), lo, hi), integrality=integrality, bounds=bounds,
               options={'time_limit': 600})
    if res.x is None:
        print('s', s, 'infeasible', res.message); return
    mu = res.x[:n]; z = res.x[n:2 * n]
    print(f"s={s} loops={loops} types={n} optimum t={-res.fun:.6f}  ({res.message})")
    for i in np.argsort(-mu):
        if mu[i] > 1e-9 or z[i] > 0.5:
            print('   ', ''.join(T[i]), f"mu={mu[i]:.4f}", f"deg={A[i] @ mu:.4f}", 'z=', round(z[i]))

if __name__ == '__main__':
    for s in map(int, sys.argv[1:]):
        solve(s, True)
        solve(s, False)
