#!/usr/bin/env python3
"""Class-level bootstrap experiments.  F: graph on [k] (adjacency matrix A), delta(F) >= (1/2+eps)k.
Weights w (vertex counts per class).  Start: w = c on a triangle T.  Add one vertex at a time to a class m with
 (E1) (Aw)_m >= (|w|+3)/2      (E2) min_{present l} (Aw)_l + (Aw)_m >= |w|+3
Goal: every class has weight >= target.  Heuristic choice among feasible classes: prefer classes with
smallest w_m/target, tie-break by larger (Aw)_m.  Report success / where it got stuck."""
import numpy as np, sys, random, itertools

def two_cliques(k, eps, rng):
    h = k // 2; A = np.zeros((k, k), int)
    A[:h, :h] = 1; A[h:, h:] = 1
    need = int(np.ceil((0.5 + eps) * k)) - (h - 1)
    # cross: random regular-ish bipartite with degree 'need'
    for i in range(h):
        js = rng.choice(range(h, k), size=need, replace=False)
        A[i, js] = 1; A[js, i] = 1
    np.fill_diagonal(A, 0); return A

def near_bip(k, eps, rng):
    h = k // 2; A = np.zeros((k, k), int)
    A[:h, h:] = 1; A[h:, :h] = 1
    need = int(np.ceil((0.5 + eps) * k)) - (k - h)
    for i in range(k):
        side = range(0, h) if i < h else range(h, k)
        cur = A[i, list(side)].sum()
        cand = [j for j in side if j != i and A[i, j] == 0]
        rng.shuffle(cand)
        for j in cand[:max(0, need - cur)]:
            A[i, j] = 1; A[j, i] = 1
    np.fill_diagonal(A, 0); return A

def random_dense(k, p, rng):
    A = (rng.random((k, k)) < p).astype(int); A = np.triu(A, 1); A = A + A.T; return A

def communities(k, q, eps, rng):
    # q cliques, plus random cross edges to reach degree >= (1/2+eps)k
    A = np.zeros((k, k), int); sz = k // q
    lab = [min(i // sz, q - 1) for i in range(k)]
    for i in range(k):
        for j in range(k):
            if i != j and lab[i] == lab[j]: A[i, j] = 1
    target = int(np.ceil((0.5 + eps) * k))
    order = list(range(k)); rng.shuffle(order)
    for i in order:
        while A[i].sum() < target:
            j = rng.integers(k)
            if j != i and lab[j] != lab[i]: A[i, j] = 1; A[j, i] = 1
    return A

def c5_blowup(k, rng):
    A = np.zeros((k, k), int); lab = [i % 5 for i in range(k)]
    for i in range(k):
        for j in range(k):
            if i != j and (lab[i] == lab[j] or (lab[i] - lab[j]) % 5 in (1, 4)): A[i, j] = 1
    return A

def triangles(A, limit, rng):
    k = len(A); res = []
    for i in range(k):
        for j in range(i + 1, k):
            if A[i, j]:
                for l in range(j + 1, k):
                    if A[i, l] and A[j, l]: res.append((i, j, l))
    rng.shuffle(res); return res[:limit]

def run(A, T, c=8, target=None, maxsteps=200000, strict=False):
    k = len(A)
    if target is None: target = 4 * c
    w = np.zeros(k, int)
    for t in T: w[t] = c
    Aw = A @ w
    steps = 0
    while steps < maxsteps:
        tot = w.sum()
        if (w >= target).all():
            rich = (Aw >= (0.5) * tot).all()
            return True, steps
        present = w > 0
        minp = Aw[present].min()
        e1 = 2 * Aw >= tot + 3
        e2 = (minp + Aw >= tot + 3)
        if strict: e2 = e2 & (2 * minp >= tot + 4)
        feas = np.where(e1 & e2)[0]
        if len(feas) == 0:
            return False, (steps, int(tot), int((w > 0).sum()))
        # prefer underweight classes; among them the richest
        key = w[feas] / target - 1e-3 * Aw[feas] / max(tot, 1)
        m = feas[np.argmin(key)]
        w[m] += 1; Aw += A[:, m]; steps += 1
    return False, ('maxsteps',)

if __name__ == '__main__':
    rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
    tests = []
    for k in (40, 80):
        tests.append((f'twocliques k={k}', two_cliques(k, 0.05, rng)))
        tests.append((f'nearbip k={k}', near_bip(k, 0.05, rng)))
        tests.append((f'random0.56 k={k}', random_dense(k, 0.56, rng)))
        tests.append((f'communities3 k={k}', communities(k, 3, 0.05, rng)))
        tests.append((f'communities4 k={k}', communities(k, 4, 0.05, rng)))
    tests.append(('c5blowup k=40', c5_blowup(40, rng)))
    for name, A in tests:
        dmin = A.sum(1).min(); k = len(A)
        Ts = triangles(A, 60, rng)
        ok = 0; fails = []
        for T in Ts:
            s, info = run(A, T)
            if s: ok += 1
            else: fails.append((T, info))
        print(f"{name}: delta/k={dmin/k:.3f}  triangles tried={len(Ts)} success={ok}  fails(sample)={fails[:3]}")
