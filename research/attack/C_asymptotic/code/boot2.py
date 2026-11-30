#!/usr/bin/env python3
"""Class-level bootstrap with ONLY (E1'):  a vertex may be added to class m iff (Aw)_m >= |w|/2 + 1.
(present classes are unconstrained; this matches the weak extension lemma 3_b'').
Start: weight c on each class of a triangle T.  Success: a state in which EVERY class is addable
(then feeding the uniform distribution keeps all classes addable and tends to equal class sizes).
Strategy S1: add to the addable class of smallest weight.  Strategy S2 (focus): pick the non-addable class m
with the largest ratio (Aw)_m/|w| and feed the addable class in N(m) of smallest weight."""
import numpy as np, sys

def mk_two_cliques(k, eps, rng, adversarial=False):
    h = k // 2; A = np.zeros((k, k), int); A[:h, :h] = 1; A[h:, h:] = 1
    need = int(np.ceil((0.5 + eps) * k)) - (h - 1)
    for i in range(h):
        if adversarial:   # cross neighbourhoods are disjoint blocks as far as possible
            js = [h + ((i * need + t) % (k - h)) for t in range(need)]
        else:
            js = list(rng.choice(range(h, k), size=need, replace=False))
        A[i, js] = 1; A[js, i] = 1
    np.fill_diagonal(A, 0); return A

def mk_cycle_cliques(k, q):  # blow-up of C_q with clique regions (q odd >= 5 gives delta = 3k/q)
    A = np.zeros((k, k), int); lab = [i % q for i in range(k)]
    for i in range(k):
        for j in range(k):
            if i != j and (lab[i] == lab[j] or (lab[i] - lab[j]) % q in (1, q - 1)): A[i, j] = 1
    return A

def mk_random(k, p, rng):
    while True:
        A = (rng.random((k, k)) < p).astype(int); A = np.triu(A, 1); A = A + A.T
        if A.sum(1).min() > k / 2 + 1: return A

def mk_nearbip(k, eps, rng):
    h = k // 2; A = np.zeros((k, k), int); A[:h, h:] = 1; A[h:, :h] = 1
    need = int(np.ceil((0.5 + eps) * k)) - h + 1
    for side in (range(0, h), range(h, k)):
        side = list(side)
        for i in side:
            while A[i, side].sum() < need:
                j = int(rng.choice(side))
                if j != i: A[i, j] = 1; A[j, i] = 1
    np.fill_diagonal(A, 0); return A

def mk_blobcycle(k, eps, rng):  # 4-cycle of blobs X1-X2-Y2-Y1-X1, complete between consecutive blobs, sparse inside
    q = k // 4; lab = [min(i // q, 3) for i in range(k)]; A = np.zeros((k, k), int)
    for i in range(k):
        for j in range(k):
            if i != j and (lab[i] - lab[j]) % 4 in (1, 3): A[i, j] = 1
    target = int(np.ceil((0.5 + eps) * k))
    for i in range(k):
        same = [j for j in range(k) if lab[j] == lab[i] and j != i]
        while A[i].sum() < target:
            j = int(rng.choice(same)); A[i, j] = 1; A[j, i] = 1
    return A

def triangles(A, rng, limit):
    k = len(A); res = []
    idx = list(range(k)); rng.shuffle(idx)
    for a in idx:
        for b in idx:
            if b <= a or not A[a, b]: continue
            for c in idx:
                if c <= b or not (A[a, c] and A[b, c]): continue
                res.append((a, b, c))
                if len(res) >= 20 * limit: break
    rng.shuffle(res); return res[:limit]

def run(A, T, strat, c=6, maxsteps=40000):
    k = len(A); w = np.zeros(k, int)
    for t in T: w[t] = c
    Aw = A @ w
    for step in range(maxsteps):
        tot = w.sum()
        add = 2 * Aw >= tot + 2
        if add.all(): return True, step
        cand = np.where(add)[0]
        if len(cand) == 0: return False, ('stuck', step)
        if strat == 1:
            m = cand[np.argmin(w[cand] + 1e-6 * np.arange(len(cand)))]
        else:
            nonadd = np.where(~add)[0]
            tgt = nonadd[np.argmax(Aw[nonadd])]
            cc = [x for x in cand if A[tgt, x]]
            if not cc: cc = list(cand)
            cc = np.array(cc); m = cc[np.argmin(w[cc])]
        w[m] += 1; Aw += A[:, m]
    return False, ('maxsteps',)

if __name__ == '__main__':
    rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
    tests = []
    for k in (30, 60):
        tests += [(f'twocliques k={k}', mk_two_cliques(k, 0.05, rng)), (f'twocliques-adv k={k}', mk_two_cliques(k, 0.05, rng, True)),
                  (f'nearbip k={k}', mk_nearbip(k, 0.05, rng)), (f'random0.6 k={k}', mk_random(k, 0.6, rng)),
                  (f'blobcycle4 k={k}', mk_blobcycle(k, 0.05, rng))]
    tests += [('C5cliques k=40', mk_cycle_cliques(40, 5)), ('C5cliques k=60', mk_cycle_cliques(60, 5))]
    for name, A in tests:
        k = len(A); Ts = triangles(A, rng, 25)
        for strat in (1, 2):
            ok = 0; fails = []
            for T in Ts:
                s, info = run(A, T, strat)
                if s: ok += 1
                else: fails.append((T, info))
            print(f"{name:22s} delta/k={A.sum(1).min()/k:.3f} strat=S{strat}: success {ok}/{len(Ts)}  fails={fails[:2]}", flush=True)
