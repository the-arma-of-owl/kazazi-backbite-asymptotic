"""Machine check of the hand proof of RL type b (notes/RL_B_PROOF.md) on random and adversarial Dirac graphs.
Instance: Z=(A,B,b), Z'=(A,B^R,b); A = 0..p-1 (w = p-1), B = p..p+k-1, b = n-1; w~m_1, w~m_k, b~m_1, b~m_k.
Checks, for every A-rotation front f* (R = all fronts reachable by rotations inside A, end w fixed):
 S1  Lemma-1 (f*,b) on (A*,B,b): M1 at a one-rotation front, M2, M3, M1, or I(f*) != {}            [Step 1]
 S2  Lemma-1 (f*,m_k) on (b,A*,B): M3 at a one-rotation front, M2, M1, or (f*~m_{s+1}, m_k~m_s, s+1<=k-1);
     and if k-1 in I(f*) then M4 holds at f*                                                          [Step 2]
 S3  if I(f*) != {} and k-1 not in I(f*): Lemma-1 (f*, m_{j*+1}) outcome list: M1/M2/M3 at f*, M4 at f*,
     or a one-rotation front y with y ~ m_{j*+1}                                                       [Step 3]
 CL  Claim: some f* in R has M1..M4 (base or extraction)                                             [Claim]
 W   the explicit walks of M1..M4 are legal sequences of front backbites (simulated), and M2/M3 produce
     Hamiltonian cycles of G-b whose stated cuts are the stated paths                                 [walks]"""
import random, sys, itertools
from collections import deque
sys.path.insert(0, '..'); sys.path.insert(0, '../explore')
from gen2opt import make
from gen2opt_adv import make_adv

def lemma1(adj, Y, c, cp):
    """all outcomes of Lemma 1 for ordering Y and (c, c'): returns list of ('a',) ('b',) ('g', i)"""
    out = []
    if Y[0] in adj[c]: out.append(('a',))
    if Y[-1] in adj[cp]: out.append(('b',))
    for i in range(len(Y)-1):
        if Y[i+1] in adj[c] and Y[i] in adj[cp]: out.append(('g', i))
    return out

def rot(P, j):
    """front backbite with target at index j (0-based, j>=2): (P[j-1],...,P[0],P[j],...)"""
    return P[:j][::-1] + P[j:]

def check_instance(adj, n, p, k, stats):
    b = n-1; M = list(range(p, p+k)); m1, mk = M[0], M[-1]; w = p-1
    S = adj[b]
    # A-rotation closure
    start = tuple(range(p)); seen = {start}; dq = deque([start]); Rarr = []
    while dq:
        A = dq.popleft(); Rarr.append(A); f = A[0]
        for j in range(2, len(A)):
            if A[j] in adj[f]:
                A2 = rot(A, j)
                if A2 not in seen: seen.add(A2); dq.append(A2)
    fronts_of = {}
    for A in Rarr: fronts_of.setdefault(A[0], A)
    def base(f):
        return f in S or m1 in adj[f] or mk in adj[f]
    def I(f): return [i for i in range(2, k) if M[i-1] in adj[f]]          # 1-based indices in B
    def m(i): return M[i-1]
    def ext(f):
        Iv = I(f)
        return any(m(j+1) in adj[m(i-1)] for i in Iv for j in Iv if j >= i)
    def onerot_fronts(A):
        f = A[0]
        return [A[j-1] for j in range(2, len(A)) if A[j] in adj[f]]   # new front after [f -> A[j]] is A[j-1]
    claim = any(base(A[0]) or ext(A[0]) for A in Rarr)
    if not claim: stats['CLAIM_FAIL'] += 1; return False
    for A in Rarr:
        f = A[0]
        # S1
        Y = list(A) + M + [b]
        oc = lemma1(adj, Y, f, b)
        ok = False
        for o in oc:
            if o[0] == 'g':
                i = o[1]
                if i + 1 <= p - 1: ok = ok or (Y[i] in S)               # rotation [f -> Y[i+1]] gives front Y[i] in S
                elif i == p - 1: ok = ok or (m1 in adj[f])
                elif i <= p + k - 2:
                    t = i - p + 1                                     # Y[i] = m_t (1-based)
                    ok = ok or (t + 1 == k and mk in adj[f]) or (2 <= t + 1 <= k - 1 and (t + 1) in I(f))
                else: ok = ok or (f in S)
        stats['S1'] += 1
        if not ok: stats['S1_FAIL'] += 1
        # S2
        Y = [b] + list(A) + M
        oc = lemma1(adj, Y, f, mk)
        found_s = False; ok2 = False
        for o in oc:
            if o[0] == 'a': ok2 = True                                 # f ~ b : M1
            elif o[0] == 'g':
                i = o[1]
                if i == 0: continue                                    # (b, f): impossible
                if 1 <= i <= p - 1 and i + 1 <= p:                     # pair in A*: (A[i-1], A[i]) -> front A[i-1] ~ m_k
                    ok2 = ok2 or (Y[i] in adj[mk])
                elif i == p: ok2 = ok2 or (m1 in adj[f])
                elif p + 1 <= i <= p + k - 1:
                    s = i - p                                          # Y[i] = m_s
                    if s + 1 == k: ok2 = ok2 or (mk in adj[f])
                    else: found_s = True; ok2 = True
        stats['S2'] += 1
        if not ok2: stats['S2_FAIL'] += 1
        if (k - 1) in I(f) and not (base(f) or ext(f)):
            # Step 2 says: then some one-rotation front is base, or M4 at f
            if not any(base(y) for y in onerot_fronts(A)): stats['S2b_FAIL'] += 1
        # S3
        Iv = I(f)
        if Iv and (k - 1) not in Iv:
            js = max(Iv)
            Y = [b] + list(A) + [m(i) for i in range(1, js+1)] + [m(i) for i in range(k, js, -1)]
            assert sorted(Y) == list(range(n))
            oc = lemma1(adj, Y, f, m(js+1))
            ok3 = base(f) or ext(f)
            for o in oc:
                if o[0] == 'g':
                    i = o[1]
                    if 1 <= i <= p - 1:                                # pair in A*: new front A[i-1] ~ m_{j*+1}
                        ok3 = ok3 or (Y[i] in adj[m(js+1)])
            stats['S3'] += 1
            if not ok3: stats['S3_FAIL'] += 1
    return True

def walks_check(adj, n, p, k, stats):
    """simulate the merge walks for the original front when M1..M4 hold there"""
    b = n-1; A = list(range(p)); M = list(range(p, p+k)); m1, mk = M[0], M[-1]; w = p-1; f = A[0]
    Z = A + M + [b]; Zp = A + M[::-1] + [b]
    def legal(P, Q):
        # Q is a front backbite of P
        front = P[0]
        for j in range(2, len(P)):
            if P[j] in adj[front] and rot(P, j) == Q: return True
        return False
    def ham(P): return len(P) == n and all(P[i+1] in adj[P[i]] for i in range(n-1))
    if f in adj[b]:
        P1 = Z[:-1][::-1] + [b]; P2 = Zp[:-1][::-1] + [b]
        ok = legal(Z, P1) and legal(Zp, P2) and ham(P1) and ham(P2) and (legal(P1, P2) or legal(P2, P1))
        stats['W_M1'] += 1; stats['W_M1_FAIL'] += (not ok)
    if mk in adj[f] and p >= 2:
        # (A, B) closes; B_{m_1} of H = (A^R, B^R, b); then [w -> m_k] gives Z'
        Q = A[::-1] + M[::-1] + [b]
        ok = ham(Q) and legal(Q, Zp)
        stats['W_M3'] += 1; stats['W_M3_FAIL'] += (not ok)
    if m1 in adj[f]:
        Q = rot(Z, p)          # [f -> m_1]: (A^R, B, b)
        ok = ham(Q) and (mk in adj[w]) and Q == A[::-1] + M + [b]
        stats['W_M2'] += 1; stats['W_M2_FAIL'] += (not ok)
    Iv = [i for i in range(2, k) if M[i-1] in adj[f]]
    for i in Iv:
        for j in Iv:
            if j >= i and M[j] in adj[M[i-2]]:
                Q1 = rot(Z, p + i - 1)                       # [f -> m_i]
                pos = Q1.index(M[j]); Q2 = rot(Q1, pos)      # [m_{i-1} -> m_{j+1}]
                X = M[i-1:j]; Bp = M[:i-1] + M[j:]
                ok = ham(Q1) and ham(Q2) and Q2 == X[::-1] + A + Bp + [b]
                R1 = rot(Zp, Zp.index(M[j-1]))               # [f -> m_j] on Z'
                R2 = rot(R1, R1.index(M[i-2]))               # [m_{j+1} -> m_{i-1}]
                ok = ok and ham(R1) and ham(R2) and R2 == X + A + Bp[::-1] + [b]
                T = X[::-1] + A + Bp[::-1] + [b]             # IND twin of Q2
                ok = ok and ham(T) and (T == R2 or legal(T, R2))   # front-block reversal of X (identity if |X| = 1)
                stats['W_M4'] += 1; stats['W_M4_FAIL'] += (not ok)
                return

if __name__ == '__main__':
    trials = int(sys.argv[1]); seed = int(sys.argv[2])
    rng = random.Random(seed)
    from collections import Counter
    stats = Counter()
    for t in range(trials):
        n = rng.choice([10, 11, 12, 13, 14, 15, 16])
        k = rng.randint(3, n - 4); p = n - 1 - k
        if p < 2: continue
        adj = make_adv(n, p, k, rng, rng.choice([0.0, 0.05, 0.1, 0.2])) if rng.random() < 0.6 else make(n, p, k, rng, rng.choice([0.0, 0.05]))
        if adj is None: continue
        stats['instances'] += 1
        check_instance(adj, n, p, k, stats)
        walks_check(adj, n, p, k, stats)
    print(dict(stats))
