# Even n, RL pairs with |C|>=1: test the "extended coarse game" where twin-preserving moves are
# A-rotations, tail moves (target c_i or b) and target-mu moves, plus finishing moves F0 and
# extraction M4 (recursively, smaller block, assumed true by induction) and RL_b (C empty).
# Report how often this game fails while the twins are connected (BFS).
import random, sys
from collections import deque
sys.path.insert(0, '.')
from h2test import dirac_min, near_bip, rand_ham_path_end, scramble, connected, moves
def game(X, p, k, adj, cap=200000):
    # state: path X with block at [p, p+k); block identity = set + port pair
    n = len(X); Bset = frozenset(X[p:p+k])
    def norm(P):
        # find block position: contiguous run of Bset
        idx = [i for i, v in enumerate(P) if v in Bset]
        s = idx[0]
        assert idx == list(range(s, s+k))
        blk = P[s:s+k]
        # canonical orientation: smaller end first
        if blk[0] > blk[-1]: blk = blk[::-1]
        return P[:s] + blk + P[s+k:], s
    start, _ = norm(X)
    seen = {start}; q = deque([start])
    while q:
        P, s = norm(q.popleft())
        if s == 0: return 'F0'
        if s + k == n - 1: return 'RLb'
        f = P[0]; blk = P[s:s+k]
        # extraction M4 (either orientation)
        for B in (blk, blk[::-1]):
            for i in range(1, k-1):
                if B[i] not in adj[f]: continue
                for j in range(i, k-1):
                    if B[j] in adj[f] and B[i-1] in adj[B[j+1]]:
                        return 'M4'
        for i in range(2, n):
            z = P[i]
            if z not in adj[f]: continue
            if s <= i < s + k:
                # target inside block: twin-preserving only if target is the block end at position s
                # and front adjacent to both ends
                if i == s and blk[0] in adj[f] and blk[-1] in adj[f]:
                    Q = P[i-1::-1] + P[i:]
                else:
                    continue
            else:
                Q = P[i-1::-1] + P[i:]
            Qn, _ = norm(Q)
            if Qn not in seen:
                seen.add(Qn); q.append(Qn)
                if len(seen) > cap: return 'cap'
    return 'FAIL'
def main(n, trials, seed, mode):
    rng = random.Random(seed); stats = {}; done = 0
    while done < trials:
        adj = dirac_min(n, rng) if mode == 'min' else near_bip(n, rng, rng.randint(0, 3))
        if min(len(adj[v]) for v in adj) < n//2: continue
        b = rng.randrange(n); X = rand_ham_path_end(adj, b, rng, n)
        if X is None: continue
        X = scramble(X, adj, rng)
        c = [(p, k) for p in range(1, n-1) for k in range(2, n-1-p) if n-1-p-k >= 1
             and X[p-1] in adj[X[p+k-1]] and X[p] in adj[X[p+k]]]
        if not c: continue
        p, k = rng.choice(c)
        r = game(X, p, k, adj)
        stats[r] = stats.get(r, 0) + 1; done += 1
    print(mode, n, stats)
if __name__ == '__main__':
    main(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4])
