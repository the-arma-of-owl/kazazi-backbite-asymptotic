import random, sys
def g6(n, adj):
    bits = []
    for j in range(1, n):
        for i in range(j):
            bits.append(1 if j in adj[i] else 0)
    while len(bits) % 6: bits.append(0)
    s = chr(n + 63)
    for t in range(0, len(bits), 6):
        v = 0
        for b in bits[t:t+6]: v = v*2 + b
        s += chr(v + 63)
    return s
def kmm(m):
    n = 2*m; adj = [set() for _ in range(n)]
    for a in range(m):
        for b in range(m, n): adj[a].add(b); adj[b].add(a)
    return n, adj
def random_min_dirac(n, rng):
    need = (n+1)//2
    while True:
        adj = [set() for _ in range(n)]
        pairs = [(a, b) for a in range(n) for b in range(a+1, n)]
        rng.shuffle(pairs)
        for a, b in pairs:
            if len(adj[a]) < need or len(adj[b]) < need:
                adj[a].add(b); adj[b].add(a)
        cand = [(a, b) for a in range(n) for b in adj[a] if a < b]; rng.shuffle(cand)
        for a, b in cand:
            if len(adj[a]) > need and len(adj[b]) > need:
                adj[a].discard(b); adj[b].discard(a)
        if min(len(s) for s in adj) >= need: return adj
if __name__ == '__main__':
    kind = sys.argv[1]
    if kind == 'kmm':
        n, adj = kmm(int(sys.argv[2])); print(g6(n, adj))
    elif kind == 'rand':
        n = int(sys.argv[2]); cnt = int(sys.argv[3]); rng = random.Random(int(sys.argv[4]))
        for _ in range(cnt): print(g6(n, random_min_dirac(n, rng)))
