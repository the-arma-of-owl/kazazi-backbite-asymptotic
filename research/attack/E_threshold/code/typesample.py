#!/usr/bin/env python3
# typesample.py n d s size1 size2 ... --N N --seed X : independent random generator for a non-1-tough
# type (S clique of size s, components of the given sizes, random connected component graphs, random
# attachments with all degrees >= d).  Prints graph6 of N random valid graphs (for membership tests).
import sys, random
import networkx as nx
args = sys.argv[1:]; N = 1000; seed = 1
if '--N' in args: i = args.index('--N'); N = int(args[i+1]); del args[i:i+2]
if '--seed' in args: i = args.index('--seed'); seed = int(args[i+1]); del args[i:i+2]
n, d, s = map(int, args[:3]); sizes = list(map(int, args[3:])); rnd = random.Random(seed)
out = 0; tries = 0
while out < N and tries < 1000*N:
    tries += 1
    G = nx.complete_graph(s); v = s
    for c in sizes:
        while True:
            C = nx.gnp_random_graph(c, rnd.random(), seed=rnd.randrange(10**9))
            if c == 1 or nx.is_connected(C): break
        m = {u: v+u for u in range(c)}
        G.add_nodes_from(m.values()); G.add_edges_from((m[a], m[b]) for a, b in C.edges())
        for u in range(c):
            need = max(0, d - C.degree(u)); k = rnd.randint(need, s) if need <= s else None
            if k is None: break
            for x in rnd.sample(range(s), k): G.add_edge(m[u], x)
        v += c
    if G.number_of_nodes() != n or min(dict(G.degree()).values()) < d: continue
    print(nx.to_graph6_bytes(G, header=False).decode().strip()); out += 1
