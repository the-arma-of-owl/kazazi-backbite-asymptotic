#!/usr/bin/env python3
# toughgen.py: generate all graphs G with a set S (|S|=s, made a clique: S-S edges are never path
# edges and never backbite targets when c(G-S)=s+1, so they do not affect R(G)), such that G-S has
# components of the given sizes (each a connected graph), and every vertex has degree >= d.
# Singleton components are independent vertices adjacent to a subset of S.
# Usage: toughgen.py n d s size1 size2 ...   -> graph6 lines (not deduplicated; pipe to labelg|sort -u)
import sys, itertools, subprocess
import networkx as nx

n, d, s = map(int, sys.argv[1:4]); sizes = sorted(map(int, sys.argv[4:]), reverse=True)
assert s + sum(sizes) == n
S = list(range(s))
subsets = [frozenset(c) for k in range(s+1) for c in itertools.combinations(S, k)]

def conn_graphs(c):
    if c == 1: return [nx.empty_graph(1)]
    out = subprocess.run(['geng', '-q', '-c', str(c)], capture_output=True, text=True).stdout.split()
    return [nx.from_graph6_bytes(x.encode()) for x in out]

# per component size: list of (graph, per-vertex allowed subsets)
comp_opts = []
for c in sizes:
    opts = []
    for C in conn_graphs(c):
        allowed = [[A for A in subsets if len(A) + C.degree(v) >= d] for v in range(c)]
        if all(allowed): opts.append((C, allowed))
    comp_opts.append(opts)

def emit(G):
    if min(dict(G.degree()).values()) < d: return
    print(nx.to_graph6_bytes(G, header=False).decode().strip())

# group equal-size components to use combinations_with_replacement over (graph, attachment) choices
def comp_choices(opts):
    for C, allowed in opts:
        for att in itertools.product(*allowed):
            yield (C, att)

from collections import Counter
cnt = Counter(sizes)
groups = []
for c in sorted(cnt, reverse=True):
    idx = sizes.index(c)
    choices = list(comp_choices(comp_opts[idx]))
    groups.append((c, cnt[c], choices))

def rec(gi, chosen):
    if gi == len(groups):
        G = nx.Graph(); G.add_nodes_from(range(n))
        for i in range(s):
            for j in range(i+1, s): G.add_edge(i, j)
        base = s
        for (C, att) in chosen:
            for u, v in C.edges(): G.add_edge(base+u, base+v)
            for v in range(C.number_of_nodes()):
                for x in att[v]: G.add_edge(base+v, x)
            base += C.number_of_nodes()
        emit(G); return
    c, k, choices = groups[gi]
    for combo in itertools.combinations_with_replacement(range(len(choices)), k):
        rec(gi+1, chosen + [choices[i] for i in combo])

rec(0, [])
