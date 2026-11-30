#!/usr/bin/env python3
"""One-segment criterion for (BL-star): does N[i] support a typical distribution p
(p(N(l)) > 1/2 for every class l)?  LP: max t s.t. sum_{k in N(l) cap N[i]} p_k >= 1/2 + t for all l."""
import sys, subprocess
import numpy as np
import networkx as nx
from scipy.optimize import linprog
def best_t(G, i):
    S = [i] + sorted(G[i]); n = G.number_of_nodes(); m = len(S)
    # variables p_0..p_{m-1}, t ; maximize t -> minimize -t
    c = np.zeros(m + 1); c[-1] = -1
    A_ub = []; b_ub = []
    for l in range(n):
        row = np.zeros(m + 1)
        for a, k in enumerate(S):
            if G.has_edge(l, k): row[a] = -1
        row[-1] = 1
        A_ub.append(row); b_ub.append(-0.5)
    A_eq = [np.r_[np.ones(m), 0]]; b_eq = [1]
    res = linprog(c, A_ub=np.array(A_ub), b_ub=b_ub, A_eq=A_eq, b_eq=b_eq,
                  bounds=[(0, None)] * m + [(None, None)], method='highs')
    return -res.fun
if __name__ == '__main__':
    r = int(sys.argv[1]); d = r // 2 + 1
    lines = subprocess.run(['geng', '-q', '-c', f'-d{d}', str(r)], capture_output=True, text=True).stdout.split()
    nograph = 0; tot = 0; examples = []
    for g in lines:
        G = nx.from_graph6_bytes(g.encode()); tot += 1
        ts = [best_t(G, i) for i in range(r)]
        if max(ts) <= 1e-9:
            nograph += 1
            if len(examples) < 5: examples.append((g, [round(x, 3) for x in ts]))
    print(f"r={r}: graphs={tot}, graphs with NO centre passing the one-segment LP: {nograph}")
    for e in examples: print("  ", e)
