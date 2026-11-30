#!/usr/bin/env python3
"""Find (BFS, parent pointers) and independently verify an explicit robust schedule for the weighted dynamics.
Instance: g6, part sizes m; start vector s (integers); rule: part j may be fed iff 2 w(N(j)) >= |w| + MARG.
Usage: schedule.py g6 m0,..  s0,..  MARG WMAX"""
import sys
from collections import deque
import networkx as nx

def find(g6, m, start, MARG, WMAX):
    G = nx.from_graph6_bytes(g6.encode()); h = G.number_of_nodes(); nbr = [sorted(G[i]) for i in range(h)]
    st = tuple(start); par = {st: None}; dq = deque([st])
    while dq:
        w = dq.popleft(); tot = sum(w)
        add = [2 * sum(w[b] for b in nbr[i]) >= tot + MARG for i in range(h)]
        if all(add):
            seq = []; x = w
            while par[x] is not None: x, i = par[x]; seq.append(i)
            return seq[::-1], w
        if tot >= WMAX: continue
        for i in range(h):
            if add[i]:
                v = list(w); v[i] += 1; v = tuple(v)
                if v not in par: par[v] = (w, i); dq.append(v)
    return None, None

def verify(g6, start, seq, MARG):
    G = nx.from_graph6_bytes(g6.encode()); h = G.number_of_nodes(); nbr = [sorted(G[i]) for i in range(h)]
    w = list(start)
    for j in seq:
        tot = sum(w)
        if not 2 * sum(w[b] for b in nbr[j]) >= tot + MARG: return False, w
        w[j] += 1
    tot = sum(w)
    return all(2 * sum(w[b] for b in nbr[i]) >= tot + MARG for i in range(h)), w

if __name__ == '__main__':
    g6 = sys.argv[1]; m = list(map(int, sys.argv[2].split(','))); s = list(map(int, sys.argv[3].split(',')))
    MARG = int(sys.argv[4]); WMAX = int(sys.argv[5])
    seq, w = find(g6, m, s, MARG, WMAX)
    if seq is None: print('no schedule found up to', WMAX); sys.exit()
    ok, wf = verify(g6, s, seq, MARG)
    print('schedule length', len(seq), 'verified', ok, 'final', wf)
    print('feeds:', ' '.join(map(str, seq)))
