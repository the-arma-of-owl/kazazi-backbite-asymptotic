#!/usr/bin/env python3
"""Test (BL-bip): bipartite bases alpha+beta on a complete bipartite pair (I,J) of H (I complete to J),
|alpha| = |beta|.  For each instance 'g6 m...' (stdin), enumerate maximal pairs (I, CN(I)), try several weightings,
run the C greedies (code/greedies with a start vector) and report whether some base reaches a typical state.
Weightings: mu-proportional on each side; LP max-min margin; a few random ones.  Integer scale D."""
import sys, subprocess, random, itertools
import numpy as np
import networkx as nx
from scipy.optimize import linprog

def maximal_pairs(G):
    h = G.number_of_nodes(); N = [set(G[v]) for v in range(h)]; out = set()
    for mask in range(1, 1 << h):
        I = [v for v in range(h) if mask >> v & 1]
        J = set(range(h))
        for v in I: J &= N[v]
        if not J: continue
        I2 = set(range(h))
        for v in J: I2 &= N[v]
        out.add((tuple(sorted(I2)), tuple(sorted(J))))
    return sorted(out)

def lp_base(A, m, I, J):
    h = len(m); M = 2 * A - 1
    # variables w (h) ; w supported on I u J ; w(I) = w(J) = 1/2 ; maximise t: m_k(w) >= t for k outside I u J,
    # and also for k in I u J (margins there are >= 0 automatically)
    idx = list(I) + list(J); n = len(idx)
    c = np.zeros(n + 1); c[-1] = -1
    Aub = []; bub = []
    for k in range(h):
        row = np.zeros(n + 1); row[:n] = -M[k, idx]; row[-1] = 1; Aub.append(row); bub.append(0)
    Aeq = [np.r_[[1 if v in I else 0 for v in idx], 0], np.r_[[1 if v in J else 0 for v in idx], 0]]
    res = linprog(c, A_ub=np.array(Aub), b_ub=bub, A_eq=np.array(Aeq), b_eq=[0.5, 0.5],
                  bounds=[(0.002, None)] * n + [(None, None)], method='highs')
    if res.status != 0: return None, None
    w = np.zeros(h); w[idx] = res.x[:n]; return w, res.x[-1]

def to_int(w, D):
    v = [int(round(x * D)) for x in w]
    return v

def run_greedies(g6, m, starts, cap=40, A0=None):
    import os
    A0 = int(os.environ.get('BIP_A0', '1')) if A0 is None else A0
    MARG = os.environ.get('BIP_MARG', '1')
    inp = ''.join(f"{g6} {' '.join(map(str, m))} @ {' '.join(map(str, s))}\n" for s in starts)
    out = subprocess.run(['./greedies', str(cap), str(A0), MARG], input=inp, capture_output=True, text=True).stdout
    res = []
    for line in out.splitlines():
        if ' | ' not in line: continue
        res.append('1' in line.split(' | ')[1])
    return res

def main():
  rng = random.Random(3)
  tot = 0; bad = 0
  for line in sys.stdin:
      t = line.split()
      if not t or t[0].startswith('#'): continue
      g6 = t[0]; m = list(map(int, t[1:])); G = nx.from_graph6_bytes(g6.encode()); h = G.number_of_nodes()
      A = nx.to_numpy_array(G, nodelist=range(h)); mu = np.array(m, float) / sum(m)
      pairs = maximal_pairs(G); starts = []; labels = []
      for (I, J) in pairs:
          cand = []
          w = np.zeros(h); w[list(I)] = mu[list(I)] / mu[list(I)].sum() / 2; w[list(J)] = mu[list(J)] / mu[list(J)].sum() / 2
          cand.append(w)
          wl, tl = lp_base(A, m, I, J)
          if wl is not None: cand.append(wl)
          for _ in range(3):
              w = np.zeros(h); a = np.array([rng.random() + 0.05 for _ in I]); b = np.array([rng.random() + 0.05 for _ in J])
              w[list(I)] = a / a.sum() / 2; w[list(J)] = b / b.sum() / 2; cand.append(w)
          for w in cand:
              for D in (24, 60):
                  s = to_int(w, D)
                  if sum(s[v] for v in I) != sum(s[v] for v in J):  # rebalance
                      diff = sum(s[v] for v in I) - sum(s[v] for v in J)
                      j = max(J, key=lambda v: s[v]) if diff < 0 else max(I, key=lambda v: s[v])
                      s[j] -= abs(diff)
                      if s[j] < 0: continue
                  starts.append(s); labels.append((I, J))
      res = run_greedies(g6, m, starts)
      okpairs = sorted(set(labels[i] for i, r in enumerate(res) if r))
      tot += 1
      if not okpairs: bad += 1
      print(g6, m, 'pairs', len(pairs), 'successful bipartite bases:', len(okpairs), okpairs[:3], flush=True)
  print(f'instances={tot} without successful bipartite base found={bad}')

if __name__ == '__main__':
    main()
