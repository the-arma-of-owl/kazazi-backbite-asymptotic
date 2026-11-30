"""Print an LP-feasible fractional solution for a pattern (Lemma J family), ends-only or all degree bounds."""
import sys, numpy as np
from scipy.optimize import linprog
exec(open(__file__.rsplit('/',1)[0] + '/lpdual.py').read().split("A = np.array(rows)")[0].replace("pat = sys.argv[1]; need = int(sys.argv[2]); mode = sys.argv[3] if len(sys.argv) > 3 else 'all'", "pat = sys.argv[1]; need = int(sys.argv[2]); mode = sys.argv[3] if len(sys.argv) > 3 else 'all'"))
A = np.array(rows); b = np.array(rhs)
bounds = [(0, 0) if k in fixed0 else (0, 1) for k in range(nv)]
# maximise total chord weight at ends to see slack
res = linprog(np.zeros(nv), A_ub=A, b_ub=b, bounds=bounds, method='highs')
print(res.status)
if res.status == 0:
    x = res.x
    for t in range(N):
        if S[t]: continue
        row = ''
        for q in range(N):
            k = key(t, q)
            if k == 'cyc': row += '|'
            elif isinstance(k, int):
                v = x[k]; row += '.' if v < 1e-6 else ('#' if v > 1 - 1e-6 else ('h' if abs(v - 0.5) < 1e-6 else 'f'))
            else: row += ' '
        print('%3d %s %s' % (t, 'E' if is_end(t) else ' ', row))
    print('   ', pat)
