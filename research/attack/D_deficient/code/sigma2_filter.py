"""read graph6 lines, keep those with sigma_2 >= m - k (k from argv[1], default 1); own implementation"""
import sys
k = int(sys.argv[1]) if len(sys.argv) > 1 else 1
need_conn = '--conn' in sys.argv
def parse(s):
    n = ord(s[0]) - 63; adj = [0] * n; bit = 0
    for j in range(1, n):
        for i in range(j):
            v = ((ord(s[1 + bit // 6]) - 63) >> (5 - bit % 6)) & 1; bit += 1
            if v: adj[i] |= 1 << j; adj[j] |= 1 << i
    return n, adj
kept = 0; tot = 0
for line in sys.stdin:
    s = line.split()
    if not s: continue
    g = s[0]; n, adj = parse(g); tot += 1
    d = [bin(a).count('1') for a in adj]; ok = True
    for x in range(n):
        for y in range(x + 1, n):
            if not (adj[x] >> y) & 1 and d[x] + d[y] < n - k: ok = False; break
        if not ok: break
    if ok:
        kept += 1; print(g, 'sig2>=m-%d' % k)
print('filter: total', tot, 'kept', kept, file=sys.stderr)
