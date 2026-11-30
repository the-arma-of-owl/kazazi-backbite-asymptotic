import sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from check import joins_list
def parse(lab, rows):
    N = len(lab); nb = {i: set() for i in range(N)}
    for t, row in rows.items():
        for j, ch in enumerate(row):
            if ch not in '.*': nb[t].add(j); nb[j].add(t)
    return nb
lab = "ATTBTTATTBBTTAAAA"
rows = {1:"A*TB.TA......AAAA",2:"AT*B..ATTBBT.....",4:"...B*TA.TBBTTA...",5:"AT.BT*A......AAAA",
7:"A.T...A*TB...AAAA",8:"A.TBT.AT*BBT.....",11:"..TBT.A.TBB*TA...",12:"A...T.A...BT*AAAA"}
nb = parse(lab, rows)
for (x, y, u) in joins_list(lab, nb):
    if lab[x] != lab[y]:
        print('cross join x=%d(%s) y=%d(%s) u=%d  a=x+1=%d(%s) c=y-1=%d(%s)' % (x, lab[x], y, lab[y], u, (x+1)%17, lab[(x+1)%17], (y-1)%17, lab[(y-1)%17]))
print('--- TX joins (a = transition left end, c not a transition right end)')
N = len(lab)
def tl(i): return lab[i]=='T' and lab[(i-1)%N]!='T'
def tr(i): return lab[i]=='T' and lab[(i+1)%N]!='T'
for (x, y, u) in joins_list(lab, nb):
    if lab[x] != lab[y] and tl((x+1)%N) and not tr((y-1)%N):
        print('x=%d y=%d u=%d a=%d c=%d(%s): c~u=%d, a~u+1=%d' % (x, y, u, (x+1)%N, (y-1)%N, lab[(y-1)%N], u, (u+1)%N))
