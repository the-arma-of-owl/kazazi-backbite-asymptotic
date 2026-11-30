import sys
sys.path.insert(0, '.')
from check import is_bad, star_ok, components, joins_list
pat = "AAAATTBBBBTTAAAATTBBBBTT"
rows = {4:"...A.TB....TAAA.TT......",5:"...AT.B..........TBBBBT.",10:".........B.TA....TBBBBT.",
11:"AAA.T....BT.A.........TT",16:"AAAAT..........A.TB....T",17:"....TTBBB.T....AT.B.....",
22:"A....TB.BBTT.........B.T",23:"A..........TAAAAT....BT."}
N = len(pat)
nb = {i: set() for i in range(N)}
for t, row in rows.items():
    for j, ch in enumerate(row):
        if ch != '.':
            nb[t].add(j); nb[j].add(t)
for i in range(N):
    nb[i] |= {(i-1)%N, (i+1)%N}
nb = {i: sorted(v) for i, v in nb.items()}
print('bad:', is_bad(pat, nb), 'star:', star_ok(pat, nb))
print('degrees T:', {t: len(nb[t]) for t in rows})
print('components of H_J:', components(pat, nb))
