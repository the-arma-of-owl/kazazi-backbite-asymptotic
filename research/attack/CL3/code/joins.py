"""Join families for a FIXED labelled pattern (string over A/B/T).  adj(p,q) returns a z3 Bool (or constant).
add_bad_constraints(sol, pat, adj, fam): forbid every join of the family between differently labelled S-vertices.
Families (combine with '+'):
  J    : Lemma J: x,y in S, y != x+1, u in [y, x-1]:  (y-1 ~ u) and (x+1 ~ u+1)            => F_x ~ B_y
  B    : only the B-joins (u = y or u+1 = x) of Lemma J
  Jp2  : J+_2 (same-side cuts, |Q2| = 2): x+1 ~ y+2 and y+1 ~ y+3   (x,y in S, x not in {y+1,y+2,y+3}
         and y+3 != x ... checked by explicit walk in verify_jp2.py)                         => F_x ~ F_y
  Jm2  : mirror of Jp2: x-1 ~ y-2 and y-1 ~ y-3                                              => B_x ~ B_y
"""
import z3

def arc(p, q, N):
    L = [p]; k = p
    while k != q:
        k = (k + 1) % N; L.append(k)
    return L

def add_bad_constraints(sol, pat, adj, fam):
    N = len(pat)
    S = [c != 'T' for c in pat]
    fams = set(fam.split('+'))
    Sv = [i for i in range(N) if S[i]]
    for i in range(N):
        j = (i + 1) % N
        if S[i] and S[j] and pat[i] != pat[j]:
            sol.add(z3.BoolVal(False))
    for x in Sv:
        for y in Sv:
            if x == y or pat[x] == pat[y]:
                continue
            if ('J' in fams or 'B' in fams) and y != (x + 1) % N:
                u = y
                while u != x:
                    up = (u + 1) % N
                    if 'J' in fams or u == y or up == x:
                        sol.add(z3.Not(z3.And(adj(y - 1, u), adj(x + 1, up))))
                    u = up
            if 'Jp2' in fams:
                # x, y in S, the vertices y+1, y+2, y+3 and x+1 must be such that the walk is valid:
                # Q1 = [x+1, y], Q2 = [y+1, y+2], Q3 = [y+3, x] all nonempty -> x not in {y+1, y+2}
                if x not in ((y + 1) % N, (y + 2) % N):
                    sol.add(z3.Not(z3.And(adj(x + 1, y + 2), adj(y + 1, y + 3))))
            if 'Jm2' in fams:
                if x not in ((y - 1) % N, (y - 2) % N):
                    sol.add(z3.Not(z3.And(adj(x - 1, y - 2), adj(y - 1, y - 3))))
