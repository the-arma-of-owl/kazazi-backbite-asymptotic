# near-extremal Hamiltonian graphs of odd order m=2h+1 with delta>=h, for testing W* (R_p connected for Hamiltonian H)
import sys, itertools
def g6(n, E):
    S=set((min(a,b),max(a,b)) for a,b in E); bits=[1 if (i,j) in S else 0 for j in range(1,n) for i in range(j)]
    while len(bits)%6: bits.append(0)
    out=chr(n+63)
    for k in range(0,len(bits),6):
        v=0
        for b in bits[k:k+6]: v=2*v+b
        out+=chr(v+63)
    return out
def deg_ok(n,E,h):
    d=[0]*n
    for a,b in E: d[a]+=1; d[b]+=1
    return min(d)>=h
h=int(sys.argv[1]); m=2*h+1
out=[]
I=list(range(h+1)); O=list(range(h+1,m))
KB=[(i,o) for i in I for o in O]
out.append(("K_{h,h+1}+e_I", KB+[(0,1)]))
out.append(("K_{h,h+1}+e_I+K_O", KB+[(0,1)]+list(itertools.combinations(O,2))))
out.append(("K_{h,h+1}+2e_I", KB+[(0,1),(2,3)]))
out.append(("K_{h,h+1}-i0o0+i0i1", [e for e in KB if e!=(0,h+1)]+[(0,1)]))
# K1 v 2K_h + one cross edge
z=0; A=list(range(1,h+1)); B=list(range(h+1,m))
E=[(z,x) for x in A+B]+list(itertools.combinations(A,2))+list(itertools.combinations(B,2))
out.append(("K1v2K_h+cross", E+[(1,h+1)]))
out.append(("K1v2K_h+2cross", E+[(1,h+1),(2,h+2)]))
# two cliques sharing two vertices: K_2 v (K_{h-1} u K_h)
H2=[0,1]; A=list(range(2,h+1)); B=list(range(h+1,m))
E=[(0,1)]+[(x,y) for x in H2 for y in A+B]+list(itertools.combinations(A,2))+list(itertools.combinations(B,2))
out.append(("K2v(K_{h-1}uK_h)", E))
out.append(("K2v(K_{h-1}uK_h)-hubedge", [e for e in E if e!=(0,1)]))
# FCZ-like: remove a near-perfect matching inside K_h part and/or hub edges
Bm=[(B[2*i],B[2*i+1]) for i in range(len(B)//2)]
out.append(("K2v(K_{h-1}uK_h)-M_B", [e for e in E if e not in Bm]))
# circulants of degree h on m vertices (h even)
if h%2==0:
    for S in itertools.combinations(range(1,h+1),h//2):
        Ec=set()
        for v in range(m):
            for s in S: Ec.add((min(v,(v+s)%m),max(v,(v+s)%m)))
        if len(Ec)==m*h//2: out.append(("C_%d(%s)"%(m,",".join(map(str,S))), list(Ec)))
for name,E in out:
    if deg_ok(m,E,h): print(g6(m,E), name)
    else: print("#degfail",name, file=sys.stderr)
