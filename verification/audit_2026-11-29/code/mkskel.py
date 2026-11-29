import sys, os
out = sys.argv[1]
os.makedirs(out, exist_ok=True)
def w(name, n, E):
    E = sorted(set(tuple(sorted(e)) for e in E))
    with open(f"{out}/{name}_{n}.txt","w") as f:
        for a,b in E: f.write(f"{a} {b}\n")
for n in range(4,13):
    w("sqpath", n, [(i,i+1) for i in range(n-1)]+[(i,i+2) for i in range(n-2)])
    w("cycle", n, [(i,(i+1)%n) for i in range(n)])
    w("d13", n, [(i,i+1) for i in range(n-1)]+[(i,i+3) for i in range(n-3)])
    w("cd13", n, [(i,(i+1)%n) for i in range(n)]+[(i,(i+3)%n) for i in range(n)])
    if n%2==0:
        m=n//2  # ladder: vertices (c,r) -> 2c+r
        w("ladder", n, [(2*c,2*c+1) for c in range(m)]+[(2*c+r,2*c+2+r) for c in range(m-1) for r in (0,1)])
        w("prism", n, [(2*c,2*c+1) for c in range(m)]+[(2*c+r,(2*c+2+r)%n) for c in range(m) for r in (0,1)])
def grid(R,C):  # vertex R*i+r, column i, row r
    E=[]
    for i in range(C):
        for r in range(R):
            v=R*i+r
            if r+1<R: E.append((v,v+1))
            if i+1<C: E.append((v,v+R))
    return E
w("grid3x3",9,grid(3,3)); w("grid3x4",12,grid(3,4))
# Lemma 2 instances J(s1..sk): T_k path 1..k plus edge (k-2,k)
def J(s):
    k=len(s); cls=[]; v=0
    for si in s: cls.append(list(range(v,v+si))); v+=si
    T=[(i,i+1) for i in range(k-1)]+[(k-3,k-1)]
    E=[(a,b) for (i,j) in T for a in cls[i] for b in cls[j]]
    return v,E
for s in [(1,2,3,3),(1,2,4,4),(1,3,4,4),(1,2,3,4,4)]:
    n,E=J(s); w("J"+"".join(map(str,s)), n, E)
