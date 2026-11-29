# random edge-minimal graphs with delta >= h on m = 2h+1 vertices (pushed down to the threshold (m-1)/2)
import random, sys
def g6(n, E):
    S=set((min(a,b),max(a,b)) for a,b in E); bits=[1 if (i,j) in S else 0 for j in range(1,n) for i in range(j)]
    while len(bits)%6: bits.append(0)
    out=chr(n+63)
    for k in range(0,len(bits),6):
        v=0
        for b in bits[k:k+6]: v=2*v+b
        out+=chr(v+63)
    return out
m=int(sys.argv[1]); cnt=int(sys.argv[2]); seed=int(sys.argv[3]); h=(m-1)//2
random.seed(seed)
for t in range(cnt):
    p=random.uniform(0.6,0.9)
    E=set((i,j) for i in range(m) for j in range(i+1,m) if random.random()<p)
    deg=[0]*m
    for a,b in E: deg[a]+=1; deg[b]+=1
    if min(deg)<h: continue
    L=list(E); random.shuffle(L)
    changed=True
    while changed:
        changed=False
        random.shuffle(L)
        for e in list(L):
            a,b=e
            if deg[a]>h and deg[b]>h:
                L.remove(e); deg[a]-=1; deg[b]-=1; changed=True
    print(g6(m,L))
