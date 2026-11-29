# diameter of R(P_n^2), own code
import sys
from collections import deque
def paths(n, adj):
    out=[]
    def rec(p, used):
        if len(p)==n:
            if p[0]<p[-1] or n==1: out.append(tuple(p))
            return
        for v in (adj[p[-1]] if p else range(n)):
            if not used>>v&1: p.append(v); rec(p, used|1<<v); p.pop()
    rec([],0); return out
def canon(p): r=p[::-1]; return min(p,r)
for n in range(4,19):
    adj=[[u for u in range(n) if u!=v and abs(u-v)<=2] for v in range(n)]
    A=[set(a) for a in adj]
    P=paths(n,adj); idx={p:i for i,p in enumerate(P)}
    nb=[[] for _ in P]
    for i,p in enumerate(P):
        s=set()
        for k in range(2,n):
            if p[k] in A[p[0]]: s.add(idx[canon(p[:k][::-1]+p[k:])])
            if p[n-1-k] in A[p[-1]]: j=n-1-k; s.add(idx[canon(p[:j+1]+p[j+1:][::-1])])
        s.discard(i); nb[i]=list(s)
    diam=0
    for s in range(len(P)):
        dist=[-1]*len(P); dist[s]=0; q=deque([s])
        while q:
            x=q.popleft()
            for y in nb[x]:
                if dist[y]<0: dist[y]=dist[x]+1; q.append(y)
        assert min(dist)>=0; diam=max(diam,max(dist))
    print(n,len(P),diam,flush=True)
