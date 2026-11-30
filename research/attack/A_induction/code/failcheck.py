# For FAIL lines (rbcomp output): check (FE') failing anchors are dirty or H has an independent (h+1)-set,
# classify failing graphs: E1 (alpha>=h+1), E2 (K1 v 2K_h), other; Hamiltonicity flag from rbcomp.
import sys, itertools
def g6dec(s):
    n=ord(s[0])-63; bits=[]
    for ch in s[1:]:
        v=ord(ch)-63; bits+=[(v>>k)&1 for k in range(5,-1,-1)]
    adj=[set() for _ in range(n)]; k=0
    for j in range(1,n):
        for i in range(j):
            if bits[k]: adj[i].add(j); adj[j].add(i)
            k+=1
    return n,adj
def alpha_ge(n,adj,k):
    for S in itertools.combinations(range(n),k):
        if all(b not in adj[a] for a,b in itertools.combinations(S,2)): return True
    return False
def is_k1v2k(n,adj,h):
    for z in range(n):
        if len(adj[z])!=n-1: continue
        R=[v for v in range(n) if v!=z]
        comp={R[0]}; st=[R[0]]
        while st:
            x=st.pop()
            for y in adj[x]:
                if y!=z and y not in comp: comp.add(y); st.append(y)
        other=set(R)-comp
        if len(comp)==h and len(other)==h and all(len(adj[x]-{z})==h-1 for x in R): return True
    return False
stats={}; bad=0; seen=set()
for line in sys.stdin:
    if not line.startswith('FAIL'): continue
    f=line.split(); g=f[1]; b=int(f[2].split('=')[1]); ham=int([x for x in f if x.startswith('ham=')][0].split('=')[1])
    n,adj=g6dec(g); h=(n-1)//2
    D={v for v in range(n) if len(adj[v])==h}
    clean = not (adj[b]&D)
    E1=alpha_ge(n,adj,h+1); E2=is_k1v2k(n,adj,h)
    typ='E1' if E1 else ('E2' if E2 else 'OTHER')
    key=(typ,ham)
    if g not in seen: stats[key]=stats.get(key,0)+1; seen.add(g)
    if clean and not E1: bad+=1; print('CLEAN_ANCHOR_FAIL',g,b)
print('distinct failing graphs by (type,ham):',stats,' clean-anchor failures outside E1:',bad)
