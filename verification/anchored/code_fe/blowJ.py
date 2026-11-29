# J(s_1..s_k): blow-up of T_k (path 1..k plus edge {k-2,k}) with independent classes
import sys; sys.path.insert(0,__file__.rsplit('/',1)[0]); from g6util import g6
s=list(map(int,sys.argv[1:])); k=len(s); cls=[]; c=0
for x in s: cls.append(list(range(c,c+x))); c+=x
T=[(i,i+1) for i in range(k-1)]+[(k-3,k-1)]
E=[(a,b) for i,j in T for a in cls[i] for b in cls[j]]
print(g6(c,E))
