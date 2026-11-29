import sys, itertools
def parse(s):
    n=ord(s[0])-63; bits=[]
    for c in s[1:]: v=ord(c)-63; bits+= [(v>>(5-k))&1 for k in range(6)]
    A=set(); t=0
    for j in range(1,n):
        for i in range(j):
            if bits[t]: A.add((i,j)); A.add((j,i))
            t+=1
    return n,A
skel=[tuple(map(int,l.split())) for l in open(sys.argv[1])]
for line in sys.stdin:
    s=line.strip(); n,A=parse(s)
    ok=any(all((p[a],p[b]) in A for a,b in skel) for p in itertools.permutations(range(n)))
    if not ok: print(s)
