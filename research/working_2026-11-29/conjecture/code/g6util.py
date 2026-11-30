# small graph6 helpers + skeleton generators
import sys
def g6(n, E):
    S=set((min(a,b),max(a,b)) for a,b in E); bits=[1 if (i,j) in S else 0 for j in range(1,n) for i in range(j)]
    while len(bits)%6: bits.append(0)
    out=chr(n+63)
    for k in range(0,len(bits),6):
        v=0
        for b in bits[k:k+6]: v=2*v+b
        out+=chr(v+63)
    return out
def parse(s):
    n=ord(s[0])-63; bits=[]
    for ch in s[1:]:
        v=ord(ch)-63; bits+= [(v>>(5-i))&1 for i in range(6)]
    E=[];k=0
    for j in range(1,n):
        for i in range(j):
            if bits[k]: E.append((i,j))
            k+=1
    return n,E
def skel(name,n):
    if name=='sq': return [(i,i+d) for i in range(n) for d in (1,2) if i+d<n]
    if name=='d13': return [(i,i+d) for i in range(n) for d in (1,3) if i+d<n]
    if name=='c13': return list({(min(i,(i+d)%n),max(i,(i+d)%n)) for i in range(n) for d in (1,3)})
    if name=='ladder':
        m=n//2;E=[]
        for i in range(m):
            E.append((2*i,2*i+1))
            if i+1<m: E+=[(2*i,2*i+2),(2*i+1,2*i+3)]
        return E
    if name=='prism':
        m=n//2;E=[]
        for i in range(m):
            E+=[(2*i,2*i+1),(2*i,(2*i+2)%n),(2*i+1,(2*i+3)%n)]
        return E
    if name=='cycle': return [(i,(i+1)%n) for i in range(n)]
    if name=='sqc': return list({(min(i,(i+d)%n),max(i,(i+d)%n)) for i in range(n) for d in (1,2)})
    raise SystemExit('unknown')
if __name__=='__main__':
    print(g6(int(sys.argv[2]),skel(sys.argv[1],int(sys.argv[2]))))
