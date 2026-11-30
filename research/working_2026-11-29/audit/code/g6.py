import sys
def to_g6(n, E):
    A=set((min(a,b),max(a,b)) for a,b in E)
    bits=[1 if (i,j) in A else 0 for j in range(1,n) for i in range(j)]
    while len(bits)%6: bits.append(0)
    s=chr(n+63)+''.join(chr(63+int(''.join(map(str,bits[i:i+6])),2)) for i in range(0,len(bits),6))
    return s
if __name__=="__main__":
    for f in sys.argv[1:]:
        n=int(f.rsplit('_',1)[1].split('.')[0])
        E=[tuple(map(int,l.split())) for l in open(f) if l.strip()]
        print(to_g6(n,E), f)
