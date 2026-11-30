import sys
for line in sys.stdin:
    s=line.strip(); n=ord(s[0])-63; bits=[]
    for c in s[1:]: v=ord(c)-63; bits+=[(v>>(5-k))&1 for k in range(6)]
    A=[[0]*n for _ in range(n)]; t=0
    for j in range(1,n):
        for i in range(j):
            if bits[t]: A[i][j]=A[j][i]=1
            t+=1
    d=[sum(r) for r in A]
    if all(A[i][j] or d[i]+d[j]>=n for i in range(n) for j in range(i+1,n)): print(s)
