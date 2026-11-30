E=set()
for l in open('data/skel/grid3x4_12.txt'):
    a,b=map(int,l.split()); E.add((a,b)); E.add((b,a))
n=12
start=(0,3,4,5,2,1,7,10,9,6,8,11)
def succ(p):
    for k in range(2,n):
        if (p[0],p[k]) in E: yield p[:k][::-1]+p[k:]
    for j in range(0,n-2):
        if (p[-1],p[j]) in E: yield p[:j+1]+p[j+1:][::-1]
canon=lambda p: min(p,p[::-1])
seen={canon(start)}; st=[start]
while st:
    p=st.pop()
    for q in succ(p):
        c=canon(q)
        if c not in seen: seen.add(c); st.append(q)
ham=[p for p in seen if all((p[i],p[i+1]) in E for i in range(n-1))]
print(len(seen),"orderings reachable (mod reversal); grid paths among them:",len(ham))
for p in sorted(seen): print(p)
unr=set(tuple(map(int,l.split())) for l in open('data/skel_unreach_grid3x4_12.txt'))
print("start in unreachable dump:", canon(start) in unr, "dump size", len(unr))
