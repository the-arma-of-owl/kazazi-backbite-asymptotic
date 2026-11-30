import sys, subprocess
sys.path.insert(0,'code')
from g6 import to_g6
def parse(s):
    n=ord(s[0])-63; bits=[]
    for c in s[1:]: v=ord(c)-63; bits+=[(v>>(5-k))&1 for k in range(6)]
    E=set(); t=0
    for j in range(1,n):
        for i in range(j):
            if bits[t]: E.add((i,j))
            t+=1
    return n,E
for line in open('../yayin/data/closure_n9.txt'):
    f=line.split(); g=f[1]; u=int(f[2][2:]); v=int(f[3][2:])
    n,E=parse(g); deg=[sum(1 for e in E if x in e) for x in range(n)]
    nonedge=(min(u,v),max(u,v)) not in E
    g2=to_g6(n,list(E)+[(u,v)])
    out=subprocess.run(['code/rg','comp'],input=g+'\n'+g2+'\n',capture_output=True,text=True).stdout.split('\n')
    print(g,'uv nonedge',nonedge,'du+dv',deg[u]+deg[v],'delta',min(deg),'| G:',out[0].split('comps:')[1].strip(),'| G+uv:',out[1].split('comps:')[1].strip())
