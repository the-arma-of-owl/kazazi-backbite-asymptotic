#!/bin/sh
# near-extremal Hamiltonian graphs at m=13 (W* test) and K_1 v K_{6,7} (n=14, universal anchor), exact
cd "$(dirname "$0")"
grep -v '^.* C_13' ../data/nearext_m13.txt | awk '{print $1}' | ./rbcomp -x -v > ../logs/nearext_m13.log 2>&1
grep ' C_13' ../data/nearext_m13.txt | awk '{print $1}' | ./rbcomp -x -v -b 0 >> ../logs/nearext_m13.log 2>&1
python3 - > ../data/k1_k67.g6 <<'PY'
def g6(n, E):
    S=set((min(a,b),max(a,b)) for a,b in E); bits=[1 if (i,j) in S else 0 for j in range(1,n) for i in range(j)]
    while len(bits)%6: bits.append(0)
    out=chr(n+63)
    for k in range(0,len(bits),6):
        v=0
        for b in bits[k:k+6]: v=2*v+b
        out+=chr(v+63)
    return out
# vertices 0..6 = I (7), 7..12 = O (6), 13 = c universal
E=[(i,o) for i in range(7) for o in range(7,13)]+[(13,x) for x in range(13)]
print(g6(14,E))
PY
./rbcomp -x -v -b 13 < ../data/k1_k67.g6 > ../logs/k1_k67_n14.log 2>&1
./rbcomp -x -v < ../data/randmin_m13.txt > ../logs/randmin_m13.log 2>&1
(awk '{print $1}' ../data/nearext_m13.txt; cat ../data/randmin_m13.txt) | ./oddcheck > ../logs/oddcheck_m13_samples.log 2>&1
echo DONE >> ../logs/nearext_m13.log
