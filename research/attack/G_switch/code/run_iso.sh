#!/bin/sh
# z3 searches for isolated Hamiltonian cycles in the 3-switch graph (delta >= n/2), even n
cd /home/user/matematik/kazazi/attack/G_switch
for n in 10 12 14 16 18 20 22 24 26 28 30; do
  echo "== iso3 n=$n $(date)"
  timeout 3600 python3 code/py/iso3_sat.py $n 0 3
done
echo "== iso3 odd n (expected UNSAT by 2-opt counting) $(date)"
for n in 9 11 13; do timeout 600 python3 code/py/iso3_sat.py $n 0 3; done
echo "== comp2 (2-element components) $(date)"
for n in 8 10 12; do timeout 3600 python3 code/py/comp2_sat.py $n 0; done
echo "== done $(date)"
