#!/bin/sh
# LBL(m) local block lemma, no transition block shorter than m, N odd
cd /home/user/matematik/kazazi/attack/CL3/code
for N in 23 25 27; do
  for m in 3 4 5 6 7; do
    NOSINGLE=1 NOLESS=$m timeout 5400 python3 localblock.py $N $m | head -8
  done
done
