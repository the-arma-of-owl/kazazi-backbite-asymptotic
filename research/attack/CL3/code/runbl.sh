#!/bin/sh
cd /home/user/matematik/kazazi/attack/CL3/code
for N in 18 20 22; do for m in 2 3 4 5; do NOSINGLE=1 timeout 3000 python3 block1.py $N $m 0 | head -14; done; done
