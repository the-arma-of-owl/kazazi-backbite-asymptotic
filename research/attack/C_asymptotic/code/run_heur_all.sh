#!/bin/bash
cd /home/user/matematik/kazazi/attack/C_asymptotic/code
geng -q -c -d5 9 | python3 heur_all.py > ../logs/heur_all_r9.log 2>&1 &
geng -q -c -d6 10 | python3 heur_all.py > ../logs/heur_all_r10.log 2>&1 &
wait
