#!/bin/bash
cd /home/user/matematik/kazazi/attack/C_asymptotic/code
( python3 bl_heur.py rand 14 20 11; python3 bl_heur.py rand 16 12 12 ) > ../logs/bl_heur_rand.log 2>&1 &
( python3 bl_heur.py ob 15 10 13; python3 bl_heur.py ob 18 8 14 ) > ../logs/bl_heur_ob.log 2>&1 &
wait
