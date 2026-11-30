#!/bin/bash
cd /home/user/matematik/kazazi/attack/C_asymptotic/code
export FIRSTOK=1
for r in 5 6 7 8; do d=$(( r/2 + 1 )); geng -q -c -d$d $r | ./gbl_star_m 60 2 0 2 > ../logs/gbl_starm2_r$r.log 2> ../logs/gbl_starm2_r$r.err; done
geng -q -c -d5 9 | ./gbl_star_m 60 2 0 2 > ../logs/gbl_starm2_r9.log 2> ../logs/gbl_starm2_r9.err &
geng -q -c -d6 10 | ./gbl_star_m 56 2 0 2 > ../logs/gbl_starm2_r10.log 2> ../logs/gbl_starm2_r10.err &
wait
