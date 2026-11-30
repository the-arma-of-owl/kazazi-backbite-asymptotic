#!/bin/sh
cd /home/user/matematik/kazazi/audit
echo start $(date +%T)
# (a) n=10 delta>=5 direct R(G), all graphs
for r in 0 1 2 3 4 5; do ( code/rg R q < data/n10_d5_part0$r > data/n10_R_bad_$r.txt 2> logs/n10_R_$r.log ) & done; wait
echo n10R $(date +%T)
# (b) n=11 delta>=6 graphs without spanning P11^2: direct R
code/rg R < data/n11_noP2.g6 > data/n11_noP2_R.txt 2> logs/n11_noP2_R.log &
# P11^2 forcing (ii) and R(P11^2) (i) are checked separately (force_all.log, skel R)
# (c) R_b for n=10 delta>=5, all graphs
for r in 0 1 2 3 4; do ( code/rg Rb q < data/n10_d5_part0$r > data/n10_Rb_bad_$r.txt 2> logs/n10_Rb_$r.log ) & done; wait
code/rg Rb q < data/n10_d5_part05 > data/n10_Rb_bad_5.txt 2> logs/n10_Rb_5.log
echo n10Rb $(date +%T)
for n in 3 4 5 6 7 8 9; do d=$(( (n+1)/2 )); geng -q -d$d $n | code/rg Rb q > data/Rb_n${n}_d${d}.txt 2> logs/Rb_n${n}_d${d}.log; done
for n in 3 5 7 9; do d=$(( (n-1)/2 )); geng -q -d$d $n | code/rg Rb q > data/Rb_n${n}_d${d}.txt 2> logs/Rb_n${n}_d${d}.log; done
echo small $(date +%T)
geng -q -d3 9 | code/rg R q > data/n9_d3_R.txt 2> logs/n9_d3_R.log
echo MAINDONE $(date +%T)
