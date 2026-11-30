#!/bin/sh
cd /home/user/matematik/kazazi/audit
echo start $(date +%T)
geng -q -d4 10 > data/n10_d4.g6; wc -l data/n10_d4.g6
code/contain data/skel/sqpath_10.txt < data/n10_d4.g6 > data/n10_d4_noP2.g6 2> logs/n10_d4_contain.log
cat logs/n10_d4_contain.log
split -n l/6 -d data/n10_d4_noP2.g6 data/n10_d4_noP2_part
for r in 0 1 2 3 4 5; do ( code/rg R q < data/n10_d4_noP2_part0$r > data/n10_d4_R_bad_$r.txt 2> logs/n10_d4_R_$r.log ) & done; wait
cat logs/n10_d4_R_*.log; cat data/n10_d4_R_bad_*.txt | head
echo EXTRADONE $(date +%T)
