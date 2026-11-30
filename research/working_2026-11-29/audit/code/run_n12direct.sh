#!/bin/sh
cd /home/user/matematik/kazazi/audit
echo start $(date +%T)
split -n l/3 -d data/n12_6reg.g6 data/n12_6reg_part
for r in 0 1 2; do ( code/rg R q < data/n12_6reg_part0$r > data/n12_6reg_bad_$r.txt 2> logs/n12_6reg_$r.log ) & done
code/rg R q < data/n12_slice_noP2.g6 > data/n12_slice_noP2_bad.txt 2> logs/n12_slice_noP2_R.log
wait
echo N12DIRECTDONE $(date +%T)
