#!/bin/sh
cd /home/user/matematik/kazazi/attack/G_switch
echo "== families n<=12 $(date)"
./code/hsw16 -m 40000000 < data/fam_le12.g6 > data/fam_le12_hsw.txt 2> logs/fam_le12.err
tail -1 data/fam_le12_hsw.txt
echo "== bipartite-like random Dirac graphs $(date)"
cat data/bipnear_m6_r1.g6 data/bipnear_m6_r2.g6 data/bipnear_m7_r1_in2.g6 data/bipnear_m7_r2.g6 | ./code/hsw16 -m 40000000 > data/bipnear_hsw.txt 2> logs/bipnear.err
tail -1 data/bipnear_hsw.txt
echo "== families 13..16 sparse $(date)"
./code/hsw16 -m 40000000 < data/fam_13_16_sparse.g6 > data/fam_13_16_hsw.txt 2> logs/fam_13_16.err
tail -1 data/fam_13_16_hsw.txt
echo "== bipartite-like m=8 $(date)"
cat data/bipnear_m8_r1.g6 data/bipnear_m8_r2.g6 | ./code/hsw16 -m 40000000 > data/bipnear8_hsw.txt 2> logs/bipnear8.err
tail -1 data/bipnear8_hsw.txt
echo "== done $(date)"
