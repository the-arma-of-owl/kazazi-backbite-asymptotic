#!/bin/sh
# sequential miscellaneous checks (one core)
cd /home/user/matematik/kazazi/attack/G_switch
echo "== R0 connectivity n=9 $(date)"
./code/rzero < data/g9.g6 > data/rzero9.txt
tail -1 data/rzero9.txt
echo "== Ore (not Dirac) n=9 $(date)"
geng -q -c -d2 9 | ./code/orefilter -s > data/ore9.g6
wc -l < data/ore9.g6
./code/hsw11 < data/ore9.g6 > data/ore9_hsw.txt 2>/dev/null
tail -1 data/ore9_hsw.txt
echo "== Ore (not Dirac) n=10 $(date)"
geng -q -c -d2 10 | ./code/orefilter -s > data/ore10.g6
wc -l < data/ore10.g6
./code/hsw11 < data/ore10.g6 > data/ore10_hsw.txt 2>/dev/null
tail -1 data/ore10_hsw.txt
echo "== local distances n=9 $(date)"
./code/ldist 1 < data/g9.g6 > data/ldist9.txt
tail -1 data/ldist9.txt
echo "== done $(date)"
