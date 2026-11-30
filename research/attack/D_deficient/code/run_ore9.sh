#!/bin/sh
cd /home/user/matematik/kazazi/attack/D_deficient/code
geng -q 9 | python3 sigma2_filter.py 1 2> ../logs/ore9_filter_k1.log | ./kd R > ../logs/ore9_k1.log 2>&1
geng -q 9 | python3 sigma2_filter.py 2 2> ../logs/ore9_filter_k2.log | ./kd R > ../logs/ore9_k2.log 2>&1
