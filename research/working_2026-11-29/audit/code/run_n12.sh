#!/bin/sh
# exhaustive n=12, delta>=6 skeleton containment (P12^2, ladder, d13), 6 parts
cd /home/user/matematik/kazazi/audit
for r in 0 1 2 3 4 5; do
  ( geng -q -d6 12 $r/6 | code/contain data/skel/sqpath_12.txt data/skel/ladder_12.txt data/skel/d13_12.txt > data/n12_none_$r.g6 2> logs/n12_part$r.log ) &
done
wait
echo N12DONE $(date +%T)
