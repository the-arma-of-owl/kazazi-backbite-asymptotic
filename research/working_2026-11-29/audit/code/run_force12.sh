#!/bin/sh
export OMP_NUM_THREADS=6
cd /home/user/matematik/kazazi/audit
for f in ladder_12 d13_12 sqpath_12; do
  echo "== $f $(date +%T)"; code/force 12 data/skel/$f.txt 2>logs/force_$f.err
  echo "== end $f $(date +%T)"
done
echo FORCE12DONE
