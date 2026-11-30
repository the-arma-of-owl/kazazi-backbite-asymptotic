#!/bin/sh
# lane_full.sh <listfile> <depth> <tag> <timeout>: full-RL (TWS unset) runs; skips children PROVED with RL_b or by this tag
cd /home/user/matematik/kazazi/attack/CL3/klb
while read f; do
  b=$(basename $f .txt)
  if grep -q PROVED logs/slb_$b.log logs/seg3b_$b.log 2>/dev/null || [ -e logs/$3_$b.log ]; then continue; fi
  start=$(date +%s)
  timeout $4 ./code/cprove4b $f certs/$3_$b.json $2 1 0 1 0 1 12 12 20000 > logs/$3_$b.log 2>&1
  rc=$?
  echo "$b d$2 rc=$rc $(( $(date +%s) - start ))s $(head -n 1 logs/$3_$b.log)" >> logs/$3_summary.log
done < $1
