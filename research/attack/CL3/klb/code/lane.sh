#!/bin/sh
# lane.sh <listfile> <depth> <tag> <timeout>  -- runs each world file of the list in its own cprove2b process
cd /home/user/matematik/kazazi/attack/CL3/klb
while read f; do
  b=$(basename $f .txt)
  start=$(date +%s)
  timeout $4 ./code/cprove2c $f certs/$3_$b.json $2 1 0 1 0 1 12 12 20000 > logs/$3_$b.log 2>&1
  rc=$?
  echo "$b d$2 rc=$rc $(( $(date +%s) - start ))s $(head -n 1 logs/$3_$b.log)" >> logs/$3_summary.log
done < $1
