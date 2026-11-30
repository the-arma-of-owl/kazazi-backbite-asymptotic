#!/bin/sh
# lane3.sh <listfile> <depth> <tag> <timeout> [bfmax] -- cprove3 (lossy memo, MEMOBITS env), one process per world
cd /home/user/matematik/kazazi/attack/CL3/klb
BF=${5:-12}
while read f; do
  b=$(basename $f .txt)
  start=$(date +%s)
  timeout $4 ./code/cprove3d $f certs/$3_$b.json $2 1 0 1 0 1 $BF 12 20000 > logs/$3_$b.log 2>&1
  rc=$?
  echo "$b d$2 bf$BF rc=$rc $(( $(date +%s) - start ))s $(head -n 1 logs/$3_$b.log)" >> logs/$3_summary.log
done < $1
