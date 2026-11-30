#!/bin/sh
# qworker.sh <id> <deadline_epoch>: claim-based worker for the conditional (full-RL) package.
# Every child that failed (fullc lanes or this queue) is refined in all its segments (code/gen_children.py);
# each refinement is claimed atomically (mkdir data/claims/<name>) and run at depth 3 with full RL steps.
cd /home/user/matematik/kazazi/attack/CL3/klb
mkdir -p data/claims
id=$1; dl=$2
while [ $(date +%s) -lt $dl ]; do
  for b in $( (grep -v PROVED logs/fullc_summary.log; grep -v PROVED logs/qw_summary.log) 2>/dev/null | awk '{print $1}'); do
    lst=data/retry_$b.lst
    if [ ! -s $lst ] && mkdir data/claims/gen_$b 2>/dev/null; then
      f=data/q_seg/$b.txt; [ -e $f ] || f=data/drv/$b.txt
      python3 -B code/gen_children.py $f > $lst.tmp.$id && mv $lst.tmp.$id $lst
    fi
  done
  got=""
  for f in $(cat data/retry_*.lst 2>/dev/null); do
    n=$(basename $f .txt)
    grep -qs "^$n d[34] PROVED" logs/drv_*.log && continue
    mkdir data/claims/$n 2>/dev/null || continue
    got=$f; break
  done
  if [ -z "$got" ]; then sleep 30; continue; fi
  start=$(date +%s)
  timeout 900 ./code/cprove4b $got certs/drv_rlq_${n}_d3.json 3 1 0 1 0 1 12 12 20000 > logs/qw_$n.log 2>&1
  rc=$?
  echo "$n d3 rc=$rc $(( $(date +%s) - start ))s $(head -n 1 logs/qw_$n.log)" >> logs/qw_summary.log
done
