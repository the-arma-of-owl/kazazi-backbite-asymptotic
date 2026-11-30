#!/bin/sh
# lane_world4.sh <list of q worlds> <timeout>: unrefined q worlds, full RL steps, depth 4
cd /home/user/matematik/kazazi/attack/CL3/klb
for w in $(cat $1); do
  start=$(date +%s)
  timeout $2 ./code/cprove4b data/q_a2o/$w.txt certs/w4m_$w.json 4 1 0 1 0 1 12 12 20000 > logs/w4m_$w.log 2>&1
  rc=$?
  echo "$w d4 rc=$rc $(( $(date +%s) - start ))s $(head -n 1 logs/w4m_$w.log)" >> logs/w4m_summary.log
done
