#!/bin/sh
# CL test: block swap (L2 #29) and double reversal (L2 #28) without Rot_b, depth 3 then 4 (no SI)
B=/home/user/matematik/kazazi/attack/B_certificates
cd $B/code/c
for w in blockswap_w29 doublerev_w28; do
  for d in 3 4; do
    timeout 1500 ./cprove $B/data/$w.txt $B/certs/CL_${w}_d$d.json $d 1 0 1 0 1 12 12 20000 > $B/logs/CL_${w}_d$d.log 2>&1
    echo "$w depth $d exit $?" >> $B/logs/CL_test_summary.log
  done
done
