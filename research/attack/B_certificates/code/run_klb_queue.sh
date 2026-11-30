#!/bin/sh
# usage: run_klb_queue.sh queue_dir tag maxdepth timeout_seconds
# KL_b worlds with Rot_b (CL assumed), Dirac calculus with finite leaves FE(r<=12); shared queue, one process per world.
B=/home/user/matematik/kazazi/attack/B_certificates
Q=$1; tag=$2; d=$3; T=$4
mkdir -p $Q/claims $B/certs/$tag
cd $B/code/c
while :; do
  got=""
  for f in $(ls $Q | grep '^w_' | sort); do
    if mkdir $Q/claims/$f 2>/dev/null; then got=$f; break; fi
  done
  [ -z "$got" ] && break
  timeout $T env ROTB=1 ./cprove_rotb "$Q/$got" "$B/certs/$tag/$got.json" "$d" 1 0 1 0 1 12 12 20000 > "$B/logs/q_${tag}_$got.log" 2>&1
  rc=$?
  echo "$got rc $rc $(grep -o 'PROVED depth [0-9]*\|FAIL' $B/logs/q_${tag}_$got.log | head -1)" >> "$B/logs/${tag}_summary.log"
done
