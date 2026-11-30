#!/bin/sh
# usage: run_ore_queue.sh queue_dir tag maxdepth timeout_seconds
# Shared work queue: several workers claim single-world files atomically (mkdir) until none is left.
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
  HINTS=$B/data/ore_hints.txt timeout $T env UNIVB=1 ROTB=1 ORE=1 ./cprove_oremode3 "$Q/$got" "$B/certs/$tag/$got.json" "$d" 1 0 1 0 1 12 0 20000 > "$B/logs/q_${tag}_$got.log" 2>&1
  rc=$?
  echo "$got rc $rc $(grep -o 'PROVED depth [0-9]*\|FAIL' $B/logs/q_${tag}_$got.log | head -1)" >> "$B/logs/${tag}_summary.log"
done
