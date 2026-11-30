#!/bin/sh
# usage: run_rotb_each.sh dir_with_single_world_files maxdepth tag
# runs each world in a fresh prover process (the memo is per process), sequentially
B=/home/user/matematik/kazazi/attack/B_certificates
cd $B/code/c
for f in "$1"/w*.txt; do
  w=$(basename "$f" .txt)
  ROTB=1 ./cprove_rotb "$f" "$B/certs/${3}_$w.json" "$2" 1 0 1 0 1 12 12 20000 > "$B/logs/${3}_$w.log" 2>&1
  echo "$w exit $?" >> "$B/logs/${3}_summary.log"
done
