#!/bin/sh
# usage: run_klb2.sh queue_dir claims_dir out_dir depth timeout_s
# Same prover call as B's run_klb_queue.sh (cprove_rotb, Rot_b = CL), separate claims/outputs.
Q=$1; CL=$2; O=$3; d=$4; T=$5
B=$HOME/matematik/kazazi/attack/B_certificates
mkdir -p "$CL" "$O/certs" "$O/logs"
cd "$B/code/c" || exit 1
while :; do
  got=""
  for f in $(ls "$Q" | grep '^w_' | sort); do
    if mkdir "$CL/$f" 2>/dev/null; then got=$f; break; fi
  done
  [ -z "$got" ] && break
  s=$(date +%s)
  timeout "$T" env ROTB=1 ./cprove_rotb "$Q/$got" "$O/certs/$got.d$d.json" "$d" 1 0 1 0 1 12 12 20000 > "$O/logs/$got.d$d.log" 2>&1
  rc=$?
  echo "$got d$d rc=$rc $(( $(date +%s) - s ))s $(grep -o 'PROVED depth [0-9]*\|FAIL[A-Za-z ]*' "$O/logs/$got.d$d.log" | head -1)" >> "$O/summary.log"
done
