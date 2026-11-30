#!/bin/sh
# usage: run_ore_each.sh input tag maxdepth timeout_seconds
# one prover process per world (fresh memo), with a per-world time limit; outputs certs/<tag>/w_NNNN.json
B=/home/user/matematik/kazazi/attack/B_certificates
in=$1; tag=$2; d=$3; T=$4
dir=$B/data/each_$tag; mkdir -p $dir $B/certs/$tag; rm -f $dir/w_*
split -l 1 -d -a 4 "$in" $dir/w_
cd $B/code/c
for f in $dir/w_*; do
  k=$(basename $f)
  timeout $T env UNIVB=1 ROTB=1 ORE=1 ./cprove_oremode2 "$f" "$B/certs/$tag/$k.json" "$d" 1 0 1 0 1 12 0 20000 > "$B/logs/each_${tag}_$k.log" 2>&1
  rc=$?
  echo "$k rc $rc $(grep -o 'PROVED depth [0-9]*\|FAIL' $B/logs/each_${tag}_$k.log | head -1)" >> "$B/logs/${tag}_summary.log"
done
