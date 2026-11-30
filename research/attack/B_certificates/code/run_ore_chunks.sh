#!/bin/sh
# usage: run_ore_chunks.sh input tag maxdepth chunk_lines
# Ore combined split rule, universal anchor, Rot_b, no finite leaves, no SI; one fresh prover process per chunk.
B=/home/user/matematik/kazazi/attack/B_certificates
in=$1; tag=$2; d=$3; cl=${4:-100}
dir=$B/data/chunks_$tag; mkdir -p $dir; rm -f $dir/c_*
split -l $cl -d -a 3 "$in" $dir/c_
cd $B/code/c
for f in $dir/c_*; do
  k=$(basename $f)
  UNIVB=1 ROTB=1 ORE=1 ./cprove_oremode2 "$f" "$B/certs/${tag}_$k.json" "$d" 1 0 1 0 1 12 0 20000 > "$B/logs/${tag}_$k.log" 2>&1
  echo "$k exit $? $(grep SUMMARY $B/logs/${tag}_$k.log)" >> "$B/logs/${tag}_summary.log"
done
