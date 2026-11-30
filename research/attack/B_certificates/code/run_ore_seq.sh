#!/bin/sh
# usage: run_ore_seq.sh input tag depth1 depth2 ...   (Ore combined split rule; runs each depth in turn)
B=/home/user/matematik/kazazi/attack/B_certificates
in=$1; tag=$2; shift 2
cd $B/code/c
for d in "$@"; do
  UNIVB=1 ROTB=1 ORE=1 ./cprove_oremode "$in" "$B/certs/${tag}_d$d.json" "$d" 1 0 1 0 1 12 0 20000 > "$B/logs/${tag}_d$d.log" 2>&1
done
