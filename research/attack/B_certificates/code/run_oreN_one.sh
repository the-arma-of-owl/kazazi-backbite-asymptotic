#!/bin/sh
# usage: run_oreN_one.sh input tag  -- Ore rule S_O + Rule N (NAMING=1), hints, depth 2..5 in turn until proved
B=/home/user/matematik/kazazi/attack/B_certificates
cd $B/code/c
for d in 2 3 4 5; do
  HINTS=$B/data/ore_hints.txt NAMING=1 UNIVB=1 ROTB=1 ORE=1 ./cprove_oremodeN "$1" "$B/certs/${2}_d$d.json" $d 1 0 1 0 1 12 0 20000 > "$B/logs/${2}_d$d.log" 2>&1
  grep -q PROVED "$B/logs/${2}_d$d.log" && break
done
