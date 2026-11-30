#!/bin/sh
# usage: run_ore_one.sh input output depth ally bfmax hints(0/1) log
B=/home/user/matematik/kazazi/attack/B_certificates
cd $B/code/c
if [ "$6" = "1" ]; then export HINTS=$B/data/ore_hints.txt; fi
UNIVB=1 ROTB=1 ORE=1 exec ./cprove_oremode3 "$1" "$2" "$3" 1 0 1 "$4" 1 "$5" 0 20000 > "$7" 2>&1
