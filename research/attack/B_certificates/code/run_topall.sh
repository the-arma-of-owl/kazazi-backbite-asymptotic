#!/bin/sh
# usage: run_topall.sh input output depth kstep si bfmax log
cd /home/user/matematik/kazazi/attack/B_certificates/code/c
exec ./cprove_topall "$1" "$2" "$3" "$4" "$5" 1 0 1 "$6" 12 20000 1 > "$7" 2>&1
