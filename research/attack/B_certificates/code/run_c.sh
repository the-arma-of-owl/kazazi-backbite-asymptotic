#!/bin/sh
# usage: run_c.sh input output maxdepth kstep si bfmax log
cd /home/user/matematik/kazazi/attack/B_certificates/code/c
exec ./cprove "$1" "$2" "$3" "$4" "$5" 1 0 1 "$6" 12 20000 > "$7" 2>&1
