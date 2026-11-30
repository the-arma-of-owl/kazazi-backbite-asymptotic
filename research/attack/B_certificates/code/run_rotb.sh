#!/bin/sh
# usage: run_rotb.sh input output maxdepth log
cd /home/user/matematik/kazazi/attack/B_certificates/code/c
ROTB=1 exec ./cprove_rotb "$1" "$2" "$3" 1 0 1 0 1 12 12 20000 > "$4" 2>&1
