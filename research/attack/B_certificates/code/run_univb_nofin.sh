#!/bin/sh
# usage: run_univb_nofin.sh input output maxdepth log   (UNIVB + Rot_b, no finite leaves, no SI)
cd /home/user/matematik/kazazi/attack/B_certificates/code/c
UNIVB=1 ROTB=1 exec ./cprove_univb "$1" "$2" "$3" 1 0 1 0 1 12 0 20000 > "$4" 2>&1
