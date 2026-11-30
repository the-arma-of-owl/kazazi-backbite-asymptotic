#!/bin/sh
# usage: run_univb_var.sh input output maxdepth ally bfmax log
cd /home/user/matematik/kazazi/attack/B_certificates/code/c
UNIVB=1 ROTB=1 exec ./cprove_univb "$1" "$2" "$3" 1 0 1 "$4" 1 "$5" 0 20000 > "$6" 2>&1
