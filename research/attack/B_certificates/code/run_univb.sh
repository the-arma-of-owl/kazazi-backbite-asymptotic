#!/bin/sh
# usage: run_univb.sh input output maxdepth log   (b universal in all models: KU worlds only)
cd /home/user/matematik/kazazi/attack/B_certificates/code/c
UNIVB=1 ROTB=1 exec ./cprove_univb "$1" "$2" "$3" 1 0 1 0 1 12 12 20000 > "$4" 2>&1
