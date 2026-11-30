#!/bin/sh
# usage: run_diag.sh input dsub topall log
cd /home/user/matematik/kazazi/attack/B_certificates/code/c
DIAG="$2" exec ./cprove_diag "$1" /dev/null 0 1 0 1 0 1 12 12 20000 "$3" > "$4" 2>&1
