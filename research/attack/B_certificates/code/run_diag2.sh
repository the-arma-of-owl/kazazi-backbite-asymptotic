#!/bin/sh
cd /home/user/matematik/kazazi/attack/B_certificates/code/c
DMAXF=40 NONVAC=1 DIAG="$2" exec ./cprove_diag "$1" /dev/null 0 1 0 1 0 1 12 12 20000 "$3" > "$4" 2>&1
