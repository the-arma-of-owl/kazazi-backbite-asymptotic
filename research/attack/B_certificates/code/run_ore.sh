#!/bin/sh
# usage: run_ore.sh input output maxdepth log   (Ore split rule, universal anchor, Rot_b, no finite leaves, no SI)
cd /home/user/matematik/kazazi/attack/B_certificates/code/c
UNIVB=1 ROTB=1 ORE=1 exec ./cprove_oremode "$1" "$2" "$3" 1 0 1 0 1 12 0 20000 > "$4" 2>&1
