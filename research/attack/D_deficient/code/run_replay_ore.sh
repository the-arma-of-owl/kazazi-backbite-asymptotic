#!/bin/sh
# usage: run_replay_ore.sh seed count nmin nmax certs log
cd /home/user/matematik/kazazi/attack/D_deficient/code
ORE=1 exec python3 dreplay.py "$1" "$2" "$3" "$4" "$5" > "$6" 2>&1
