#!/bin/sh
# usage: run_replay.sh seed count nmin nmax log
cd /home/user/matematik/kazazi/attack/D_deficient/code
exec python3 dreplay.py "$1" "$2" "$3" "$4" ../data/certcopy/*.json > "$5" 2>&1
