#!/bin/sh
# usage: run_pw_ore.sh seed K lo hi certs log inflate(0/1)
cd /home/user/matematik/kazazi/attack/D_deficient/code
ORE=1 INFLATE=$7 exec python3 dreplay_pw.py "$1" "$2" ../data/dworlds_sdb_n19.pkl "$5" "$3" "$4" > "$6" 2>&1
