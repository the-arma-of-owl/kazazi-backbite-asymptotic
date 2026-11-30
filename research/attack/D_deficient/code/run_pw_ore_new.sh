#!/bin/sh
# usage: run_pw_ore_new.sh seed K inflate log
cd /home/user/matematik/kazazi/attack/D_deficient/code
ORE=1 INFLATE=$3 ONLYNEW=../data/ore_release/ore_certs_partial.json exec python3 dreplay_pw.py "$1" "$2" ../data/dworlds_sdb_n19.pkl ../data/ore_release/ore_certs_final.json 0 100000 > "$4" 2>&1
