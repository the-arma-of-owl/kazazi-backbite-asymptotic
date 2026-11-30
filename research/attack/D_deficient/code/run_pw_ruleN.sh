#!/bin/sh
# usage: run_pw_ruleN.sh seed K inflate log
cd /home/user/matematik/kazazi/attack/D_deficient/code
ORE=1 INFLATE=$3 exec python3 dreplay_pw.py "$1" "$2" ../data/dworlds_sdb_n19.pkl ../data/ore_release/ruleN_root.json 0 100000 > "$4" 2>&1
