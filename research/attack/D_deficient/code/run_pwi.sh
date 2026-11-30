#!/bin/sh
# usage: run_pwi.sh seed K lo hi log   (segments inflated)
cd /home/user/matematik/kazazi/attack/D_deficient/code
INFLATE=1 exec python3 dreplay_pw.py "$1" "$2" ../data/dworlds_sdb_n19.pkl ../data/release/kd_certs.json "$3" "$4" > "$5" 2>&1
