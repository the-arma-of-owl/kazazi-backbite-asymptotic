#!/bin/sh
# final KD-Ore audit run on B's completed ore_certs.json.gz (snapshot first)
D=/home/user/matematik/kazazi/attack/D_deficient
cd $D/data/ore_release
cp /home/user/matematik/kazazi/attack/B_certificates/ore_release/certs/ore_certs.json.gz ore_certs_final.json.gz
cp /home/user/matematik/kazazi/attack/B_certificates/ore_release/data/ku_worlds.txt ku_worlds_ore.txt
zcat ore_certs_final.json.gz > ore_certs_final.json
sha256sum ore_certs_final.json.gz ore_certs_final.json ku_worlds_ore.txt > SHA256SUMS
cd $D/code
SYMDIFF=1 BMATCH=1 python3 dworlds.py compare ../data/dworlds_sdb_n19.pkl ../data/ore_release/ku_worlds_ore.txt > ../logs/ore_worlds_compare.log 2>&1
python3 dcheck.py --univb --ore ../data/ore_release/ore_certs_final.json > ../logs/ore_dcheck.log 2>&1
python3 dcover.py --nofinite --ore ../data/ore_release/ore_certs_final.json > ../logs/ore_dcover.log 2>&1
python3 dmutate_ore.py ../data/ore_release/ore_certs_final.json 9 600 > ../logs/ore_mutate.log 2>&1
python3 dcheck.py --univb ../data/ore_release/ore_certs_final.json > ../logs/ore_certs_in_kd_mode.log 2>&1
echo DONE > ../logs/ore_final.done
