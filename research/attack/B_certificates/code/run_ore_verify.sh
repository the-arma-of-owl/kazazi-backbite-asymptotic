#!/bin/sh
B=/home/user/matematik/kazazi/attack/B_certificates
cd $B && python3 code/assemble_ore.py > $B/ore_release/logs/assemble.log 2>&1
cp $B/code/verify_cert_ore.py $B/ore_release/src/
cd $B/ore_release
python3 src/verify_cert_ore.py certs/ore_certs.json.gz 1 univb nofinite ore > logs/verify_ore.log 2>&1
python3 src/coverage_ku.py certs/ore_certs.json.gz > logs/coverage_ore.log 2>&1
