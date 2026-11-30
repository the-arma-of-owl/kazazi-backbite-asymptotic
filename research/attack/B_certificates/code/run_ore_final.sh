#!/bin/sh
# Final KD-Ore pipeline: assemble, check (Ore rule, no finite leaves), coverage, replay on random Ore graphs, mutations.
B=/home/user/matematik/kazazi/attack/B_certificates
S=/tmp/claude-1000/-home-user/1db30d0e-7ff9-42a8-9b0a-f3687adefb44/scratchpad
cd $B && python3 code/assemble_ore.py > $B/ore_release/logs/assemble.log 2>&1
cp $B/code/verify_cert_ore.py $B/code/replay.py $B/code/mutate_ore.py $B/ore_release/src/
cp $B/code/c/cprove_ore.c $B/ore_release/src/cprove_ore.c
cd $B/ore_release
python3 src/verify_cert_ore.py certs/ore_certs.json.gz 1 univb nofinite ore > logs/verify_ore.log 2>&1
python3 src/coverage_ku.py certs/ore_certs.json.gz > logs/coverage_ore.log 2>&1
zcat certs/ore_certs.json.gz > $S/ore_final.json
cd src && python3 replay.py $S/ore_final.json kuore 5 10 40 8 31 > ../logs/replay_ore.log 2>&1
python3 mutate_ore.py $S/ore_final.json ../../kd_release/certs/kd_certs.json.gz $S/mutore_final.json > ../logs/mutation_ore.log 2>&1
cd .. && sha256sum certs/ore_certs.json.gz data/ku_worlds.txt src/*.py src/*.c ORE_PROOF.md README.md > SHA256SUMS
