#!/bin/sh
cd /home/user/matematik/kazazi/attack/B_certificates/code
python3 replay.py ../certs/KU_merged_for_replay.json ku 6 10 25 6 3 > ../logs/replay_ku.log 2>&1
