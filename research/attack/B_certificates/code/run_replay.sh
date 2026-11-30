#!/bin/sh
cd /home/user/matematik/kazazi/attack/B_certificates/code
python3 replay.py ../certs/KLb_c_d3_0_140.json klb 6 10 30 6 1 > ../logs/replay_klb_0_140.log 2>&1
