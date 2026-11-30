#!/bin/sh
cd /home/user/matematik/kazazi/attack/B_certificates/code
python3 mutate_ore.py "$1" ../kd_release/certs/kd_certs.json.gz /tmp/claude-1000/-home-user/1db30d0e-7ff9-42a8-9b0a-f3687adefb44/scratchpad/mutore.json > "$2" 2>&1
