#!/bin/sh
B=/home/user/matematik/kazazi/attack/B_certificates
S=/tmp/claude-1000/-home-user/1db30d0e-7ff9-42a8-9b0a-f3687adefb44/scratchpad
zcat $B/ore_release/certs/ore_certs.json.gz > $S/ore_plain.json
cd $B/code && python3 replay.py $S/ore_plain.json kuore "$1" "$2" "$3" "$4" "$5" > "$6" 2>&1
