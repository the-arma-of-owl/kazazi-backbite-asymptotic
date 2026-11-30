#!/bin/sh
cd /home/user/matematik/kazazi/attack/B_certificates/kd_release
python3 -c "
import json, gzip
d = json.load(gzip.open('certs/kd_certs.json.gz', 'rt'))
json.dump(d, open('/tmp/claude-1000/-home-user/1db30d0e-7ff9-42a8-9b0a-f3687adefb44/scratchpad/kd_certs_plain.json', 'w'))
"
cd src && python3 replay.py /tmp/claude-1000/-home-user/1db30d0e-7ff9-42a8-9b0a-f3687adefb44/scratchpad/kd_certs_plain.json ku 6 10 40 8 11 > ../logs/replay_release.log 2>&1
