#!/bin/sh
cd /home/user/matematik/kazazi/attack/B_certificates/code
for f in KU_rotb_d2_p0 KU_rotb_d2_p1; do echo "== $f"; python3 verify_cert.py ../certs/$f.json 1 rotb 2>&1 | tail -1; done > ../logs/verify_ku_rotb.log 2>&1
for f in KU_univb_d2_extra_p0 KU_univb_d2_fails_p0; do echo "== $f"; python3 verify_cert.py ../certs/$f.json 1 univb 2>&1 | tail -1; done > ../logs/verify_ku_univb_a.log 2>&1
