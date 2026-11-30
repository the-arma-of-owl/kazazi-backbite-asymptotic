#!/bin/sh
cd /home/user/matematik/kazazi/attack/B_certificates/kd_release
python3 src/verify_cert.py certs/kd_certs.json.gz 1 univb nofinite > logs/verify_release.log 2>&1
python3 src/coverage_ku.py certs/kd_certs.json.gz > logs/coverage_release.log 2>&1
