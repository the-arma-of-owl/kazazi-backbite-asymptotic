#!/bin/sh
cd /home/user/matematik/kazazi/attack/B_certificates/code
geng -q -c -d5 9 | ./klbtest -b > ../logs/klbtest_n9_b.log 2>&1
geng -q -c -d5 9 | ./klbtest > ../logs/klbtest_n9_all.log 2>&1
