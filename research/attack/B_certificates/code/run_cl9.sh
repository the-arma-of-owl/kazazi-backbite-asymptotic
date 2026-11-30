#!/bin/sh
cd /home/user/matematik/kazazi/attack/B_certificates/code
geng -q -c -d5 9 | python3 cyclelemma_test.py 300 > ../logs/cyclelemma_n9.log 2>&1
python3 gengraphs.py rand 10 300 5 | python3 cyclelemma_test.py 200 > ../logs/cyclelemma_n10r.log 2>&1
python3 gengraphs.py rand 12 200 6 | python3 cyclelemma_test.py 100 > ../logs/cyclelemma_n12r.log 2>&1
