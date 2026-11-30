#!/bin/bash
cd /home/user/matematik/kazazi/attack/C_asymptotic/code
geng -q -c -d5 9 | ./gbl 36 1 > ../logs/gbl_r9.log 2> ../logs/gbl_r9.err &
geng -q -c -d6 10 | ./gbl 30 1 > ../logs/gbl_r10.log 2> ../logs/gbl_r10.err &
wait
