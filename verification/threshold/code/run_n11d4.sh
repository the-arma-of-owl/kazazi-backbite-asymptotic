#!/bin/bash
# Exhaustive check: all graphs on 11 vertices with delta>=4 (geng res/mod 0..59 of 60), 6 workers.
cd "$(dirname "$0")/.."
seq 0 59 | xargs -P 6 -I{} sh -c 'geng -q -d4 11 {}/60 | ./code/rgc -b data/cbad_n11.txt > logs/n11d4/out_{}.txt 2> logs/n11d4/err_{}.txt'
echo DONE > logs/n11d4/DONE
