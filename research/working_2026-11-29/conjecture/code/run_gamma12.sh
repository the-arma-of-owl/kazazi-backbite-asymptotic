#!/bin/sh
cd "$(dirname "$0")"; mkdir -p ../logs/gamma12
for r in $(seq 0 399); do [ -s ../logs/gamma12/$r.txt ] && continue; geng -q -d6 12 $r/400 | ./gamma > ../logs/gamma12/$r.tmp && mv ../logs/gamma12/$r.tmp ../logs/gamma12/$r.txt; done
echo ALLDONE > ../logs/gamma12/done.txt
