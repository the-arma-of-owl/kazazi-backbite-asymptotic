#!/bin/bash
# All graphs on 11 vertices with delta exactly 3 (geng -d3, filter -e 3), 1 worker, 1000 shards.
cd "$(dirname "$0")/.."
for i in $(seq 0 999); do [ -f logs/n11d3/err_$i.txt ] && grep -q SUMMARY logs/n11d3/err_$i.txt && continue; echo $i; done | \
  xargs -P 1 -I{} sh -c 'geng -q -d3 11 {}/1000 | ./code/rgc -e 3 -s -L 3000 -b data/cbad_n11.txt > logs/n11d3/out_{}.txt 2> logs/n11d3/err_{}.txt'
echo DONE > logs/n11d3/DONE
