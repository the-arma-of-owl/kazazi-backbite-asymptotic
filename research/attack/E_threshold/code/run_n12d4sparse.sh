#!/bin/bash
# Independent cross-check (no Jung): all graphs on 12 vertices with delta>=4 and 24..28 edges.
cd "$(dirname "$0")/.."
for e in 24 25 26 27 28; do for r in 0 1; do echo "$e $r"; done; done | xargs -P 2 -L 1 sh -c 'geng -q -d4 12 $0:$0 $1/2 | ./code/rgc -s -L 3000 -b data/cbad_n12.txt > logs/n12d4sparse/out_$0_$1.txt 2> logs/n12d4sparse/err_$0_$1.txt'
echo DONE > logs/n12d4sparse/DONE
