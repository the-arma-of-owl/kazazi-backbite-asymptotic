#!/bin/bash
# Exhaustive check: all graphs on 12 vertices with delta>=5 (geng res/mod over 2000 shards), 6 workers.
# rgc: P_12^2 containment (forcing, Kazazi) -> connected; else Hamiltonian-cycle pruning with the exact
# bad-ordering set of C_12 (3240 classes); else full BFS. DISC graphs re-verified by full decomposition.
cd "$(dirname "$0")/.."
for i in $(seq 0 1999); do [ -f logs/n12d5/err_$i.txt ] && grep -q SUMMARY logs/n12d5/err_$i.txt && continue; echo $i; done | \
  xargs -P 5 -I{} sh -c 'geng -q -d5 12 {}/2000 | ./code/rgc -s -L 3000 -b data/cbad_n12.txt > logs/n12d5/out_{}.txt 2> logs/n12d5/err_{}.txt'
echo DONE > logs/n12d5/DONE
