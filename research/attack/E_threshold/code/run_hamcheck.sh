#!/bin/bash
# Independent sparse cross-checks of h(n) (max delta of Hamiltonian graphs with disconnected R):
# all graphs in the class are checked exactly; every disconnected one is tested for Hamiltonicity.
cd "$(dirname "$0")/.."
run(){ # n d e1 e2 tag
  geng -q -d$2 $1 $3:$4 | ./code/rgc -s -L 3000 -b data/cbad_n$1.txt > logs/hamcheck/$5.out 2> logs/hamcheck/$5.err
  awk '{print $1}' logs/hamcheck/$5.out | ./code/nonham > logs/hamcheck/$5.nonham 2>/dev/null
  echo "$5: $(cat logs/hamcheck/$5.err) ; disconnected=$(grep -c DISC logs/hamcheck/$5.out) nonHamiltonian_among_them=$(wc -l < logs/hamcheck/$5.nonham)" >> logs/hamcheck/summary.txt
}
: > logs/hamcheck/summary.txt
run 12 3 18 22 n12_d3_e18-22 &
run 13 3 20 22 n13_d3_e20-22 &
run 14 4 28 28 n14_d4_e28 &
wait
echo DONE >> logs/hamcheck/summary.txt
