#!/bin/bash
# Reach tests for the bottom-up DF chain in J(s): from EVERY ordering ending at b, can J-adding front moves
# make the front a vertex of a prescribed class?  (pgood mode 1, mask = bitmask of target vertices)
cd "$(dirname "$0")"
run(){ local name="$1" g="$2" b="$3" mask="$4"; echo "$name b=$b mask=$mask: $(echo $g | ./pgood 1 $b $mask | grep -v SUMMARY)"; }
# J(1,2,4,4): W1={0}, W2={1,2}, W3={3..6}, W4={7..10}
g=$(python3 gtools.py J 1 2 4 4); run "J(1,2,4,4) b in W1 -> W2" $g 0 $(( (1<<1)|(1<<2) ))
# J(1,3,4,4): W1={0}, W2={1,2,3}, W3={4..7}, W4={8..11}
g=$(python3 gtools.py J 1 3 4 4); run "J(1,3,4,4) b in W1 -> W2" $g 0 $(( (1<<1)|(1<<2)|(1<<3) ))
run "J(1,3,4,4) b in W2 -> W1" $g 1 $(( 1<<0 ))
# J(2,3,3,3): W1={0,1} W2={2,3,4} W3={5,6,7} W4={8,9,10}
g=$(python3 gtools.py J 2 3 3 3); run "J(2,3,3,3) b in W2 -> W1" $g 2 $(( 3 ))
run "J(2,3,3,3) b in W1 -> W2" $g 0 $(( (1<<2)|(1<<3)|(1<<4) ))
# J(1,2,3,3,3)?: W1={0} W2={1,2} W3={3,4,5} W4={6,7,8} W5={9,10,11}
g=$(python3 gtools.py J 1 2 3 3 3); run "J(1,2,3,3,3) b in W1 -> W2" $g 0 $(( 6 ))
run "J(1,2,3,3,3) b in W2 -> W1" $g 1 1
run "J(1,2,3,3,3) b in W3 -> W2" $g 3 6
