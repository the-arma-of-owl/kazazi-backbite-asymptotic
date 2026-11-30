#!/bin/bash
# runs pgood (mode 0) on each (graph, anchor) line of data/blowjobs.txt, 4 in parallel
cd /home/user/matematik/kazazi/attack/C_asymptotic/code
run() { name="$1"; g="$2"; b="$3"; r=$(echo "$g" | ./pgood 0 "$b" 2>&1 | head -1); echo "$name b=$b :: $r"; }
export -f run
tr '\t' ' ' < ../data/blowjobs.txt | xargs -P 4 -L 1 bash -c 'run "$0" "$1" "$2"' > ../logs/blowjobs.log 2>&1
echo DONE >> ../logs/blowjobs.log
