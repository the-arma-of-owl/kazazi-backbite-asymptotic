#!/bin/bash
# anchored goodness survey 1 (n <= 12)
cd "$(dirname "$0")"
run(){ local name="$1"; local g="$2"; local out; out=$(echo "$g" | ./pgood 0); local good=$(echo "$out" | grep -c GOOD); local bad=$(echo "$out" | grep BAD | cut -d' ' -f1 | tr '\n' ' '); echo "$name $g good=$good bad=[$bad]"; }
for s in "1 1 1" "1 2 2" "2 2 2" "1 1 2" "2 2 3" "1 3 3" "2 3 3" "3 3 3" "2 2 4" "1 4 4" "3 3 4" "2 4 4" "3 4 4" "1 1 3" "1 2 3" "2 3 4"; do run "K($s)" "$(python3 gtools.py Kmulti $s)"; done
for s in "2 2" "3 3" "4 4" "5 5" "2 3" "3 4" "4 5" "5 6"; do run "Kbip($s)" "$(python3 gtools.py Kmulti $s)"; done
for s in "1 1 2 2" "1 2 2 2" "2 2 3 3" "1 2 3 4" "1 3 3 3" "2 3 3 3" "1 1 2 3 3" "1 2 2 3 3" "1 2 3 3" "2 3 3 2" "1 2 3 3 1" "1 3 4 4" "1 2 4 4" "2 2 2 2" "1 1 1 1" "1 1 1 1 1" "1 2 2 3" "2 2 3 4"; do run "J($s)" "$(python3 gtools.py J $s)"; done
for n in 7 8 9 10 11 12; do run "C$n(1,3)" "$(python3 gtools.py circ $n 1 3)"; run "C$n(1,2)" "$(python3 gtools.py circ $n 1 2)"; done
