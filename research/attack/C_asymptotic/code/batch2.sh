#!/bin/bash
# anchored goodness survey 2 (cycle blow-ups, equal-size J, J+b)
cd "$(dirname "$0")"
run(){ local name="$1"; local g="$2"; local out; out=$(echo "$g" | ./pgood 0 $3); local good=$(echo "$out" | grep -c GOOD); local bad=$(echo "$out" | grep BAD | cut -d' ' -f1 | tr '\n' ' '); echo "$name $g good=$good bad=[$bad]"; }
cyc(){ local k=$1; local e=""; for ((i=0;i<k;i++)); do e="$e $i-$(( (i+1)%k ))"; done; echo "$e"; }
for t in 2; do for k in 5 6; do s=""; for ((i=0;i<k;i++)); do s="$s $t"; done; run "C${k}[$t]" "$(python3 gtools.py blow $s -- $(cyc $k))"; done; done
run "C4[3]=K66" "$(python3 gtools.py blow 3 3 3 3 -- $(cyc 4))"
run "C5[2]+tri" "$(python3 gtools.py blow 2 2 2 2 2 -- $(cyc 5) 0-2)"
run "C6[2]+tri" "$(python3 gtools.py blow 2 2 2 2 2 2 -- $(cyc 6) 0-2)"
run "C4[2]+tri" "$(python3 gtools.py blow 2 2 2 2 -- $(cyc 4) 0-2)"
for s in "2 2 2 2" "2 2 2 2 2" "1 1 1 1 1" "1 1 1 1 1 1" "1 2 2 2 2" "1 2 3 3 3" "1 2 2 2 2 2" "2 3 3 3 3"; do run "J($s)" "$(python3 gtools.py J $s)"; done
# J(s)+b joined to listed classes (b is the last vertex); test only b
for spec in "1 2 3 3 -- 2 3" "1 2 3 3 -- 1 2 3" "1 2 3 3 -- 0 2" "1 2 3 3 -- 3" "1 2 3 3 -- 1 3" "1 2 3 3 -- 0 1" "2 3 3 -- 0 1" "2 3 3 -- 1 2" "1 2 2 2 -- 1 3" "1 2 2 2 -- 0 2"; do
  g=$(python3 gtools.py Jb $spec); nn=$(python3 -c "import sys; s='$spec'.split('--')[0].split(); print(sum(map(int,s)))"); run "J+b($spec)" "$g" "$nn"; done
