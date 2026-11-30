#!/bin/bash
# run_types.sh n d [check]: non-1-tough type enumeration for graphs on n vertices with delta>=d.
# For every type (s; sizes) from types.py:
#   s=1 : cut vertex. For each component size c, enumerate X on c+1 vertices with anchor b such that
#         all non-anchor vertices have degree >= d (anchgen.py), and check R(X + pendant at b) = R_b(X).
#   s>=2: toughgen.py (S clique, all connected component graphs, all attachments with degree >= d),
#         canonical labelling (labelg) and dedup, then exact R(G) with rgx (full BFS).
# With 3rd arg "check", the rgx step is skipped when data/tough$n/t_<type>.err already exists.
cd "$(dirname "$0")/.."
set -o pipefail
n=$1; d=$2; mode=$3; out=data/tough$n; mkdir -p $out logs
log=logs/types_n${n}_d${d}.log; : > $log
python3 -I code/nttypes.py $n $d | while read -r s rest; do
  name="${s}_$(echo $rest | tr ' ' '_')"
  if [ "$s" = 1 ]; then
    for c in $rest; do k=$((c+1));
      r=$(python3 code/anchgen.py $k $d | ./code/rgx -m comp 2>&1 | tail -1) || { echo "GENERATION FAILED (anchgen $k $d)" >> $log; exit 1; }
      echo "type s=1 sizes=($rest) anchored X on $k vertices (non-anchor degree >= $d): $r" >> $log
    done
  else
    f=$out/t_$name.g6
    python3 code/toughgen.py $n $d $s $rest | labelg -q 2>/dev/null | sort -u > $f.new || { echo "GENERATION FAILED ($name)" >> $log; rm -f $f.new; exit 1; }
    if [ -s $f ] && cmp -s $f $f.new; then same=identical; rm -f $f.new
    elif [ -s $f ]; then echo "LIST DIFFERS from saved $f (kept saved list, new one in $f.new)" >> $log; same=DIFFERENT; f=$f.new
    else same=new; mv $f.new $f; fi
    if [ "$mode" = check ] && [ -f $out/t_$name.err ]; then r="$(cat $out/t_$name.err) (previous run)"
    else ./code/rgx -m comp < $f > $out/t_$name.out 2> $out/t_$name.err; r=$(cat $out/t_$name.err); fi
    echo "type s=$s sizes=($rest): $(wc -l < $f) graphs [list $same]: $r" >> $log
  fi
done
cat $log
