#!/bin/sh
# fixed-endpoint forcing of skeletons at n=11,12
cd "$(dirname "$0")"
for nn in 11 12; do for s in sq sqc c13 d13 prism ladder; do
  [ $s = ladder -o $s = prism ] && [ $((nn%2)) = 1 ] && continue
  case $s in sqc|c13|prism) arg=0;; *) arg=-1;; esac
  echo "== $s n=$nn (b-arg $arg)"; t0=$(date +%s)
  python3 g6util.py $s $nn | ./bforce $arg
  echo "time $(( $(date +%s)-t0 ))s"
done; done
echo DONE
