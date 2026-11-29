#!/bin/sh
# usage: run_rb11.sh K : shard K of 4 of geng -d5 11 (odd order, delta>=(m-1)/2), R_b components, pruned
cd "$(dirname "$0")"
geng -q -d5 11 $1/4 | ./rbcomp -v > ../logs/rb11_d5_$1.log 2>&1
echo DONE >> ../logs/rb11_d5_$1.log
