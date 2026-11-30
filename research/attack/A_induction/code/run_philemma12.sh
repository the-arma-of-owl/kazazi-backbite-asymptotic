#!/bin/sh
# usage: run_philemma12.sh K  (shard K of 4)
cd "$(dirname "$0")"
geng -q -d6 12 $1/4 | ./philemma -f -d ../data/m12_closure_incomplete_$1.g6 > ../logs/philemma12_$1.log 2>&1
echo DONE >> ../logs/philemma12_$1.log
