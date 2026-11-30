#!/bin/sh
# usage: run_odd11.sh K  (shard K of 2): endpoint lemma, Gamma_odd, NW, clean-vertex universality at m=11
cd "$(dirname "$0")"
geng -q -d5 11 $1/2 | ./oddcheck > ../logs/odd11_$1.log 2>&1
echo DONE >> ../logs/odd11_$1.log
