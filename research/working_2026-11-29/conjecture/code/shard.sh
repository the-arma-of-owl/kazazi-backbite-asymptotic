#!/bin/sh
# usage: shard.sh N D MOD TAG [rbconn args]   runs MOD shards in parallel (<=8 cores)
N=$1; D=$2; MOD=$3; TAG=$4; shift 4
cd "$(dirname "$0")"; L=../logs/$TAG; mkdir -p $L
for r in $(seq 0 $((MOD-1))); do
  ( geng -q -d$D $N $r/$MOD | ./rbconn "$@" > $L/out_$r.txt 2> $L/err_$r.txt ) &
done
wait; echo "ALLDONE $(date)" > $L/done.txt
