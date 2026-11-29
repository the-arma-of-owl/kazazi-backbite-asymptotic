#!/bin/sh
# usage: shardq.sh N D MOD TAG [rbconn args] ; runs MOD geng shards through 8 workers
N=$1; D=$2; MOD=$3; TAG=$4; shift 4
cd "$(dirname "$0")"; L=../logs/$TAG; mkdir -p $L/out
echo "start $(date)" > $L/start.txt
seq 0 $((MOD-1)) | xargs -P8 -I{} sh -c "[ -s $L/out/{}.txt ] && grep -q SUMMARY $L/out/{}.txt || (geng -q -d$D $N {}/$MOD | ./rbconn $* > $L/out/{}.tmp && mv $L/out/{}.tmp $L/out/{}.txt)"
echo "ALLDONE $(date)" > $L/done.txt
