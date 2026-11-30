#!/bin/sh
cd /home/user/matematik/kazazi/attack/G_switch
for cfg in "16 0.5 0 1" "16 0.5 0 2" "20 0.5 0 3" "20 0.5 0 4" "20 0.5 1 5" "24 0.5 0 6" "24 0.5 1 7" "30 0.5 0 8" "30 0.5 1 9" "30 0.55 2 10" "40 0.5 1 11" "40 0.55 2 12"; do
  set -- $cfg
  echo "== advsearch n=$1 p=$2 c=$3 seed=$4 $(date)"
  timeout 1500 ./code/advsearch $1 $2 $3 $4 20000 | grep -v "^[0-9]*:" | tail -8
done
echo "== done $(date)"
