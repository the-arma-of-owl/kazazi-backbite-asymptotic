#!/bin/sh
cd "$(dirname "$0")"; L=../logs
echo "== n11 unpruned cross-check shard 0/2000 $(date)" > $L/extra.log
geng -q -d6 11 0/2000 | ./rbconn -x | tail -1 >> $L/extra.log
geng -q -d6 11 0/2000 | ./rbconn | tail -1 >> $L/extra.log
for n in 13 14; do
  echo "== planted n=$n $(date)" >> $L/extra.log
  python3 planted.py $n 300 $n > ../data/planted_n$n.txt
  ./rbconn -x -m 5000000 < ../data/planted_n$n.txt >> $L/extra.log 2>&1
done
echo "== lsearch n=13 $(date)" >> $L/extra.log
for s in 1 2; do ./lsearch 13 120 $s 3000000 30 >> $L/extra.log; done
echo "ALLDONE $(date)" >> $L/extra.log
