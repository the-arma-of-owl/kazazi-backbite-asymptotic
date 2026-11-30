#!/bin/sh
# usage: run_n12.sh reg | e37 i k
cd /home/user/matematik/kazazi/attack/G_switch
if [ "$1" = reg ]; then
  echo "== n=12 6-regular $(date)"
  geng -q -d6 -D6 12 | ./code/hsw12 -m 40000000 > data/n12_reg6.txt 2> logs/n12_reg6.err
  tail -1 data/n12_reg6.txt
else
  echo "== n=12 delta>=6, 37 edges, part $2/$3 $(date)"
  geng -q -d6 12 37:37 $2/$3 | ./code/hsw12 -m 40000000 > data/n12_e37_p$2.txt 2> logs/n12_e37_p$2.err
  tail -1 data/n12_e37_p$2.txt
fi
echo "== done $(date)"
