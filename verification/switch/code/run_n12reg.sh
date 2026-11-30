#!/bin/sh
cd $HOME/matematik/kazazi/attack/G_switch
echo "== n=12 6-regular $(date)"
geng -q -d6 -D6 12 | ./code/hsw12 -m 40000000 > data/n12_reg6.txt 2> logs/n12_reg6.err
tail -1 data/n12_reg6.txt
echo "== n=12 delta>=6, 37 edges, part $1/$2 $(date)"
geng -q -d6 12 37:37 $1/$2 | ./code/hsw12 -m 40000000 > data/n12_e37_p$1.txt 2> logs/n12_e37_p$1.err
tail -1 data/n12_e37_p$1.txt
echo "== done $(date)"
