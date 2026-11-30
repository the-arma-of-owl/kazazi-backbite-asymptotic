#!/bin/sh
cd /home/user/matematik/kazazi/attack/G_switch
echo "== ldist n=10 delta>=5 edges 25..28 $(date)"
geng -q -d5 10 25:28 | ./code/ldist 1 > data/ldist10_e25_28.txt
tail -1 data/ldist10_e25_28.txt
echo "== ldist n=10 delta>=5 edges 29..30 $(date)"
geng -q -d5 10 29:30 | ./code/ldist 1 > data/ldist10_e29_30.txt
tail -1 data/ldist10_e29_30.txt
echo "== done $(date)"
