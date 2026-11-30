#!/bin/sh
# h=10 pipeline: graphs with no 1-good vertex (pair property) -> optimal weights -> star greedies -> bipartite bases
geng -q -c -d2 10 | ./no1good > ../logs/no1good_h10.txt 2> ../logs/no1good_h10.err
python3 optweights.py < ../logs/no1good_h10.txt > ../logs/inst_no1good_h10.txt
./greedies 40 2 1 < ../logs/inst_no1good_h10.txt > ../logs/greedies_no1good_h10.log 2> ../logs/greedies_no1good_h10.err
grep -E " \| 0+ 0+ 0+ 0+$" ../logs/greedies_no1good_h10.log | sed 's/ | .*//' > ../logs/allgreedyfail_h10.txt
python3 bipbase.py < ../logs/allgreedyfail_h10.txt > ../logs/bipbase_h10.log 2>&1
