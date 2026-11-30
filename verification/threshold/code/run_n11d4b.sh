#!/bin/bash
cd "$(dirname "$0")/.."
cat logs/n11d4/todo.txt | xargs -P 6 -I{} sh -c 'geng -q -d4 11 {}/60 | ./code/rgc -b data/cbad_n11.txt > logs/n11d4/out_{}.txt 2> logs/n11d4/err_{}.txt'
echo DONE > logs/n11d4/DONE
