#!/bin/bash
cd "$(dirname "$0")/.."
ls data/tough14/part_?? | xargs -P 4 -I{} sh -c './code/rgx -m comp < {} > {}.out 2> {}.err'
echo DONE > data/tough14/DONE
