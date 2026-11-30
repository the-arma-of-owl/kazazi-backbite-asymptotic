#!/bin/bash
cd /home/user/matematik/kazazi/attack/G_switch
while IFS='|' read -r tag g qk; do
  Q=$(echo "$qk" | sed 's/^Q=\([^ ]*\) k=.*/\1/'); k=$(echo "$qk" | sed 's/.* k=//')
  r1=$(timeout 900 ./code/pairdist "$g" "$Q" "$k" 2 1)
  r2=$(timeout 900 ./code/pairdist "$g" "$Q" "$k" 1 2)
  echo "$tag | $g | Q=$Q k=$k | (2,1): $r1 | (1,2): $r2"
done < data/big_inst.txt
echo "== done $(date)"
