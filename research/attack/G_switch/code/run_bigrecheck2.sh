#!/bin/bash
cd /home/user/matematik/kazazi/attack/G_switch
while IFS=$'\t' read -r tag g Q k ok; do
  r1=$(timeout 900 ./code/pairdist "$g" "$Q" "$k" 2 1)
  echo "$tag | n=$(( $(printf '%d' "'${g:0:1}") - 63 )) | Q=$Q k=$k | (2,1): $r1"
done < data/big_inst.tsv
echo "== done $(date)"
