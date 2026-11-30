#!/bin/sh
cd /home/user/matematik/kazazi/attack/G_switch
while IFS="$(printf "\t")" read -r g n tag; do
  r=$(timeout 300 ./code/advsearch $n 0 0 7 300000 "$g" | grep -E "DONE")
  f=$(echo "$r" | sed 's/.*D2fails=//')
  echo "$tag | n=$n | $r"
done < data/adv_struct.tsv
echo "== done $(date)"
