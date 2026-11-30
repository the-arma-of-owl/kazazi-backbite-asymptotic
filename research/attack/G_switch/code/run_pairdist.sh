#!/bin/sh
# for structured graphs: find D2-failing backbite instances, compute exact local distance (<=4 or >4)
cd /home/user/matematik/kazazi/attack/G_switch
while IFS="$(printf "\t")" read -r g n tag; do
  [ "$n" -lt 12 ] && continue
  timeout 120 ./code/advsearch $n 0 0 11 100000 "$g" | grep "^D2-FAIL" | awk '{print $5, $6}' | sort -u | head -4 > /tmp/claude-1000/-home-user/1db30d0e-7ff9-42a8-9b0a-f3687adefb44/scratchpad/inst_$$.txt
  while read Qs ks; do
    Q=${Qs#Q=}; k=${ks#k=}
    r=$(timeout 600 ./code/pairdist "$g" "$Q" "$k" 2 2)
    echo "$tag | $g | Q=$Q k=$k | $r"
  done < /tmp/claude-1000/-home-user/1db30d0e-7ff9-42a8-9b0a-f3687adefb44/scratchpad/inst_$$.txt
done < data/adv_struct.tsv
echo "== done $(date)"
