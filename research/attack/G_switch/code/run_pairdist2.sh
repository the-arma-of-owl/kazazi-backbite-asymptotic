#!/bin/sh
cd /home/user/matematik/kazazi/attack/G_switch
echo "== recheck n=18..22 instances with 512-bit keys $(date)"
./code/run_bigrecheck.sh
echo "== new structured instances n=20..30 $(date)"
while IFS="$(printf "\t")" read -r g n tag; do
  timeout 300 ./code/advsearch $n 0 0 13 60000 "$g" | grep "^D2-FAIL" | awk '{print $5, $6}' | sort -u 2>/dev/null | head -3 > data/inst2_tmp.txt
  echo "$tag n=$n: $(wc -l < data/inst2_tmp.txt) D2-failing instances"
  while read -r Qs ks; do
    Q=${Qs#Q=}; k=${ks#k=}
    r1=$(timeout 900 ./code/pairdist "$g" "$Q" "$k" 2 1)
    echo "$tag | $g | Q=$Q k=$k | (2,1): $r1"
  done < data/inst2_tmp.txt
done < data/adv_struct2.tsv
echo "== done $(date)"
