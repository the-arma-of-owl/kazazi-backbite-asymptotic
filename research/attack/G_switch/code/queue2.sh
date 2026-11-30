#!/bin/bash
cd /home/user/matematik/kazazi/attack/G_switch
MAXJ=4
Q=(
 "n12e38s|geng -q -d6 12 38:38 0/10 | ./code/hsw12 -m 40000000 > data/n12_e38_res0of10.txt 2> logs/n12_e38.err"
 "n13e46s|geng -q -d7 13 46:46 0/100 | ./code/hsw16 -m 40000000 > data/n13_e46_res0of100.txt 2> logs/n13_e46.err"
 "n14r7s|geng -q -d7 -D7 14 0/2000 | ./code/hsw16 -m 40000000 > data/n14_reg7_res0of2000.txt 2> logs/n14_reg7.err"
)
for job in "${Q[@]}"; do
  name=${job%%|*}; cmd=${job#*|}
  while :; do
    act=$(systemctl --user list-units 'kz-atkG-*' --no-legend --state=active 2>/dev/null | grep -v queue | wc -l)
    [ "$act" -lt "$MAXJ" ] && break
    sleep 20
  done
  systemd-run --user --unit=kz-atkG-$name -p MemoryMax=3G -p MemorySwapMax=512M --working-directory=/home/user/matematik/kazazi/attack/G_switch sh -c "$cmd"
  echo "$(date) started $name"
  sleep 5
done
echo "$(date) queue2 drained"
