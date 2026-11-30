#!/bin/bash
cd /home/user/matematik/kazazi/attack/G_switch
MAXJ=4
Q=(
 "n12reg8|geng -q -d8 -D8 12 | ./code/hsw12 -m 40000000 > data/n12_reg8.txt 2> logs/n12_reg8.err"
 "n12d8e49|geng -q -d8 12 49:49 | ./code/hsw12 -m 40000000 > data/n12_d8_e49.txt 2> logs/n12_d8_e49.err"
)
until grep -q drained logs/queue2.log 2>/dev/null; do sleep 30; done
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
echo "$(date) queue3 drained"
