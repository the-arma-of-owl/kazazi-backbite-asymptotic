#!/bin/bash
cd /home/user/matematik/kazazi/attack/G_switch
MAXJ=4
until grep -q drained logs/queue2.log 2>/dev/null && grep -q drained logs/queue3.log 2>/dev/null; do sleep 30; done
while :; do
  act=$(systemctl --user list-units 'kz-atkG-*' --no-legend --state=active 2>/dev/null | grep -v queue | wc -l)
  [ "$act" -lt "$MAXJ" ] && break
  sleep 20
done
systemd-run --user --unit=kz-atkG-rzero10 -p MemoryMax=3G -p MemorySwapMax=512M --working-directory=/home/user/matematik/kazazi/attack/G_switch sh -c "geng -q -d5 10 25:27 | ./code/rzero > data/rzero10_e25_27.txt 2> logs/rzero10.err"
echo "$(date) started rzero10"
while :; do
  act=$(systemctl --user list-units 'kz-atkG-*' --no-legend --state=active 2>/dev/null | grep -v queue | wc -l)
  [ "$act" -lt "$MAXJ" ] && break
  sleep 20
done
systemd-run --user --unit=kz-atkG-pairdist2 -p MemoryMax=3G -p MemorySwapMax=512M --working-directory=/home/user/matematik/kazazi/attack/G_switch sh -c "./code/run_pairdist2.sh > logs/pairdist2.log 2>&1"
echo "$(date) started pairdist2"
