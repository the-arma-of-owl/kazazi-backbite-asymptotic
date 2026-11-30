#!/bin/bash
# launches queued jobs keeping at most MAXJ kz-atkG units active
cd /home/user/matematik/kazazi/attack/G_switch
MAXJ=4
Q=(
 "n12reg|./code/run_n12.sh reg"
 "iso|./code/run_iso.sh"
 "n12e37a|./code/run_n12.sh e37 0 3"
 "n12e37b|./code/run_n12.sh e37 1 3"
 "n12e37c|./code/run_n12.sh e37 2 3"
 "misc|./code/run_misc.sh"
 "fam|./code/run_fam.sh"
)
for job in "${Q[@]}"; do
  name=${job%%|*}; cmd=${job#*|}
  while :; do
    act=$(systemctl --user list-units 'kz-atkG-*' --no-legend --state=active 2>/dev/null | grep -v queue | wc -l)
    [ "$act" -lt "$MAXJ" ] && break
    sleep 20
  done
  systemd-run --user --unit=kz-atkG-$name -p MemoryMax=3G -p MemorySwapMax=512M --working-directory=/home/user/matematik/kazazi/attack/G_switch sh -c "$cmd > logs/job_$name.log 2>&1"
  echo "$(date) started $name"
  sleep 5
done
echo "$(date) queue drained"
