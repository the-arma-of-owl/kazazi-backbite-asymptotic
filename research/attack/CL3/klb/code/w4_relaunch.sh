#!/bin/sh
# w4_relaunch.sh: lanes w4a/b/c run w_0001/w_0007/w_0004 first (timeout 2400 s). When a lane finishes that world,
# stop the lane (its later worlds run in their own units). If the world timed out, relaunch it alone with a
# timeout ending at 19:25. Exits when all three are handled.
cd /home/user/matematik/kazazi/attack/CL3/klb
done_a=0; done_b=0; done_c=0
while [ $((done_a + done_b + done_c)) -lt 3 ]; do
  for p in "a w_0001" "b w_0007" "c w_0004"; do
    set -- $p; x=$1; w=$2
    eval d=\$done_$x; [ $d -eq 1 ] && continue
    line=$(grep "^$w d4 " logs/w4_summary.log 2>/dev/null | head -n 1)
    [ -z "$line" ] && continue
    systemctl --user stop kz-cl3-w4$x.service
    case "$line" in
      *rc=124*) t=$(( $(date -d "19:25" +%s) - $(date +%s) )); echo $w > data/w4_$w.lst
                systemd-run --user --unit=kz-cl3-w4$w -p MemoryMax=1200M -p MemorySwapMax=100M -p OOMPolicy=continue \
                  -E ROTB=1 -E A2O=1 -E MEMOBITS=24 /bin/sh $PWD/code/lane_world4.sh data/w4_$w.lst $t ;;
    esac
    eval done_$x=1
  done
  sleep 15
done
