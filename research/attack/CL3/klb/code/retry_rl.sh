#!/bin/sh
# retry_rl.sh <tag> <k> <K>: for every full-RL child that failed or timed out in the fullc lanes (summary line number
# = k mod K), refine all its segments (code/gen_children.py) and run the full-RL driver on the refinements.
cd /home/user/matematik/kazazi/attack/CL3/klb
tag=$1; k=$2; K=$3; done_f=data/retry_$tag.done; touch $done_f
while :; do
  todo=$(grep -v PROVED logs/fullc_summary.log 2>/dev/null | awk -v k=$k -v K=$K '(NR-1)%K==k {print $1}' | while read b; do grep -qx "$b" $done_f || echo $b; done | head -n 1)
  if [ -z "$todo" ]; then
    act=0; for i in 0 1 2 3 4 5 6; do systemctl --user is-active --quiet kz-cl3-fl$i.service && act=1; done
    [ $act -eq 0 ] && break
    sleep 60; continue
  fi
  echo $todo >> $done_f
  python3 -B code/gen_children.py data/q_seg/$todo.txt > data/retry_$todo.lst
  xargs python3 -B code/driver.py $tag 1 3 4 1500 < data/retry_$todo.lst
done
