#!/bin/sh
# re-run unresolved (graph,b) pairs with stronger search, 3 seeds; usage: resolve.sh listfile logfile
cd "$(dirname "$0")"
while read -r g nm; do
  case $nm in *:C[0-9]*\(*) bb="-b 0";; *) bb="";; esac
  for seed in 7 8 9; do
    echo "## $nm seed=$seed" >> $2
    printf '%s\n' "$g" | timeout 900 ./rbsample -s 24 -B 4 -u 200000 -x 10 -r $seed -C 4000000 $bb | grep -v SUMMARY >> $2
    tail -1 $2 | grep -q "status=OK" && break
  done
done < $1
echo ALLDONE >> $2
