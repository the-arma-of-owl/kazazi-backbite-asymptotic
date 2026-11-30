#!/bin/sh
# usage: hunt_part.sh K  (sampling hunt on ../data/fam_rem_K.txt, 300 s cap per graph)
cd "$(dirname "$0")"; LOG=../logs/hunt_sample_part$1.log
while read -r g name; do
  grep -qxF "## $name" $LOG 2>/dev/null && continue
  case $name in *:C[0-9]*\(*) bb="-b 0";; *) bb="";; esac
  echo "## $name" >> $LOG
  printf '%s\n' "$g" | timeout 300 ./rbsample -s 24 -C 2000000 $bb | grep -v SUMMARY >> $LOG
done < ../data/fam_rem_$1.txt
echo ALLDONE >> $LOG
