#!/bin/sh
# sampling/steering check on structured families n=13..24 (resumable, 300 s cap per graph)
cd "$(dirname "$0")"; LOG=../logs/hunt_sample.log
while read -r g name; do
  grep -qxF "## $name" $LOG 2>/dev/null && continue
  case $name in *:C[0-9]*\(*) bb="-b 0";; *) bb="";; esac
  echo "## $name" >> $LOG
  printf '%s\n' "$g" | timeout 300 ./rbsample -s 24 -C 2000000 $bb | grep -v SUMMARY >> $LOG
  [ $? -ne 0 ] && echo "TIMEOUT_OR_ERR $name" >> $LOG
done < ../data/families_13_24.txt
echo ALLDONE >> $LOG
