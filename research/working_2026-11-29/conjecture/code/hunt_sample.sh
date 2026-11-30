#!/bin/sh
# sampling/steering check on structured families n=13..24
cd "$(dirname "$0")"
while read -r g name; do
  case $name in *:C[0-9]*\(*) bb="-b 0";; *) bb="";; esac
  echo "## $name"
  printf '%s\n' "$g" | ./rbsample -s 24 -C 2000000 $bb | grep -v SUMMARY
done < ../data/families_13_24.txt
echo ALLDONE
