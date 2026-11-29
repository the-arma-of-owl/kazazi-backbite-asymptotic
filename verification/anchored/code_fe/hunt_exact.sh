#!/bin/sh
# exact R_b check on structured families, n=13..16 (circulants: b=0 only, vertex-transitive)
cd "$(dirname "$0")"
awk '{split($2,a,":"); n=substr(a[1],2)+0; if(n<=16) print}' ../data/families_13_24.txt | while read -r g name; do
  case $name in *:C[0-9]*\(*) bb="-b 0";; *) bb="";; esac
  echo "## $name $g"
  printf '%s\n' "$g" | ./rbconn -x -vv -m 5000000 $bb | grep -v SUMMARY
done
echo ALLDONE
