#!/bin/sh
# Assemble the q-world certificates from refinement-children certificates (type-b runs) and verify them.
cd /home/user/matematik/kazazi/attack/CL3/klb
for w in w_0000 w_0001 w_0003 w_0004 w_0005 w_0006 w_0007 w_0008 w_0010 w_0011 w_0012; do
  [ -s certs/final/klb15_$w.json ] && continue
  python3 -B code/assemble2.py data/q_a2o/$w.txt certs/final/klb15_$w.json 8 certs/slb_${w}_*.json certs/seg3b_${w}_*.json certs/drv_[!r]*${w}*.json certs/tb4_$w.json 2>/dev/null | tail -n 1
  if grep -q '"roots": \[\]' certs/final/klb15_$w.json 2>/dev/null || grep -q '"roots":\[\]' certs/final/klb15_$w.json 2>/dev/null; then rm -f certs/final/klb15_$w.json; fi
done
ls certs/final/
