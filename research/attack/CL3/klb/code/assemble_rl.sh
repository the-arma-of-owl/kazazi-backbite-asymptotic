#!/bin/sh
# Assemble conditional (full RL, checker mode a2o) certificates for the 11 open q worlds from all available
# pieces: RL_b children (slb, seg3b, drv), full-RL children (fullc, qseg) and whole-world full-RL certificates.
cd /home/user/matematik/kazazi/attack/CL3/klb
for w in w_0000 w_0001 w_0003 w_0004 w_0005 w_0006 w_0007 w_0008 w_0010 w_0011 w_0012; do
  [ -s certs/final_rl/klbRL_$w.json ] && continue
  python3 -B code/assemble2.py data/q_a2o/$w.txt certs/final_rl/klbRL_$w.json 8 certs/a2o_w_0000.json certs/w4_$w.json certs/w4m_$w.json certs/w3_$w.json certs/q_a2o.json certs/q_w239_a2os1.json certs/slb_${w}_*.json certs/seg3b_${w}_*.json certs/drv_*${w}*.json certs/fullc_${w}_*.json certs/qseg_${w}_*.json 2>/dev/null | tail -n 1
  if grep -q '"roots": \[\]' certs/final_rl/klbRL_$w.json 2>/dev/null || grep -q '"roots":\[\]' certs/final_rl/klbRL_$w.json 2>/dev/null; then rm -f certs/final_rl/klbRL_$w.json; fi
done
ls certs/final_rl/
