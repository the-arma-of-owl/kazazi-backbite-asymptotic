#!/bin/sh
# Verification of the KL_b closure package (CL3/klb).  Prints every checker result.
cd /home/user/matematik/kazazi/attack/CL3/klb
echo "== A. Existing 141 KL_b certificates (independent checker verify_cert.py, mode rotb, finite r<=12)"
python3 -B code/audit_klb.py 2>&1 | grep -E "verified=|needed|MISSING" | sed 's/^/   /'
echo "== B. New KL_b certificates (verify_cert2.py, mode a2ob: reversal steps only for a run directly before b = RL_b)"
for f in certs/final/klb15_*.json; do echo "   $f: $(python3 -B code/verify_cert2.py $f 1 rotb a2ob 2>&1 | tail -n 1)"; done
echo "== C. Coverage of the 156 needed worlds"
python3 -B code/coverage156.py 2>&1 | sed 's/^/   /'
echo "== D. Completeness of the 156-world list (needed worlds for n <= 21)"
(cd code && python3 -B bound_klb.py 21 2>&1 | tail -n 2 | sed 's/^/   /')
echo "== E. Mutation tests of the reversal / induction / segsplit rules"
python3 -B code/mutate_twin.py 2>&1 | tail -n 1 | sed 's/^/   /'
echo "== F. RL_b proof checks (Steps 1-3, walks M1-M4) on random/adversarial Dirac graphs"
(cd code/rlb && python3 check_rlb.py 1000 11 2>&1 | sed 's/^/   /' && python3 check_rlb_walks.py 1000 12 2>&1 | sed 's/^/   /')
echo "== G. Conditional certificates for the remaining q worlds (verify_cert2.py, mode a2o: any reversal step = RL)"
for f in certs/final_rl/klbRL_*.json; do echo "   $f: $(python3 -B code/verify_cert2.py $f 1 rotb a2o 2>&1 | tail -n 1)"; done
echo "   certs/final_rl/klbRL_w_0003.json in mode a2os1 (only C empty or one vertex; unconditional for odd n): $(python3 -B code/verify_cert2.py certs/final_rl/klbRL_w_0003.json 1 rotb a2os1 2>&1 | tail -n 1)"
echo "== H. Coverage: unconditional (RL_b) and conditional on RL"
python3 -B code/coverage156_rl.py 2>&1 | sed 's/^/   /'
echo "== I. Whole-world runs with full RL steps (depth 4; logs/w4_summary.log, logs/w4m_summary.log)"
cat logs/w4_summary.log logs/w4m_summary.log 2>/dev/null | cut -c1-110 | sed 's/^/   /'
