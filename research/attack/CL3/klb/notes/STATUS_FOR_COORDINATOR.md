# KL_b closure — status (CL3/klb), kept current

## 1. Unconditional (checker-verified, RL_b steps only)
| world | how | certificate | check (mode a2ob) |
|---|---|---|---|
| miss_1 w0 | RL_b steps, depth 4 | certs/final/klb15_miss1_w0.json | VERIFIED |
| miss_1 w1 | RL_b step, depth 0 | certs/final/klb15_miss1_w1.json | VERIFIED |
| q w_0002 | RL_b steps, depth 2 | certs/final/klb15_w_0002.json | VERIFIED |
| q w_0009 | RL_b step, depth 0 | certs/final/klb15_w_0009.json | VERIFIED |
| 141 others | B's certificates | B's certificate files (repaired versions) | audit_klb.py: all VERIFIED |
Coverage: **145/156** (code/coverage156.py, code/coverage156_rl.py).
RL_b (the lemma behind the reversal steps): PROVED by hand, notes/RL_B_PROOF.md; machine checks in code/rlb/.

## 2. Conditional on the Reversal Lemma RL (any C)
certs/final_rl/klbRL_<w>.json, checker mode a2o (any reversal of one run, with something before it and b
outside it). Built from whole-world runs (depth 3/4) or segment-length refinements (rule segsplit, code/assemble2.py).
Runs: lanes fl* (code/lane_full.sh), queue workers qw* (code/qworker.sh), world runs w4* (code/lane_world4.sh).
Status script: code/rl_status.py. Coverage with RL: see code/coverage156_rl.py (numbers in sec. 4).

## 3. What is proved about RL beyond C = ∅ (notes/RL_S_PROOF.md)
* PROVED: RL_b (C = ∅), every n.
* PROVED: |C| = 1 for odd n. For odd n, G − b is Dirac, so RL_b applies in G − b with anchor v.
* PROVED: parity reduction RL(n odd, t) ⟸ RL(n − 1, t − 1).
* PROVED reduction: |A| = 1 ⟸ Cycle Lemma with a tail (the Cycle Lemma with a tail is CONJECTURED).
* F0 (front ~ first(C)) and extraction M4 carry over to any C; M1–M3 do not.
* A's odd step gives FE(2h) ⇒ FE(2h+1), so FE needs RL only for even n. **Open, and exactly what FE needs:
  RL for even n with |C| ≥ 1.** In G − b (odd order m, δ ≥ (m − 1)/2) the RL_b argument fails only where vertices
  of degree exactly n/2 adjacent to b take part. Moves through b are really needed: near K_{n/2,n/2} the twins lie
  in different components of R_v(G − b) (331 of 495 instances, n = 10, 12) but are always connected in R_b(G)
  (code/explore/kd_twin_check2.py). Random instances that are not near-extremal (808, n = 10–14) connect already
  inside R_v(G − b).
* Machine: RL root shapes 14/18 at depth ≤ 3 and p3k3t0 at depth 4 (lexicographic IND). p2k3t2 and p3k3t2 fail at
  depth 4.

## 4. Current numbers and what to run afterwards (hand-back 17:30)
State at hand-back (30 Nov, 17:30; notes/VERIFICATION_OUTPUT.txt, final_check run 17:26):
* Unconditional: **145/156**.
* With RL steps: **148/156**. The three extra worlds are w_0000 (whole world, depth 3), w_0001 (whole world,
  depth 4, 1678 s) and w_0003 (depth 0, RL_S1 steps only, hence unconditional for odd n).
* No certificate yet, even with RL: w_0004, w_0005, w_0006, w_0007, w_0008, w_0010, w_0011, w_0012.
  Whole-world depth-4 runs (full RL) are still going for all eight:
  - kz-cl3-w4w_0005, w4w_0006, w4w_0008, w4w_0010, w4w_0011, w4w_0012: started 16:27; the timeout ends them by 19:25.
  - kz-cl3-w4w_0004, w4w_0007: restarted 16:48 (the first 40-min runs timed out); the timeout ends them by 19:25.
  Each runs `code/cprove4b data/q_a2o/<w>.txt certs/w4_<w>.json 4 …` with ROTB=1 A2O=1 MEMOBITS=24 and
  MemoryMax=1375M (8 units, 10.7G). Each writes logs/w4_<w>.log and appends a line to logs/w4_summary.log.
  Refinement children were tried as well: at the next level their generic children (segments kept long) time
  out or fail at depth 3 (w_0007_SS_SS FAIL, w_0001_SS_* timeouts), so refinement does not close these worlds.

Commands, run from ~/matematik/kazazi/attack/CL3/klb once the world-level units have ended:
1. `sh code/assemble_rl.sh`. For each q world not yet in certs/final_rl/ it prints
   `assembled 1 of 1 roots into certs/final_rl/klbRL_<w>.json (missing leaves: 0)` when the world is closed, or
   `assembled 0 of 1 roots ... (missing leaves: k)` when it is not (the empty file is then removed). It ends by
   listing certs/final_rl/.
2. `python3 -B code/coverage156_rl.py`. This verifies every certificate with the independent checker and prints
   `needed 156; audited 141; unconditional (RL_b only) 145; with RL steps N; missing 156-N`, then one line per
   world outside the 145 (`RL: klbRL_<w>.json ...` or `MISSING ...`). Full success:
   `with RL steps 156; missing 0`.
3. `sh code/final_check.sh > notes/VERIFICATION_OUTPUT.txt 2>&1`. Sections A–F are unchanged. G prints
   `certs/final_rl/klbRL_<w>.json: VERIFIED roots=1 {...}` for every file, and H is the output of step 2.
   Section I lists logs/w4_summary.log. Each world shows `w_XXXX d4 rc=0 …s world 0: PROVED depth 4 …` if its run
   closed it, `rc=0 … FAIL` if the depth-4 search was exhausted, or `rc=124` if it timed out at 19:25.
Quick check without verifying anything: `cat logs/w4_summary.log`.
