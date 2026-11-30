# KL_b closure — working notes (CL3/klb, 30 Nov 2026)

## 1. The hard worlds are anchored 2-opts
* miss_1 w0: X=(0,1,2,S3,4,5,S6,7,8,b), X'=(5,S6,7,2,S3,4,0,1,8,b). [0->4] on X and [5->4] on X' give
  Y=(U,M,v,b), Y'=(U,M^R,v,b), U=(S3^R,2), M=(1,0,4,5,S6,7), v=8 (coordinator's observation, checked).
* miss_1 w1: [0->5] on X and [6->5] on X' give Y=(U,M,b), Y'=(U,M^R,b), U=(S4^R,3),
  M=(2,S1^R,0,5,6,S7,8): the 2-opt with v=b (W2N type).
* In general: two valid arrangements that differ by reversing one contiguous run (not at the front,
  anchor not in it) are "twins".  Validity of both forces the double adjacency automatically.

## 2. Reversal Lemma (RL)
RL. Let G be a graph on n vertices with delta(G) >= n/2, b in V(G). If (A,B,C,b) and (A,B^R,C,b) are both
Hamiltonian paths of G (A nonempty, C possibly empty), they lie in one component of R_b(G).
* RL is the 2-opt part of (L2^b); FE => RL.  With CL, RL is exactly what the hard worlds need (sec. 4).
* Elementary facts (proved by hand, used for intuition only):
  - |B| <= 2 type b (C empty): Lemma 1 (front, b) always gives a merge.
  - (coordinator) first(A) ~ first(C) (or ~b if C empty): 3 moves.
  - twin principle: walks in G_B (B contracted to mu, mu ~ N(b1) cap N(b2)) lift to both twins.
  - Extraction: if front f ~ m_i, f ~ m_j (2<=i<=j<=k-1) and m_{i-1} ~ m_{j+1}, then
    Z ~ (X^R,F,M',b), Z' ~ (X,F,M'^R,b) with X=(m_i..m_j), M'=M-X (2 moves each side) -> smaller block.
  - Insertion: if f ~ m_i, m_{i+1}: Z ~ (F-f, M+, b), Z' ~ (F-f, M+^R, b), M+ = M with f inserted.
  - Random/adversarial models (n <= 16): extraction-or-base always found; insertion can fail (n=14 example).

## 3. Machine proof of RL by strong induction on |B|
Rule IND (sound by strong induction on k = |B|): inside a certificate whose root is a generic RL world
(X=(F,M,T,b), X'=(F,M^R,T,b), M0 = items of M, M0 tracked through refinements), a chain step between two
valid arrangements that differ by reversing a run R (1 <= start, anchor excluded) is allowed when
R\M0 consists of points and |R\M0| < |M0\R|  (then |R| < |M| vertices in every model).
Root worlds: F in {(w),(f,w),(f,S,w)} x M in {(m1,mk),(m1,S,mk)} x T in {(),(v),(v,S)}: 18 worlds; they cover
every RL instance with |B| >= 2 (|B| = 1 is trivial).
Other rules: single front moves, Rot_b (CL), finite leaves (FE(r), r <= 12, exhaustive), Lemma-1 splits.
Code: code/cprove2.c (env IND=1 / A2O=1; M0 in the world key and in refinement), code/verify_cert2.py
(modes 'ind' / 'a2o'; independent re-implementation of the twin check).

## 5. Audit of the KL_b pipeline (read-only on B_certificates)
* 141 existing certificates: code/audit_klb.py re-checks every parsable KLb_*.json with the independent
  checker (verify_cert.py, mode rotb, finite leaves r <= 12). All roots in the parsable files pass
  (KLb_c_d3_0_140 134, cl_miss_d4_0_repaired 2, n3_rotb_d3_part0 72, n3_rotb_d3_part1_stopped_repaired 62,
  n3_todo_d3_part0 19, n3_todo_d3_part1_repaired 8, need_rest_d3_part0_stopped_repaired 21,
  need_rest_d3_part1_stopped_repaired 20, rotb_p1rest_1_d3 2, rotb_p1rest_2_d3 3).  Several raw files are
  truncated JSON (runs that were stopped); only their *_repaired versions are usable.
  Coverage: 141/156 needed worlds; the 15 missing are exactly miss_1 w0, w1 and q_klb_d4 w_0000..w_0012.
* Completeness of the 156-list for all n: a needed configuration names at most 9 vertices
  (u, b, p1, p_{j-1}, p_j, p_{c1}, p_{c1+1}, p'_{c2}, p'_{c2+1}: every hypothesis and every edge of
  E(X) xor E(X') has its ends there), so a world has <= 9 points and <= 10 segments, n <= 19 realises it
  (shortening an unnamed run of length >= 2 by one vertex gives a configuration on n-1 vertices with the
  same world and the same needed3 status).  code/bound_klb.py: the needed set is 156 from n = 13 on and
  identical to data/klb_needed3_keys.pkl for every n <= 21 (max 9 points, max 13 items).
* R1 and the canonical scheme: re-derived (Prop. 4 case analysis: e = ub is always the last edge, the only
  e-adding/removing move is the reversal, which is E_0; exits at c >= j coincide for P and P'; if
  c*(P) >= j then E_{c*}(P) -> E_{c*}(P') is the same front move [p1 -> p_j]; Lemma 3_b counting gives an exit
  c >= 1).  No gap found.

## 4. Runs (30 Nov, 12:40-13:20)
* Assuming full RL (mode a2o): miss_1 w0, w1 depth 0; q w_0002 d2, w_0003 d0, w_0009 d0, w_0000 d3.
* RL_S (first(C) ~ b) and RL_S1 (C empty or a single vertex) suffice for miss_1 w0, w1, q w_0002, w_0003, w_0009
  at the same depths (certs/miss1_a2os1.json, certs/q_w239_a2os1.json, VERIFIED in mode a2os1).
* RL root worlds: depth <= 3 closes 14/18 (RL_S) and 10/12 (RL_S1); open: |A|>=3,|B|>=3 with C=() or |C|=1
  (and, for RL_S, the |C|>=2 shapes p2k3t2, p3k3t2 which FAIL at depth 4).
* q worlds under RL_S at depth 3: w_0005, w_0006, w_0010 FAIL, w_0008 OOM (1.5G) -> rerun at depth 4 under RL_S1
  (cprove3d, lossy memo).
* Decision: aim for RL_S1 (12 root worlds), the weakest lemma that the hard KL_b worlds need so far.
* Near-bipartite test (K_{s,s} - fb + fr' + bl'): RL holds, extraction available (block with the added edge).

## 6. 13:30-14:00 — refinement and lexicographic induction
* Rule segsplit (pure case split on the length of one segment: (P), (P,P), (P,S,P)) added to verify_cert2.py;
  code/assemble2.py assembles certificates from proven refinements (searches over split choices).
* RL_S1, |A|>=3,|B|>=3: refined roots proved at depth <= 3 except the ones with a generic B in type v1
  (A3B5+t1, A4B5+t1, A5+B5+t1) and the doubly generic A5+B5+t0; their next refinements again leave a generic
  child (A3B7+t1, A4B7+t1 fail at depth 3).
* q worlds: segsplit children with all segments resolved to points prove at depth 2-3 (w_0010: 15/27 so far);
  children that keep a segment are slow at depth 3.
* Lexicographic induction (|B| first, then |A|; same block items, strictly shorter front part) for full RL
  (any C): code/cprove4.c (env LEX=1, A0 tracked), checker mode `indlex`. Depth 3: same 14/18 as before.
  Hand analysis: with LEX, the case "front in S" of type v1 closes for |A| = 3 via Lemma 1 (c = c' = v) on the
  ordering (f, a, b, w, m1..mk, v): every outcome merges (5-move walk when v ~ m_i, m_{i+1}) or yields a
  twin pair with |A| = 1.
* Depth-4 runs (full RL + LEX) on p2k3t2, p3k3t0, p3k3t1, p3k3t2 started 13:58.

## 7. 14:00-14:35 — RL_b proved by hand; unconditional certificates
* **RL_b PROVED** (notes/RL_B_PROOF.md): (A,B,b) ≈ (A,Bᴿ,b) for every Dirac G. Strong induction on |B|; finishing
  moves M1 (front in S), M2/M3 (front ~ m_1 / m_k, via CL), M4 (extraction); claim "some A-rotation front
  satisfies M1-M4" by a monotone index argument (three Lemma-1 applications). Machine checks: code/rlb/.
* Full RL + lexicographic IND at depth 4 also PROVES the generic root p3k3t0 (1032 s) — consistent, not needed.
* KL_b certificates using only RL_b steps (mode a2ob), all VERIFIED:
  miss_1 w0 (depth 4), miss_1 w1 (d0), q w_0002 (d2), q w_0009 (d0)  -> coverage 145/156 unconditional.
* q w_0003: fails with RL_b steps at depth 4 (622 s); its 27 segsplit children mostly prove at depth <= 3 with
  RL_b steps (12S, 1SS fail at depth 3 so far).
* Type v1 (C = (v)) with RL_b for any block + IND for smaller blocks (mode inds1b): 5/6 root shapes proved at
  depth <= 3; |A|>=3, |B|>=3 running at depth 4.

## 8. 14:35-16:00 — the 11 remaining q worlds
* RL_b route (unconditional): segsplit children at depth 3 with RL_b steps (lanes pl0-pl9, code/lane_skip.sh);
  failing children refined again by code/driver.py. Children that keep a long segment fail at every level
  (w_0003_12S -> 12S_S -> 12S_S_S fail at depth 3; their length-1/2 siblings prove), so refinement alone does not
  terminate for them. A depth-4 driver run is kept as evidence.
* RL_S1 steps (C = one vertex) help only partly: of 46 RL_b-failing children, 11 prove at depth 2. Full RL steps
  prove 4 more at depth 2.
* Correction: a full-RL certificate existed only for w_0000 (d3) and w_0003 (d0, RL_S1). w_0001 proves at depth 4
  with full RL, but that certificate file was truncated. The other 8 q worlds fail at depth 3 even with full RL.
  So "FE <= RL" also has to be built by refinement: lanes fl0-fl6 (code/lane_full.sh, tag fullc) run full-RL
  steps on every child not yet proved with RL_b, and driver rlA refines the hardest ones (w_0000_SS, w_0001_SS,
  w_0007_SS). Assembly: code/assemble_rl.sh -> certs/final_rl/klbRL_<w>.json (mode a2o). Coverage:
  code/coverage156_rl.py.
* The twin steps in klbRL_w_0000 are general: tails of up to 5 items, block not directly before b. That
  certificate does not verify in mode a2os or a2os1, so the hypothesis really is RL with a general C.

## 9. 16:00-17:00 — conditional package, parity
* With full RL, refinement fails in the same way as with RL_b: for generic children the next level again has
  generic children that time out (w_0001_SS -> SS_S1, SS_S2, SS_SS: 900 s each at depth 3). Whole-world runs
  are better. w_0000 proves at depth 3 (172 s), w_0001 at depth 4 (1678 s; certs/w4_w_0001.json). The other
  unrefined q worlds fail at depth 3 (w_0010 102 s, w_0011 60 s) and are running at depth 4
  (code/lane_world4.sh, units kz-cl3-w4*, timeouts up to 19:25).
* Assembled and VERIFIED (mode a2o): klbRL_w_0000, klbRL_w_0001, klbRL_w_0003 -> 148/156 with RL.
* New PROVED facts (notes/RL_S_PROOF.md): RL with |C| = 1 for odd n; the parity reduction
  RL(n odd, t) ⟸ RL(n − 1, t − 1); RL with |A| = 1 ⟸ a Cycle Lemma with a tail.
  With A's odd step (FE(2h) ⇒ FE(2h+1)), FE needs RL only for even n. Open: even n, |C| ≥ 1.
* Even n needs moves through b. For RL_v1 twins in G near K_{n/2,n/2}, the twins lie in different components of
  R_v(G − b) in 331 of 495 instances (n = 10, 12), but are connected in R_b(G) in all 495
  (code/explore/kd_twin_check2.py). Random instances that are not near-extremal connect inside R_v(G − b)
  (code/explore/odd_v1_check.py, 808 instances at n = 10, 12, 14).
* w_0007 by refinement: children 11, 12, 21, S1 proved, SS_SS FAIL (depth 3, exhausted), SS_1S timeout. That
  route is blocked; the world-level depth-4 run decides it.
