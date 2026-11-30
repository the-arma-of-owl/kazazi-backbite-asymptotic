# FE (anchored backbite conjecture under Dirac) — proof outline (CL3/klb, 30 Nov 2026)

**FE(n).** For every graph G on n vertices with δ(G) ≥ n/2 and every b ∈ V(G), the graph R_b(G)
(Hamiltonian paths of G ending at b; moves = front backbites) is connected.

Labels: PROVED (written proof), VERIFIED (independent checker / exhaustive computation).

## Chain
1. **R1** (B; re-derived here, PROVED). FE(n) ⟺ [7.8 for all H on n−1 vertices with δ(H) ≥ ⌈n/2⌉−1]
   ∧ KL_b(n). G⁺ = G + all edges at b has R_b(G⁺) ≅ oriented R(G − b); delete the added edges at b one by one
   with the anchored Prop. 4 (every intermediate graph contains G, hence is Dirac). Prop. 4 needs an exit scheme
   S(P) with (i) S(P) in one component, (ii) S(P), S(P') linked for every front move P → P' keeping e = ub,
   (iii) E_0(P) linked to S(P). e = ub is always the last edge of a path containing it, and the only move that
   adds or removes e is the reversal (target b), whose result is E_0.
2. **First condition.** n odd: Estereg's theorem. n even: KD (B; audited by D): odd m, δ(H) ≥ (m−1)/2 ⇒ R(H)
   connected (VERIFIED: 4486 certificates).
3. **Canonical scheme** (B; re-derived, PROVED). S(P) = {E_{c*}(P)}, c* = largest anchored exit ≥ 1
   (exists by the Lemma 3_b count). Exits at positions c ≥ j coincide for P and P'; if c*(P) ≥ j the two
   canonical exits are one front move [p_1 → p_j] apart. Needed: K1 (j ≥ 3, 1 ≤ c1, c2 ≤ j−1) and
   K0 (j = 2, {c1, c2} = {0, c ≥ 1}).
4. **The needed worlds** (PROVED + VERIFIED). A needed configuration names at most 9 vertices
   (u, b, p1, p_{j−1}, p_j, p_{c1}, p_{c1+1}, p'_{c2}, p'_{c2+1}); shortening an unnamed run keeps the world,
   so n ≤ 19 realises every world; recomputed for n ≤ 21 (code/bound_klb.py): exactly the 156 keys of
   data/klb_needed3_keys.pkl.
5. **Certificates for the 156 worlds** (VERIFIED). 141 by B (anchored calculus + Rot_b; finite leaves
   FE(r ≤ 12)), re-checked with the independent checker (code/audit_klb.py, logs/audit_klb.log). 4 more
   (miss_1 w0, w1, q w_0002, w_0009) with the additional chain step "RL_b" (code/verify_cert2.py mode a2ob):
   **145/156 unconditional.** The remaining 11 q worlds (w_0000, w_0001, w_0003–w_0008, w_0010–w_0012) are
   certified with reversal steps of the general form (A, B, C, b) → (A, Bᴿ, C, b) (mode a2o, i.e. assuming
   RL), assembled from segment-length refinements (rule segsplit): certs/final_rl/klbRL_<w>.json, coverage by
   code/coverage156_rl.py. See "Result" below for the current count.
6. **CL** (CL3/notes/CL_PROOF.md, PROVED): Rot_b steps.
7. **RL_b** (notes/RL_B_PROOF.md, PROVED; machine-checked case analysis and walks): if (A, B, b) and
   (A, Bᴿ, b) are Hamiltonian paths of a Dirac graph, A ≠ ∅, they are R_b-connected. Proof: strong induction on
   |B|; rotations inside A; four finishing moves (reversal, two CL closures, extraction); a monotone index
   argument with three applications of Lemma 1.
8. **FE(r ≤ 12)** (project's exhaustive computation; VERIFIED): used only as finite leaves.

No step uses FE for n > 12. RL_b, CL and the calculus use only Lemma 1 (degree sums) and explicit moves.

## Result (30 Nov 2026, hand-back 17:30)
* **Unconditional:** KL_b holds for **145 of the 156** needed worlds, checker-verified. The ingredients are RL_b, CL,
  Lemma 1 and FE(r ≤ 12).
* **Conditional on RL:** **148/156.** The extra worlds are w_0000 (whole world, depth 3), w_0001 (whole world,
  depth 4) and w_0003 (depth 0, only RL steps with |C| ≤ 1, hence unconditional for odd n). Files:
  certs/final_rl/klbRL_<w>.json, checker mode a2o.
  The other 8 q worlds (w_0004–w_0008, w_0010–w_0012) have no certificate yet, even with RL. Whole-world depth-4
  runs are still going, until 19:25 at the latest; see notes/STATUS_FOR_COORDINATOR.md §4 for how to finish the
  assembly afterwards.
  RL is a special case of FE (two Hamiltonian paths ending at b). So once those 8 are covered,
  **FE(n) ⟺ RL(n)** modulo the verified computations.
* **Parity.** A's odd step (attack/A_induction/REPORT.md, Thm 2.6 Γ(m) for even m;
  yayin-main/verification/anchored/REPORT_odd_step.md) proves FE(2h) ⇒ FE(2h+1) for all h. So FE for all n
  needs only even n, and the chain above needs RL only for **even n**.
* **What is proved about RL** (notes/RL_B_PROOF.md, notes/RL_S_PROOF.md):
  - RL_b (C = ∅), every n: PROVED.
  - |C| = 1, odd n: PROVED. For odd n, G − b is Dirac, and RL_b in G − b with anchor v applies.
  - Parity reduction: for odd n, RL(n, |C| = t) ⟸ RL(n − 1, t − 1). PROVED.
  - |A| = 1: RL ⟸ Cycle Lemma with a tail. PROVED reduction; the Cycle Lemma with a tail is CONJECTURED.
* **The precise open statement.** RL for **even n and |C| ≥ 1**: if (A, B, C, b) and (A, Bᴿ, C, b) are Hamiltonian
  paths of a graph G on an even number n of vertices with δ(G) ≥ n/2, A ≠ ∅, C ≠ ∅, then they lie in one component
  of R_b(G). By the parity remark this is **exactly the case FE needs**. The odd-n argument does not reach it:
  in G − b, of odd order m = n − 1, only δ ≥ (m − 1)/2 holds, so Lemma 1 and CL fail by one, and only at the
  neighbours of b of degree n/2. Moves through b are really necessary there. For G near K_{n/2,n/2} the twins
  lie in different components of R_v(G − b), but are connected in R_b(G) (notes/RL_S_PROOF.md, kd_twin_check2.py).
* Verification: `sh code/final_check.sh` (sections A–I); output in notes/VERIFICATION_OUTPUT.txt.
