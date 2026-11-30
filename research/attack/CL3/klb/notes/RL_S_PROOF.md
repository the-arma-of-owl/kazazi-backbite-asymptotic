# Reversal Lemma beyond type b: induction framework and status (CL3/klb, 30 Nov 2026)

**Status.** Type b (C empty) is PROVED by hand: notes/RL_B_PROOF.md. C = (v) is PROVED for odd n (sec. "General RL"
below). The general case is CONJECTURED, and the case still open is exactly the one FE needs: even n, |C| ≥ 1.
The unconditional KL_b certificates (145/156) use only type-b steps. The certificates for the 11 q worlds use
general reversal steps (mode a2o, assuming RL). This file documents the machine framework (rule IND), which root
shapes it closes, and what carries over from RL_b to general C.

(The machine part below targets RL_S1, i.e. C empty or a single vertex. RL_S (C arbitrary with first(C) ~ b) was
also tried; its two shapes with |C| >= 2 do not close at depth 4.)

## Statement
**RL_S1.** Let G be a graph on n vertices with δ(G) ≥ n/2 and b ∈ V(G). Let A, B be vertex-disjoint nonempty
paths and C either empty or a single vertex v, with V(G) = V(A) ∪ V(B) ∪ V(C) ∪ {b}, such that
X = (A, B, C, b) and X' = (A, Bᴿ, C, b) are both Hamiltonian paths of G. Then X and X' lie in one component of
R_b(G).   (If C = (v), then v ~ b because X is a path.)

(Both being Hamiltonian paths is the same as: last(A) and first(C) — or b if C = ∅ — are each adjacent to
both ends of B.)

## Proof: strong induction on k = |B|, cases by machine certificate
k ≤ 1: Bᴿ = B, X = X'.
k ≥ 2: X, X' form a model of exactly one of the 18 root worlds below; each root world has a certificate
checked by code/verify_cert2.py in mode `inds`.

### Root worlds (abstraction of A, B, C)
Items are points (named vertices) and segments (unnamed nonempty paths, any length ≥ 1).
* A ↦ (w) if |A| = 1; (f, w) if |A| = 2; (f, S, w) if |A| ≥ 3   [S = the |A|−2 middle vertices].
* B ↦ (m1, mk) if k = 2; (m1, S, mk) if k ≥ 3.
* C ↦ () if C = ∅; (v) if |C| = 1.
X = (A, B, C, b), X' = (A, Bᴿ, C, b); known facts: only the junctions of X and X' (automatic).
M0 := the items of B. No other hypothesis. Every instance with k ≥ 2 is a model of the
world whose shapes match |A|, |B|, |C|, and conversely every model of a root world is an RL_S instance.
Files: data/rls1_named.txt (12 lines, order: p{1,2,3} x k{2,3} x t{0,1}), data/rls1_named.names; root coverage
checked by code/check_rls_roots.py --s1 (regenerates the 12 worlds from the shape definitions).

### Rules used in the certificates (and nothing else)
1. Lemma-1 splits (Flandrin–Li–Shu crossing lemma; uses only d(c) + d(c') ≥ n).
2. Single front moves (junction distance ≤ 1) — moves of R_b(G).
3. Rot_b: two valid arrangements whose prefixes close into the same known cycle — CL (proved,
   CL3/notes/CL_PROOF.md).
4. Finite leaves: all items points and r ≤ 12 — FE(r), exhaustive computation for n ≤ 12 (project data).
5. IND: two valid arrangements Z1, Z2 such that Z2 is Z1 with one run R reversed, R starting at position ≥ 1,
   the anchor not in R, the part after R being empty or a single point, R∖M0 consisting of points and
   |R∖M0| < |M0∖R|. Then in every model |R| < |M0| = k vertices, and (Z1, Z2) is an RL_S1 instance with a
   smaller block, true by the induction hypothesis (mode `inds1`).
FE for n > 12 is never used. KL_b is not used.

### Checker (code/verify_cert2.py, independent of the provers)
`twin_step` re-checks (b) exact reversal of one run, (c) start ≥ 1 and anchor excluded, (d) the RL_S
condition from the known port pairs, (e) the M0 count; validity (a) of every chain arrangement is checked by
the leaf rule. M0 is carried through refinement (`refine`), kept by Lemma-1 cases (`addf`) and must agree
between case worlds and children (`implies`); the root must equal the stated world (key includes M0).
Mutation tests: code/mutate_twin.py (all conditions; whole-certificate mutations of M0) — ALL OK.


## Status of the root shapes (30 Nov, 15:05)
* RL_S1 (C empty or one vertex), IND on |B|: 10/12 shapes at depth <= 3; the two |A|>=3, |B|>=3 shapes open.
  With RL_b (hand proof) the C = () shape is PROVED for all sizes.
* C = (v) with RL_b steps for any block plus IND for smaller blocks (mode inds1b): shapes |A| in {1,2,>=3} x
  |B| in {2,>=3}: 5/6 at depth <= 3; |A|>=3, |B|>=3 open (depth 4 > 50 min, stopped). Refined
  (|A|, |B| in {3, 4, >=5}): A3B3, A3B4, A4B3, A4B4 finite, A3B5+ FAILS at depth 3.
* Full RL (any C) with lexicographic IND (|B|, then |A|), mode indlex: 14/18 at depth <= 3; p3k3t0 PROVED at
  depth 4 (1032 s); p2k3t2 and p3k3t2 FAIL at depth 4; p3k3t1 open.
* Hand analysis for C = (v): with the general (lexicographic) induction the case "front in S" reduces to |A| = 1;
  without it, Lemma 1 (c = c' = v) leaves an extremal case (d(v) = n/2, v's neighbours alternate along B and
  along A*), which occurs in random graphs (912 of 135 089 S-fronts, code/explore/v1_sfront.py).

## General RL (C ≠ ∅): what carries over from RL_b (30 Nov, 15:45)
Notation as in notes/RL_B_PROOF.md, C = (c_1, …, c_t), t ≥ 1. Validity of X and X' gives w ~ m_1, w ~ m_k,
c_1 ~ m_1, c_1 ~ m_k, c_t ~ b. Labels: PROVED / CONJECTURED.
* PROVED (explicit walks; the tail (C, b) is never touched):
  - A-rotations act on both twins in the same way (as for RL_b).
  - F0: f ~ c_1 ⇒ Z(A*) ≈ Z'(A*): [f → c_1] on both gives (Bᴿ, A*ᴿ, C, b) and (B, A*ᴿ, C, b), one move [m_k → w] apart.
  - M4 (extraction) works without change: it gives an RL pair with a shorter block and the same C (induction on |B|).
* Lost:
  - M1 (f ∈ S): [f → b] gives (Cᴿ, Bᴿ, A*ᴿ, b) and (Cᴿ, B, A*ᴿ, b). That is again an RL pair, with the front part and
    the tail exchanged, so it does not finish the proof.
  - M2/M3 (f ~ m_1 or f ~ m_k): the two twins become cuts of a cycle on V(A) ∪ V(B) at two vertices of N(c_1),
    each followed by the fixed tail (C, b). Finishing needs a Cycle Lemma with a tail (CONJECTURED). The proof of CL
    uses (D) in G − b, and (D) fails in G − V(C) − b.
  - RL_b as a finishing move needs both ends of the block in S. When C ≠ ∅, m_1, m_k ∉ S can happen, and then the
    block cannot be brought directly before b without being broken.
* Experiment (code/explore/coarse_game2.py). Contract B to μ with N(μ) = N(m_1) ∩ N(m_k). Lift only
  twin-preserving moves, and finish when μ is at the front or directly before b (then RL_b). On adversarial
  type-v instances this fails in 52/100 cases at n = 12 and 14/60 at n = 14, although RL holds there (rbwalk). So a
  proof of general RL must use moves that break the block (of type M2–M4). The monotone-index claim of RL_b would
  need, for C ≠ ∅, either a Cycle Lemma with a tail or a substitute for it.
* Reduction (PROVED, 2 moves): **RL with |A| = 1 follows from a Cycle Lemma with a tail.** Write X = (a, B, C, b).
  [a → m_k] on X gives Y = (m_{k−1}, …, m_1, a, m_k, C, b), and [a → m_1] on X' gives
  Y' = (m_2, …, m_k, a, m_1, C, b). Both are cuts of the cycle Γ = (a, m_1, …, m_k) ending at a vertex of N(c_1),
  followed by the fixed tail (C, b). **CL_tail** (CONJECTURED, implied by FE) says: for a Hamiltonian cycle Γ of
  G − V(C) − b, all cuts of Γ ending at vertices of N(c_1), each followed by (C, b), lie in one component of
  R_b(G). For C = ∅ this is CL. CL's proof needs d(t) ≥ ⌈n/2⌉ inside G − b. In G − V(C) − b that bound drops by
  up to |C|, so the proof does not transfer without using moves whose target lies in the tail.
* **RL_v1 for odd n (PROVED, from RL_b).** Let C = (v). Then (A, B, v) and (A, Bᴿ, v) are Hamiltonian paths of
  H = G − b ending at v. Every move of R_v(H) is a move of R_b(G) on the paths (…, v, b): the target lies in H, at
  position ≤ n − 1. If n is odd, δ(G) ≥ (n+1)/2, so δ(H) ≥ (n−1)/2 = |H|/2 and H is Dirac. RL_b in H (anchor v)
  then gives X ≈ X'. More generally this holds whenever G − b is Dirac. For n even it can fail by one, because
  neighbours of b may have degree n/2 in G.
  The same idea turns a tail of length t into a tail of length t − 1 in G − b (anchor c_t), but for t ≥ 2 the
  degree bound of the smaller graph fails.
  Consequence: q w_0003 (certificate with one RL_S1 step) is unconditional for odd n.
* Parity reduction (PROVED, same argument). Write RL(n, t) for RL on n vertices with |C| = t. For odd n,
  RL(n, t) follows from RL(n − 1, t − 1), applied in the Dirac graph G − b with anchor c_t. With RL(·, 0) = RL_b
  this gives RL(n odd, 1). The case left open is even n with t ≥ 1. There G − b has odd order m = n − 1 and only
  δ ≥ (m − 1)/2, so Lemma 1 and CL are off by one exactly at the neighbours of b of degree n/2.
* Where the proof for even n, |C| = 1 breaks (analysis, not a proof). Run the RL_b proof in H = G − b with anchor
  v (|H| = m = n − 1 odd). Call x ∈ V(H) *deficient* if d_H(x) = (m − 1)/2; then x ~ b and d_G(x) = n/2. All
  other vertices have d_H ≥ (m + 1)/2. Lemma 1 in H needs d_H(c) + d_H(c') ≥ m, which fails only when **both**
  c and c' are deficient. CL in H needs (D), which fails only at deficient t ∉ N(v), or when v is deficient.
  So the RL_b argument transfers except in configurations where deficient vertices (degree exactly n/2,
  adjacent to b) take part. Those are the extremal near-bipartite configurations, which also appear in the
  machine search (v1_sfront.py: d(v) = n/2 and alternating neighbourhoods). A proof of the open case could start
  from this extremal analysis. In G the extra move [x → b] is available at every deficient front x, but the
  result, (v, Bᴿ, A*ᴿ, b), is an RL pair with |A| = 1 and a long tail.
* Evidence for the open case (VERIFIED on samples only; code/explore/odd_v1_check.py). On type-v instances with
  C = (v), random and adversarial (the generator of typev.py, degrees close to n/2), the twins are already
  connected inside R_v(G − b), with no move using b:
  n = 11: 220/220, n = 13: 129/129, n = 11 (random): 200/200 — as RL_b in the Dirac graph G − b predicts;
  **even n**: n = 10: 251/251, n = 12: 154/154 and 300/300, n = 14: 103/103, distances 3–8.
  **But the restricted statement is false for even n in general** (code/explore/kd_twin_check2.py). Take G close
  to K_{n/2,n/2}: H = K_{Q,P} with |P| = |Q| + 1, plus a few random edges, and b adjacent to every vertex of
  degree (m − 1)/2. For RL_b twins (A, B, v), (A, Bᴿ, v) in H, the twins lie in **different** components of
  R_v(G − b) in 331 of 495 instances (n = 10, 12; all 150 for pure K_{Q,P}, n = 12). They are connected in R_b(G)
  in all 495. So a proof of the open case must use moves through b, and exactly at the deficient vertices
  (degree n/2, adjacent to b). The extremal graph is K_{n/2,n/2}.
  Why (code/explore/kqp_components.py): R_v(K_{Q,P}) with |Q| = q, |P| = q + 1 has exactly q components of equal
  size (q = 1..5). The vertex just before v is invariant, because the front always lies in P and P is
  independent, so it is never adjacent to v. RL twins change exactly that vertex (last(B) ↔ first(B)), so they
  can be joined only through the move [f → b], which is available in G = K_{n/2,n/2}.
