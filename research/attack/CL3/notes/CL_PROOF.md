# The anchored Cycle Lemma under Dirac — complete proof (CL3, 30 Nov 2026)

Status: **PROVED** for every n (written argument below). External ingredients, PROVED earlier in this project:
Lemma J and the elementary joins (F_cyclelemma/notes/LEMMA_J.md). New here: Lemma MJ (two pieces suffice) and the
Shortest Block Theorem; the two-transition lemma of LEMMA_J is re-proved in §3 for all N. The parity reduction
(Lemma E-CL) is NOT needed. Every new step was also checked by machine (§6).

## 0. Setting and statement
G is a graph on n ≥ 3 vertices with δ(G) ≥ n/2, b ∈ V(G), C = (0, 1, …, N−1) a Hamiltonian cycle of G' = G − b
(N = n − 1, indices mod N, arcs [p, q] read forward). S = N(b), T = V(C) ∖ S, τ = |T|. For x ∈ S,
F_x = (x+1, x+2, …, x−1, x, b), B_x = (x−1, x−2, …, x+1, x, b). R_b(G): Hamiltonian paths of G ending at b; moves:
front backbites. ≈ means "same component of R_b(G)".

**Theorem (CL).** All F_x, B_x (x ∈ S) lie in one component of R_b(G).

Put h := ⌈n/2⌉ = ⌈(N+1)/2⌉. The proof uses only
 (D)  d_{G'}(t) ≥ h for every t ∈ T (t ≁ b, so d_{G'}(t) = d_G(t)),  and  |S| = d_G(b) ≥ h.
Consequences: τ = N − |S| ≤ N − h, and 2h ≥ N + 1, 4h ≥ 2N + 2.

## 1. Joins
(E) F_x ≈ B_x (front x+1 ~ x, target x); and F_x ≈ B_{x+1} if x+1 ∈ S (target b).  [LEMMA_J]
For x, y ∈ S with y ≠ x+1 put a = x+1, c = y−1, W = [a, c], P = [y, x].
(J) Lemma J [LEMMA_J]: if c ~ u and a ~ u+1 for some u ∈ [y, x−1], then F_x ≈ B_y.
    B-joins (special cases): u = y: a ~ y+1 ⇒ F_x ≈ B_y.  u = x−1: c ~ x−1 ⇒ F_x ≈ B_y.
(MJ) Two-piece insertion (NEW; general k-piece version and its walk in CL3/REPORT.md §P1): if a ≤ q < c and there
    are distinct u_1, u_2 ∈ [y, x−1] with q ~ u_1, a ~ u_1+1, c ~ u_2, q+1 ~ u_2+1, then F_x ≈ B_y.
    Walk: [a → u_1+1], [u_1 → q], [q+1 → u_2+1], [u_2 → c] (front is now y; the last move is void if u_2 = y),
    [y → b], [x → a], [u_1+1 → u_1], [q → q+1], [u_2+1 → u_2] (a move is void when its target would be at position 2,
    in which case the path already has the required form); the result is B_y. Here "[f → z]" = front f, target z.

Let H be the graph on S with x ~ y iff F_x ≈ B_y or F_y ≈ B_x. By (E), CL ⟺ H is connected, and H contains every
edge {x, x+1} with x, x+1 ∈ S.

## 2. Setup of the contradiction
Suppose H is disconnected; let A be the vertex set of a component and B = S ∖ A. Both are nonempty unions of
S-runs. A *transition block* is a maximal T-arc of C whose two neighbouring S-vertices lie in different classes;
the class changes exactly at transition blocks, so there are 2r ≥ 2 of them. By definition of H no instance of
(J) or (MJ) has {x, y} meeting both A and B ("no cross join").
Notation for a set X ⊆ S: X⁺ = {v : v−1 ∈ X}, X⁻ = {v : v+1 ∈ X}.

## 3. r = 1 (exactly two transitions)
Let W' = (t_1, …, t_m) be the B→A block. For v ∈ B⁻, w ∈ A⁺ and 1 ≤ i < m, the cross pair (x, y) = (w−1, v+1)
has t_i ∈ [y, x−1] (from y one runs through the rest of the B-region, then W', then the A-region containing x), so
(J) forbids "t_i ~ v and t_{i+1} ~ w". Every t ∈ W' has a neighbour in A⁺ ∪ B⁻: t ∉ A⁺ ∪ B⁻, |A⁺ ∪ B⁻| ≥ |S| − 1 ≥
h − 1, and t has at most N − 1 − h < h − 1 non-neighbours. B-joins give: t_1 has no neighbour in A⁺, t_m none in B⁻.
Induction: if t_i has no neighbour in A⁺ it has one in B⁻, hence t_{i+1} has none in A⁺. So t_m has no neighbour in
A⁺ ∪ B⁻ — contradiction.

## 4. r ≥ 2 — Shortest Block Theorem
Let W be a transition block of minimum length m; after renaming A ↔ B it is an A→B block:
W = (t_1 = a, t_2, …, t_m = c), x = a−1 ∈ A, y = c+1 ∈ B. Index P = (p_0 = y, p_1, …, p_{L−1} = x), L = N − m.
For v ∈ W: Z_v = {i : v ~ p_i}, g_v = |Z_v|, w_v = |N(v) ∩ W| ≤ m − 1, so g_v ≥ h − w_v by (D). Put
    Σ_a = {u ∈ [0, L−2] : a ~ p_{u+1}},   Σ_c = {u ∈ [0, L−2] : c ~ p_u}.
(1) No (J) for (x, y) ⟺ Σ_a ∩ Σ_c = ∅. As |Σ_a| ≥ g_a − 1 and |Σ_c| ≥ g_c − 1, the number
    z := (L−1) − |Σ_a| − |Σ_c| ≥ 0 satisfies z ≤ L + 1 − g_a − g_c ≤ L + 1 − 2h + w_a + w_c.
(2) No B-join at a: u ∈ Σ_a ⇒ p_u ∉ B (else a ~ p_u + 1 with p_u ∈ B). No B-join at c: u ∈ Σ_c ⇒ p_{u+1} ∉ A.
    A *ca-position* is a v with v ∈ Σ_a and v−1 ∈ Σ_c; then p_v ∈ T. No two ca-positions are consecutive (that
    would put a point into Σ_a ∩ Σ_c). Let #ca be their number and η := |T ∩ P| − #ca ≥ 0;
    |T ∩ P| = τ − m ≤ N − h − m.
(3) For 1 ≤ j ≤ m let P_j :⟺ Z_{t_j} ∩ Σ_a ≠ ∅,  Q_j :⟺ Z_{t_j} ∩ (Σ_c + 1) ≠ ∅. For 1 ≤ j < m, (MJ) with pieces
    [t_1, t_j], [t_{j+1}, t_m] applies iff P_j ∧ Q_{j+1} (choose u_1 ∈ Σ_a with t_j ~ p_{u_1}, u_2 ∈ Σ_c with
    t_{j+1} ~ p_{u_2+1}; u_1 ≠ u_2 by (1)). Q_1 and P_m are false (each would give a point of Σ_a ∩ Σ_c). If every
    j had P_j ∨ Q_j, then P_1, ¬Q_2, P_2, …, P_{m−1}, ¬Q_m, contradicting P_m ∨ Q_m. So some t ∈ W satisfies
    Z_t ∩ (Σ_a ∪ (Σ_c + 1)) = ∅.
(4) Σ_a ∩ (Σ_c + 1) is the set of ca-positions, hence |Σ_a ∪ (Σ_c + 1)| = |Σ_a| + |Σ_c| − #ca and
      h − w_t ≤ g_t ≤ L − |Σ_a| − |Σ_c| + #ca = 1 + z + #ca ≤ 1 + (L + 1 − 2h + w_a + w_c) + (N − h − m − η).
    With L = N − m and 4h ≥ 2N + 2 this gives  η ≤ w_a + w_c + w_t − 2m ≤ 3(m − 1) − 2m = m − 3.
(5) P contains the other 2r − 1 ≥ 3 transition blocks; each is a run of ≥ m consecutive T-positions of P, and at
    most ⌈ℓ/2⌉ positions of a run of length ℓ are ca-positions. Hence η ≥ 3⌊m/2⌋ > m − 3, contradicting (4).

## 5. Conclusion
In both cases a cross join exists, contradicting §2. So H is connected and CL holds. ∎

Remarks. (i) Hypothesis actually used: (D) — no condition on the degrees of vertices of S.
(ii) Joins used: (E), Lemma J (with its B-join cases) and two-piece MJ.
(iii) Without MJ the corresponding statement for H_J is false: under (D), H_J is disconnected for the configurations
CL3/data/cx33.adj (n = 34, balanced) and cx35.adj (n = 36); MJ joins them at every transition block.
(iv) For m = 1 step (1) is J1; for m = 2, 3 the bound (4) reads η ≤ −1, η ≤ 0, so the theorem needs no assumption on
the number of transitions when m ≤ 4 (then 2r − 1 ≥ 1 already gives η ≥ ⌊m/2⌋ > m − 3).

## 6. Machine checks (code/ and logs/ of CL3)
- MJ walk: verify_multipiece.py (k ≤ 18 pieces, random graphs): 318,251 + 15,888 instances; exhaustive_mj2.py: all
  4,004 two-piece instances on minimal graphs with N ≤ 14. Every move asserted legal; endpoint B_y.
- §4 with exactly its hypotheses and joins (degree bounds only on W, no transition block shorter than m, ≥ 4
  transitions): verify_sbt.py UNSAT for (N, m) = (11,1), (9,2), (10,2), (17,2), (18,2), (21,2), (24,3), (25,3),
  (26,3), (27,3), (29,3), (33,4) [785 s; the same model WITHOUT the MJ clauses is SAT, i.e. MJ is
  essential]; with exactly 2 transitions and m ≤ 4: (12,2), (13,2), (15,3), (16,3), (19,4), (20,4), (21,4).
  Sanity: SAT for m = 5 with 2 transitions (N = 21) and SAT when the degree bound on W is lowered by one.
- Steps (1)–(4) as pure combinatorics (no degree hypothesis): check_sbt_steps.py on 3,313 random instances with no
  join at W, 0 violations.
- §3 with exactly its hypotheses: verify_2trans.py UNSAT for (N, m) = (11,2), (12,2), (13,3), (14,3), (15,4), (16,4),
  (17,5), (18,5), (19,6), (21,5), (23,7).
- End to end (H generated by consecutive vertices, Lemma J and two-piece MJ is connected): random_hd.py (5,000
  random configurations, N ≤ 41) and random_pat.py (3,000 tight configurations on long-block patterns, N = 29, 33);
  exhaustive pattern checks with lazy MJ: all open-case patterns N = 25, 27, 29 (35 + 567 + 6,552), all patterns with
  four transition blocks ≥ 4 at N = 33 (84) and N = 35 (1,668): UNSAT (check_open.py).
