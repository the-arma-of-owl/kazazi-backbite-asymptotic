# Attack F — the anchored Cycle Lemma (CL): Lemma J and the H_J reduction

Status labels: PROVED (complete argument here), VERIFIED (finite computation, range given), CONJECTURED.

## Setting and notation
G graph on n vertices, b ∈ V(G), G' = G − b (N = n − 1 vertices), C = (0, 1, …, N−1) a Hamiltonian cycle of G'
(indices mod N, v⁺ = v+1, v⁻ = v−1). S = N(b) ⊆ V(C), T = V(C) ∖ S. Runs = maximal arcs of C inside S.
For x ∈ S: F_x = (x+1, x+2, …, x−1, x, b), B_x = (x−1, x−2, …, x+1, x, b). Both are Hamiltonian paths of G ending at b.
R_b(G): front backbites (target w_k, 3 ≤ k ≤ n, w_1 ~ w_k). ≈ = same component of R_b(G).
Arcs [p, q] are taken in the forward direction p, p+1, …, q.

CL: all F_x, B_x (x ∈ S) lie in one component of R_b(G).

Elementary joins (B, PROVED): F_x ≈ B_x (front x+1 ~ x, target x); F_x ≈ B_{x+1} if x+1 ∈ S (target b).

## Lemma J (PROVED)
Let x, y ∈ S, x ≠ y, and let W = [x+1, y−1] be nonempty and P = [y, x] (so C = W ∪ P). Put a := x+1, c := y−1
(the two ends of W). If there is a vertex u ∈ [y, x−1] (so that u, u+1 are consecutive on P) with
        c ~ u   and   a ~ u+1,
then F_x ≈ B_y, by a walk of at most 5 front backbites.

Proof. Write W = (w_1 = a, …, w_m = c) and P = (p_1 = y, …, p_k = x), u = p_j, u+1 = p_{j+1} (1 ≤ j ≤ k−1).
F_x = (w_1, …, w_m, p_1, …, p_k, b).
1. Backbite at w_1 = a with target p_{j+1} (a ~ p_{j+1}; position m+j+1 ≥ 3):
   (p_j, …, p_1, w_m, …, w_1, p_{j+1}, …, p_k, b).
2. If j ≥ 2: backbite at p_j with target w_m (p_j = u ~ c = w_m; position j+1 ≥ 3):
   M := (p_1, …, p_j, w_m, …, w_1, p_{j+1}, …, p_k, b).   (If j = 1, step 1 already gave M.)
3. Front p_1 = y ∈ S: backbite with target b (reversal):
   M' = (p_k, …, p_{j+1}, w_1, …, w_m, p_j, …, p_1, b).
   Put q_i := p_{k+1−i}, so M' = (q_1, …, q_r, w_1, …, w_m, q_{r+1}, …, q_k, b) with r = k − j, q_r = p_{j+1}.
4. If r ≥ 2: backbite at q_1 = x with target w_1 = a (x ~ a, cycle edge; position r+1 ≥ 3):
   (q_r, …, q_1, w_1, …, w_m, q_{r+1}, …, q_k, b).
5. Backbite at the front (q_r, or q_1 if r = 1) with target q_{r+1} (q_r = p_{j+1} ~ p_j = q_{r+1}, a cycle edge;
   position r+m+1 ≥ 3): (w_m, …, w_1, q_1, …, q_k, b) = (c, c−1, …, a, x, x−1, …, y, b) = B_y.  ∎

Remarks.
* B's three local joins are the special cases u = y (condition x⁺ ~ y⁺) and u = x−1 (condition x⁻ ~ y⁻), and the
  consecutive case W = ∅.
* The walk was checked mechanically on 4,754 random instances (`code/verify_lemmaJ.py`, 0 failures).
* The mirror image (reversed orientation of C) gives nothing new: it is Lemma J for the swapped pair.

## The graph H_J and the reduction
H_J: graph on S with x ~ y iff y = x ± 1, or Lemma J applies to (x, y) or to (y, x).
**Corollary (PROVED).** If H_J is connected, CL holds for (G, b, C).  (F_x ≈ B_x for every x.)

**Lemma J1 (PROVED).** If x, y ∈ S and W = {t} is a single vertex with 2·d_{G'}(t) ≥ N + 1, then Lemma J applies.
Proof: the vertices of N(t) (all on P, |P| = N−1, x and y among them) form at most N − d(t) runs along P,
so some consecutive pair u, u+1 of P lies in N(t): 2d(t) − N ≥ 1. ∎

## Computations (all own code, in `code/`, logs in `logs/`)
1. `hjtest.c` — exhaustive H_J test.
   * n = 10, all 108,376 graphs with δ ≥ 5, every b, every Hamiltonian cycle of G−b:
     594,859,615 cycles, 477,873,991 with ≥ 2 runs, **H_J connected in all**. (logs/hj_n10_d5_full_*.log)
   * n = 12, all 7,849 6-regular graphs, every b, every cycle: 208,330,009 cycles, **all connected**.
   * With B's joins only (u ∈ {y, x−1}): fails, e.g. IZVYTEVio (B's example); Lemma J (u = 5) joins it.
2. `hjsat.py` — z3 SAT model over ALL configurations: cycle 0..N−1, all chord sets, all S, all bipartitions of S
   into unions of runs; hypothesis δ(G) ≥ ⌈n/2⌉ encoded as T-degrees ≥ ⌈n/2⌉, S-degrees ≥ ⌈n/2⌉−1, |S| ≥ ⌈n/2⌉;
   constraint: no H_J edge across the bipartition.
   **UNSAT (no counterexample) for every n ≤ 25** (n even ≤ 24 and n odd ≤ 25; times: N = 19: 24 s,
   N = 21: 182 s, N = 22: 137 s, N = 23: 835 s, N = 24: 1,291 s; logs/sat_dirac_N*.log). N = 25 (n = 26) was
   still running at the time of writing.
   Sanity: with B-joins only the model is SAT at n = 10 (reproduces B's failure) and UNSAT at n = 8.
   **Hence CL holds for all n ≤ 25 (VERIFIED, computer-assisted: Lemma J + z3; the odd cases also follow from
   the even ones by the parity reduction below).**
3. Which hypotheses matter (z3):
   * S-degree condition: irrelevant (UNSAT without it, N ≤ 17).  |S| ≥ ⌈n/2⌉−1 suffices; |S| ≥ ⌈n/2⌉−2 fails.
   * T-degree ⌈n/2⌉−1 fails (bipartite-type examples, all T-vertices of degree h−1).
   * **Ore at b (sharp hypothesis).** (★) d(t) + d(b) ≥ n for every t ≁ b, t ≠ b; equivalently
     d_{G−b}(t) ≥ |T| + 1 for all t ∈ T. No condition on N(b) or on d(b) separately.
     z3: UNSAT (H_J connected) for every N ≤ 21, i.e. n ≤ 22 (`code/hjsat8.py`, logs/sat_star.log).
     Sharp: with d(t) + d(b) = n − 1 allowed there are bad configurations (bipartite type: T independent,
     every T-vertex of degree |T|), already at N = 9.
     Meaning: (★) is exactly the hypothesis of Lemma 1 for the pair (t, b), i.e. "every path with a T-front has a
     backbite to a path with an S-front".  (★) is implied by δ(G) ≥ n/2, holds in every intermediate graph of B's
     edge-deletion-at-b induction (d(b) only grows, T-degrees unchanged), is preserved by deleting a T-vertex
     (bridging its cycle neighbours) and by adding edges at b.
     **CONJECTURE CL_Ore:** under (★), CL holds for every Hamiltonian cycle of G − b (via H_J).
   * Only crossings inside transition regions are needed (UNSAT for N ≤ 19 with that restriction).
   * Not sufficient: crossings with x⁺ or y⁻ in T only (fails N = 17); windows |W| ≤ 4 (fails N = 13);
     joins only between consecutive runs (fails N = 13); the "same-run" property in place of degrees (fails N = 17).

## Partial proof of H_J connectivity (PROVED parts)
Let (A, B) be a "bad" bipartition of S into unions of runs (no H_J edge across). Write v ∈ X⁺ if v−1 ∈ X, v ∈ X⁻ if
v+1 ∈ X. A *transition block* is a maximal T-arc whose neighbouring S-vertices have different classes.
* (B-joins) If t ∈ T and t−1 ∈ A then N(t) ∩ B⁺ = ∅; if t+1 ∈ A then N(t) ∩ B⁻ = ∅ (and symmetrically).
* (No single-T transitions) by Lemma J1.
* **Two-transition lemma.** Under δ(G) ≥ n/2 a bad bipartition has at least 4 transitions.
  Proof: suppose exactly 2; let W' = (t_1, …, t_m) be the B→A block. In the S-order starting after W' all of A
  precedes all of B, so Lemma J at the edge (t_i, t_{i+1}) forbids: t_i has a neighbour in B⁻ and t_{i+1} has a
  neighbour in A⁺. Every t ∈ T has a neighbour in A⁺ ∪ B⁻ (|A⁺ ∪ B⁻| = |S| ≥ h > N − d(t)). B-joins: N(t_1) ∩ A⁺ = ∅,
  N(t_m) ∩ B⁻ = ∅. Induction along W': t_i has no A⁺-neighbour for all i; then t_m has no neighbour in A⁺ ∪ B⁻. ∎
* Generalised propagation: for a transition block W from class P to class Q with S-order ≺ starting after W, if
  there are Z_1 ⊆ Q, Z_2 ⊆ P with Z_1 ≺ Z_2 and |Z_1| + |Z_2| ≥ N − h + 1 … (see report) then W is jumped.

* (Transfer lemma for T-deletion, PROVED.) Delete a T-vertex t_0 with t_0 ± 1 ∈ T and bridge t_0−1, t_0+1.
  Every Lemma-J join of the reduced cycle is a Lemma-J join of C, except a "bridge crossing": a cross pair
  c = y−1 ~ t_0−1, a = x+1 ~ t_0+1 with t_0−1 ∈ [y, x−1]; it lifts as well if c ~ t_0 or a ~ t_0
  (crossing at (t_0, t_0+1), resp. (t_0−1, t_0)). Remaining obstruction: c ≁ t_0, a ≁ t_0.
* (S-compression, PROVED; no S–S chords assumed, which is WLOG.) Under (★), an S-vertex s with s−1, s+1 ∈ S and no
  T-neighbour can be deleted (bridging s−1, s+1) without destroying (★) or creating a cross join. Proof: the only
  new joins would use x = s−1 (then (s, y) is already a join of C with the same crossing, or (s−1, y) with crossing
  (s−2, s−1)), y = s+1 (symmetric), or the bridge as crossing edge (then x, y have the class of the run of s by the
  B-joins at s−1 and s+1). So in a minimal bad configuration every interior run vertex has a T-neighbour.

The general case (≥ 4 transitions) is OPEN; see the final report for the precise remaining gap.


## Further lemmas (30 Nov 2026, 07:00–08:00)

Notation as above; d = degree in G' = G − b unless stated; "Dirac" = δ(G) ≥ n/2; (★) = Ore at b.

**Lemma J2 (displaced vertex; PROVED, 8,267 explicit walks checked by `code/verify_lemmaJ2.py`).**
Let x, y ∈ S, a = x+1, c = y−1 (W = [a, c] ≠ ∅, P = [y, x]). Let t be a vertex with t−1, t, t+1 ∈ P, t−1 ≠ y,
t+1 ≠ x, such that c ~ t−1 and a ~ t+1, and let e = (v, v+1) be an edge of C with v, v+1 ∈ N(t), e not incident
to t and e ∉ {(x, a), (c, y)}. Then F_x ≈ B_y.
Walk: F_x → [a→t+1] (t, Q) with Q = (t−1, …, y, c, …, a, t+1, …, x, b) → (≤2 moves, Claim 1 of attack C's Lemma E)
Q with t inserted at e → [t−1 → c] → front y → reversal → [x → a] → (≤2 moves) (t, t+1, …, x, a, …, c, t−1, …, y, b)
→ [t → t−1] = B_y.  (If c ~ t or a ~ t, plain Lemma J applies at (t, t+1) or (t−1, t).)

**Lemma E-CL (vertex extension for CL; PROVED; brute force on all CL-failing configurations with n ≤ 7: 0
violations).** Let t_0 ∈ T with 2·d_{G'}(t_0) ≥ N + 1, p = t_0 − 1, q = t_0 + 1, G⁻ = (G − t_0) + pq,
C⁻ = C − t_0 + pq. Assume |S| ≥ (N − 2)/2 or {p, q} ∩ S ≠ ∅. If CL holds for (G⁻, b, C⁻), then CL holds for (G, b, C).
Proof: lifts = insert t_0 at an eligible edge (at pq if the path uses the new edge pq). Every Hamiltonian path of G⁻
has an eligible edge (2d(t_0) − N ≥ 1). Attack C's Claims 1, 2 (vertex extension) go through; moves that add or
delete pq are lifted through the front attachment (t_0, ·). Some C⁻-cut has its front adjacent to t_0 (counting),
so all lifts of all paths in the CL-component of R_b(G⁻) lie in one component of R_b(G). The C-cuts are lifts at pq
of C⁻-cuts, or front attachments (t_0, C⁻-cut) when t_0 is next to an S-vertex.
No condition on any vertex other than t_0 is used.

**Parity reduction (PROVED, from Lemma E-CL): CL(2h) ⇒ CL(2h+1).** For odd n and δ(G) ≥ (n+1)/2, delete any
t_0 ∈ T (2d(t_0) ≥ n+1 > N+1). Then G⁻ is a graph on n−1 vertices with δ(G⁻) ≥ (n−1)/2 (the bridge only adds),
and C⁻ is a Hamiltonian cycle of G⁻ − b. So CL holds for all n iff it holds for all even n. If T = ∅, CL is trivial.
For even n the same step gives CL(n) ⇐ CL on the deficient odd class: n−1 vertices, d(b) ≥ ⌈(n−1)/2⌉, all other
vertices of degree ≥ (n−2)/2. Ore at b holds there, so this class is covered by CL_Ore.
(Lemma E-CL brute force: n = 8, 6,250 CL-failing configurations, 5,310 lemma instances, 0 violations.)

**Theorem DO (PROVED, from Lemma E-CL).** If the vertices of T can be deleted one at a time (bridging each time) so
that each deleted vertex has 2d ≥ N_cur + 1 in the current graph, and |S| ≥ (N − 2)/2, then CL holds.
Corollaries (PROVED):
* (DO-Δ) CL holds if d_G(t) ≥ n/2 + Δ_T for all t ∉ N[b], Δ_T := max_{t ∈ T} |N(t) ∩ T|, and d(b) ≥ (n−3)/2.
* Under Dirac (n even) any independent set of G'[T] can be deleted first; in general CL_Ore reduces to the
  **low-degree regime** 2d_{G'}(t) ≤ N for every t ∈ T (then d(b) > n/2). (Only T-vertices are deleted, so
  (★) is preserved.)

**Proposition TI (T independent; PROVED, using only B-joins).** Under (★), if T is independent in G', then H_J is
connected. Proof: every T-block is one vertex, so there are exactly |T| runs. For a single-vertex A→B transition t,
the B-joins force every neighbour v of t to satisfy: v−1 ∈ S ⇒ v−1 ∈ A, and v+1 ∈ S ⇒ v+1 ∈ B. So t has at most
one neighbour per run (the last vertex of an A-run, the first of a B-run, or a singleton run), and d(t) ≤ |T| < |T|+1. ∎
(z3: with T–T chords allowed, B-joins alone no longer suffice.)

**Proposition TC (T a clique; PROVED).** Under Dirac, if G'[T] is complete, then H_J is connected: a bad bipartition
has ≥ 4 transition blocks of length ≥ 2, and an internal edge (u, u+1) of another block gives a Lemma-J crossing
c ~ u, a ~ u+1 for any transition block.

**Two-transition lemma under (★) (PROVED).** The propagation proof above only uses that every T-vertex meets every
set of size |S| that does not contain it, which (★) gives. A single-vertex B→A block is excluded directly by
counting (B-joins).

**T-deletion transfer and bridge crossings (PROVED).** Deleting an interior T-vertex t_0 (t_0 ± 1 ∈ T) loses exactly
the "bridge crossings": c ~ t_0−1, a ~ t_0+1, with c ≁ t_0, a ≁ t_0. Each of these is repaired by Lemma J2 as soon as
t_0 has two C-consecutive neighbours other than the forbidden pairs; this always holds when 2d(t_0) ≥ N + 1.
So H_J(G⁻) connected ⇒ H_{J ∪ J2}(G) connected, and CL(G⁻) ⇒ CL(G) (Lemma E-CL).
**Why this does not close the induction.** Dirac is not preserved by T-deletion (half-unit loss). (★) is preserved,
but under (★) alone T-degrees can be as low as |T| + 1, and then neither Lemma J2 nor Lemma E-CL is available.
Everything reduces to the low-degree (★)-regime, where z3 shows that crossings at edges touching T suffice (N ≤ 14).

## Precise remaining gap
**H_J connectivity (equivalently CL via Lemma J) for configurations with ≥ 4 transitions** in the low-degree
(★)-regime: Ore at b, 2d_{G'}(t) ≤ N for every t ∈ T, T neither independent nor a clique. Verified by z3 for every
n ≤ 22 under Ore at b, and every n ≤ 25 under Dirac (N = 24 took 1,291 s).
