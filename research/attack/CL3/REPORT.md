# CL3 — anchored Cycle Lemma under Dirac: PROVED (see notes/CL_PROOF.md)

## Türkçe özet (güncel, 11:00)
- **SONUÇ: CL, Dirac koşulu (δ(G) ≥ n/2) altında her n için KANITLANDI.** Tam metin: notes/CL_PROOF.md.
- Yeni parçalar: (1) **MJ birleşimi** (pencereyi parçalara bölüp ters çevrilmiş parçaları P'nin farklı
  kenarlarına sokma) — açık R_b yürüyüşüyle kanıtlandı, 318k rastgele + küçük N'de tam (exhaustive) mekanik
  kontrol. (2) **En kısa blok teoremi**: ≥ 4 geçiş varsa, en kısa geçiş bloğunda Lemma J, B-birleşimleri ya da
  2 parçalı MJ mutlaka bir çapraz birleşim verir (sayım: ca-konumları T'de ve ardışık değil; η ≤ m−3 ama
  η ≥ 3⌊m/2⌋). 2 geçiş durumu eski iki-geçiş lemmasıyla kapanıyor. Argüman tek ve çift n için doğrudan
  çalışıyor (h = ⌈n/2⌉); parite indirgemesine (E-CL) gerek kalmadı.
- Kullanılan hipotez yalnız: b'ye komşu olmayan her tepe derece ≥ ⌈n/2⌉ ve d(b) ≥ ⌈n/2⌉; S-dereceleri gerekmiyor.
- Yan sonuç: F2'deki (HD) boşluğu yalnız Lemma J ile YANLIŞ (n = 34, 36 karşı örnekleri, dengeli durum dahil);
  MJ eklenince bu örnekler de birleşiyor. Yani doğru hedef "H_J" değil "H_{J ∪ MJ}" idi.
- Makine kontrolleri: yeni teoremin tam hipotezleriyle z3 (N ≤ 29, m ≤ 4), iki-geçiş lemması z3 (N ≤ 23),
  uçtan uca rastgele testler (N ≤ 41, 8.000 deneme, hep bağlı).

## Log
- 08:57 start.
- 09:28 **(HD) as stated in F2 is FALSE.** Counterexample N = 35 (n = 36): pattern
  AAAAATTTTBBBBBTTTTAAAAATTTTBBBBTTTT, |S| = 19, every T-vertex has degree exactly 18 = n/2, H_J has exactly
  2 components (A = {0..4,18..22}, B = {9..13,27..30}). Verified by code/check.py, by the exact port hj_port.py of
  hjtest.c, and by a fresh independent checker code/indep_check.py. File: data/cx35.adj (b = vertex 35).
  BUT: S-vertices have small degree (δ(G) = 8). Under FULL Dirac (S-degrees >= n/2 in G, S-S chords allowed)
  the same pattern is UNSAT (code/patfull.py). So the S-degree condition, dropped in (HD), is essential at large n.
- 09:47 Full-Dirac pattern scans (S-degrees >= n/2 in G, S-S chords allowed): random structured patterns,
  N = 37, 41 (240 patterns), N = 43 (r = 3, 400), N = 45 (400): all UNSAT (code/randfull.py, logs/randfull_*).
  (HD)-type scans at N = 35: transition blocks of length 2 (300 patterns), 3 (300), six 2-blocks (200): 0 bad;
  blocks of length 4: 4 bad patterns out of 408. So the (HD) failure is tied to long (>= 4) transition blocks.
- 09:52 Smallest (HD) counterexample found so far: **N = 33 (n = 34), balanced**: pattern
  AAAATTTTBBBBTTTTAAAAATTTTBBBBTTTT, |S| = 17 = τ+1, all T-degrees 17 = n/2, H_J two components
  ({0..3,16..20} | {8..11,25..28}); data/cx33.adj; checked by check.py, hj_port.py, indep_check.py.
  So the "balanced case (a)" of the F2 plan is false as well. No (HD) counterexample with single-run regions and
  blocks (3,4,4,4) at N = 31 or (3,3,4,4),(3,4,3,4) at N = 29 (code/scanfull.py).
- 09:55 S-degree mechanism (z3, all (HD)-bad patterns found at N = 33, 35): for EVERY interior S-vertex s
  (s-1, s+1 in S) the single extra bound d(s) >= (N-1)/2 makes the pattern UNSAT; for run-end S-vertices it does
  not (code/eachS.py, eachS3.py). Same under (STAR) for the F2 patterns N = 23, 24 (code/eachS2.py): interior
  S-vertices have degree <= 9 there (N = 24). CONJECTURE (S-int): in a bad configuration with T-degrees >= n/2 and
  |S| >= n/2, interior S-vertices have degree < (N-1)/2; hence under full Dirac every S-run has length <= 2.
- 10:10 **New join MJ (multi-piece insertion), PROVED by explicit R_b walk.** Let x, y ∈ S, y ≠ x+1,
  W = [x+1, y−1] = W_1 W_2 … W_k (consecutive nonempty arcs, W_i = [p_i, q_i]), P = [y, x]. If there are pairwise
  distinct u_1, …, u_k ∈ [y, x−1] (any order on P) with q_i ~ u_i and p_i ~ u_i+1 for all i, then F_x ≈ B_y.
  Walk: for i = 1..k: [front p_i → u_i+1], [front u_i → q_i] (W_i^R is now inserted between u_i and u_i+1); then
  [y → b]; then for i = 1..k: [front → p_i], [front u_i+1 → u_i]; result B_y (degenerate moves with target at
  position 2 are skipped). k = 1 is Lemma J. Mechanically checked on 318,251 random instances
  (code/verify_multipiece.py, 0 failures).
  With MJ added (lazy CEGAR, code/cegar_mj.py), ALL known obstructions become UNSAT: the (HD) patterns at N = 33, 35
  (four tested) and the (STAR) patterns N = 23, 24 of F2. MJ with two singleton pieces already joins cx24
  (x = 3, y = 6, W = {4, 5}: each T-vertex of the 2-block has its own pair of consecutive neighbours on P).
- 10:20 **2-block Lemma (PROVED; SAT-checked for all odd N = 7..31, code/verify2block.py).** See §P2 below.
  Consequence with J1: under (HD) every transition block of a (J ∪ MJ)-bad configuration has length >= 3.
- 10:22 **Reduction (PROVED, given the lemmas):** CL for all n ⇐ LBL(m) for every m >= 3, where
  LBL(m) [Local Block Lemma]: N odd, |S| >= (N+1)/2, no transition block of length < m, W = [a, c] a transition
  block of length m (x = a−1 ∈ A, y = c+1 ∈ B) all of whose vertices have degree >= (N+1)/2  ⇒  x and y are joined
  by Lemma J, by MJ, or a or c violates its B-join (a ~ y'+1 with y' ∈ B, or c ~ x'−1 with x' ∈ A).
  Proof of the reduction: take a shortest transition block; m = 1: J1; m = 2: 2-block lemma; m >= 3: LBL(m).
  LBL(m) VERIFIED (z3 + lazy MJ, code/localblock.py with NOSINGLE, NOLESS=m): m = 3: N = 11..21; m = 4: N = 15..21;
  larger N, m running (logs/lbl.log). Without "no shorter transition blocks" the local statement is FALSE
  (m = 3 with a singleton transition elsewhere, N = 9..17; m = 4 with a 3-block elsewhere, N = 15..21) — the
  induction on the shortest block is essential.
- 10:36 LBL results (code/localblock.py, NOSINGLE + NOLESS=m): m = 3 UNSAT N = 11..23; m = 4 UNSAT N = 15..23;
  m = 5 **SAT** at N = 21, 23 (pattern ATTTTTBBBBBBTTTTTAAAA: only 2 transitions, the other block unconstrained) —
  so the purely local lemma fails for m = 5; with exactly 2 transitions the PROVED two-transition lemma applies
  instead (it uses the degrees of one block). Also: LBL is tight — with block degrees (N-1)/2 it fails for
  m = 2, 3, 4 (N = 15..19).
  Current reduction: CL ⇐ [(HD), J ∪ MJ]: 2 transitions: two-transition lemma; shortest block m = 1: J1;
  m = 2: 2-block lemma (PROVED). OPEN: >= 4 transitions with all transition blocks of length >= 3
  (needs N >= 25; LBL(3), LBL(4) VERIFIED locally for N <= 23 even without the 4-transition assumption).

---------------------------------------------------------------------------------------------------
## P. Proofs (PROVED items, complete arguments)

Notation as in F_cyclelemma/notes/LEMMA_J.md: C = (0..N−1), S = N(b), T = V(C)∖S, κ: S → {A, B} constant on
runs; a configuration is *bad* for a join family if no join of the family connects A and B. Arcs [p, q] are
forward. For x, y ∈ S put a = x+1, c = y−1, W = [a, c] (window), P = [y, x].

### P1. Lemma MJ (multi-piece insertion) — PROVED
Let x, y ∈ S, y ≠ x+1. Cut W into consecutive nonempty arcs W = W_1 W_2 ⋯ W_k, W_i = [p_i, q_i] (so p_1 = a,
q_k = c, p_{i+1} = q_i + 1). Suppose there are pairwise distinct u_1, …, u_k ∈ [y, x−1] (in any order along P)
with q_i ~ u_i and p_i ~ u_i + 1 (1 ≤ i ≤ k). Then F_x ≈ B_y in R_b(G).

*Proof (explicit walk).* All moves are front backbites; "[f → z]" means: front f, target z (f ~ z).
Invariant before step i (1 ≤ i ≤ k): the path is (W_i, W_{i+1}, …, W_k, Π_{i−1}, b), where Π_{i−1} is P with
W_1^R, …, W_{i−1}^R inserted into the edges (u_1, u_1+1), …, (u_{i−1}, u_{i−1}+1) (Π_0 = P, read from y to x).
The edge (u_i, u_i+1) is still an edge of Π_{i−1} (the u's are distinct original edges).
Step i: [p_i → u_i+1]: reverses the prefix ending at u_i; the front becomes u_i, and W_i^R now stands
immediately before u_i+1, preceded by W_{i+1}^R … (reversed remainder). Then [u_i → q_i]: q_i is the first
vertex of W_i^R; this reverses the prefix up to the vertex preceding q_i and restores the remaining pieces
W_{i+1} … W_k at the front, with W_i^R inserted between u_i and u_i+1. (If u_i = y and i = k the second move is
void: the front is already y.) After step k the path is (Q, b) with Q = Π_k, a Hamiltonian path of G' from y to x.
Since y ∈ S, [y → b] gives (Q^R, b), a path ending at y that starts with x.
Return: for i = 1..k: [front → p_i], then [u_i + 1 → u_i]. Invariant: the path is
((W_1 ⋯ W_{i−1})^R, x, …, y, b) with the pieces W_i, …, W_k still sitting (forward) in their gaps; the front is
q_{i−1} (resp. x for i = 1), which is adjacent to p_i by a cycle edge (q_{i−1}+1 = p_i, x+1 = p_1). The first move
brings u_i+1 to the front, the second (cycle edge u_i+1 ~ u_i) moves (W_1⋯W_i)^R to the front. (If p_i is at
position 2 the first move is void: the front is already u_i+1.) After i = k the path is (W^R, x, x−1, …, y, b) = B_y.
Every move has its target at position ≥ 3 except the explicitly void ones. ∎
Mechanical check: code/verify_multipiece.py, 318,251 random instances (random graphs, random cuts, random
distinct edges in random order, degenerate positions included), every move asserted legal, end = B_y: 0 failures.
k = 1 is Lemma J. MJ is invariant under reflection of C.

### P2. 2-block Lemma — PROVED
*Let N be odd, |S| ≥ (N+1)/2, and let W = {a, c} (c = a+1) be a transition block of length 2: x = a−1 ∈ A,
y = c+1 ∈ B. If d(a), d(c) ≥ (N+1)/2, then x and y are joined by one of: a B-join at a (a ~ y'+1, y' ∈ B), a B-join
at c (c ~ x'−1, x' ∈ A), Lemma J for (x, y), or MJ for (x, y) with the two singleton pieces {a}, {c}.*
(No condition on any other vertex; S–S chords irrelevant.)

*Proof.* Index P = (p_0 = y, p_1, …, p_{L−1} = x), L = N−2 (odd). Z_a = {i : a ~ p_i}, Z_c = {i : c ~ p_i};
L−1 ∈ Z_a and 0 ∈ Z_c (cycle edges). Since a's only possible neighbour in W is c, |Z_a| ≥ (N+1)/2 − 1 = (L+1)/2,
and likewise |Z_c| ≥ (L+1)/2. Assume none of the listed joins exists:
 (Ba) i ∈ Z_a, i ≥ 1 ⇒ p_{i−1} ∉ B;   (Bc) i ∈ Z_c, i ≤ L−2 ⇒ p_{i+1} ∉ A;
 (J)  no i ∈ [0, L−2] with i ∈ Z_c and i+1 ∈ Z_a;
 (M)  no distinct i, j ∈ [0, L−2] with {i, i+1} ⊆ Z_a and {j, j+1} ⊆ Z_c.
Let E(a) = {i ≤ L−2 : i, i+1 ∈ Z_a}, E(c) likewise. By (M): E(a) = ∅, or E(c) = ∅, or E(a) = E(c) = {u_0}.
Fact: a subset of a path with L (odd) vertices with no two consecutive elements has ≤ (L+1)/2 elements, with
equality only for the even positions; with exactly one consecutive pair it has ≤ (L+1)/2 elements, and if equality
holds its span is ≥ L−2. (Gaps between consecutive elements are ≥ 2, resp. all but one ≥ 2.)
Case E(a) = ∅. Then Z_a = {0, 2, …, L−1}. By (Ba) no odd position is in B. By (J), c is not adjacent to any odd
position (i odd ⇒ i+1 ∈ Z_a), so Z_c ⊆ even positions, hence Z_c = all even positions. By (Bc) no odd position is
in A. So all (L−1)/2 odd positions of P are in T, and τ ≥ (L−1)/2 + 2 = (N+1)/2 > N − |S|. Contradiction.
Case E(c) = ∅: mirror image (Z_c = even positions; (Bc) kills A on odd positions; (J) forces Z_a ⊆ even positions,
hence Z_a = even positions; (Ba) kills B on odd positions). Contradiction.
Case E(a) = E(c) = {u_0}. Then |Z_a| = (L+1)/2 exactly, Z_a has exactly one consecutive pair and contains L−1.
So either (α) Z_a = {1, 3, …, 2j+1, 2j+2, 2j+4, …, L−1} (span L−2), or (β) min Z_a = 0, max Z_a = L−1, all gaps
2 except one gap 1 (at p) and one gap 3 (at q).
(α): (J) forbids c at every i ≤ L−2 with i+1 ∈ Z_a, i.e. at {0, 2, …, 2j, 2j+1, 2j+3, …, L−2}; but 0 ∈ Z_c
(cycle edge c ~ y) — contradiction already (and anyway at most (L−1)/2 positions remain).
(β): (J) leaves for c exactly the (L−1)/2 positions of [0, L−2] not of the form z−1 (z ∈ Z_a), plus L−1; |Z_c| ≥
(L+1)/2 forces Z_c to be exactly this set. Computing it (both orders of the gap-1 at p and the gap-3 at q) one finds
that {q, q+1} ⊆ Z_c, i.e. q ∈ E(c), while E(a) = {p}, p ≠ q. So (M) is violated. ∎
SAT check of exactly these hypotheses and joins: code/verify2block.py, UNSAT for every odd N = 7, 9, …, 31.

### P3. Consequences (PROVED)
(a) [with J1 and the two-transition lemma of LEMMA_J] In a configuration with N odd, all T-degrees ≥ (N+1)/2 and
|S| ≥ (N+1)/2 that is bad for J ∪ MJ: there are ≥ 4 transitions, and every transition block has length ≥ 3.
(b) The (HD) counterexamples of §log (n = 34, 36) and the (★) counterexamples of F2 (n = 24, 25) are NOT
counterexamples to CL: MJ joins them (in cx24: x = 3, y = 6, pieces {4}, {5}).

### P4. Even 2-block Lemma — PROVED
*N even, W = {a, c} a transition block, d(a), d(c) ≥ N/2 + 1 ⇒ Lemma J joins x = a−1 and y = c+1.*
Proof: L = N − 2, Z_a, Z_c as in P2; |Z_a|, |Z_c| ≥ N/2 = (L+2)/2. If Lemma J fails, the sets
Z_c ∩ [0, L−2] and (Z_a − 1) ∩ [0, L−2] are disjoint subsets of the L−1 positions [0, L−2], of sizes ≥ |Z_c| − 1
and ≥ |Z_a| − 1; total ≥ L > L−1. ∎  (SAT check code/verify2block_gen.py, N = 8..26, even without any |S| bound.)

### P5. Lemma J forces dense ends — PROVED
If W = [a, c] (length m) is a transition block and Lemma J fails for (x, y), then g_a + g_c ≤ L + 1 where
g_v = |N(v) ∩ P|, L = N − m (same pigeonhole). Hence, if d(a), d(c) ≥ (N+1)/2, then w_a + w_c ≥ m, where
w_v = |N(v) ∩ W|. In particular a chordless transition block of length ≥ 3 is always joined by Lemma J, and a
transition block of length 3 in a bad configuration is a triangle.

### P6. Status of the proof of CL (Dirac)
CL(all n) ⇐ CL(n even) [parity reduction, LEMMA_J] ⇐ "H_{J ∪ MJ} connected whenever N is odd, all T-degrees
≥ (N+1)/2 and |S| ≥ (N+1)/2" =: (HD+). (HD+) is weaker than full Dirac (no S-degree condition).
PROVED parts of (HD+): exactly 2 transitions (two-transition lemma); a transition block of length 1 (J1) or 2
(P2). OPEN part: **≥ 4 transitions and every transition block of length ≥ 3** (then N ≥ 25).
Evidence for (HD+): CEGAR with MJ on all (HD)/(★) obstructions found (UNSAT); random structured patterns
under (HD) with J ∪ MJ: N = 33 (300 patterns, blocks 3–5), N = 37 (300, blocks 3–6), N = 41 (200, 6 transitions,
blocks 3–4): all UNSAT; N = 45 (blocks 4–7): running (two patterns needed > 5000 CEGAR rounds, rerun).
Under (★) with J ∪ MJ: N = 25 (400), 27 (300, r = 3), 29 (300): all UNSAT.

### P7. Extending the verified range of CL beyond n = 25 (method; results below)
By P3(a) [two-transition lemma, J1, 2-block lemma — all PROVED, none uses S-degrees], a configuration with N odd,
T-degrees ≥ (N+1)/2, |S| ≥ (N+1)/2 that is bad for J ∪ MJ must lie in the OPEN CASE: ≥ 4 transitions, every
transition block of length ≥ 3 (so τ ≥ 12, N ≥ 25). code/enum_open.py enumerates all labelled patterns of the open
case up to rotation, reflection and A/B swap (all three preserve the join families and the hypotheses):
N = 25: 35, N = 27: 567, N = 29: 6,552, N = 31: 59,040 patterns. code/check_open.py checks each pattern with z3
(all chords free except S–S chords, which are WLOG absent; every T-vertex degree ≥ (N+1)/2; all Lemma-J
constraints encoded; MJ instances added lazily, each added clause is a verified MJ certificate).
- N = 25: all 35 UNSAT, already with Lemma J alone (1 solver call each).
- N = 27: all 567 UNSAT, Lemma J alone.
- N = 29, 31: running (logs/open_N29.log, open_N31_s0.log, open_N31_s1.log).
Consequence (VERIFIED, computer-assisted): (HD+) holds for N ≤ 27, hence CL holds for every n ≤ 28 (n even) and,
by the parity reduction, n ≤ 29. [Previously: n ≤ 25.]
- 10:50 **Shortest Block Theorem (PROVED)** — closes the open case; full proof of CL in notes/CL_PROOF.md.
  Let W be a shortest transition block (length m), ≥ 4 transitions, N odd, T-degrees ≥ (N+1)/2, |S| ≥ (N+1)/2.
  Then B-join, Lemma J or two-piece MJ at W gives a cross join. Key count: ca-positions (v ∈ Σ_a, v−1 ∈ Σ_c) are
  T-vertices and never consecutive; a vertex of W that cannot close/open a piece forces η ≤ w_a + w_c + w_t − 2m
  ≤ m − 3, while the ≥ 3 other transition blocks (each ≥ m long) give η ≥ 3⌊m/2⌋. With 2 transitions the old
  two-transition lemma applies. ⇒ **CL holds for all n under δ(G) ≥ n/2.**
  (The 2-block and 3-block lemmas of P2/B3 become special cases; their separate proofs remain valid.)

---------------------------------------------------------------------------------------------------
## FINAL (11:05) — verdict: **CL PROVED for all n under δ(G) ≥ n/2**
Complete proof: notes/CL_PROOF.md (self-contained except Lemma J and the elementary joins of LEMMA_J.md).
The "OPEN part" of §P6 is closed by the Shortest Block Theorem (CL_PROOF §4); the 2-block and 3-block lemmas
(P2, P4, B3 in the log) are special cases of it. The parity reduction is no longer needed: the argument works for
every N with h = ⌈(N+1)/2⌉ (only 2h ≥ N+1 and 4h ≥ 2N+2 are used).
Hypothesis actually used: every vertex t ∉ N[b] has d(t) ≥ ⌈n/2⌉, and d(b) ≥ ⌈n/2⌉. No condition on N(b).
Joins actually used: F_x ≈ B_x, F_x ≈ B_{x+1} (x+1 ∈ S), Lemma J (incl. B-joins), two-piece MJ.

Verification summary (all own code in code/, logs in logs/):
- MJ walk: 318,251 + 15,888 random instances (k ≤ 18 pieces) and all 4,004 two-piece instances on minimal graphs
  with N ≤ 14 — every move legal, endpoint B_y.
- Shortest Block Theorem with exactly its hypotheses/joins (z3): UNSAT for N ≤ 29 (m ≤ 3, ≥ 4 transitions),
  2-transition cases m ≤ 4 (N ≤ 21), odd and even N; SAT in the sanity variants (m = 5 with 2 transitions; degree
  bound lowered by 1). N = 33, m = 4 (first case with long blocks and 4 transitions): UNSAT in 786 s; the
  same model without the MJ clauses is SAT (logs/sbt_N33_m4.log).
- Two-transition lemma with exactly its hypotheses: UNSAT, 11 cases N = 11..23 (odd and even).
- Steps (1)–(4) as pure combinatorics: 3,313 random instances, 0 violations.
- End to end: 8,000 random (D)-configurations (odd and even N ≤ 41) + 3,000 tight long-block configurations: the
  graph generated by consecutive S-vertices, Lemma J and two-piece MJ was always connected.
- Exhaustive pattern checks (z3 + lazy MJ, (D) on all T): open-case patterns N = 25 (35), 27 (567), 29 (6,552);
  four transition blocks ≥ 4: N = 33 (84), 35 (1,668): all UNSAT.
Refuted along the way (data/): (HD) for H_J alone, n = 34 (balanced) and n = 36.
