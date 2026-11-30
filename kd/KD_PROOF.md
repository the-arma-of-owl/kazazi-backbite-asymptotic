# Kazazi's backbite conjecture holds at δ ≥ (n−1)/2 for odd n (computer-assisted proof)

> Türkçe not: Bu belge KD'nin (tek n için δ ≥ (n−1)/2 ⇒ R(H) bağlı) tam, kendi içinde kapalı ispatıdır.
> İspat bilgisayar destekli: sonlu sayıda "dünya" için türetme sertifikaları üretildi ve bağımsız bir
> denetleyiciyle kontrol edildi. Henüz insan hakemli değil; bağımsız denetim (agent D) GEÇTİ (`audit/AUDIT.md`).

**Status (30 Nov 2026, 02:50): all 4486 worlds certified; `verify_cert.py ... univb nofinite` → VERIFIED
roots=4486; coverage 4486/4486; regeneration identical. Pending: independent audit (agent D).**

Status labels used below: **PROVED** (a complete written argument is given here), **VERIFIED-BY-CHECKER**
(a finite statement checked by the independent checker `kd_release/src/verify_cert.py`), **TESTED** (empirical).
Nothing here has been refereed by a human. Draft of 30 Nov 2026.

## 0. Result

**Theorem KD.** Let m be odd and let H be a graph on m vertices with δ(H) ≥ (m−1)/2. Then the backbite
reconfiguration graph R(H) is connected.

Together with the theorem of Estereg/math-results (δ ≥ n/2 suffices, computer-assisted, Lean-checked), this
says that **minimum degree ⌊n/2⌋ suffices for every n**. For even n the threshold ⌊n/2⌋ = n/2 is Estereg's;
the new case is odd n, one below the Dirac bound (asked in open problem 3 of Estereg's paper; "the (n−1)/2
version" in their review2). Kazazi's examples have δ = ⌊n/2⌋ − 3 and disconnected R(G); whether
δ ≥ ⌊n/2⌋ − 1 or ⌊n/2⌋ − 2 suffices remains open.

Structure of the proof:
1. KD for H ⟺ the fixed-endpoint graph R_b(G) of G = H + b (b adjacent to everything) is connected (§2).
2. Edge-deletion induction from K_n down to G, never touching b; each step is an anchored analogue of
   Estereg's Proposition 4 and needs an anchored Key Lemma KL_u (§3, §4).
3. KL_u reduces to 4486 finite "worlds" (§4), each of which has a derivation in a sound calculus (§5); the
   derivations were found by computer and checked by an independent checker (§6).

## 1. Definitions

Graphs are finite and simple. A Hamiltonian path is a sequence (w_1,…,w_n) of all vertices with
w_i ~ w_{i+1}. A **backbite at the front** with target w_k (3 ≤ k ≤ n, w_1 ~ w_k) replaces it by
(w_{k−1},…,w_1,w_k,…,w_n); a backbite at the back is symmetric. R(G) (Kazazi, arXiv:2610.05068) has the
Hamiltonian paths of G as vertices, a path identified with its reversal, and backbites as edges.
For a vertex b, **R_b(G)** has the Hamiltonian paths ending at b (written front-to-back, w_n = b) and the front
backbites as edges (Pósa rotations; b never moves). A front backbite is invertible (the inverse is the front
backbite with target w_k of the new path), so R_b(G) is an undirected graph. We write X ≈_b X' if X, X' are in
one component of R_b(G).

## 2. Reduction to a universal anchor

**Lemma 2.1 (PROVED).** Let H be a graph on m ≥ 3 vertices and G = H + b, b adjacent to all of V(H). Then R(H)
is connected iff R_b(G) is connected.

*Proof.* The Hamiltonian paths of G ending at b are (Q, b) with Q an oriented Hamiltonian path of H (the last
vertex of Q is adjacent to b). A front backbite of (Q, b) with target w_k, 3 ≤ k ≤ m, is (Q', b) with Q' the
front backbite of Q in H; the target k = m+1 (= b) is always available and gives (Qᴿ, b). Hence R_b(G) is the graph
on oriented Hamiltonian paths of H whose edges are front backbites and reversal. Projecting a walk of R_b(G)
gives a walk of R(H). Conversely a backbite of R(H) at the back of Q is realised as reversal, front backbite;
so any two oriented paths are joined (finish with one reversal if necessary). ∎

(m = 1 is trivial. From now on m ≥ 3 is odd, n := m + 1 ≥ 4 is even and δ(G) ≥ (m−1)/2 + 1 = n/2.)

**Lemma 2.2 (PROVED).** R_b(K_n) is connected for n ≥ 2.

*Proof.* Fix T = (t_1,…,t_{n−1},b). Given P ending at b, let the common suffix of P and T have length s and
r = n − s. If r ≥ 2, the vertex t_r sits at a position i < r of P (positions r+1..n agree with T). If i = 1,
the backbite with target w_{r+1} (index r+1 ≥ 3) reverses the prefix and puts t_r at position r. If
2 ≤ i ≤ r−1, the backbite with target w_{i+1} (≥ 3) first brings t_r to the front. In K_n all targets are
available. The common suffix grows; r = 1 is impossible (the last remaining vertex is t_1). ∎

**Lemma 2.3 ((L1^b), PROVED).** In any graph, if X, X' are Hamiltonian paths ending at b and
|E(X) ∖ E(X')| ≤ 1, then X = X' or X' is one front backbite of X.

*Proof.* Let f = (last(A), first(B)) be the edge of X = (A, B) missing in X'. X' = A ∪ B ∪ {g} with g joining an
end of A to an end of B, g ≠ f. If g = first(A)first(B), X' = (Aᴿ, B), the front backbite with target first(B)
(|A| ≥ 2 since g ≠ f). If g = last(A)last(B) with |B| ≥ 2, X' does not end at b; if |B| = 1, g = f. If
g = first(A)last(B): if |B| ≥ 2, b = last(B) is interior; if |B| = 1, X' = (Aᴿ, b), the backbite with target b. ∎
TESTED: all connected graphs with n ≤ 7, every b (352 834 pairs at n = 7).

## 3. Anchored exits and the anchored edge-deletion step

Fix a graph F on n vertices with δ(F) ≥ n/2, a vertex b, a non-edge e = uv with u, v ≠ b, and J = F + e.
𝒫_e denotes the Hamiltonian paths of J that end at b and use e. Write P ∈ 𝒫_e as (p_1,…,p_n), p_n = b, with
e = {p_m, p_{m+1}}, x := p_m, y := p_{m+1} (1 ≤ m ≤ n−2; the order of u, v along P is arbitrary).

**Definition 3.1 (anchored exit; Estereg's exits with the b-end kept).** For c ∈ [0, n−1] ∖ {m}:
- c < m: c is an exit index if y ~ p_{c+1} and (c = 0 or x ~ p_c); E_c(P) := (p_1..p_c, p_m..p_{c+1}, p_{m+1}..p_n);
- c > m: c is an exit index if x ~ p_c and y ~ p_{c+1}; E_c(P) := (p_1..p_m, p_c..p_{m+1}, p_{c+1}..p_n).
(All adjacencies in F. c = m ± 1 never qualifies since x ≁ y.) E_c(P) is a Hamiltonian path of F ending at b.
Estereg's exit with c = n (which moves b) is excluded.

**Lemma 3.2 (anchored exits exist; PROVED).** If d_F(x) + d_F(y) ≥ n, every P ∈ 𝒫_e has an anchored exit.

*Proof.* If y ~ p_1, c = 0 works. Otherwise let I = {i ∈ [1,n−1] : y ~ p_{i+1}} and I' = {i ∈ [1,n−1] : x ~ p_i}.
All neighbours of y are among p_2..p_n, so |I| = d(y); |I'| ≥ d(x) − 1 (x ~ p_n = b possible). I avoids
m−1, m and I' avoids m, m+1, so both lie in [1,n−1] ∖ {m}, a set of n−2 elements, and |I|+|I'| ≥ n−1. A common
element is an exit index. ∎ TESTED: all connected graphs n ≤ 8, all pairs with d(u)+d(v) ≥ n.

**Remark 3.3.** A front backbite of P ∈ 𝒫_e removes e iff its target is p_{m+1} with p_1 ~ y; the result is
E_0(P). (Front backbites remove the edge (w_{k−1}, w_k).)

**Definition 3.4 (anchored Key Lemma KL(F,e,b)).** For every P ∈ 𝒫_e and every j ∈ [2,n] ∖ {m+1} with
p_1 ~_F p_j, put P' := (p_{j−1},…,p_1,p_j,…,p_n) (for j = 2, P' = P). Then every anchored exit of P is ≈_b (in F)
to every anchored exit of P'. (P' ∈ 𝒫_e; its exits are taken with respect to its own position of e.)

**Proposition 3.5 (anchored Proposition 4; PROVED).** Assume KL(F,e,b). If two Hamiltonian paths Q, Q' of F
ending at b are in one component of R_b(J), they are in one component of R_b(F).

*Proof (Estereg's Proposition 4, front moves only).* Take a walk Q = P_0,…,P_t = Q' in R_b(J). Put S_i = {P_i}
if P_i ⊆ F and S_i = anchored exits of P_i otherwise; S_i ≠ ∅ by Lemma 3.2. We show every element of S_i is
≈_b every element of S_{i+1}.
- P_i, P_{i+1} ⊆ F: the move adds an edge of P_{i+1} ⊆ F, so it is a move of F.
- P_i ∈ 𝒫_e, P_{i+1} ∉ 𝒫_e (or the reverse, using the inverse move): by Remark 3.3, P_{i+1} = E_0(P_i) ∈ S_i,
  and we need all elements of S_i to be ≈_b: this is KL with j = 2 if m ≥ 2. If m = 1, p_1 ∈ {u,v} has an
  F-neighbour p_j with j ≥ 3 (p_2 is not one), the move with target p_j keeps e, and KL for it gives that all
  exits of P_i are ≈_b to all exits of P' (non-empty), hence to each other.
- both in 𝒫_e: the move keeps e, has the form P → P' of Definition 3.4 (or its inverse, which is again such a
  move), and KL applies. ∎

**Theorem 3.6 (PROVED).** Suppose KL(F,e,b) holds for every n, every F on n vertices with δ(F) ≥ n/2 in which b
is adjacent to all other vertices, and every non-edge e of F. Then Theorem KD holds.

*Proof.* Let H, m, n, G = H + b be as in §2. Order the non-edges of G (none contains b) and delete them from K_n
one by one: K_n = F_0 ⊋ F_1 ⊋ … ⊋ F_t = G. Every F_i contains G, so δ(F_i) ≥ n/2, and b is universal in F_i.
R_b(F_0) is connected (Lemma 2.2); Proposition 3.5 with F = F_i, J = F_{i−1} gives R_b(F_i) connected. Hence
R_b(G) is connected, and R(H) is connected by Lemma 2.1. ∎

So everything rests on **KL_u**: KL(F,e,b) when b is universal in F. The rest of this document proves KL_u.

## 4. Reduction of KL_u to finitely many worlds

**4.1 Configurations.** A configuration is 𝔠 = (F, b, u, v, P, j, c1, c2) with F, b universal, e = uv, P ∈ 𝒫_e,
j and P' as in Definition 3.4, c1 an anchored exit index of P and c2 an anchored exit index of the sequence P'
(e sits in P' at positions m', m'+1, with m' = m if j ≤ m and m' = j−1−m if j > m+1; the exit formulas of
Definition 3.1 are applied to P' with x' = p'_{m'}, y' = p'_{m'+1}). The claim of 𝔠 is
X := E_{c1}(P) ≈_b X' := E_{c2}(P'). KL_u is the claim for all configurations.

The **hypotheses** of 𝔠 (all are facts about F): H0 — consecutive pairs of P other than e are edges;
H1 — p_1 ~ p_j; H2 — the exit conditions of c1; H3 — the exit conditions of c2; H_b — b is adjacent to every
vertex; N — u ≁ v. The **named** vertices are u, v, p_1, p_j, b, the vertices occurring in H2, H3, and in
addition every end-vertex of an edge in the symmetric difference E(X) Δ E(X') (this is how the generator names
vertices). Since E(X) Δ E(X') ⊆ {f_1, g_1, g_1', h, p_1p_j, f_2, g_2, g_2'} — the edges cut and created by the
two exits and by the move, h = p_{j−1}p_j — the only vertex this can add is p_{j−1}. So there are at most
2+2+2+2+1+1 = **10** named vertices.

*Remark (audit).* For j ≥ 3 the vertex p_{j−1} is always named, by one of three routes. Let h = p_{j−1}p_j.
- If h ∈ X', then h is a new exit edge, and p_{j−1} is named by H3.
- If h ∈ X ∖ X', then h lies in the symmetric difference.
- If h is in neither, then h = f_1, and p_{j−1} is named by H2.

So the named set is purely positional: {p_1, p_{j−1}, p_j, u, v, b} together with the vertices of H2 and H3. This was checked on all 49,192 configurations with n ≤ 14.

**Lemma 4.2 (new junctions are named; PROVED).** Every edge of X or of X' that is not an edge of P has both
end-vertices named.
*Proof.* The new edges are: of E_{c1}(P), (p_{c1}, p_m) [c1 ≥ 1] and (p_{c1+1}, p_{m+1}) if c1 < m, resp.
(p_m, p_{c1}) and (p_{m+1}, p_{c1+1}) if c1 > m — all named by H2 and e; of P', (p_1, p_j) — named by H1; of
E_{c2}(P'), the analogous pairs in P' — named by H3 and e. ∎

**Lemma 4.3 (segments are never cut; cf. Lemma R1 of Estereg's review2; PROVED).** Let S be a maximal run of
consecutive unnamed vertices of P. Then S is a run of consecutive vertices of X and of X', traversed in one
direction in each.
*Proof.* X, P' and X' arise from P by reversing blocks between "boundaries" (the gap between p_i and p_{i+1}).
The boundaries used are: m (u, v named); j−1 (p_j named); the boundary at c1 (both neighbouring vertices are
named by H2, or c1 = 0 and no cut is made); the boundary of P that corresponds to the P'-boundary c2 (named by
H3), or the new junction (p_1, p_j) of P' (both named). A run of unnamed vertices cannot contain both vertices
next to a used boundary, so it crosses none of them; it stays contiguous and is traversed in one direction. ∎
(Naming more vertices only refines the runs, so the lemma holds for the generator's naming.)
Consequence: an unnamed vertex w has, in X and in X', only P-neighbours as neighbours (Lemma 4.2), so the
direction in which X, X' traverse the run of w is determined by w and its P-neighbour inside the run, or, for
a run of length 1, by either P-neighbour (both are adjacent to w in X and X', or w is an end of the sequence).

**4.4 Worlds.** The world W(𝔠) has as items the named vertices (points) and the maximal unnamed runs
(segments), numbered in the order of X; it records X and X' as item sequences (each segment with the sign of
its traversal in X' relative to X), the facts E = named pairs that are adjacent by H0–H3, H_b or are
consecutive in X or X', and N = {uv}. The generator records H0 and H_b facts only among the vertices named by H1–H3, u, v and b, not for a vertex named only through the symmetric difference. Recording fewer facts only weakens the world, so this is harmless. The anchor b is the last item of X and of X' (a point).

**Lemma 4.5 (PROVED).** 𝔠 is a model of W(𝔠) (Definition 5.1). ∎ (Assign each item to itself; X, X' are the
concatenations by Lemma 4.3; the facts hold in F.)

**Lemma 4.6 (finiteness, cf. Lemma R3 of review2; PROVED).** Let 𝔠̂ be obtained from 𝔠 by deleting all but one
vertex of every segment (renumbering positions). Then W(𝔠̂) = W(𝔠). Since p_1 and p_n = b are named, there are at
most 10 − 1 = 9 segments, so 𝔠̂ has at most 10 + 9 = **19** vertices.
*Proof.* The hypotheses mention only named vertices and their P-adjacencies, which are unchanged; the block
operations act on whole segments (Lemma 4.3), so the item sequences and signs are unchanged. ∎
W(𝔠) depends only on the abstract configuration (n, m, j, c1, c2) (positions), not on F. Hence the set of
worlds is the set of W over all *possible* abstract configurations with n ≤ 19 (possible: no hypothesis is a
loop or equals uv).

**4.7 Computation (VERIFIED by generation).** `kd_release/src/klu.py` (driver `src/gen_worlds.py`) enumerates all abstract configurations with
4 ≤ n ≤ 19 (the bound of Lemma 4.6), builds W (and the world of the swapped pair, keeping the smaller canonical
form, since the claim is symmetric), and finds **4486 distinct worlds**; the count is already the same for every
bound n ≤ 15, 16, …, 19.
The canonical form numbers items by their position in X, so it is a function of the world.

## 5. The calculus (after Estereg's §6, anchored; soundness PROVED)

**Definition 5.1 (world, model).** A world W has items 0..r−1, each a *point* or a *segment*; X = (0,…,r−1);
X' a signed permutation of the items (a segment may be reversed) whose last item is r−1, a point (the anchor);
sets E, N of pairs of points. A *model* of W is a graph F with δ(F) ≥ |F|/2, **in which the anchor vertex b is
adjacent to all other vertices**, together with an assignment of a vertex to each point and a non-empty vertex
sequence to each segment, disjoint and covering V(F), such that the concatenations X and X' (reversing segments
with sign −) are Hamiltonian paths of F, pairs in E are edges and pairs in N are non-edges. W *holds* if X ≈_b X'
in every model. KL_u ⟸ "all 4486 worlds hold" by Lemma 4.5.

**Ports, arrangements.** A point has one port; a segment has two (its first and its last vertex in the
direction of X). An *arrangement* is a signed permutation of the items ending with the anchor; it denotes a
vertex sequence in every model. A *junction* is a pair of consecutive items, i.e. a pair of ports. A pair of
ports is *known* if (K1) it is a pair of points in E, or (K2) it is a junction of X or of X', or **(K3, UNIVB)**
one of the ports is the anchor b. An arrangement is *valid* if all its junctions are known.
- In every model a valid arrangement is a Hamiltonian path ending at b: internal edges of segments are edges of
  X; (K1) are edges by definition; (K2) are edges of X or X'; (K3) are edges because b is universal. PROVED.
- *Port identification* (Estereg, research-k3 Lemma "ports"): for valid arrangements Z, Z',
  |E(Z) ∖ E(Z')| ≤ jd(Z,Z') := number of junctions of Z that are not junctions of Z'. PROVED (all internal
  segment edges are common; a junction common as a port pair gives a common edge; length-1 segments can only
  merge pairs).

**Rule L (leaf step).** Z → Z' with jd(Z,Z') ≤ 1. Sound: by port identification and Lemma 2.3, Z' = Z or Z' is
one front backbite of Z, in every model.

**Rule R (Rot_b).** Let Z = (Z°, b), Z' = (Z'°, b) be valid, with Z° consisting of at least 3 items; let the pair (exit port of the last item of Z°,
entry port of the first item of Z°) be known, and let Z'° be a cyclic rotation of Z° or of its reflection
(reverse order, flip segment signs). Then Z ≈_b Z'.
*Soundness.* In a model, Z° closed by the known pair is a Hamiltonian cycle C of F − b, Z is C cut at one edge
and continued to b, and Z' is C (same or opposite direction) cut at another edge (an item junction or the closing
pair) and continued to b. Lemma 5.2 applies.

**Lemma 5.2 (cycle lemma for a universal anchor; PROVED).** Let b be adjacent to all other vertices of F
(n ≥ 4) and C a Hamiltonian cycle of F − b with a fixed direction (x⁺ successor, x⁻ predecessor). For x ∈ V(C)
let F_x = (x⁺, x⁺⁺, …, x⁻, x, b) and B_x = (x⁻, x⁻⁻, …, x⁺, x, b). All F_x, B_x lie in one component of R_b(F).
*Proof.* The front of F_x is x⁺ ~ b; the backbite with target b (index n) gives (x, x⁻, …, x⁺⁺, x⁺, b) = B_{x⁺}.
The front of B_y is y⁻ ~ y (an edge of C); the backbite with target y (index n−1 ≥ 3) gives
(y⁺, …, y⁻, y, b) = F_y. So F_x ≈ B_{x⁺} ≈ F_{x⁺}; going round C, all F_x are equivalent, and B_x ≈ F_x. ∎
(For a general anchor this "cycle lemma" is the main open ingredient of the fixed-endpoint conjecture; with a
universal anchor it is the triviality above. This is why the universal-anchor case is accessible.)

**Rule S (split, Estereg's Lemma 1).** *Lemma 1* (Estereg; credited by them to Flandrin–Li–Shu, Discrete Math.
307 (2007)): if δ(F) ≥ |F|/2, y_1..y_n is any ordering of V(F) and c, c' are any vertices (c = c' allowed), then
c ~ y_1, or c' ~ y_n, or there is i with c ~ y_{i+1} and c' ~ y_i. (Proof: if the first two fail,
|{i : c ~ y_{i+1}}| = d(c) and |{i : c' ~ y_i}| = d(c') are subsets of [1,n−1] with d(c)+d(c') ≥ n.)
A split of W is given by an arrangement-like ordering Y (any signed permutation of the items; the anchor may be
anywhere) and c, c' ∈ {points} ∪ {"first vertex of Y", "last vertex of Y"}. Its children are:
0. naming: if c or c' is the first (last) vertex of Y and that item is a segment S, two cases: S is a single
   vertex (it becomes a point) or S = (a, S°) in the direction of Y (a new point a and a new segment);
1. (α) c ~ y_1 (y_1 named as in 0; omitted if c = y_1); (β) c' ~ y_n likewise;
2. (γ) for every consecutive pair (y_i, y_{i+1}) of Y: at a junction of two items, each end named as in 0; or
   inside a segment S = (L, p, q, R) in Y-direction with L, R each empty or a new segment (4 cases); add
   c ~ y_{i+1}, c' ~ y_i, and c ≁ y_1, c' ≁ y_n when y_1, y_n are points (legitimate: γ is used only when α, β
   fail); omit the case if c = y_{i+1} or c' = y_i;
3. drop children with E ∩ N ≠ ∅.
*Soundness:* every model of W is a model of at least one child (Lemma 1 holds in F; a vertex of a segment is
its only vertex, its first/last vertex, or an inner vertex; refinements of segments keep the model property).
This is Estereg's split rule (PROOF.md §6, review2 §1b) verbatim; the anchor and Rule K3 do not affect it.

**Derivations.** W is derivable if a chain of Rules L/R leads from X to X' through valid arrangements, or some
split has all children derivable. A child supplied in a certificate may be weaker than the computed case
(same items and X', facts ⊆ the case's facts); every model of the case is then a model of the child.
**Theorem 5.3 (PROVED):** a derivable world holds (induction on the derivation).
Not used in the KD certificates: Estereg's rotation (F2) and backbites at the back (they move b), the
"finite world" leaf, suffix induction (all available in the code, all switched off for KD).

## 6. Certificates and the checker

**6.1 Search (untrusted).** `kd_release/src/cprove.c` (C) searches derivations: iterative deepening on split
depth; split candidates Y = arrangements reachable from X or X' by leaf steps, their cyclic shifts, and all
(c, c') pairs; best-first ordering of candidates by the number of children that are not leaves. Options used
for KD: UNIVB=1 (rule K3), ROTB=1 (rule R), leaf step jd ≤ 1, no finite leaves, no suffix induction, depth ≤ 4.
The prover's correctness is irrelevant for soundness: only the checker is trusted.

**6.2 Checker (trusted part).** `kd_release/src/verify_cert.py` (≈ 300 lines of Python) shares no code
with the prover or the world generator. For every certificate node it re-reads the world, recomputes the
known port pairs (K1–K3), and:
- leaf: checks that the chain starts at X and ends at X', that every arrangement is a signed permutation of the
  items ending with the anchor and has only known junctions, and that every step has jd ≤ 1 or is a Rule-R step
  (it recomputes the canonical cyclic form of both prefixes and the closing pair itself);
- split: recomputes all cases of Rule S from (Y, c, c') with its own implementation of naming and refinement,
  drops inconsistent cases, and requires every case to imply one of the supplied children (same items, same X',
  facts contained); then checks the children recursively;
- rejects finite leaves when called with `nofinite`.
At the root it checks that the certificate's world is the stated world; `kd_release/src/coverage_ku.py`
checks that the stated worlds are exactly the 4486 generated worlds.

**6.2b Statistics (VERIFIED-BY-CHECKER, `logs/verify_release.log`, `logs/cert_stats.log`).** 4486 certificates,
one per world (worlds of 4 to 15 items: 2, 22, 91, 252, 503, 772, 917, 852, 606, 325, 120, 24 by size). Split
depth: 0 for 2506 worlds, 1 for 1030, 2 for 664, 3 for 285, 4 for 1. In total 5250 split nodes with 124 319
recomputed cases, 122 063 leaves and 1 040 047 leaf steps (106 658 of them Rule R); the checker processes all
of them in a few minutes (pure Python): `VERIFIED roots=4486`. Coverage: 4486 of 4486 generated worlds,
no root outside the list. Regeneration with n ≤ 19 reproduces the list exactly. No finite leaves, no suffix
induction; leaf steps are front backbites (jd ≤ 1) or cycle rotations (Rule R). Compressed size 6 MB.

**6.3 Checker tests.** Mutation tests on KD certificates (`src/mutate_ku.py`, `logs/mutation_tests.log`):
dropped split child 20/20 rejected, c ↔ c' exchanged 14/14 rejected, chain step deleted 20/20 rejected,
certificates checked without the `univb` flag (so without Rules R, K3) 10/10 rejected; unmutated 20/20
accepted. (Earlier, on the level-2 certificates: 58/58 mutations rejected.)

**6.4 End-to-end replay (TESTED).** `kd_release/src/replay.py` takes random graphs H on m ∈ {5, 7, 9} vertices
with δ(H) ≥ (m−1)/2, G = H + b, random non-edges, paths P ∈ 𝒫_e, moves and exits, finds a certified world of
which the concrete configuration is a model by brute-force matching (not by the generator), follows the
certificate (at a split it finds a child the concrete instance satisfies), and checks every leaf step on the
graph: a genuine front backbite, or (Rule R/K3 steps) R_b-connectivity by BFS. With the final certificate set:
**956 random configurations (n = 6, 8, 10), all replayed, every configuration matched a certified world**
(`logs/replay_release.log`; 2013 front backbites and 282 rotation steps checked on the concrete graphs).

**6.5 Vertex-level tests of the reduction (TESTED).** For all graphs with δ ≥ n/2 and n ≤ 9 (all non-edges,
all b, all P ∈ 𝒫_e, all moves, all exit pairs; 8.2·10⁹ configurations at n = 9) anchored exits exist, are
Hamiltonian paths ending at b, and the anchored Key Lemma holds (`kd_release/src/klbtest.c`).

## 7. What is taken from Estereg, and what is new

Taken from Estereg/math-results, kazazi-backbite-conjecture (PROOF.md, review2/REVIEW.md, research-k3/REPORT.md,
paper), with credit; re-implemented from their text, none of their code was read or run:
- the edge-deletion induction from K_n, the notion of exits and Proposition 4 (§3);
- Lemma 1 (crossing lemma; they credit Flandrin–Li–Shu 2007) and the split rule built on it (Rule S);
- the reduction of a Key Lemma to finitely many "worlds" of points and segments, with the "segments are never
  cut" and "shortening" lemmas (review2's R1–R3, adapted here as Lemmas 4.3, 4.6);
- the macro leaf rule and port identification (research-k3), used here only with jd ≤ 1;
- the idea of an independent checker and of mutation tests.

New here (this attack, B):
- the anchored setting: R_b, anchored exits (Definition 3.1), Lemma 3.2 (only d(u)+d(v) ≥ n is needed), the
  anchored Proposition 3.5 with front moves only, (L1^b) (Lemma 2.3), R_b(K_n) (Lemma 2.2);
- the reduction KD ⟺ R_b(H + b) connected (Lemma 2.1) and the induction that never deletes an edge at b
  (Theorem 3.6), which keeps b universal throughout;
- the universal-anchor cycle lemma (Lemma 5.2) and the rules R (cycle rotation) and K3 (UNIVB) it justifies —
  the anchored substitute for Estereg's rotation (F2), which is unavailable when b is fixed;
- the world generator for the universal-anchor configurations (4486 worlds, n ≤ 19 bound), the C prover, the
  independent checker and all certificates.

## 8. Caveats and threats to validity

- Computer-assisted; the checker, the generator and the prover were written by the same author (an AI agent),
  in one session. The checker shares no code with the prover or the generator, but a conceptual error in the
  definition of worlds or of the split rule common to all three would not be caught by the checker; it would
  have to survive the concrete replay (§6.4) and the vertex-level tests (§6.5).
- The trusted base is: Lemmas 2.1–2.3, 3.2, Proposition 3.5, Theorem 3.6, Lemmas 4.2–4.6 (paper proofs above),
  the soundness of Rules L, R, S and K3 (§5), the generator `gen_worlds.py` + `klu.py` + `klgen.py` +
  `worldgen.py` + `anch.py` + `export_worlds.py` (the list of worlds), and `verify_cert.py` + `coverage_ku.py`.
- Not refereed by a human. An independent audit by a second agent, with its own generator, checker and semantic replay, passed with no flaw found; see `audit/AUDIT.md`.
- No Lean formalisation (Estereg's Lean development covers their unanchored calculus, not this one).

## 9. Relation to the fixed-endpoint conjecture FE (context; not needed for KD)

FE: δ(G) ≥ n/2 ⇒ R_b(G) connected for every b. Lemma 2.1 shows FE(n+1) ⇒ KD at order n (n odd), so KD was a
necessary condition for FE. Attack A proved FE(2h) ⇒ FE(2h+1) and identified KD as the universal-anchor part of
the open even step. With KD, by the reduction R1 of `REPORT.md` (FE(n) ⟺ KD(n−1) ∧ KL_b(n) for even n), FE for
even n is equivalent to the anchored Key Lemma for edges at b, KL_b; that part needs the cycle lemma for a
non-universal anchor (open; Lemma 5.2 fails to generalise, see REPORT.md §6) and is not claimed here.
