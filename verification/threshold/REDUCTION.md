# A Jung-based reduction that gives t(12)=4, t(13)=5 and t(14)=5

Written for audit (attack E). Everything below can be checked independently: the three lemmas that carry the logic are short, the search is a finite computation with an exactness proof, and every program and output file is listed in §6.

## 0. Definitions

- **Hamiltonian paths.** A Hamiltonian path is an ordering w_1…w_n of V(G) in which consecutive vertices are adjacent. A path is identified with its reversal.
- **Backbites.** A backbite at w_1 with target w_k (k ≥ 3, w_1w_k ∈ E) produces w_{k−1}…w_1w_k…w_n. It adds the edge w_1w_k and deletes w_{k−1}w_k. Backbites at w_n are symmetric. A backbite is undone by another backbite, so R(G) is an undirected graph.
- **t(n).** This is the least d such that R(G) is connected for every G on n vertices that has a Hamiltonian path and δ(G) ≥ d. Equivalently, t(n) = 1 + max{δ(G) : G has a Hamiltonian path and R(G) is disconnected}.
- **Components and toughness.** c(H) is the number of components of H. G is *1-tough* if c(G−S) ≤ |S| for every S with c(G−S) ≥ 2.
- **σ₂.** σ₂(G) = min{d(u)+d(v) : u≠v, uv∉E}.

**Theorem J** (Jung 1978; stated as Theorem 5 of Bauer–Broersma–Schmeichel, *Toughness in graphs – a survey*, Graphs Combin. 22 (2006)). Every 1-tough graph on n ≥ 11 vertices with σ₂ ≥ n−4 is Hamiltonian.

The survey also mentions a simpler proof for n ≥ 16 by Bauer, Morgana and Schmeichel.

**Lemma 0 (reduction).** Let n ≥ 11, and let G on n vertices have a Hamiltonian path and δ(G) ≥ (n−4)/2. Then one of the following holds:

- G is Hamiltonian; or
- there is a non-empty S ⊆ V with c(G−S) = |S|+1.

*Proof.*
1. σ₂ ≥ 2δ ≥ n−4.
2. If G is 1-tough, it is Hamiltonian by Theorem J.
3. Otherwise some S has c(G−S) ≥ 2 and c(G−S) > |S|. This S is non-empty, because G is connected.
4. Removing the |S| vertices of S from a Hamiltonian path P leaves at most |S|+1 subpaths. Each subpath lies in one component of G−S, and each component contains at least one subpath. So c(G−S) ≤ |S|+1. □

For (n,d) = (12,4), (13,5) and (14,5) we have d ≥ (n−4)/2, so Lemma 0 applies to every G with δ ≥ d.

## 1. Hamiltonian graphs: reduction to the bad orderings of C_n

Fix the labelled cycle C = C_n on 0,…,n−1.

- An *ordering* is a permutation of [n], read as a Hamiltonian path of K_n.
- A *C-adding backbite* is a backbite of K_n whose added edge lies in E(C).
- An ordering π is *good* if some sequence of C-adding backbites leads from π to a Hamiltonian path of C, that is, to some path C−e. Otherwise π is *bad*.
- B_n is the set of bad orderings, taken modulo reversal. Reversal preserves goodness.

**Computing B_n.** We run a reverse BFS from the 2n directed paths C−e over all orderings. The predecessors of q under C-adding backbites are of two kinds:

- *Front:* P = rev(q_0…q_j) q_{j+1}…q_{n−1}, with 1 ≤ j ≤ n−2 and q_jq_{j+1} ∈ E(C).
- *Back:* P = q_0…q_j rev(q_{j+1}…q_{n−1}), with 0 ≤ j ≤ n−3 and q_jq_{j+1} ∈ E(C).

Here is why. If P → q is the front backbite with target P_k (0-indexed, k ≥ 2), then q = rev(P_0…P_{k−1}) P_k… and the added edge is P_0P_k = q_{k−1}q_k; put j = k−1.

The good orderings are exactly the orderings reached by this BFS. Two programs compute B_n:

- `code/cbad.c` keeps a bitmap over all n! orderings and is used for n ≤ 13.
- `code/cbadrot.c` uses the fact that goodness is invariant under the rotations v ↦ v+r. It stores only orderings with q_0 = 0, which is (n−1)! states, and is used for n = 14. `code/expandrot.py` expands its output back to all rotations.

| n | ≤9 | 10 | 11 | 12 | 13 | 14 |
|---|---|---|---|---|---|---|
| \|B_n\| (mod reversal) | 0 | 20 | 264 | 3240 | 35061 | 379092 |

The B_n were checked as follows:

- n = 10, 11: the counts equal those in paper §6.6.
- n = 12: the set is identical to the output of the independent `audit/code/force.c`.
- n = 13: the sets from cbad.c and cbadrot.c+expandrot.py are identical.
- n = 12, 13: cbadrot.c+expandrot.py reproduces cbad.c exactly.
- n = 13, 14: `code/bcheck.py` confirms three necessary conditions. B_n is closed under the dihedral group, closed under C-adding backbites, and contains no path C−e.

Why these checks certify B_n:

- *Every element of B_n is bad.* B_n is closed under C-adding backbites and contains no C-path, so no C-adding sequence starting in B_n can ever reach a C-path.
- *Every ordering outside B_n is good.* Such an ordering was reached by the reverse BFS, so the predecessor formulas above give an explicit C-adding sequence from it to a C-path. Those formulas are the only part of the BFS that could be wrong, and they are validated by the exact agreement with the independent `audit/code/force.c` at n = 12 and with the published counts at n = 10 and 11.

**Lemma H1.** If C ⊆ G, the n paths C−e lie in one component K_C of R(G).

*Proof.* In c_0c_1…c_{n−1}, the backbite at c_0 with target c_{n−1} (position n ≥ 3) deletes c_{n−2}c_{n−1}. Iterating this walks the missing edge around C. □

**Lemma H2.** Suppose C ⊆ G, π is a Hamiltonian path of G and π is good. Then π ∈ K_C.

*Proof.*
1. A C-adding backbite applied to a Hamiltonian path of G is a backbite of G, because the added edge lies in C ⊆ G.
2. Its result is again a Hamiltonian path of G: one edge is removed and one C-edge is added.
3. So the certifying sequence is a walk in R(G) that ends at some C−e. □

**Definitions for T ⊆ B_n.**

- *Potential moves.* For π ∈ T, a potential move is a pair (u,t). Either u = π_0 and t = π_k with 2 ≤ k ≤ n−1 (front), or u = π_{n−1} and t = π_k with 0 ≤ k ≤ n−3 (back). Its result is the ordering given by the backbite formula in K_n.
- *Required edges:* R(T) = E(C) ∪ ⋃_{π∈T} E(π).
- *Forbidden edges:* F(T) = { {u,t} : some π ∈ T has a potential move (u,t) whose result is not in T }.
- *Validity:* T is valid if R(T) ∩ F(T) = ∅.
- *Δ(F):* the maximum degree of the graph ([n], F).

**Lemma H3.**

(a) Let G ⊇ C have R(G) disconnected, and let T be the vertex set of a component of R(G) other than K_C. Then:

- T ⊆ B_n;
- R(T) ⊆ E(G) and F(T) ∩ E(G) = ∅, so T is valid;
- δ(G) ≤ n−1−Δ(F(T)).

(b) Let T ⊆ B_n be non-empty and valid, and put G_T = K_n − F(T). Then C ⊆ G_T, R(G_T) is disconnected, and δ(G_T) = n−1−Δ(F(T)).

*Proof of (a).*
1. T ⊆ B_n by H2.
2. R(T) ⊆ E(G), because C ⊆ G and the paths of T are Hamiltonian paths of G.
3. Suppose {u,t} ∈ F(T) ∩ E(G). Then the corresponding potential move of some π ∈ T is a backbite of G. Its result therefore lies in the component T, which contradicts the definition of F(T).
4. Each vertex v has at least deg_F(v) non-neighbours in G. This gives the degree bound.

*Proof of (b).*
1. Validity gives E(C) ⊆ R(T) ⊆ E(G_T). So C ⊆ G_T, and every π ∈ T is a Hamiltonian path of G_T.
2. A backbite of π ∈ T in G_T adds an edge {u,t} ∉ F(T). By the definition of F(T), its result lies in T. Hence T is a union of components of R(G_T).
3. The paths C−e are good, so T contains none of them. But they are Hamiltonian paths of G_T, so R(G_T) is disconnected. □

**Corollary.** Let h(n) be the maximum δ over Hamiltonian G on n vertices with R(G) disconnected. Then h(n) = max over valid non-empty T ⊆ B_n of n−1−Δ(F(T)). For the inequality ≤, relabel G so that one of its Hamiltonian cycles is C.

### 1.1 The exact search (`code/hamT.c`; `code/hamT.py` is a second implementation, written separately, and agrees for n = 10–14; see `logs/hamT_py_n13.log` and `logs/hamT_py_n14.log`)

For each d we decide whether some valid T has Δ(F(T)) ≤ lim := n−1−d.

**Symmetry.** The dihedral group of C preserves B_n, validity and Δ(F). So we may assume that T contains the dihedral orbit representative of one of its elements. The seeds are these orbit representatives: 2, 13, 145, 1362 and 13643 for n = 10…14.

**closure(T, R).** Repeat until nothing changes. For every π ∈ T and every potential move of π whose edge lies in R:

- if the result is good, report failure;
- otherwise add the result to T and its edges to R.

**decide(T, R, X).** Start from T = closure({ρ}, E(C) ∪ E(ρ)) for a seed ρ, with X = ∅.

1. Compute F = F(T). If Δ(F) ≤ lim, report FOUND.
2. Otherwise pick v with deg_F(v) = Δ(F), and let k = Δ(F) − lim.
3. Let e_1 < e_2 < … be the edges of F at v that are not in X. If there are fewer than k of them, report "none".
4. Branch i: put R' = R ∪ {e_i}. Add to T the results of all potential moves along e_i from paths of T, failing if one of them is good. Run closure, require R' ∩ X_i = ∅ where X_i = X ∪ {e_1,…,e_{i−1}}, and recurse with (T', R', X_i).
5. Stop branching as soon as fewer than k candidates remain outside X_i.

*Soundness.* When FOUND is reported, T is closed under the moves along R. So no edge of R lies in F(T); that is, T is valid. Lemma H3(b) then produces a Hamiltonian graph with δ ≥ d and disconnected R.

*Completeness.* Suppose a valid T* with Δ(F(T*)) ≤ lim exists, and put G* = K_n − F(T*). Then T* is closed in G* (see the proof of H3(b)). We maintain the invariant

> T ⊆ T*, R ⊆ E(G*), X ∩ E(G*) = ∅.

- *Initial node.* Every path added by closure is the result of a G*-backbite from a path in T*, so it lies in T* and is bad. Hence the initial closure does not fail and satisfies the invariant.
- *Branching node.* deg_{G*}(v) ≥ d, so v has at most lim non-neighbours in G*. Hence at least k edges of F(T) at v lie in E(G*), and none of them is in X. Let e_i be the first candidate that lies in E(G*).
  - The edges e_1,…,e_{i−1} are not in E(G*), so X_i ∩ E(G*) = ∅.
  - The new paths are results of G*-moves from T ⊆ T*, so they lie in T* and the closure does not fail.
  - R' ⊆ E(G*), so R' ∩ X_i = ∅.
  - The loop reaches i, because the ≥ k candidates lying in E(G*) all come at or after e_i.
- *Termination.* Each branch adds to R an edge of F(T), and R ∩ F = ∅ after closure. So R grows strictly, and the depth is at most C(n,2).

Thus along the branch that keeps the invariant, the search reaches FOUND. □

**Results** (`logs/hamT_n10.log` … `logs/hamT_n14.log`):

| n | 10 | 11 | 12 | 13 | 14 |
|---|---|---|---|---|---|
| h(n) | 2 | 2 | 2 | 2 | 3 |
| search nodes for d = h(n)+1 (none found) | 2 | 15 | 162 | 1692 | 13595 |

For n ≤ 9, C_n is forcing (B_n = ∅), so h(n) does not exist: every Hamiltonian graph has connected R.

Witnesses, verified by `code/rgx`:

- n = 10, δ = 2: `Ih[JZS@yw`, components 144 and 4.
- n = 14, δ = 3: `MxCXwCBKxc_@?B{f_`, components 3264 and 64. It is Hamiltonian, and it consists of a 6-vertex dense core with four 2-vertex "ears".

**Lower bound for every n: h(n) ≥ ⌊(n−2)/4⌋ for n ≥ 10.**

*Construction (V–V ears).* Take the core K_6 on {0,…,5} and four disjoint cliques E01, E02, E34 and E35 of sizes r_1, …, r_4 ≥ 1, with Σr_i = n−6. Every vertex of E_xy is joined to x and y. Then:

- the graph is Hamiltonian, by the cycle 0 E01 1 4 E34 3 E35 5 2 E02 0;
- δ = min r_i + 1.

The family Φ of Hamiltonian paths of the form [E01] 1 2 [E02] 0 3 [E34] 4 5 [E35] is closed under backbites. Here each ear may be in any internal order, and each half may be swapped, as in [E02] 2 1 [E01] 0 and 3 [E35] 5 4 [E34].

*Why Φ is closed.* An endpoint u ∈ E01 has N(u) = E01 ∪ {0,1}, and all of these vertices lie in the first block. The three possible targets act as follows:

- a target in E01 or the target 1 reorders the ear;
- the target 0 swaps the half.

The back end is symmetric.

The paths C−e are not in Φ, so R is disconnected, and the small component has 4·∏r_i! paths. Choosing min r_i = ⌊(n−6)/4⌋ gives δ = ⌊(n−2)/4⌋.

This is verified with `code/rgxb` (a version of rgx for n ≤ 24) for all ear vectors with n = 10–18 and for (4,4,4,4) at n = 22. See `data/ears/`.

**For 10 ≤ n ≤ 14 the bound is exact: h(n) = ⌊(n−2)/4⌋.**

Consistency with the exhaustive data:

- n = 10: there are 267 Hamiltonian disconnected graphs, all with δ = 2.
- n = 11, δ = 3: all 389,980,895 graphs were checked. 453 are disconnected, and every one of them is non-Hamiltonian with a cut vertex.

## 2. Graphs that are not 1-tough: finite type enumeration

**Setting.** G has n vertices, a Hamiltonian path and δ ≥ d. S ≠ ∅, s = |S|, and c(G−S) = s+1 with components C_0,…,C_s.

**Lemma N1 (pieces).** Every Hamiltonian path P of G has these properties:

- no endpoint of P lies in S;
- no two vertices of S are consecutive on P;
- for each i, P ∩ C_i is one subpath, and it is a Hamiltonian path of G[C_i].

*Proof.*
1. P − S has at most s+1 subpaths. Equality holds only if no endpoint of P is in S and no two S-vertices are consecutive.
2. Each component of G−S contains at least one subpath.
3. There are s+1 components, so there are exactly s+1 subpaths, one per component. □

**Lemma N2 (S–S edges do not matter).** Let G' be G with S made a clique. Then G and G' have the same Hamiltonian paths and the same backbites, so R(G) = R(G'). Also δ(G') ≥ δ(G).

*Proof.*
1. c(G'−S) = c(G−S) = s+1, so N1 also holds in G'. Hence no Hamiltonian path of G or of G' uses an S–S edge, and the two graphs have the same Hamiltonian paths.
2. A backbite at endpoint u with target t adds the edge ut. Since u ∉ S, this is not an S–S edge, so it is present in G exactly when it is present in G'.
3. The deleted edge is a path edge. □

**Lemma N3 (sizes).** A vertex in a component C has degree at most |C|−1+s. Hence |C| ≥ max(1, d−s+1). Also Σ|C_i| = n−s.

`code/nttypes.py n d` lists every pair (s; multiset of sizes) allowed by N3. This list is complete by construction: it ranges over all s ≥ 1 and all partitions into s+1 parts.

- (12,4): s=1: (7,4), (6,5); s=2: (4,3,3); s=3: (3,2,2,2); s=4: (4,1⁴), (3,2,1³), (2,2,2,1,1); s=5: (2,1⁵).
- (13,5): s=1: (7,5), (6,6); s=5: (3,1⁵), (2,2,1⁴); s=6: (1⁷).
- (14,5): s=1: (8,5), (7,6); s=2: (4,4,4); s=4: (2⁵); s=5: (4,1⁵), (3,2,1⁴), (2,2,2,1³); s=6: (2,1⁶).

**Case s = 1 (cut vertex b).**

**Lemma N4.** Let X_i = G[C_i ∪ {b}], and let R_b(X) be the graph on the Hamiltonian paths of X that end at b, where two paths are adjacent when a backbite at the free end turns one into the other (the target may be b). Then R(G) ≅ R_b(X_1) □ R_b(X_2), a Cartesian product. Moreover R_b(X) ≅ R(X^b), where X^b is X plus a new vertex adjacent only to b.

*Proof.*
1. By N1, every Hamiltonian path has the form P = P_1 b P_2 with V(P_i) = C_i. Map P to the pair (P_1b, rev(P_2)b). This is a bijection, because C_1 and C_2 are distinguishable.
2. Consider a backbite at the end u ∈ C_1. Its target lies in N(u) ⊆ C_1 ∪ {b}. It reverses an initial segment of P_1, or exactly P_1 if the target is b. This is precisely the anchored move of P_1b, and it leaves P_2 unchanged. Conversely, every anchored move is such a backbite. The same holds at the other end.
3. For X^b: the pendant vertex z is always an endpoint, with b next to it. No backbite at z is possible, because its only neighbour is at position 2. □

So R(G) is connected if and only if R(X_1^b) and R(X_2^b) are connected. Every vertex of C_i has degree at least d in X_i, and X_i is connected.

`code/anchgen.py k d` enumerates every connected X on k vertices (from `geng -c k`) together with every admissible anchor b:

- if X has exactly one vertex of degree < d, b is that vertex;
- if X has no such vertex, b is any vertex;
- if X has two or more such vertices, there is no admissible b.

`code/rgx` then computes R(X^b) exactly. The values of k are |C_i|+1: {5,6,7,8} for n = 12, {6,7,8} for n = 13 and {6,7,8,9} for n = 14. **All of these R(X^b) are connected.**

**Case s ≥ 2.** By N2 we may assume S is a clique. G is then determined by two things:

- the connected graphs G[C_i] (there are no edges between different components);
- the sets N_S(v) for v ∉ S.

The condition δ ≥ d says |N_S(v)| ≥ d − d_{C_i}(v), plus a check of the S-degrees at the end. `code/toughgen.py n d s sizes…` enumerates the following:

1. for each component, every connected graph on |C_i| vertices (`geng -c`), or a single vertex;
2. every tuple of attachments satisfying the bound;
3. for equal-size components, every multiset of (graph, attachment) choices.

It outputs every resulting graph with δ ≥ d. Isomorphic copies are removed with nauty `labelg` and `sort -u`. Then `code/rgx` computes R(G) exactly, by BFS over all Hamiltonian paths using a perfect ranking.

*Completeness.* Take any such G and its witness S, and let G' be G with S made a clique.

- δ(G') ≥ d, and the same S witnesses c(G'−S) = s+1, with the same components and attachments.
- Each component is isomorphic to the geng representative. Every attachment function on that labelling is enumerated, and the vertices of the clique S are interchangeable. So G' is isomorphic to a generated graph.
- By N2, R(G) = R(G').

**Results** (graphs after deduplication; every R is connected):

| (n,d) | s ≥ 2 types: number of graphs |
|---|---|
| (12,4) | (4,3,3): 14; (3,2,2,2): 9; (4,1⁴): 1350; (3,2,1³): 456; (2,2,2,1,1): 65; (2,1⁵): 647 |
| (13,5) | (3,1⁵): 51; (2,2,1⁴): 17; (1⁷): 44 |
| (14,5) | (4,4,4): 1; (2⁵): 1; (4,1⁵): 1964; (3,2,1⁴): 523; (2,2,2,1³): 68; (2,1⁶): 1238 |

The anchored instances (X,b) checked, by number of vertices k of X:

| (n,d) | k=5 | k=6 | k=7 | k=8 | k=9 |
|---|---|---|---|---|---|
| (12,4) | 5 | 29 | 255 | 4395 | – |
| (13,5) | – | 6 | 36 | 490 | – |
| (14,5) | – | 6 | 36 | 490 | 15308 |

The logs are `logs/types_n12_d4.log`, `logs/types_n13_d5.log` and `logs/types_n14_d5.log`. For n = 14, the s=5 and s=6 lists are checked in one combined file, `data/tough14/all_s56.g6`, split into `part_00`…`part_03`, with outputs `.err`. That file is the exact concatenation of the four type lists; the log records this comparison.

## 3. Conclusion

**Theorem.** R(G) is connected for every G with a Hamiltonian path on n = 12 vertices with δ ≥ 4, on n = 13 vertices with δ ≥ 5, and on n = 14 vertices with δ ≥ 5.

*Proof.*
1. Apply Lemma 0.
2. Hamiltonian G has connected R, because d > h(n) (§1).
3. Graphs that are not 1-tough have connected R (§2). □

The lower bounds come from these examples, each verified by `rgx -m comp`:

| n | δ | graph | construction | components |
|---|---|---|---|---|
| 12 | 3 | `Kz_VwCA?fz~m` | Kazazi A_3(H_2) | 144, 144 |
| 12 | 3 | `Ks`zoOHAWR`N` | K_{3,4} glued at a big-side vertex to K_6 | 1440 ×3 |
| 13 | 4 | `LsaBzx{@?G_b@F` | K_{4,5} glued at a big-side vertex to K_5 | 3456 ×4 |
| 14 | 4 | `Mz_VwCA?_C^n~]~]?` | Kazazi A_4(H_2) | 2880, 2880 |
| 14 | 4 | `MsaBzx{@?G_b@F@F_` | K_{4,5} glued at a big-side vertex to K_6 | 17280 ×4 |

**Hence t(12) = 4, t(13) = 5 and t(14) = 5.** These rest on Theorem J.

## 4. Checks that do not use Jung's theorem

- **n = 11, δ ≥ 4** (exhaustive, `code/rgc`): all 187,095,840 graphs have connected R. In the same class, all 6,609 non-Hamiltonian graphs are not 1-tough (`code/nonham`, `code/tough.py`). This agrees with Theorem J at n = 11.
- **n = 11, δ = 3** (exhaustive): 453 disconnected graphs, all with a cut vertex. This agrees with t(11) = 4 and with h(11) = 2.
- **n = 12, δ ≥ 4 with 24–28 edges** (exhaustive): all 81,961,038 graphs are connected.
- **n = 12, δ ≥ 5** (a partial exhaustive run, stopped by request at the wrap-up): 940 of the 2000 geng res/mod shards are complete, covering 3,924,479,357 graphs, and all are connected. The stop point is recorded in `logs/n12d5/STOPPED.txt`. `code/run_n12d5.sh` resumes the run, skipping completed shards; the rest needs roughly 6 to 9 CPU-hours.
- **Hamiltonian bound h(n), checked on sparse classes** (exhaustive over each class; each disconnected graph found is tested for a Hamiltonian cycle by an independent DP, `code/nonham`):
  - n = 12, δ ≥ 3, 18–22 edges: 6,706,593 graphs. 3,017 are disconnected, all non-Hamiltonian.
  - n = 13, δ ≥ 3, 20–22 edges: 1,750,178 graphs. 3,066 are disconnected, all non-Hamiltonian.
  - n = 14, δ ≥ 4, 28 edges: 88,193 graphs. None is disconnected.

  These agree with h(12) = h(13) = 2 and h(14) = 3; see `logs/hamcheck/summary.txt`.
- **Completeness of the type lists, sampled independently.** `code/typesample.py` builds random graphs of each type with separate code: random connected components and random attachments subject to δ ≥ d. Every sample, after labelg canonicalisation, occurs in the enumerated list; see `logs/typesample_check.log`.

`rgc` is exact and works in three stages:

1. If G contains a spanning P_n², R is connected (Kazazi: P_n² is forcing).
2. Otherwise it takes a Hamiltonian cycle C of G and checks each Hamiltonian path of G that lies in B_C. Such a path must reach a path outside B_C (BFS, stopping at the first exit); by Lemmas H1 and H2 this is equivalent to connectivity.
3. Otherwise it runs a full BFS.

Every reported disconnection is re-verified by a full decomposition. rgc and rgx agree with `audit/code/rg` on all connected graphs with n ≤ 9 (4, 43, 630 and 12,269 disconnected for n = 6–9) and on a slice of n = 10.

## 5. What remains unproved in general

For general n the argument is the same. Lemma 0 holds whenever d ≥ (n−4)/2. What fails is finiteness: B_n grows (|B_15| is out of memory reach), and the type lists grow. The data supports a general conjecture:

- h(n) < ⌊n/2⌋ − 2 for all n. More precisely, we conjecture h(n) = ⌊(n−2)/4⌋ for n ≥ 10. This is exact for n = 10–14, and the V–V ear family (§1) gives the lower bound for every n.
- Non-1-tough graphs with δ ≥ ⌊n/2⌋ − 2 have connected R once n ≥ 14.

A probe of the odd case below the Jung bound also found only connected graphs. The family has τ = 1: S = K_s, Z = s−1 singletons complete to S, and H a non-traceable graph on 6 vertices that is covered by two paths, with minimal attachments; it has n = 2s+5 and δ = s = (n−5)/2. Results (`data/tau1_*`, `data/tau1_15/`):

- n = 13: 1,325 graphs, all connected;
- n = 15: 6,550 graphs, all connected;
- full attachments, s = 3, 4, 5: 18 graphs each, all connected.

Partial evidence at n = 15, δ ≥ 5 (`data/tough15/`):

- The non-1-tough types with s = 2, 3, 4, namely (5,4,4), (3,3,3,3) and (3,2,2,2,2), were enumerated exhaustively: 20, 1 and 9 graphs, all connected.
- For the eight types with s ≥ 5, 230 random members were sampled with `typesample.py` (about 30 per type). All are connected.

This is evidence only, not a proof for n = 15: B_15 is out of reach, Theorem J does not cover δ = 5 there, and the s = 1 anchored case with |X| = 10 was not enumerated.

If both hold, then t(n) = n/2 − 2 for every even n ≥ 12; for even n, d = n/2 − 2 = (n−4)/2, so Jung's theorem applies exactly. For odd n, Jung's theorem needs δ ≥ (n−3)/2. So the same argument would give t(n) ≤ ⌊n/2⌋ − 1 for odd n. Deciding between ⌊n/2⌋ − 2 and ⌊n/2⌋ − 1 for odd n ≥ 15 would need, in addition, the 1-tough non-Hamiltonian graphs with σ₂ = n−5.

## 6. Files and reproduction

All paths are relative to `~/matematik/kazazi/attack/E_threshold`.

- **B_n:** `code/cbad.c`, `code/cbadrot.c`, `code/expandrot.py`, `code/bcheck.py`; data `data/cbad_n10.txt` … `data/cbad_n14.txt`.

  | file | md5 |
  |---|---|
  | cbad_n12 | b5230ab8bb654ceadca6c55d616279ef |
  | cbad_n13 | dfeed182d96ae26cc5ee1682d6b9a788 |
  | cbad_n14 | 5b09c7b573d31a0e2bde5c64b4127554 |

- **Hamiltonian search:** `code/hamT.c` (and `code/hamT.py`). Run as `code/hamT n data/cbad_n$n.txt`; logs in `logs/hamT_n*.log`.
- **Types:** `code/nttypes.py`, `code/toughgen.py`, `code/anchgen.py`, `code/run_types.sh n d`; lists and outputs in `data/tough12`, `data/tough13` and `data/tough14`.
- **Exact R(G):** `code/rgx.c` (ranking plus bitmap, full components) and `code/rgc.c` (pruned connectivity, used for the bulk runs).
- **Bulk runs:** `code/run_n11d4*.sh` and `code/run_n11d3.sh`, with logs in `logs/n11d4`, `logs/n11d3`, `logs/n12d4sparse` and `logs/n12d5`.
- **Examples:** `data/cut_examples.txt`, `data/kazazi_examples.txt`, `data/ham_disc_examples.txt`.

## 7. Lower-bound constructions, with proofs

**(a) Cut-vertex family: D(n) ≥ ⌊(n−1)/3⌋ for n ≥ 7.** Here D(n) = t(n)−1 is the largest δ of a disconnected example.

*Construction.* Let h ≥ 2 and m ≥ h+1. Take K_{h,h+1} with sides A (h vertices) and B (h+1 vertices), choose b ∈ B, and glue a clique K_m to it at b. Then n = 2h+m and δ = h:

- the vertices of B−b have degree h;
- the vertices of A have degree h+1;
- the vertices of K_m − b have degree m−1 ≥ h.

*Proof that R is disconnected.*

1. By Lemma N4, R(G) ≅ R_b(K_{h,h+1}) □ R_b(K_m).
2. A Hamiltonian path of K_{h,h+1} that ends at b has the form b_0 a_1 b_1 … a_h b. Its free end b_0 ∈ B is adjacent only to A. So every move has a target a_j with j ≥ 2.
3. Such a move reverses the prefix b_0 a_1 … b_{j−1}. The A-sequence a_1…a_h becomes a_{j−1}…a_1 a_j…a_h, a prefix reversal of length at most h−1.
4. Hence a_h, the A-vertex next to b, never moves, so R_b(K_{h,h+1}) has at least h ≥ 2 components.
5. With h = ⌊(n−1)/3⌋ and m = n−2h ≥ h+1, this gives D(n) ≥ ⌊(n−1)/3⌋. □

Comparison with Kazazi's D(n) ≥ ⌊n/2⌋−3: the cut-vertex family is strictly better for 7 ≤ n ≤ 11 and n = 13, ties at n = 12 and 14–17, and is worse for n ≥ 18. For every n with 7 ≤ n ≤ 14 it attains the exact value D(n) = t(n)−1 = 2, 2, 2, 3, 3, 3, 4, 4.

**(b) Kazazi's family A_m(H_t): D(n) ≥ ⌊n/2⌋−3 for n ≥ 8.** The proof is in [K, §7]. More generally, R(A_m(H)) has at least as many components as R(H) for every H. The reason is that the edge set of the H-piece changes only by backbites of H at a free end, and S-moves never change it. So the smallest disconnected H (6 vertices; 7 for odd order) gives exactly Kazazi's bound.

**(c) Hamiltonian V–V ears: h(n) ≥ ⌊(n−2)/4⌋ for n ≥ 10.** See §1.

All examples cited in this file are recertified by `code/rgxb -m comp` in one run (`data/cut_examples.txt`, `data/kazazi_examples.txt`, `data/ham_disc_examples.txt`, `data/ears/vv*.txt`).
