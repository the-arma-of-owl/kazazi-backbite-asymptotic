# Attack C — the asymptotic anchored backbite theorem: proof draft

*Working document (30 Nov 2026). Every statement carries a label: **PROVED**, **VERIFIED-COMPUTATIONALLY
(range)** or **CONJECTURED**. Lean is not attempted; statements are written with explicit quantifiers so
that they can be formalised.*

## 0. Status in one paragraph

**Theorem A (δ ≥ (1/2+γ)n) is NOT proved.** PROVED:
- the vertex-extension lemma with closure (Lemma E; gap **G2 closed**);
- all-anchor propagation (Lemma HP);
- the random-phase lemma (Lemma RP);
- bases K_{a,a}, K_{a,a,a}, K_{1,t,t} and K_{a,a} + v_0 (Lemma KB);
- as a corollary, the **anchored theorem for δ ≥ (2/3+γ)n (Theorem A′)**.

Gap **G1** is reduced (**Theorem D**) to a purely extremal statement, **(BL-star)**: in every graph F with
δ(F) ≥ (1/2+ε)r, majority growth of weights from some "star" (a class together with its neighbourhood)
reaches a typical weighting. (BL-star) holds for **all 4,794 graphs F with δ(F) > r/2 and r ≤ 10**
(exhaustive). Proposition OB shows that bases inside N[b], or Hamiltonian-connected bases such as triangles,
cannot work below 2n/3, and that the half-global K_{a,a}-star is what escapes OB. Equivalent formulations:
(G1-blow) (Theorem C) and the stronger (PG).

## 1. Notation

* Graphs are finite and simple. For a graph H and c ∈ V(H), HP(H,c) is the set of Hamiltonian paths of H
  ending at c, written front to back: P = (p_1,…,p_h), p_h = c. The *front* of P is p_1.
* A *move* on P: choose 3 ≤ k ≤ h with p_1p_k ∈ E(H); the result is (p_{k−1},…,p_1,p_k,…,p_h). It deletes
  the pair p_{k−1}p_k and adds p_1p_k; it never changes p_h. Moves are invertible (the inverse of the move
  with target p_k is the move from p_{k−1} with target p_k).
* R_c(H): the graph on HP(H,c) whose edges are moves. We write **conn_c(H)** for: HP(H,c) ≠ ∅ and R_c(H) is
  connected.
* A *spanning supergraph* of H is a graph H' with V(H') = V(H) and E(H') ⊇ E(H). We write H' ⊒ H.
* **Closure property.** 𝒫*_c(H) means: conn_c(H') for every H' ⊒ H.
* An *ordering* of V(J) is a Hamiltonian path of the complete graph on V(J). A move on an ordering is
  *J-adding* if the added pair p_1p_k is an edge of J. A pair of consecutive vertices of an ordering is
  *bad* if it is not an edge of J.
* **Pósa-good.** b is Pósa-good in J if there is P_0 ∈ HP(J,b) such that every ordering of V(J) ending
  at b can be transformed into P_0 by J-adding moves.
* F_c(H) = { p_1 : (p_1,…,p_h) ∈ HP(H,c) } (the possible fronts).

## 2. Basic tools

**Fact 1 (forcing; PROVED).** If J is a spanning subgraph of H and b is Pósa-good in J, then 𝒫*_b(H).

*Proof.* Let H' ⊒ H and P ∈ HP(H',b). P is an ordering of V(J) ending at b; a J-adding move applied to an
ordering all of whose consecutive pairs are H'-edges again has this property (it adds a J-edge ⊆ E(H') and
deletes a pair). So the J-adding sequence from P to P_0 is a walk in R_b(H'). Hence every vertex of R_b(H')
is joined to P_0 ∈ HP(J,b) ⊆ HP(H',b). □

**Fact 2 (monotonicity; PROVED).** If b is Pósa-good in J then b is Pósa-good in every J' ⊒ J; if
𝒫*_c(H) then 𝒫*_c(H') for every H' ⊒ H. (Immediate from the definitions.)

**Lemma D (decomposition; PROVED — `conjecture/RESULTS.md` §3.1, Lean `rbConnected_of_decomposition`).**
Let |V(G)| = n ≥ 3, c ∈ V(G), and for p ∈ N(c) let X_p ⊆ HP(G,c) be the set of paths whose vertex before
c is p.
(a) (…,p,c) ↦ (…,p) is a bijection X_p → HP(G−c,p); a move with target position ≤ n−1 maps X_p to X_p and
corresponds exactly to a move of R_p(G−c), and every move of R_p(G−c) arises so.
(b) The move with target c, applied to (f,…,p,c) with f ∈ N(c), gives (p,…,f,c) ∈ X_f.
(c) Let Π ⊆ N(c). If R_p(G−c) is connected for every p ∈ Π, the graph Γ on Π (p ~ f iff G−c has a
Hamiltonian path with ends p and f) is connected, and every P ∈ HP(G,c) is R_c(G)-connected to some element
of ⋃_{p∈Π} X_p, then R_c(G) is connected.

*Proof.* (a), (b): the move with target position k keeps positions k,…,n, so for k ≤ n−1 the last two
vertices are kept and the front and target lie in G − c. (c): each X_p (p ∈ Π) is connected by (a); if
p ~ f in Γ, take a Hamiltonian path Q of G − c from f to p: (Q,c) ∈ X_p and by (b) its move with target c
(legal since f ∈ N(c)) lies in X_f. □

**Lemma DF (decomposition for forcing; PROVED).** Let J be a graph with |V(J)| ≥ 3, b ∈ V(J), and
∅ ≠ Π ⊆ N_J(b). Assume
* (DF1) every p ∈ Π is Pósa-good in J − b;
* (DF2) the graph Γ on Π (p ~ f iff J − b has a Hamiltonian path with ends p, f) is connected;
* (DF3) every ordering of V(J) ending at b can be transformed by J-adding moves into an ordering whose
  vertex before b lies in Π.
Then b is Pósa-good in J.

*Proof.* Let σ be an ordering ending at b. By (DF3) σ ⇝ (τ,p,b) with p ∈ Π. The ordering (τ,p) of
V(J−b) ends at p; by (DF1) it can be brought by (J−b)-adding moves to a fixed Q_p ∈ HP(J−b,p). Each of
these moves has its target at a position ≤ |V(J)|−1 of (τ,p,b), adds an edge of J − b ⊆ J and keeps the
suffix (p,b); so σ ⇝ (Q_p,b), a J-path. All J-paths (Q,b) with Q ∈ HP(J−b,p), p ∈ Π, lie in one component
of R_b(J): for fixed p by (DF1) and Lemma D(a), and for p ~ f in Γ by Lemma D(b). Moves between J-paths
are J-adding and reversible, so every σ reaches the fixed path (Q_{p_0},b). □

**Lemma RF (reach by deletion; PROVED).** Let J be a graph, b ∈ V(J), w ∈ V(J) ∖ {b}. Assume
* b is Pósa-good in J − w, and
* (AV) for all distinct x, y ∈ V(J) ∖ {w}, some Hamiltonian path of J − w ending at b does not contain x
  and y as consecutive vertices.

Then every ordering of V(J) ending at b can be transformed by J-adding moves into an ordering with front w.

*Proof.* Let σ end at b and suppose w = σ_i with 2 ≤ i ≤ N−1 (if i = 1 we are done); let x = σ_{i−1},
y = σ_{i+1} (possibly y = b). O := σ − w is an ordering of V(J − w) ending at b, with x,y consecutive.
Choose P* ∈ HP(J−w,b) in which x,y are not consecutive (AV). Since b is Pósa-good in J − w and moves between
(J−w)-paths are reversible, there are (J−w)-adding moves O = O_0 → O_1 → … → O_r = P*. Let t be the first
index for which x,y are not consecutive in O_t; then the move O_{t−1} → O_t deletes exactly the pair {x,y}
(a move deletes one consecutive pair and creates one, and the created pair (front, target) cannot be the
deleted one). For s < t let σ_s be O_s with w inserted between x and y. For s ≤ t−2 the move O_s → O_{s+1}
(front u_1, target u_k, k ≥ 3, deleted pair u_{k−1}u_k ≠ {x,y}) is legal in σ_s and gives σ_{s+1}: the front
of σ_s is u_1 because w is not first; the target has position ≥ 3 and predecessor u_{k−1} because w does not
sit between u_{k−1} and u_k; the added pair u_1u_k ∈ E(J−w) ⊆ E(J); and the reversed prefix contains w iff it
contains both x and y, so w stays between x and y. For s = t−1 the deleted pair is {u_{k−1},u_k} = {x,y}; in
σ_{t−1} the target u_k is preceded by w, so the same move is J-adding, deletes w u_k and produces
(w, u_{k−1}, …, u_1, u_k, …) = (w, O_t), whose front is w. □

*Remark.* Lemma RF needs no adjacency of w. Combined with Lemma DF it gives the two-branch recursion
**b Pósa-good in J ⟸ [∀p ∈ Π: p Pósa-good in J − b] ∧ (DF2) ∧ [∃ w ∈ Π: b Pósa-good in J − w, and (AV)]**
(after w becomes the front, one more J-adding move with target b makes w the vertex before b).

## 3. Vertex extension with closure — gap G2 closed

**Lemma E (closure extension, old anchor; PROVED).** Let H be a graph on h ≥ 2 vertices, c ∈ V(H), and let
G = H + v where v is a new vertex with N_G(v) = N ⊆ V(H). Assume
* (i) 𝒫*_c(H);
* (ii) |N| ≥ h/2 + 1;
* (iii) F_c(H) ∩ N ≠ ∅.

Then 𝒫*_c(G).

*Proof.* Let G' ⊒ G and put H' = G' − v (so H' ⊒ H) and N' = N_{G'}(v) ⊇ N. By (i), conn_c(H') and
conn_c(H'+e) for every pair e. We show conn_c(G').

*Eligible edges and lifts.* Let P = (p_1,…,p_h) ∈ HP(H',c). An edge p_jp_{j+1} of P is *eligible* if
p_j, p_{j+1} ∈ N'. The |N'| vertices of N' form at most h − |N'| + 1 maximal runs along P, so P has at least
2|N'| − h − 1 ≥ 1 eligible edges by (ii). Inserting v into an eligible edge e gives the *lift* P_e ∈ HP(G',c).
If p_1 ∈ N', the *front attachment* (v,P) ∈ HP(G',c).

*Claim 1.* If p_1 ∈ N', then (v,P) is R_c(G')-connected to every lift of P. — For the eligible edge p_1p_2
the move from v with target p_2 gives (p_1,v,p_2,…) = P_{p_1p_2}. For an eligible edge p_jp_{j+1}, j ≥ 2: the
move from v with target p_{j+1} (position j+2) gives (p_j,…,p_1,v,p_{j+1},…), and then the move from p_j with
target v (position j+1 ≥ 3; p_j ∈ N') gives (p_1,…,p_j,v,p_{j+1},…) = P_{p_jp_{j+1}}.

*Claim 2.* Let P → Q be a move of R_c(H') with front p_1 and target p_k, deleting g = p_{k−1}p_k. Then every
lift of P is connected to some lift of Q. — If e ≠ g is eligible in P, the same move is legal in P_e (the
front is still p_1; p_k has position ≥ 3 and predecessor p_{k−1}; p_1p_k ∈ E(G')) and yields Q_e (v travels
with the reversed prefix), and e is eligible in Q. If e = g, then in P_g the target p_k is preceded by v,
so the move from p_1 with target p_k yields (v,p_{k−1},…,p_1,p_k,…) = (v,Q), a front attachment
(p_{k−1} ∈ N'), which by Claim 1 is connected to every lift of Q.

*Claim 3.* All lifts of all P ∈ HP(H',c) lie in one component K of R_c(G'), and K contains every front
attachment. — By (iii) there is P* ∈ HP(H,c) ⊆ HP(H',c) with front in N ⊆ N'. All lifts of P* are
connected (Claim 1). Given P, take a walk from P to P* in R_c(H') (connected by (i)); by Claim 2, each lift
of P is connected to some lift of P*. Front attachments are connected to lifts by Claim 1.

*Claim 4 (the former gap G2).* Every Q ∈ HP(G',c) lies in K. — If v = q_1, Q is a front attachment. Otherwise
v = q_i with 2 ≤ i ≤ h (v ≠ c); put x = q_{i−1}, y = q_{i+1}. If xy ∈ E(H'), Q is the lift of Q − v at the
eligible edge xy. Otherwise O := Q − v ∈ HP(H'+xy, c), and conn_c(H'+xy) holds by (i). Take a walk
O = O_0 → … → O_r in R_c(H'+xy) to some element of HP(H',c) (non-empty). Let t be the first index with
xy ∉ O_t. Exactly as in the proof of Lemma RF, the moves O_s → O_{s+1} (s ≤ t−2) are legal moves of G'
between the paths Q_s = O_s with v inserted between x and y (the added edge is an edge of H'+xy that is not
xy, since xy already lies on O_s, hence an edge of H'), and the move O_{t−1} → O_t, which deletes xy, is a
legal move of G' turning Q_{t−1} into (v,O_t) with O_t ∈ HP(H',c) and v adjacent to the second vertex — a
front attachment. Hence Q ∈ K.

So HP(G',c) = K ≠ ∅, i.e. conn_c(G'). □

*What changed with respect to `conjecture/RESULTS.md` §3.3.* The induction hypothesis is the closure
property 𝒫* instead of conn; this makes Claim 4 a two-line translation instead of an open multi-step Pósa
argument. Moreover Claim 2/3 replace the old one-step counting for "(a_c), q_1 ∉ N(v)", so the condition
δ(H) + d(v) ≥ h+3 used there is no longer needed.

**Lemma Fr (fronts grow; PROVED).** Under the hypotheses of Lemma E, F_c(G) ⊇ F_c(H) ∪ {v}. In
particular, if |F_c(H)| ≥ h/2 then |F_c(G)| ≥ (h+1)/2, and if moreover u is a further vertex with
|N(u) ∩ V(G)| ≥ (h+1)/2 + 1, then F_c(G) ∩ N(u) ≠ ∅.

*Proof.* A lift of a path with front x has front x (v is never inserted before the first vertex), and every
path of H has an eligible edge (G is the case G' = G of the proof above); (v,P*) has front v. For the last
statement: F_c(G) ⊆ V(G) ∖ {c} and |N(u) ∖ {c}| ≥ (h+1)/2, so the two sets cannot be disjoint inside the
h-element set V(G) ∖ {c}. □

**Corollary EG (growth; PROVED).** Let H_0 be a graph, c ∈ V(H_0), with 𝒫*_c(H_0) and
|F_c(H_0)| ≥ |H_0|/2. Let v_1, v_2, …, v_m be new vertices and H_j = H_{j−1} + v_j, where
|N(v_j) ∩ V(H_{j−1})| ≥ |H_{j−1}|/2 + 1 for every j. Then 𝒫*_c(H_j) for all j; in particular R_c(H_m) is
connected. — Induction with Lemma E and Lemma Fr. □

**Lemma V (new vertex as anchor; PROVED).** Let H be Hamiltonian-connected and assume 𝒫*_a(H) for every
a ∈ V(H). Then 𝒫*_v(H+v) for every new vertex v with N(v) ≠ ∅. — Lemma D(c) in G' ⊒ H + v with
Π = N_{G'}(v); each X_a ≅ R_a(G'−v), connected since G' − v ⊒ H; Γ is complete because every spanning
supergraph of a Hamiltonian-connected graph is Hamiltonian-connected. □

(By Ore's theorem [Ore 1963], δ(H) ≥ (|H|+1)/2 implies Hamiltonian-connected.)

**Lemma HP (all-anchor propagation; PROVED).** Write 𝒜*(H) for "𝒫*_a(H) for every a ∈ V(H)". Let H be
Hamiltonian-connected on h ≥ 3 vertices with 𝒜*(H), and let v be a new vertex with N = N(v) ⊆ V(H),
|N| ≥ h/2 + 1. Then H + v is Hamiltonian-connected and 𝒜*(H + v).

*Proof.* Old anchors a: Lemma E with c = a; (iii) holds because F_a(H) = V(H) ∖ {a} (H is
Hamiltonian-connected) and |N ∖ {a}| ≥ 1. New anchor v: Lemma V. Hamiltonian-connectedness: for
u, w ≠ v take a Hamiltonian u–w path of H and insert v into an eligible edge (there are ≥ 2|N| − h − 1 ≥ 1
of them); for u = v take p ∈ N ∖ {w} and a Hamiltonian p–w path of H, and put v in front. □

*Consequence.* If G has a Hamiltonian-connected induced subgraph H_0 with 𝒜*(H_0) and the remaining vertices
can be ordered so that each has ≥ half-plus-one of its predecessors as neighbours, then R_b(G) is connected
for **every** b at once. The anchor plays no role in the base. Bases with 𝒜* and Hamiltonian-connected:
K_3, K_{a,a,a} (Lemma CM), and (VERIFIED-COMPUTATIONALLY, Pósa-goodness at every vertex) F(2) for all F with
δ(F) > r/2, r ≤ 6, G_trap(a,a,a) for a ≤ 4, random graphs with n ≤ 10 and δ ≥ 4.

### 3.1 Computational verification of Lemma E (own code, `code/rbc.c`, `code/test_ext*.py`, `code/test_g2.py`)

* `rbc.c` computes R_c(G) exactly (all Hamiltonian paths ending at c, BFS). Validation against known counts
  (graphs with some disconnected R_c): n=5, δ≥2: 2 graphs; n=7, δ≥3: 9 graphs (26 pairs); n=8, δ≥3:
  136 graphs (359 pairs); n=8, δ≥4: 0 — all equal to `conjecture/RESULTS.md` and the paper.
* Lemma E with the stronger hypotheses (E1) d ≥ (h+3)/2, (E2) δ(H)+d ≥ h+3 (`test_ext.py`, seeds 11–13):
  20,752 pairs (G',c), of which 10,869 have δ(G') < |G'|/2; iterated growth P_6² → n=10: 4,720 pairs.
  **0 failures.**
* Lemma E as stated (only (ii)+(iii); `test_ext2.py weak`, seeds 5, 21–23): H = P_h² (+ random edges),
  h=6..9, c an end of the P² (Pósa-good, so (i) holds by Fact 1), random v with |N(v)| ≥ h/2+1, G' = G,
  all single-edge supergraphs and random supergraphs: 31,149 pairs, 27,564 of them with δ(G') < |G'|/2.
  **0 failures.** Control with |N(v)| ∈ {2,3}: 63 failures among 935 pairs (the test detects failures).
* The translation in Claim 4 was checked step by step (`test_g2.py`): 6,978 states (h = 6..8), every
  translated move legal and the final state a front attachment.

### 3.2 Dense bases

**Lemma KAA (PROVED).** For every a ≥ 1, every vertex of K_{a,a} is Pósa-good.

*Proof.* Sides A ∋ b and B, N = 2a. (1) *A bad pair can always be deleted.* Let σ be an ordering ending at
b with a bad pair (a same-side consecutive pair), front x on side X, other side Y. Every Y-vertex other than
the one at position 2 is a legal target. Suppose no target has a same-side predecessor. Then every Y-vertex
(the one at position 2 included) has its predecessor in X, and these predecessors are distinct and
different from b. If b ∈ X this injects Y into X ∖ {b}, impossible (|Y| = a > a−1). If b ∈ Y, it injects Y
into X, hence bijectively, so every X-vertex is followed by a Y-vertex and every Y-vertex is preceded by an
X-vertex: σ alternates and has no bad pair, a contradiction. So some move deletes a bad pair; the number of
bad pairs never increases, hence σ reaches a K_{a,a}-path. (2) *R_b(K_{a,a}) is connected.* A path ending at
b ∈ A has B-vertices at the odd positions and A-vertices at the even ones; its legal moves are exactly the
reversals of the prefixes of length 2j−1, j = 2,…,a, which reverse the first j B-vertices and the first j−1
A-vertices. The group H ≤ S_a × S_{a−1} generated by these "coupled prefix reversals" ρ_j = (rev_j, rev_{j−1})
projects onto S_a and onto S_{a−1} (prefix reversals generate the symmetric group). By Goursat's lemma, H is
the graph of an isomorphism S_a/N_1 ≅ S_{a−1}/N_2. Quotients of symmetric groups are 1, Z_2, S_m, and
S_4/V_4 ≅ S_3; the element ρ_2 = ((12), id) excludes the sign coupling (sgn(12) = −1 ≠ sgn(id)) and, for
a = 4, the coupling through S_4 → S_3 (whose kernel V_4 does not contain (12)). Hence H = S_a × S_{a−1}
(a ≥ 2; a ≤ 3 also by direct inspection), so the action on paths is transitive. □
VERIFIED-COMPUTATIONALLY for a ≤ 5 (`code/pgood`, `logs/batch1.log`).

**Lemma CM-step (PROVED).** Let K = K_{n_1,…,n_r} be complete multipartite with N = Σ n_l ≥ 2 vertices,
b in part i, and let j ≠ i be a part with n_j = max_{l≠i} n_l ≥ 1. Suppose N ≥ 2n_i, every vertex of part j
is Pósa-good in K − b, and either n_j = 1 or K − b has a Hamiltonian path with both ends in part j. Then b is
Pósa-good in K.

*Proof.* Lemma DF with Π = part j. (DF2): by symmetry inside part j. (DF3): if the front lies in part i,
the ≥ N − n_i − 1 targets outside part i have distinct predecessors in V ∖ {front, b}; if all of them were
in part i we would get N ≤ 2n_i − 1; so one move puts the front outside part i. If the front lies in a part
l ∉ {i,j}, the ≥ N − n_l − 1 targets outside part l have distinct predecessors in V ∖ {front, b}; if none
were in part j we would get n_j < n_l; so one move puts the front in part j. Finally the move with target b
makes the front the vertex before b. □

**Lemma CM (PROVED).** For every a ≥ 1, every vertex of K_{a,a,a} is Pósa-good.

*Proof.* Induction on a along the chain (a,a,a) [part 1] → (a−1,a,a) [part 2] → (a−1,a−1,a) [part 3] →
(a−1,a−1,a−1) [part 1], each step an instance of Lemma CM-step: N ≥ 2n_i holds (3a ≥ 2a, 3a−1 ≥ 2a,
3a−2 ≥ 2a for a ≥ 2), the next part is a largest other part, and the required Hamiltonian paths are given by
the part sequences (2 3 1)^{a−1} 3 2, (3 1 2)^{a−1} 3 and (1 2 3)^{a−2} 2 3 1 (a ≥ 3; for small a the part
in question has one vertex). The base cases (1,1,1) → (0,1,1) → (0,0,1) are immediate. By symmetry the
statement holds for every part. □

*Further CM cases.* The chain of Lemma CM-step succeeds for all part-size vectors with 4 or 5 parts, all
parts ≤ 8 and 2·max ≤ N−1, and for 3 parts with the same bound except the singleton of K_{1,c,c}
(VERIFIED-COMPUTATIONALLY, `code/cmchain.py`); K_{1,c,c} at its singleton follows from Lemma DF with
Π = the two big parts and Lemma KAA. Exhaustively (pgood), K_{a,b,c} (a ≤ b ≤ c, N ≤ 10) is good at every
vertex iff c ≤ a+b.

## 4. Bases and reductions

**Lemma UA (universal anchor; PROVED; VERIFIED-COMPUTATIONALLY on 400 random graphs, n ≤ 9).** Let b be
adjacent to every other vertex of H and let F = H − b, |V(F)| ≥ 2. Then R_b(H) is connected iff R(F) is
connected (R(F): Kazazi's unanchored graph, paths up to reversal, backbites at both ends).

*Proof.* HP(H,b) = {(Q,b) : Q an oriented Hamiltonian path of F}, and (Q,b), (Q^R,b) both occur. The move with
target b maps (Q,b) to (Q^R,b). A move with target position ≤ |V(F)| on (Q,b) is exactly a backbite of Q at its
first vertex; a backbite of Q at its last vertex is the same move applied to (Q^R,b). Hence R_b(H) is R(F)
with every vertex blown up into an edge, and connected components correspond. □

**Lemma B (bases; PROVED).** Let b ∈ Z ⊆ V(G) and S = Z ∖ {b}. Each of the following implies 𝒫*_b(G[Z]):
* (B1) J ⊆ G[Z] spanning and b Pósa-good in J (Fact 1); in particular J = K_{a,a,a} with b in a part (Lemma CM).
* (B2) S ⊆ N(b), δ(G[S]) ≥ (1/2+γ')|S| and |S| ≥ n_0(γ') of Theorem 1 of the paper. — Every H' ⊒ G[Z] has b
  universal and H' − b ⊒ G[S], so R(H'−b) is connected by Theorem 1 and R_b(H') by Lemma UA.
* (B3) S ⊆ N(b) and G[S] contains a spanning subgraph J that is *forcing* in the paper's (unanchored) sense,
  e.g. J(s_1,…,s_k) with s_1 < … < s_{k−1} = s_k (Lemma 2 of the paper). — b is Pósa-good in J + b: from an
  ordering (σ',b) apply the paper's two-ended procedure to σ'; a backbite at the back end of σ' is simulated
  by "move with target b (always legal, b universal), front move, move with target b"; and R_b(J+b) ≅ R(J) is
  connected (Lemma UA).
* (B4) S ⊆ N(b) and G[S] contains a spanning K_{t,t}, t ≥ 1. — b is Pósa-good in K_{1,t,t} (b the singleton):
  Lemma DF with Π = S; (DF1) by Lemma KAA; (DF2) K_{t,t} has Hamiltonian paths between any two vertices on
  opposite sides; (DF3) is empty. (This also gives R(H') connected for every H' ⊒ K_{t,t}, by Lemma UA.)

Front sets: in (B2) F_b(G[Z]) ⊇ S (G[S] is Hamiltonian-connected by Ore); in (B4) F_b(G[Z]) ⊇ S (a
Hamiltonian path of K_{t,t} can start at any vertex); for K_{a,a,a} in (B1) every vertex other than b is a front.
In (B3) one checks |F_b(G[Z])| ≥ |Z|/2 separately (it holds e.g. when G[S] is Hamiltonian-connected).

**Theorem R (growth; PROVED).** Let b ∈ Z ⊆ V(G) with 𝒫*_b(G[Z]) and |F_b(G[Z])| ≥ |Z|/2, and let the other
vertices be ordered v_1,…,v_{n−|Z|} with |N(v_j) ∩ (Z ∪ {v_1,…,v_{j−1}})| ≥ (|Z|+j−1)/2 + 1 for every j.
Then R_b(G) is connected. — Corollary EG. □

**Theorem A′ (anchored theorem above 2n/3; PROVED).** For every γ ∈ (0,1/3] there is n_1(γ) such that every
graph G on n ≥ n_1 vertices with δ(G) ≥ (2/3+γ)n has R_b(G) connected for every b.

*Proof.* Put Z = N[b]. For v ∈ N(b): d_{N(b)}(v) ≥ δ − (n − |N(b)|) ≥ |N(b)| − (1/3−γ)n, and since
|N(b)| ≥ (2/3+γ)n this is ≥ (1/2+γ)|N(b)| (compute (1/3+2γ)/(2/3+γ) − 1/2 = (3γ/2)/(2/3+γ) ≥ γ). So (B2)
gives 𝒫*_b(G[Z]) for n large; G[N(b)] is Hamiltonian-connected (Ore), so F_b(G[Z]) ⊇ N(b). Order the
non-neighbours of b arbitrarily: if H ⊇ Z is the current set, a further vertex x has at least
δ − (n − |H|) ≥ |H|/2 + (3γ/2)n − 1 ≥ |H|/2 + 1 neighbours in H. Theorem R applies. □

*Remark.* Theorem A′ is the anchored analogue (asymptotically) of Kazazi's (2n−1)/3 theorem for R(G). The
threshold 2/3 is where "neighbourhood first, then anything" stops working: for δ = (1/2+c)n with c < 1/6 a
non-neighbour of b may see fewer than half of N[b].

**Proposition OB (local growth is capped at 2/3; PROVED).** Let V(G) = X ∪ Y_1 ∪ Y_2 (disjoint), X
independent, Y_1, Y_2 ≠ ∅, no edge between Y_1 and Y_2. Let b ∈ Y_1 and Z ∋ b with Z ∩ Y_2 = ∅ and
HP(G[Z],b) ≠ ∅. Then no ordering v_1, v_2, … of V(G) ∖ Z satisfies
|N(v_j) ∩ (Z ∪ {v_1,…,v_{j−1}})| ≥ (|Z|+j−1)/2 + 1 for all j; in fact no vertex of Y_2 can ever be added.

*Proof.* Let H_j = Z ∪ {v_1,…,v_j}, ξ_j = |H_j ∩ X|, η_j = |H_j ∩ Y_1|, and suppose v_1,…,v_j ∉ Y_2. We
show ξ_j ≤ η_j. For j = 0 take a Hamiltonian path of G[Z] ending at b ∈ Y_1: X is independent and has no
neighbour in Y_2, so the successor of every X-vertex on the path lies in Y_1, and x ↦ successor is
injective. If v_{j+1} ∈ X, it sees exactly the η_j vertices of H_j ∩ Y_1, so the condition gives
η_j ≥ (ξ_j+η_j)/2 + 1, i.e. ξ_{j+1} = ξ_j + 1 ≤ η_j − 1. A vertex of Y_1 only increases η. A first vertex
of Y_2 sees exactly H_j ∩ X and would need ξ_j ≥ (ξ_j+η_j)/2 + 1, i.e. ξ_j ≥ η_j + 2, which is impossible. □

*Consequence.* Let G_trap(m) have X independent of size m, Y_1, Y_2 cliques of size m, X complete to
Y_1 ∪ Y_2 (n = 3m, δ = 2m − 1 = 2n/3 − 1, so δ ≥ (1/2+γ)n for every γ < 1/6 and n large). For b ∈ Y_1
every base of Lemma B avoids Y_2: (B2)–(B4) live in N[b] = X ∪ Y_1; for K_{a,a,a} ∋ b, a Y_2-vertex in the
part of b would have to be complete to the other two parts, which would then lie in the independent set X
although they are complete to each other. Hence **Theorem R cannot be applied to G_trap(m) with any base
of Lemma B**, and Theorem A′ is the limit of the method "local base + majority growth". The obstruction
concerns the method only: R_b(G_trap(m)) is connected for m ≤ 4 and every b (`code/gtrap.py`, `code/rbc`;
463,104 paths for m = 4). The same mechanism already appears at the region level: among all 29 + 46 graphs
F with δ(F) > r/2 on r = 7, 8 vertices exactly one (r = 7: K_{3,4} plus a perfect matching on the 4-side,
4-regular, i.e. δ(F(m)) = 4n/7) admits no growth schedule to a typical weighting from any triangle
(`code/gbl.c`, exhaustive integer BFS, total weight ≤ 60). So any proof of Theorem A below 2n/3 needs a
**global** base: a typical structure containing b at which the closure property is proved directly.

*Anchor-free form.* The same invariant works without b. If H_0 ⊆ X ∪ Y_1 is Hamiltonian-connected, a
Hamiltonian path between two Y_1-vertices shows |X ∩ H_0| ≤ |Y_1 ∩ H_0| − 1, and the growth can never reach
Y_2. So in Lemma HP the base must meet both Y_1 and Y_2; triangles and K_{a,a,a} never do in G_trap. Region
level: running `code/gbl.c` over **all** F with δ(F) > r/2 for r ≤ 10 (29, 46, 1165, 3547 graphs for
r = 7, 8, 9, 10) finds exactly 5 graphs F with no successful triangle (r = 7: 1, r = 9: 3, r = 10: 1). Every
one of them has the structure of Proposition OB: an independent set X with F − X disconnected
(`logs/gbl_r*.log`). So, in all small cases, OB is the *only* obstruction to growing from a triangle.

**Lemma RP (random phase; PROVED).** Let 0 < γ ≤ 1/2, G a graph on n vertices with δ(G) ≥ (1/2+γ)n,
P ⊆ V(G) with q = |P| ≤ √n, and s = ⌈1 + ln(64/γ²)/γ⌉. Let V_good = {v ∉ P : |N(v) ∩ P| ≥ q/2 + s} and
assume |V(G) ∖ (P ∪ V_good)| ≤ γn/2. If n ≥ n_RP(γ), there is an ordering v_1,…,v_{n−q} of V(G) ∖ P with
|N(v_j) ∩ (P ∪ {v_1,…,v_{j−1}})| ≥ (q+j−1)/2 + 1 for every j.

*Proof.* Put m = ⌈32 ln(8n)/γ³⌉ + ⌈8(q+2)/γ⌉ (so m ≤ γn/8 for n large). Hoeffding's bound for sampling
without replacement [Hoeffding 1963, Thm 1 and §6] is used throughout: a sum of k draws without replacement
from a 0/1 population falls below its mean by λ with probability ≤ exp(−2λ²/k). Every vertex v has
|N(v) ∩ V_good| ≥ (1/2+γ)n − q − γn/2 = (1/2+γ/2)n − q ≥ (1/2+γ/4)n, as n ≥ 4q/γ for n large.
*Phase 1.* Let (r_1,…,r_m) be a uniformly random sequence of distinct vertices of V_good and R_{<j} =
{r_1,…,r_{j−1}}. Given r_j = x, R_{<j} is a uniform (j−1)-subset of V_good ∖ {x}, so X_j = |N(x) ∩ R_{<j}|
has mean ≥ (1/2+γ/4)(j−1). Since |N(x) ∩ P| ≥ q/2 + s, position j is valid as soon as X_j ≥ (j−1)/2 + 1 − s.
The required deviation is λ ≥ (γ/4)(j−1) + (s−1), and 2λ²/(j−1) ≥ (γ²/8)(j−1) + γ(s−1). Summing over j,
the failure probability is ≤ e^{−γ(s−1)} Σ_{i≥1} e^{−γ²i/8} ≤ (8/γ²) e^{−γ(s−1)} ≤ 1/8.
*Typicality of R.* For every v, |N(v) ∩ R| has mean ≥ (1/2+γ/4)m; it is < (1/2+γ/8)m with probability
≤ exp(−γ²m/32) ≤ 1/(8n). So with probability ≥ 7/8 every vertex has ≥ (1/2+γ/8)m neighbours in R.
*Phase 2.* Order Rest = V ∖ (P ∪ R) uniformly at random, x_1, x_2, …; X_{<j} = {x_1,…,x_{j−1}}. Position j is
valid if |N(x_j) ∩ R| + Y_j ≥ (q+m+j−1)/2 + 1 with Y_j = |N(x_j) ∩ X_{<j}|. Since (γ/8)m ≥ q + 2, this holds
trivially if j − 1 ≤ (γ/4)m − q − 2, and otherwise it suffices that Y_j ≥ (j−1)/2. Given x_j = x, Y_j has
mean ≥ (j−1)(d(x) − q − m)/n ≥ (1/2+γ/2)(j−1), so it fails with probability ≤ exp(−γ²(j−1)/2) ≤ exp(−γ³m/16)
≤ 1/(64n²), because j−1 > (γ/4)m − q − 2 ≥ (γ/8)m. A union bound over the ≤ n positions gives ≤ 1/8.
The three failure probabilities sum to < 1, so a valid ordering (r_1,…,r_m,x_1,…) exists. □

*Remark.* Lemma RP replaces §5 of the paper and the condition "typical core of size ≥ s*": a bounded prefix
that is additively typical (margin s = O(γ^{−1} log(1/γ))) for all but γn/2 vertices suffices.

**Theorem B (anchored typical core; PROVED — the sampling argument of Garib's backbite-dirac PROOF.md §4,
with two changes).** Let 0 < γ ≤ 1/32. There is r_B(γ) such that for all r ≥ r_B and t ≥ 1 there is
n_B(γ,r,t) with the following property. If G has n ≥ n_B vertices, δ(G) ≥ (1/2+16γ)n and b ∈ V(G), then
there are a graph F on [r] with δ(F) ≥ (1/2+8γ)r, a set I ⊆ [r] with |I| ≥ (1/2+8γ)r, and disjoint sets
B_1,…,B_r ⊆ V(G) ∖ {b} of size t such that, with B = ⋃B_i and s = rt,
(i) B_i is complete to B_j for every ij ∈ E(F);
(ii) b is complete to B_j for j ∈ I and anticomplete to B_j for j ∉ I;
(iii) all but at most γn/4 vertices outside B have ≥ (1/2+4γ)s neighbours in B, and every vertex of B has
≥ (1/2+8γ)s neighbours in B.

*Proof.* Call an ordered tuple x = (x_1,…,x_r) ∈ V^r *good* if (E1) its entries are distinct and different
from b; (E2) δ(G[x]) ≥ (1/2+8γ)r; (E3) b has ≥ (1/2+8γ)r neighbours among the entries; (E4) at most γ²n
vertices of G have fewer than (1/2+8γ)r neighbours among the entries. For a uniformly random tuple:
P(¬E1) ≤ (r+1)²/n; for each i, conditionally on x_i, its number of neighbours among the other entries is
binomial with mean ≥ (1/2+16γ)(r−1), and the threshold is ≥ 7γr below the mean for r ≥ 1/γ, so P(¬E2) ≤ r·exp(−98γ²r); P(¬E3) ≤ exp(−128γ²r); and the
expected number of vertices violating (E4) is ≤ n·exp(−128γ²r), so by Markov P(¬E4) ≤ exp(−128γ²r)/γ².
For r ≥ r_B(γ) = ⌈C γ^{−2} log(1/γ)⌉ (C absolute) and n large, P(good) ≥ 1/2. Classify good tuples by the
pair (F, I) with F the labelled graph G[x] (ij ∈ E(F) iff x_ix_j ∈ E(G)) and I = {i : bx_i ∈ E(G)}; some class
𝒟 has |𝒟| ≥ p n^r with p = 2^{−1−C(r,2)−r}. By the iterated Jensen argument (replace one coordinate at a time
by t independent copies and require that all transversals lie in 𝒟; the success probability goes from q to
≥ q^t), a random r×t array has all t^r transversals in 𝒟 with probability ≥ p^{t^r}, and its entries are
distinct with probability ≥ 1 − (rt)²/n; so for n ≥ n_B there are disjoint B_1,…,B_r as required with every
transversal in 𝒟. (i), (ii) and δ(F), |I| hold because every pair (resp. every entry) lies in a transversal.
(iii): every y ∈ B_i sees ⋃_{j∈N_F(i)} B_j, i.e. ≥ (1/2+8γ)rt vertices. Let Q be the set of z ∉ B with
d_B(z) < (1/2+4γ)s. For z ∈ Q and a uniformly random transversal T, E|N(z) ∩ T| = d_B(z)/t < (1/2+4γ)r, so by
Markov z violates "(1/2+8γ)r neighbours in T" with probability > 1 − (1/2+4γ)/(1/2+8γ) > 4γ. Every
transversal is good, so it has ≤ γ²n such violators. Double counting pairs (T, z): |Q|·4γ·t^r < γ²n·t^r,
i.e. |Q| < γn/4. □

(The only changes to Garib's argument are (E3), the condition "≠ b" in (E1), and the extra pigeonhole on I.)

**Theorem C (reduction of Theorem A to twin-rich blow-ups; PROVED).** For a graph F on [r] and m ≥ 1 let
F(m) be the balanced blow-up (classes of size m, independent; complete bipartite between classes ij ∈ E(F)).
Consider

> **(G1-blow)(ε, r, m):** for every graph F on [r] with δ(F) ≥ (1/2+ε)r and every vertex a of F(m):
> 𝒫*_a(F(m)).

Let γ ∈ (0,1/32], ε = 8γ, r ≥ r_B(γ) and m ≥ ⌈1/ε⌉. If (G1-blow)(ε, r, m) holds, then for n large every G on n
vertices with δ(G) ≥ (1/2+16γ)n has R_b(G) connected for every b. Conversely, Theorem A with slack ε implies
(G1-blow)(ε, r, m) whenever rm ≥ n_0(ε) (every H ⊒ F(m) has δ(H) ≥ (1/2+ε)|H|).

*Proof.* (a) *From F(m) to F(t), t ≥ m.* Add the missing vertices round-robin, one new vertex per class per
round. If the current graph is F(s) with s_j ∈ {m', m'+1} (m' ≥ m), a new vertex of class i has
≥ (1/2+ε)r m' neighbours in it, which is ≥ (rm' + r − 1)/2 + 1 because εm' ≥ 1 ≥ (r+1)/(2r); F(s) has
δ ≥ (|F(s)|+1)/2 by the same computation, hence is Hamiltonian-connected (Ore) and F_a(F(s)) = V ∖ {a}.
Lemma E gives 𝒫*_a(F(t)) for every a. (b) Take B_1,…,B_r, F, I from Theorem B with t ≥ m so large that
4γ·rt ≥ 1/2 + s_RP(16γ) + 1. G[B] ⊒ F(t), so 𝒫*_a(G[B]) for all a ∈ B (Fact 2), and G[B] is
Hamiltonian-connected; N(b) ∩ B ⊇ B_j (j ∈ I) ≠ ∅. Lemma V gives 𝒫*_b(G[B ∪ {b}]), and F_b(G[B ∪ {b}]) ⊇ B
(Hamiltonian path of G[B] from any f to a neighbour of b, then b). (c) Apply Lemma RP with γ_RP = 16γ,
P = B ∪ {b}, q = s + 1: by Theorem B(iii) all but γn/4 ≤ 8γn vertices outside P have
≥ (1/2+4γ)s ≥ q/2 + s_RP neighbours in P. Corollary EG along the resulting ordering gives conn_b(G). □

*Simplification by Lemma HP.* (b) and (c) can be replaced by: G[B] is Hamiltonian-connected with 𝒜*(G[B]),
and the ordering of Lemma RP (with P = B, b treated like every other vertex) satisfies the hypothesis of
Lemma HP at every step. So Garib's core without the extra conditions (E3), I already suffices, and the
conclusion is 𝒜*(G).

*Remark (self-reducibility).* Lemma HP also gives Theorem A(γ) on n vertices from Theorem A(γ − C√(log n/n))
on ⌈n/2⌉ vertices. Take a random half S; then δ(G[S]) ≥ (1/2+γ)|S| − O(√(n log n)), and every supergraph of
G[S] satisfies the same bound. A random order of V ∖ S is a majority order w.h.p. The slack losses are
summable, so Theorem A(γ) for all n ≥ n_0 follows from Theorem A(γ/2) on the single window [n_0, 2n_0], with
n_0 = n_0(γ). This is a finite statement for each γ. It does not prove anything, since the window is as hard
as the general case, but it shows that no growth of n is involved: **only a base is missing**.

So **Theorem A is equivalent (up to the constants) to Theorem A for balanced blow-ups F(m), m ≥ 1/ε**,
graphs in which every vertex has ≥ 1/ε − 1 twins. In these terms the anchored analogue of Garib's Lemma 3
(Euler tours in F(t), unanchored) is exactly what is missing.

**Lemma KB (a half-global base with closure everywhere; PROVED).** Let a ≥ 2, K = K_{a,a} with sides S, T, and
let v_0 be a further vertex adjacent to all of S and to at least two vertices of T. Then Z_0 = K + v_0 is
Hamiltonian-connected and 𝒜*(Z_0).

*Proof.* 𝒜*(K) by Lemma KAA and Fact 1. Old anchors c ∈ V(K): Lemma E with H = K, v = v_0. Here
|N(v_0)| ≥ a + 2 ≥ |K|/2 + 1, and F_c(K) is the side not containing c, which meets N(v_0). New anchor v_0: use
Lemma D(c) in any G' ⊒ Z_0 with Π = N_{G'}(v_0). Each X_p is connected because G' − v_0 ⊒ K and
𝒫*_p(K). Γ ⊇ the complete bipartite graph between Π ∩ S and Π ∩ T, both non-empty, because K_{a,a} has a
Hamiltonian path between any two vertices on opposite sides; and every p ∈ Π lies in S or in T.
Hamiltonian-connectedness: S–T pairs use an alternating path with v_0 inserted into an edge st with
t ∈ N(v_0); S–S pairs use S(TS)…T v_0 T…S with the two T-vertices next to v_0 taken from N(v_0); T–T pairs
are symmetric, with v_0 between two S-vertices; and v_0–x pairs use v_0 followed by an alternating path. □

**Theorem D (Theorem A from a purely extremal statement; PROVED).** For a graph F on [r] consider the
*robust weight dynamics* on integer vectors w ∈ ℤ^r_{≥0}: class j may be increased by one unit iff
2Σ_{l∈N_F(j)} w_l ≥ |w| + 2; w is *typical* if every class may be increased. The *star base at i with scale
A_0* is w_i = A_0|N_F(i)|, w_j = A_0 for j ∈ N_F(i), and 0 elsewhere. (The robust rule is equivalent to the
continuous rule "increase j only while Σ_{N(j)} w > |w|/2" up to scaling, since a finite continuous schedule
has all margins bounded away from 0.)

> **(BL-star)(ε):** every graph F on r ≥ r_B vertices with δ(F) ≥ (1/2+ε)r has a class i and a scale A_0
> such that some finite sequence of allowed unit increases leads from the star base at i to a typical state.

If (BL-star)(8γ) holds, then for n large every G with δ(G) ≥ (1/2+16γ)n has R_b(G) connected for every b.

*Proof.* Take Garib's core B = ⋃B_j ⊇ F(t) (Theorem B; conditions (E3) and I are not needed) with t large. Fix
the schedule given by (BL-star). Multiply it by a scale A ≥ 3; each unit increase becomes A single-vertex
additions to the same class. Before the k-th of them (0 ≤ k < A) the margin 2Σ_{N(j)}w − |w| is
≥ 2A − k ≥ A + 1 ≥ 4. The one extra vertex v_0 changes every margin by at most 1, so every added vertex x
satisfies |N(x) ∩ H| ≥ |H|/2 + 1.
1. The star base at i is realized by K = K_{a,a} with S ⊆ B_i (a = A A_0 |N_F(i)| vertices) and T spread
   over the classes B_j, j ∈ N_F(i) (A A_0 vertices each), plus v_0 ∈ B_l for some l ∈ N_F(i) with
   N_F(l) ∩ N_F(i) ≠ ∅. This is possible because |N(l) ∩ N(i)| ≥ 2εr, and T is placed so that v_0 has two
   T-neighbours.
2. By Lemma KB, Z_0 is Hamiltonian-connected and 𝒜*(Z_0). Every vertex x of class j added according to the
   schedule has at least Σ_{l∈N_F(j)} w_l neighbours in the current set (extra edges of G only help).
   Lemma HP keeps "Hamiltonian-connected and 𝒜*" at every step.
3. When the weights are typical, feed round-robin until every class is full. The direction (1,…,1) has
   margin 2d_F(j) − r ≥ 2εr at every class j, so along round-robin feeding the margins grow linearly, up to
   O(r) rounding, which is small against the scaled margins. This gives 𝒜*(G[B]) with G[B]
   Hamiltonian-connected.
4. Lemma RP (with P = B) orders V ∖ B, and Lemma HP at each step gives 𝒜*(G). □

*So Theorem A is reduced to (BL-star): a statement about weights on a fixed finite graph, without
Hamiltonian paths.* Proposition OB does not apply, because the K_{a,a} side T can meet both Y_1 and Y_2
(the independent side S has exactly half the weight, which no Hamiltonian-connected base can have).

**Evidence for (BL-star) (VERIFIED-COMPUTATIONALLY).** `code/gbl_star.c`: exact integer BFS from every star
base, strict majority (margin ≥ 1, the non-robust rule), total weight ≤ 40 (≤ 36 for r = 10), over **all**
connected F with δ(F) > r/2 and r ≤ 10 (3 + 4 + 29 + 46 + 1165 + 3547 = 4,794 graphs). **Every graph has
a successful centre.** Robust rule (margin ≥ 2): **all 4,794 graphs with r ≤ 10 have a successful centre**. For r ≤ 8 this was
checked by exact BFS (`code/gbl_star_m.c`, scale A_0 = 2, `logs/gbl_starm2_r*.log`). For r = 9, 10 it was
checked by explicit greedy schedules (`code/heur_all.py`, `logs/heur_all_r*.log`; every success is a
certificate). The greedy search was validated on the OB graphs, where it finds exactly the X-centres, as
Proposition OB predicts. Heuristic search for larger r
(`code/bl_heur.py`, `logs/bl_heur_*.log`): random F with r = 14 (20 graphs) and r = 16 (12 graphs) succeed
from **every** centre; OB-type F with r = 12, 15, 18 (6 + 10 + 8 graphs) succeed exactly from the X-centres.
*One segment is not enough.* `code/star_lp.py` tests whether N[i] supports a typical distribution, i.e.
whether feeding along one fixed direction from the star at i suffices. It fails at every centre for 1, 13 and
2 graphs with r = 7, 9, 10 (e.g. the complement of C_7, where the LP optimum is exactly 0). In all of these
the BFS schedules use frozen weights: a class is fed, becomes non-positive, and is re-activated later; see
`code/star_sched.py` (complement of C_7: from (4,0,1,1,1,1,0) the feed sequence 2,3,4,4,5,1,6 reaches the
typical state (4,1,2,2,3,2,1)). So a proof of (BL-star) has to handle genuinely multi-phase schedules.

*Traps.* An obstruction to (BL-star) at a centre i is a forward-invariant polyhedral set T containing the star
base and no typical state. Example: in OB, T = {w(Y_2) = 0, w(X) ≤ w(Y_1)}; tight constraints forbid exactly
the classes that would break them. (BL-star) says that no family of traps covers all star bases. Two traps of OB
type (R_k, X_k) always overlap, because |R_k ∪ X_k| > r/2 + 1. Only 5 graphs
have a failing centre; they are exactly the OB-type graphs of Proposition OB, and the successful centres are
exactly the classes of the separating independent set X (`logs/gbl_star_r*.log`). By scaling, every success is
a certificate valid at all scales. Structural remark: two trap structures (R_k, X_k), with R_k closed except
through the independent set X_k, always overlap, since |R_k ∪ X_k| > r/2 + 1. A centre in their intersection
meets both, but three or more traps could in principle have empty common intersection. No such F is known
with δ(F) > r/2.

**Lemma Top (reduction of Lemma 2_b to the top class; PROVED — suggested by the coordinator).** In the setting
of Lemma 4 of the paper (core S = ⋃ S_i ⊆ ⋃ D_i, reduced graph F with δ(F) ≥ (1/2+12α)k, |S_i| = t + π(i)),
refine the box so that b is complete or anticomplete to every D_i, and let I_b = {i : b complete to D_i},
|I_b| ≥ (1/2+12α)k (include "d_Q(b) ≥ (1/2+12α)k" in the definition of good tuples). F[I_b] has minimum degree
≥ 24αk, so pick an edge aβ in F[I_b], a common F-neighbour c of a and β, and a Hamiltonian path of F − {β,c}
ending at a (Dirac). This is a T_k-labelling π_b with labels k−2 = a, k−1 = β, k = c. With t' = t+1−k take
S'_b ⊆ S with |S'_{π_b^{-1}(i)}| = t'+i (i < k), |S'_c| = t'+k−2, and put b into W_k. Then
J_b = J(t'+1,…,t'+k−1,t'+k−1) ⊆ G[S'_b ∪ {b}] is spanning with b ∈ W_k. If b is Pósa-good in J_b, then
𝒫*_b(G[S'_b ∪ {b}]), and the remaining ≤ k² vertices of S are added by Lemma E: (E1′) holds since each has
≥ (1/2+12α)k(t'+1) ≥ (k(t+k)+1)/2 + 1 neighbours inside (t ≥ k/(12α) suffices), and (E0) holds because the
current graph contains the blow-up of F with all classes of size ≥ t'+1, which is Hamiltonian-connected.
Then §5 of the paper (or Lemma RP) finishes. **So Theorem A follows from: b ∈ W_k is Pósa-good in J(t'+1,…,t'+k−1,t'+k−1)
(CONJECTURED; all small cases tested are good).**

**Corollary R′ (PROVED).** Theorem A follows from any of

> **(BL-star)** of Theorem D (purely extremal; main formulation since 30 Nov 03:50);
>
> **(G1-blow)** of Theorem C;
>
> **(G1-top)** the anchored goodness of the top class of J(s) as in Lemma Top;
>
> **(MG)** a set Z ∋ b with 𝒫*_b(G[Z]), |F_b(G[Z])| ≥ |Z|/2, and a majority growth order of the rest.

By Proposition OB, (MG) with Z one of the bases of Lemma B (B2–B4, K_{a,a,a}) is **false** for every
γ < 1/6 (G_trap). So (MG) is only useful with a global base Z, and then the closure property at the base is
again an instance of (G1-blow)/(G1-top). The coordinator's "early wave" idea (greedy averaging for
2/γ ≤ h ≤ γn, then Hoeffding) is correct as far as it goes (some vertex is always addable for
1/γ ≲ h ≲ 2γn), but it cannot steer: in G_trap, and in two cliques joined by a sparse regular bipartite
graph, greedy fills the wrong side and stops.

## 5. What is missing, and what we know about it

**Status of the formulations.**
* (G1-top): exhaustive computations (all orderings) show J(s) is Pósa-good at every vertex in all tested
  cases of the paper's family s_1 < … < s_{k−2} < s_{k−1} = s_k (n ≤ 12, `data/gtable_n3_10.txt`,
  `logs/batch*.log`; few such s have |s| ≤ 12). Depleted tops can fail: J(1,2,4,1,1), J(1,4,1,1), J(2,5,1,1)
  are bad at some class, so any recursion leaving the family is in danger. With b ∈ W_k,
  Advancing and Closing bring the front into N(b) = W_{k−1} ∪ W_{k−2} (or delete a bad pair). The missing
  step is the analogue of the paper's *Descending*: deleting bad pairs deep in the path part with b fixed.
  The decomposition recursion (Lemma DF, Reach by Advancing) stays among top anchors but deletes only top
  vertices, so after about s_{k−2} − s_{k−3} levels Advancing fails at nodes that are still huge; the path part
  is never removed. Using Lemma RF for path anchors needs gaps ≥ 2 at every level, which the recursion
  destroys (`code/derive*.py`: no J(s) with k ≥ 4 is derivable from the exhaustive table at n ≤ 10).
* (MG): dead with local bases (Proposition OB). Lemma RP shows that only a bounded additively-typical
  prefix is needed, and the averaging argument always offers an addable vertex for 1/γ ≲ h ≲ 2γn, but
  majority growth cannot leave the "wrong side" (two cliques joined by a sparse regular bipartite graph,
  G_trap). Steering to typicality needs the base itself to be global.
* (G1-blow) (Theorem C): equivalent to Theorem A for balanced blow-ups F(m) with m ≥ 1/ε twins per class.
  The coordinator's **3-move identity** is correct (PROVED, and VERIFIED on 558 instances in F(2), F(3),
  r ≤ 7, `code/test_identity.py`). For P = A B C with A = w_1…w_i, B = w_{i+1}…w_{j−1}, and twins w_i, w_j,
  the prefix reversals R_{j−1}, R_{|B|}, R_{j−1} give A Bᴿ C. Only the first needs an extra adjacency,
  w_1 ~ w_j; for |B| = 1 the middle step is empty. Steering the front by moves with targets in A succeeded in
  30 of 31 cases; the failure had |A| ≤ 3. This gives property (i) of an anchored Garib Lemma 3, modulo
  steering and exchange steps. It does **not** give property (ii) (descent): in an ordering, the third move
  is J-adding only if the boundary pair is good, and in a supergraph H the twins of J are not twins of H.
  Theorem D avoids (ii) altogether.
  Exhaustive small cases (`code/run_blowjobs.py`, `logs/blowjobs.log`): see §6. A proof would be an anchored
  version of the Euler-tour argument of Garib's Lemma 3 (fixed multiplicities via reversals between twins,
  plus exchanges). The anchored difficulty is the same as in (G1-top): interval reversals between twins
  in the middle of the path are compositions of three front moves, but the first of them needs the front to
  be adjacent to the vertex after the interval, and there is no rotation of the cut, since the cut is always at
  the anchor.

**The sparse typical structures.** Lemma 4 of the paper gives cores containing J(s) (blow-up of a path
ending in a triangle) and also cycle blow-ups C_k[t] (F has a Hamilton cycle). Exhaustively (pgood, all
(n−1)! orderings, n ≤ 12): J(s) is good at every vertex in every tested case of the paper's family
s_1 < … < s_{k−2} < s_{k−1} = s_k; it fails when two bottom classes are equal (e.g. J(2,2,3,3),
J(1,1,2,3,3)) and for some depleted tops (J(1,2,4,1,1)).
C_5[2], C_6[2], C_4[3] = K_{6,6}, C_n(1,3), C_n(1,2) (n ≤ 12) are good at every vertex.
The decomposition recursion (Lemma DF + RF) for J(s) needs "descending reach" statements such as: *from
every ordering ending at b ∈ W_1, J-adding moves can make the front a vertex of W_2*. These hold in all tested
cases (`logs/reach_tests.log`: J(1,2,4,4), J(1,3,4,4), J(2,3,3,3), J(1,2,3,3,3), several anchor classes) but
are not proved; Lemma RF proves them when the relevant gap s_{j}−s_{j−1} is ≥ 2, but the induction then
needs gap-1 cases (`code/derive2.py`: with RF, Advancing and counting as the only reach certificates, no
J(s) with k ≥ 4 is derivable, while all complete tripartite graphs are).

**(PG) Pósa-goodness of dense graphs (CONJECTURED).** For every ε > 0 and n ≥ n_0(ε), every vertex of every
graph J with δ(J) ≥ (1/2+ε)n is Pósa-good. (PG) implies Theorem A by Fact 1 with J = G. Evidence: every
vertex is Pósa-good in 130 random graphs with n = 9, 10 and δ ∈ {4,5,6}, in F(2) for all F with δ(F) > r/2
(r = 5, 6, so n = 10, 12), in G_trap(a,a,a) (a = 3, 4), and in K_{a,a}, K_{a,a,a}, K_{1,t,t}. The proof of
(PG) faces the anchored form of the paper's "Descending" step: a bad pair in the middle of the path must be
reached by the front, while the cut can never be rotated away from b.

**Obstructions found (PROVED).**
1. With the old condition (E2) of the extension lemma, no growth order exists for the C_5-clique blow-up from
   any local seed (an added part needs the common neighbour part of every present part at distance 2).
   Dropping (E2) (Lemma E) is therefore essential.
2. (B2) alone cannot work for K_4-free G (N(b) is triangle-free, so δ(G[S]) ≤ |S|/2), e.g. K_{n/3,n/3,n/3}
   (coordinator's observation). (B4) repairs this: for K_{n/3,n/3,n/3} take a K_{t,t} in N(b), add one vertex
   of b's part, then grow in balance; so (MG) holds there.
3. Bootstrap from a single triangle with uniform feeding gets stuck at "majority-closed" sets; focusing on an
   edge {u,v} ⊆ N(m) of currently addable classes always makes m addable ("edge-focusing lemma": both u,v
   stay addable while being fed alternately, and m becomes addable once the total weight has doubled).

**Computational evidence at region level** (`code/region_bl.py`, `code/region_bl2.py`, `code/gbl.c`): exact BFS
over integer weights. Circulant and random region graphs with min degree > half (r ≤ 10): all admit a growth
schedule from a triangle. All 4,794 graphs F with δ(F) > r/2 and r ≤ 10: exactly 5 admit none, and all 5 are
of OB type (see Proposition OB).

## 6. Index of computations

| file | what | range | result |
|---|---|---|---|
| `code/pgood.c` | Pósa-goodness / reach, exhaustive backward BFS | n ≤ 12 | see `logs/batch*.log`, `data/gtable_n3_10.txt` |
| `code/rbc.c` | R_c(G) exact components | n ≤ 16 | validated (n=5,7,8 counts) |
| `code/test_ext.py`, `test_ext2.py` | Lemma E | h ≤ 9, ~56,000 pairs | 0 failures |
| `code/test_g2.py` | Claim 4 translation | 6,978 states | all valid |
| `code/cmchain.py` | Lemma CM-step chains | parts ≤ 8 | see §5 |
| `code/boot2.py` | bootstrap experiments | k ≤ 60 | see §5 |
| `code/gbl.c` | region-level bootstrap from every triangle, exhaustive over F | r ≤ 10 (all F, δ > r/2: 4,794 graphs) | 5 failures, all of OB type, `logs/gbl_r*.log` |
| `code/gbl_star.c` | same, star bases (class i + its neighbourhood) | r ≤ 8 | the r = 7 OB graph succeeds from X-centres only |
| `code/dense_posa.py` | Pósa-goodness at every vertex, random dense graphs | n = 9, 10 | 130 graphs, all GOOD |
| `code/gbl_star_m.c`, `code/heur_all.py` | (BL-star), robust rule (margin ≥ 2) | r ≤ 10, all 4,794 F | every F has a centre |
| `code/bl_heur.py` | (BL-star) heuristic search | r = 12–18 (random and OB type) | all graphs have a centre |
| `code/star_lp.py` | one-segment criterion for (BL-star) | r ≤ 10 | fails at all centres for 16 graphs (multi-phase needed) |
| `code/test_identity.py` | coordinator's 3-move identity + steering | F(2), F(3), r ≤ 7 | 558/558 identities; steering 30/31 |
| `code/gtrap.py` + `rbc` | conn_b(G_trap(x,y1,y2)) | n ≤ 12 | all connected |
| `code/run_blowjobs.py` | Pósa-goodness in F(2) (r = 5, 6) and G_trap(a,a,a) | n ≤ 12 | `logs/blowjobs.log` |
| `code/test_ua.py` | Lemma UA | 400 graphs, n ≤ 9 | 0 mismatches |

## References

* [Ore 1963] O. Ore, Hamiltonian connected graphs, J. Math. Pures Appl. 42 (1963) 21–27.
* Goursat's lemma: E. Goursat, Ann. Sci. ÉNS 6 (1889) 9–102; see any group theory text.
* The paper: `yayin-main/paper/asymptotic_threshold.md` (Lemmas 1–4, §5); `conjecture/RESULTS.md` §3.
* Garib, *Backbite connectivity above the Dirac threshold*, github Repla09/solved-conjectures,
  results/backbite-dirac/PROOF.md (read only): sampling argument for the core (used in Theorem B), Euler-tour
  proof of R(F(t)) connected (unanchored; its anchored analogue is (G1-blow)), exact-threshold family.
* W. Hoeffding, Probability inequalities for sums of bounded random variables, JASA 58 (1963) 13–30.
