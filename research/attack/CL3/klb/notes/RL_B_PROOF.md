# Reversal Lemma, type b (RL_b) — hand proof (CL3/klb, 30 Nov 2026)

Status: **PROVED** (written argument below; uses CL, Lemma 1 and explicit walks). Every step was also
machine-checked on random and adversarial Dirac graphs (sec. 5).

## 0. Statement
G a graph on n vertices with δ(G) ≥ n/2, b ∈ V(G), S = N(b). R_b(G): Hamiltonian paths of G ending at b, moves =
front backbites; ≈ = same component.

**RL_b.** Let X = (A, B, b) and X' = (A, Bᴿ, b) be Hamiltonian paths of G, A ≠ ∅. Then X ≈ X'.

Notation: A = (a_1, …, a_p), w := a_p; B = (m_1, …, m_k). Since X, X' are paths: w ~ m_1, w ~ m_k, b ~ m_1,
b ~ m_k (so m_1, m_k ∈ S). For a path P, [x → y] denotes the front backbite with front x and target y
(the prefix before y is reversed). Proof by strong induction on k; k = 1 is trivial (Bᴿ = B).

Tools.
* **Lemma 1** (crossing lemma, Flandrin–Li–Shu): for any ordering y_1..y_n of V(G) and any c, c' (c = c'
  allowed): c ~ y_1, or c' ~ y_n, or there is i with c ~ y_{i+1} and c' ~ y_i. (Only d(c) + d(c') ≥ n is used.)
* **CL** (CL3/notes/CL_PROOF.md): for a Hamiltonian cycle H of G − b, all paths obtained by deleting one edge
  of H incident to a vertex x ∈ S, oriented to end at x and extended by b, lie in one component.
* **A-rotations.** For any Hamiltonian path A* of G[V(A)] ending at w, the pair Z(A*) = (A*, B, b),
  Z'(A*) = (A*, Bᴿ, b) consists of Hamiltonian paths, and a front backbite with target inside A* acts on both
  in the same way. Let 𝒜 be the set of A* reachable from A by such rotations and R the set of their fronts.
  If Z(A*) ≈ Z'(A*) for one A* ∈ 𝒜 then X ≈ X'.

## 1. Four ways to finish (for A* ∈ 𝒜 with front f)
* **M1** f ∈ S: [f → b] on both gives (Bᴿ, A*ᴿ, b) and (B, A*ᴿ, b); these differ by one move [m_k → w]
  (m_k ~ w).
* **M2** f ~ m_1: [f → m_1] gives Q = (A*ᴿ, B, b); its prefix closes (w ~ m_k) into a Hamiltonian cycle H of
  G − b, Q is the cut of H at the edge (m_k, w) ending at m_k ∈ S, and Z'(A*) = (A*, Bᴿ, b) is the cut of H at
  the edge (f, m_1) ending at m_1 ∈ S. CL.
* **M3** f ~ m_k: Z(A*) closes into H = (A*, B); by CL Z(A*) ≈ (A*ᴿ, Bᴿ, b) (cut of H at (w, m_1) ending at
  m_1 ∈ S), and [w → m_k] turns this into Z'(A*).
* **M4 (extraction)** there are 2 ≤ i ≤ j ≤ k−1 with f ~ m_i, f ~ m_j and m_{i−1} ~ m_{j+1}. Put
  X_0 = (m_i, …, m_j), B' = (m_1, …, m_{i−1}, m_{j+1}, …, m_k) (a path, via the chord).
  Z(A*) → [f → m_i] → [m_{i−1} → m_{j+1}] = (X_0ᴿ, A*, B', b);
  Z'(A*) → [f → m_j] → [m_{j+1} → m_{i−1}] = (X_0, A*, B'ᴿ, b).
  (X_0ᴿ, A*, B', b) and (X_0ᴿ, A*, B'ᴿ, b) are an RL_b instance with |B'| = k − |X_0| < k: ≈ by induction.
  (X_0ᴿ, A*, B'ᴿ, b) → [m_j → f] = (X_0, A*, B'ᴿ, b) (identity if i = j).

## 2. Claim: some A* ∈ 𝒜 satisfies one of M1–M4
Suppose not. For a front f ∈ R (with its A* ∈ 𝒜) let I(f) = {i ∈ [2, k−1] : f ~ m_i}.

**Step 1. I(f) ≠ ∅.** Lemma 1 with c = f, c' = b, ordering (A*, B, b). Here c ~ y_1 and c' ~ y_n are
impossible, so f ~ y_{i+1}, b ~ y_i for consecutive y_i, y_{i+1}:
inside A* the rotation [f → y_{i+1}] gives a front y_i ∈ S (M1 at an element of 𝒜); (w, m_1) gives M2;
(m_k, b) gives M1; (m_{k−1}, m_k) gives M3; any other pair (m_t, m_{t+1}) gives t+1 ∈ I(f).

**Step 2. k−1 ∉ I(f).** Lemma 1 with c = f, c' = m_k, ordering (b, A*, B). c ~ y_1 is M1, c' ~ y_n is
impossible; a pair inside A* gives a front adjacent to m_k (M3 in 𝒜); (w, m_1) gives M2; (b, f) is
impossible. So f ~ m_{s+1}, m_k ~ m_s for some s with s+1 ≤ k−1 (s+1 = k would be M3). If k−1 ∈ I(f), then
i = s+1, j = k−1 is an extraction (chord m_s ~ m_k): M4.

**Step 3. If j* = max I(f), some front y ∈ R has y ~ m_{j*+1}.** By Step 2, j* ≤ k−2. Lemma 1 with c = f,
c' = m_{j*+1}, ordering (b, A*, m_1, …, m_{j*}, m_k, m_{k−1}, …, m_{j*+1}):
c ~ y_1 is M1; c' ~ y_n is impossible; (b, f) impossible; (w, m_1) is M2; (m_i, m_{i+1}) with i < j* gives
f ~ m_{i+1}, m_{j*+1} ~ m_i, i.e. the extraction i' = i+1, j' = j* (M4); (m_{j*}, m_k) gives f ~ m_k (M3);
a pair (m_{l+1}, m_l) of the reversed tail needs f ~ m_l with j* < l ≤ k−1, impossible by maximality.
The only remaining case is a pair inside A*: the rotation [f → y_{i+1}] gives a front y = y_i ∈ R with
y ~ m_{j*+1}.

**Step 4.** By Step 3, max I(y) ≥ max I(f) + 1, and by Step 2 max I ≤ k − 2 on R. Starting from f = a_1
(I(a_1) ≠ ∅ by Step 1) this gives an infinite strictly increasing sequence bounded by k − 2.
Contradiction. ∎ (For k = 2, Step 1 already contradicts I(f) ⊆ [2, 1] = ∅.)

## 3. Conclusion
By sec. 2 some A* ∈ 𝒜 satisfies M1–M4; by sec. 1 Z(A*) ≈ Z'(A*); hence X ≈ X'. The induction never leaves
type b (M4 produces an RL_b instance with a shorter block), so RL_b uses only Lemma 1, CL and explicit moves.

## 4. Consequences
* The RL root shapes with C = () are PROVED for every |A|, |B| (in particular |A| ≥ 3, |B| ≥ 3, which no
  certificate reached at depth ≤ 4).
* Every reversal step with the reversed run directly before b (checker mode `a2ob`) is justified.

## 5. Machine checks (code/rlb/)
check_rlb.py / check_rlb_walks.py, random and adversarial Dirac graphs, n = 9..16, 2312 + 2306 + 3000
instances (seeds 1, 2, 3):
* the case analyses of Steps 1, 2, 3 (every Lemma-1 outcome falls into one of the listed cases):
  4.5·10⁶ / 4.5·10⁶ / 3.5·10⁵ checks, 0 violations;
* the Claim (some A* ∈ 𝒜 has M1–M4): 0 violations;
* the walks M1 (1653), M2 (1447), M3 (1443), M4 (4108 simulations): every move a legal front backbite,
  every path Hamiltonian, end points as stated, cycles of M2/M3 as stated: 0 violations.
