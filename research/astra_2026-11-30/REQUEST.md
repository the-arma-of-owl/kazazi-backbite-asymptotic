# Request: the Reversal Lemma for the anchored backbite conjecture (even n)

## Context
Kazazi (arXiv:2610.05068) studies the backbite graph R(G) of Hamiltonian paths. We work on an anchored version.

**Setting.**
- G is a graph on n vertices, n even, with minimum degree δ(G) ≥ n/2. Fix a vertex b, the anchor.
- R_b(G) is the graph whose vertices are the Hamiltonian paths of G that end at b, written P = (p_0, p_1, …, p_{n−1} = b).
- A move (front backbite) [p_0 → p_i] is allowed when p_0 ~ p_i and 2 ≤ i ≤ n−1. The case i = n−1 (target b) is allowed.
  - The move produces (p_{i−1}, p_{i−2}, …, p_0, p_i, p_{i+1}, …, p_{n−1}).
  - Moves are reversible.
- X ≈ Y means that X and Y lie in the same component of R_b(G).

**Anchored backbite conjecture (FE).** If δ(G) ≥ n/2, then R_b(G) is connected for every b.
- Verified by computer for all graphs with n ≤ 12.
- It fails at δ = (n−1)/2 for n = 5, 7, 9.

**Where we are.**
- FE(2h) ⇒ FE(2h+1) is proved, so only even n matters.
- For even n we reduced FE, with computer assistance, to the lemma below:
  - The reduction is an edge-deletion argument at b with 156 local configurations.
  - 145 of them are certified unconditionally. The others need the lemma below.
- This lemma is the one missing piece of mathematics.

## The open lemma
**Reversal Lemma (RL).** Let n be even, δ(G) ≥ n/2 and b ∈ V(G). Let A, B, C be vertex-disjoint paths with
V(G) = V(A) ∪ V(B) ∪ V(C) ∪ {b}, A ≠ ∅, |B| ≥ 2 and C ≠ ∅, such that

  X = (A, B, C, b)   and   X′ = (A, Bᴿ, C, b)

are both Hamiltonian paths (Bᴿ is B reversed). Then X ≈ X′.

**Notation.**
- A = (a_1, …, a_p), with front a_1, and w := a_p.
- B = (m_1, …, m_k).
- C = (c_1, …, c_t).
- X and X′ are both paths iff w ~ m_1, w ~ m_k, c_1 ~ m_1, c_1 ~ m_k and c_t ~ b.

**Main goal.** A complete proof for even n and every t = |C| ≥ 1. A proof for t = 1 alone (C = (v) with v ~ b) would already be very valuable.

### Tools you may use (all proved)
- **(T1) Crossing lemma.** For every ordering y_1, …, y_n of V(G) and all c, c′ (c = c′ allowed), one of these holds:
  - c ~ y_1;
  - c′ ~ y_n;
  - c ~ y_{i+1} and c′ ~ y_i for some i.

  The proof uses only d(c) + d(c′) ≥ n.
- **(T2) Cycle Lemma (CL), all n.**
  - Let H be a Hamiltonian cycle of G − b. For x ∈ N(b), let F_x and B_x be the two Hamiltonian paths of H that end at x, each followed by b.
  - Then all F_x and B_x (x ∈ N(b)) lie in one component of R_b(G).
  - The proof uses only two facts: every vertex t ≠ b with t ≁ b has d_{G−b}(t) ≥ ⌈n/2⌉, and d(b) ≥ ⌈n/2⌉.
- **(T3) RL_b**, i.e. RL with C = ∅ (block directly before b), all n. A sketch is given below.
- **(T4) Strong induction on |B|.** RL may be assumed for pairs with a smaller block on the same graph (any A, C).
- **(T5) Induction on n.** FE may be assumed for every graph with fewer vertices and minimum degree ≥ half its order. FE is also known for n ≤ 12.
- **(T6) Odd n.** For odd n, G − b is Dirac. So RL(n odd, |C| = t) follows from RL(n−1, t−1) with anchor c_t in G − b. This is why odd n is settled for t = 1, and why only even n is open for FE.

### Moves that are already understood
Write A* for any Hamiltonian path of G[V(A)] ending at w that is reachable by A-rotations, and f for its front.
- **A-rotations.** [a_1 → a_i] (3 ≤ i ≤ p) acts the same way on X and X′.
- **F0 (finishes).** If f ~ c_1, then [f → c_1] gives (Bᴿ, A*ᴿ, C, b) and (B, A*ᴿ, C, b). These two paths are one move [m_k → w] apart.
- **Extraction M4.** Works for any C and reduces |B|.
  - Condition: f ~ m_i, f ~ m_j and m_{i−1} ~ m_{j+1} for some 2 ≤ i ≤ j ≤ k−1.
  - Apply [f → m_i], [m_{i−1} → m_{j+1}] to X, and [f → m_j], [m_{j+1} → m_{i−1}] to X′.
  - The result is an RL pair with block B′ = (m_1, …, m_{i−1}, m_{j+1}, …, m_k).
  - One final move [m_j → f] completes the step.
- **Tail moves.** These preserve the twin structure but do not finish.
  - If f ~ c_i (i ≥ 2), [f → c_i] on both twins gives the RL pair (c_{i−1}, …, c_1 | Bᴿ or B | A*ᴿ, c_i, …, c_t | b).
  - If f ~ b, [f → b] gives (Cᴿ | Bᴿ or B | A*ᴿ | b): the roles of A and C swap.
- **Cycle closures.**
  - If f ~ m_k, or f ~ m_1 (after the move [f → m_1]), the prefix (A*, B) closes into a Hamiltonian cycle Γ of G − V(C) − b.
  - Finishing then needs a **Cycle Lemma with a tail**: for every Hamiltonian cycle Γ of G − V(C) − b, all cuts of Γ ending at a vertex of N(c_1), each followed by (C, b), lie in one component of R_b(G).
  - This is open for t ≥ 1, because CL's proof loses up to t in its degree condition.
  - It would also give RL for |A| = 1, by two moves.

### Sketch of RL_b (C = ∅), to be generalised
- Strong induction on k = |B|.
- Finishing moves for an A-rotation with front f:
  - M1: f ~ b ([f → b] on both twins, then one move);
  - M2: f ~ m_1, and M3: f ~ m_k (cycle closure + CL);
  - M4: extraction.
- **Claim:** some A-rotation has one of M1–M4. Let I(f) = {i ∈ [2, k−1] : f ~ m_i}. Use the crossing lemma three times:
  1. With (c, c′) = (f, b) on the ordering (A*, B, b): I(f) ≠ ∅.
  2. With (f, m_k) on (b, A*, B): k−1 ∉ I(f), since otherwise M4 applies.
  3. With (f, m_{j+1}) on (b, A*, m_1, …, m_j, m_k, m_{k−1}, …, m_{j+1}), where j = max I(f): some A-rotation front y has y ~ m_{j+1}.
- So max I strictly increases along A-rotations but stays ≤ k−2, a contradiction.

## Why it is hard (what we know fails)
1. **The extremal graph.** In K_{n/2,n/2} with |A| odd, every move that keeps the twin structure keeps |A| odd:
   - the moves are A-rotations, tail moves, swaps, and moves whose target is an end of the block;
   - and F0 and M4 are then impossible, by parity;
   - so a proof must use moves that cut B.

   **Example** (n = 10, K_{5,5}, parts = even / odd numbers, b = 9):
   - X = (0 | 1 2 3 | 4 5 6 7 8 | 9) and X′ = (0 | 3 2 1 | 4 5 6 7 8 | 9).
   - A shortest connection, 6 moves, with the path after each move:
     - [0→3] 2 1 0 3 4 5 6 7 8 9
     - [2→5] 4 3 0 1 2 5 6 7 8 9
     - [4→1] 0 3 4 1 2 5 6 7 8 9
     - [0→5] 2 1 4 3 0 5 6 7 8 9
     - [2→3] 4 1 2 3 0 5 6 7 8 9
     - [4→5] 0 3 2 1 4 5 6 7 8 9 = X′
   - The walk never uses b. It uses c_2 = 5 as a target three times.
2. **G − b is one short.** G − b has odd order m = n − 1 and only δ ≥ (m − 1)/2.
   - Run the RL_b argument in G − b with anchor c_t. It fails exactly at "deficient" vertices, i.e. vertices of degree n/2 in G that are adjacent to b:
     - the crossing lemma fails only when both c and c′ are deficient;
     - CL fails only at deficient vertices.
   - Near K_{n/2,n/2} the twins really are in different components of R_{c_t}(G − b). R_v(K_{q,q+1}) has exactly q components, because the vertex just before v is invariant.
   - So moves through b, or deep into the tail, are necessary.
3. **The connection can need targets deep inside the tail.**
   - Example: n = 10, degrees 7,5,5,…,5. Edges: 02 03 04 05 06 07 08 12 14 15 16 17 23 27 28 34 35 36 48 49 56 59 69 78 79 89.
   - b = 4, X = (1 | 6 3 5 | 9 8 2 7 0 | 4).
   - The twins are not connected by moves that keep the suffix (c_3, c_4, c_5, b) = (2, 7, 0, 4) in place.
   - A shortest walk:
     - [1→7] 2 8 9 5 3 6 1 7 0 4
     - [2→1] 6 3 5 9 8 2 1 7 0 4
     - [6→9] 5 3 6 9 8 2 1 7 0 4
     - [5→1] 2 8 9 6 3 5 1 7 0 4
     - [2→7] 1 5 3 6 9 8 2 7 0 4 = X′
   - This is a tail move to c_4, then F0 in the new pair.
4. **Random experiments** (n = 10, 12). Consider the game with only twin-preserving moves, plus F0 and M4. It fails in:
   - 114 of 300 near-bipartite instances at n = 10;
   - 51 of 150 near-bipartite instances at n = 12;
   - 5 of 300 random edge-minimal Dirac graphs.

   RL itself always holds in these instances.

## What we ask
1. **A complete proof** of RL for even n (or first for |C| = 1). Alternatively, a proof of the Cycle Lemma with a tail, together with a way to handle the tail moves.
   - Please write every walk as explicit moves [front → target], with the path after each move.
   - At each step, say which adjacency or degree bound is used.
   - We will machine-check all walks.
2. **If a direct proof is out of reach**, either of these would help:
   - the right stronger statement that can be proved by induction (on |B|, on |C|, on n, or with a potential function);
   - a stability split: far from K_{n/2,n/2}, the odd-n argument with slack; near K_{n/2,n/2}, explicit structure.
3. **If you think RL is false**, describe a candidate counterexample (n = 14 or 16, near K_{n/2,n/2}). We can check candidates by computer.

Please separate clearly what is proved from what is heuristic.
