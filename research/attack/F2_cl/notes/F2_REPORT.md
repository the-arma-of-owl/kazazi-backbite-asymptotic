# F2 — anchored Cycle Lemma: status after 30 Nov 2026 (08:00–08:40)

Labels: PROVED (argument below), VERIFIED (computer, range given), CONJECTURED, REFUTED.

## 1. H_J connectivity under Ore at b is REFUTED (n = 24 and n = 25)
Setting as in F_cyclelemma/notes/LEMMA_J.md. Two explicit configurations, both in the low-degree (★)-regime,
4 transitions, 4 transition blocks of length 2, no S–S chords, every T-vertex of degree exactly τ+1 (so
d(t)+d(b) = n):
* N = 23 (n = 24): pattern AAATTBBBBTTAAAATTBBBBTT, |S| = 15, τ = 8 (data/cx23_rows.txt, data/cx23.adj).
* N = 24 (n = 25): pattern AAAATTBBBBTTAAAATTBBBBTT, |S| = 16, τ = 8 (data/cx24_README.txt, data/cx24.adj).
In both, H_J has exactly two components (the A/B classes). Checked with code/check.py and with
code/hj_port.py, an exact port of F_cyclelemma/code/hjtest.c (Lemma J in both orientations).
**CL itself holds in both**: code/rbcomp.c (BFS in R_b(G)) from F_0 reaches every F_x and B_x, x ∈ S.
Shortest R_b walk from F_0 to the other class (N = 24): 6 moves, to F_9 (code/rbpath.c).
Pattern scan (code/patscan.py; 4 alternating single-run regions, transition blocks ≥ 2): no bad pattern for N ≤ 22,
exactly one for N = 23 (4104 patterns).
Consequences: the "CL_Ore via H_J" route is dead. "Conjecture S" (d(t) ≥ τ for all t and T not independent ⇒ no
bad bipartition; VERIFIED only for N ≤ 16/17) is REFUTED by the same example.

## 2. New join J⁺₂ (PROVED; walk checked on 140,324 random instances, code/verify_jp2.py)
x, y ∈ S, x ∉ {y+1, y+2}, x+1 ~ y+2 and y+1 ~ y+3  ⇒  F_x ≈ F_y, by the 6-move walk
F_x →[x+1→y+2] →[y+1→y+3] →[y+2→y+1] (front y) →[y→b] (front x) →[x→x+1] →[y+2→y+3] = F_y.
Mirror J⁻₂: x−1 ~ y−2 and y−1 ~ y−3 ⇒ B_x ≈ B_y.
(J⁺₂ is the |Q2| = 2 case of the same-side 3-opt H = b, rev[x+1,y], rev[y+1,u], [u+1,x], b with chords
(x+1,u), (y+1,u+1). For |Q2| ≥ 3 no short walk is known.)
With J ∪ J⁺₂ ∪ J⁻₂ both counterexample patterns become UNSAT. Scans of (★) with this family at N = 24, 26 were
stopped by request after about 230 s CPU each, with 0 bad patterns found (partial).

## 3. Lemma 1 (single-vertex transition block; PROVED, no degree hypothesis)
In a bad configuration, let t ∈ T with t−1 ∈ A, t+1 ∈ B. Then d(t) ≤ τ, and d(t) ≤ τ−1 if t has a T-neighbour.
Hence under (★) every transition block has length ≥ 2.
Proof. Constraints on v ∈ N(t): (a) v−1 ∈ S, v ≠ t+1 ⇒ κ(v−1) = A (Lemma J, x = t−1, y = v−1, u = y);
(b) v+1 ∈ S, v ≠ t−1 ⇒ κ(v+1) = B (x = v+1, y = t+1, u = x−1); (c) no two consecutive vertices of [t+1, t−1]
are both in N(t) (J1: x = t−1, y = t+1, W = {t}). For each t' ∈ T let I(t') = (t', t'⁺], where t'⁺ is the next
T-vertex. Then I(t') = R ∪ {t'⁺}, with R the S-run after t' (possibly empty), and these τ intervals partition
the cycle. Each interval holds at most one neighbour of t:
* R an A-run: only last(R) is allowed by (b), and last(R), t'⁺ are consecutive (c).
* R a B-run: only first(R) is allowed by (a), and t'⁺ is excluded by (a).
* R = ∅: only one vertex.
* The two intervals around t itself hold only t−1 and t+1.
So d(t) ≤ τ. If t' ∈ N(t) ∩ T, then by (a) and (b) t' ≠ t⁻, and I(t') contributes nothing: if t'+1 ∈ S it is
first of a B-run, its only candidate is t'+1, and this is excluded by (c); if t'+1 ∈ T, then I(t') = {t'+1} is
excluded by (c). ∎

## 4. S-deletion Lemma (PROVED; 1,495 random deletions checked, 0 failures, code/check_sdel.py)
For any s ∈ S such that both colour classes survive in S∖{s}, deleting s and adding the edge (s−1, s+1)
turns a bad configuration into a bad one (same colouring). No degree hypothesis; S–S chords allowed.
Proof: lift a join (x, y, u) of C⁻.
* Generic case: the join is already a join of C.
* x = s−1: use the pair (s, y), which has the same a = s+1. If u = s−2, use the B-join (s−1, y, s−2).
* y = s+1: mirror of the previous case.
* Crossing edge = the bridge (u = s−1). The B-joins of C at the edges {y−1, s−1} and {x+1, s+1} give
  κ(y) = κ(s) = κ(x), so the join is not across. The degenerate sub-cases where y−1 or x+1 is itself the
  bridge cannot occur.
Corollary (PROVED): with N odd, d(t) ≥ (N+1)/2 on T and |S| ≥ (N+3)/2, deleting two S-vertices with disjoint
T-neighbourhoods keeps both the Dirac-type hypothesis (at N−2) and badness. So a minimal Dirac counterexample
has |S| = (N+1)/2 (the balanced (★) case |S| = τ+1), or has no such pair.

## 5. Dirac
CL for all n ⇐ H_J connected for N odd with d(t) ≥ (N+1)/2 on T and |S| ≥ (N+1)/2 (parity reduction).
VERIFIED: all configurations N ≤ 23 (F_cyclelemma z3). Pattern scan N = 25: 2500 patterns, 0 bad.
N = 27: partial, 0 bad. Single patterns at N = 37 and 41: UNSAT.
The LP relaxation of these Dirac patterns is feasible, so no purely fractional (Pósa-sum) proof exists for them;
the proof must use order/integrality, as in Lemma 1.
Deficient class (N even, d ≥ N/2, |S| ≥ N/2+1): H_J connected for N ≤ 16 (z3). With d ≥ (N−1)/2 (N odd) bad
configurations exist (bipartite type), so the Dirac threshold is sharp.
The (★) counterexamples have |S| ≈ 2τ; Dirac forces d ≥ τ+1+(|S|−τ−1)/2. OPEN.
