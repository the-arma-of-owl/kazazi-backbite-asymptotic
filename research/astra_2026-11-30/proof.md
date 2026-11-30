# Anchored backbites on balanced bipartite cores with a matching deleted

Working note, 30 November 2026. The motivating question asks for the Reversal Lemma at even order in a Dirac graph. This note gives two partial results. Theorem 1 is independent of the general conjecture. Proposition 2 uses the smaller-order induction hypothesis T5 of the request and Lemma 8 of the public manuscript. Neither argument uses the private certificates or the unpublished Cycle Lemma.

Throughout, a path is written free end first, anchor last. For a legal target x = p_j of P = (p_0,...,p_{n-1}), the instruction [p_0 → x] produces (p_{j-1},...,p_0,x,p_{j+1},...,p_{n-1}). It requires j ≥ 2 and p_0 adjacent to x. The inverse uses the same target x. All graphs are simple and undirected.

## Theorem 1. A near-bipartite class with all tail lengths

Let V(G) = U ∪ V, with |U| = |V| = h ≥ 5. Suppose that the missing edges between U and V form a matching, possibly empty. Edges within a part are unrestricted. For every anchor b, the anchored Hamiltonian-path graph R_b(G) is connected. In particular any two admissible reversal twins are connected, for any block and any tail length. This statement also covers some graphs of minimum degree h−1.

### A. Reaching an alternating path

Call an edge of the current path a defect if both ends are in the same part. Write F for the part of the free end f and O for the other part. Let d_F,d_O count same-part edges of the path. Let e_F,e_O count path endpoints in the respective parts. Summing path degrees in each part gives 2(d_O−d_F)=e_F−e_O. Thus d_O=d_F or d_F+1. Whenever there is a defect, some defect is an O-edge.

Orient the path from f to b. For an O-defect z,w in that order, if fw is present, use [f → w]. Written as (D,z,w,T) → (z,Dᴿ,w,T), where D starts at f. The old edge zw disappears, the new edge fw crosses the partition, and the defect count drops by one. The target is at position at least 2 with zero-based indexing since f is in F.

If no such move is available, the second vertex of every O-defect misses f. Distinct O-defects have distinct second vertices, and f misses at most one vertex of O. There is therefore precisely one O-defect z,w and fw is the unique missing cross edge at f. Choose y in O, other than w, whose predecessor g is distinct from f and adjacent to z. Such a y exists. Every y other than w has predecessor in F, at most one y has predecessor f, and at most one predecessor in F misses z. This excludes at most three of the h choices. The edge fy is present. Also gw is present since w misses at most one vertex across the cut and that vertex is f.

Use [f → y]. If P = (D,g,y,T), the new path is (g,Dᴿ,y,T). The deleted edge gy and added edge fy both cross the cut, so the defect count is unchanged. The O-edge zw survives, since gy is a cross edge. Write its endpoints in their new order as s,t. Use [g → t]. If the current path is (D',s,t,T'), the result is (s,D'ᴿ,t,T'). The edge gt exists because g is adjacent to both z and w. This decreases the defect count. Iteration ends at an alternating path in at most two moves per initial defect. All moves allow the anchor itself as a target; it always remains last.

### B. Connecting alternating paths, retaining every missing cross edge

Use only cross edges in this stage. By symmetry take b in V. For an alternating path ending at b, write its final triple as (y,a,b), with y in V other than b and a in U. A class consists of the paths with this triple fixed. It is indexed by (y,a), where ya and ab are edges.

Base h=5. Up to relabelling, the missing edges are (i,5+i) for 0 ≤ i < s, with 0 ≤ s ≤ 5. Up to symmetries preserving the matching, the anchor in V can be incident or nonincident to the matching when that type exists. These are all ten cases. Enumerate the 5!4! alternating orders with the chosen anchor, retain those with all consecutive pairs adjacent, then traverse the graph using the displayed front move. The sets of enumerated and reached paths are equal in each case. The following are their common sizes. The script check_walks.py is a finite proof of this base and uses only the Python standard library.

| Missing edges s | Anchor incident | Anchor nonincident |
|---:|---:|---:|
| 0 | — | 2880 |
| 1 | 2304 | 1728 |
| 2 | 1404 | 1080 |
| 3 | 888 | 696 |
| 4 | 576 | 456 |
| 5 | 384 | — |

Now suppose h ≥ 6. Deleting the terminal a,b from paths in class (y,a) gives all alternating Hamiltonian paths of the smaller balanced cross graph ending at y. The smaller graph again lacks at most a matching. By induction the class is connected. Every elementary move [u → x] in the smaller graph lifts verbatim: (D,g,x,T,a,b) → (g,Dᴿ,x,T,a,b), where D starts at u. The edge ux is the edge used below order 2h, and the last triple stays fixed, even if x=y.

To pass between classes (y,a) and (d,f) with y ≠ d and a ≠ f, construct a bridge path beginning f,d and ending y,a,b. Arrange V minus b in any order z_0=d,...,z_r=y, where r=h−2. Assign the r vertices of U minus {a,f} bijectively to the r consecutive gaps, using a vertex adjacent to both ends of its gap. In this gap-assignment graph every gap forbids at most two vertices. Each available vertex is forbidden from at most two gaps because it misses at most one V-vertex. Minimum degree on both sides is at least r−2 ≥ r/2. Hall's condition holds: a nonempty subset of at most r/2 gaps has at least r/2 neighbours; if a larger subset missed any vertex on the other side, that vertex would have degree below r/2. This supplies the assignment.

The resulting bridge has the form (f,d,L,y,a,b). Reach it inside the current class by induction. Use the single move

    (f,d,L,y,a,b)  [f → b]  (a,y,Lᴿ,d,f,b).

Its only extra edge is fb, which belongs to the definition of class (d,f). It enters the required class. If two distinct classes share one coordinate, choose an intermediate class (s,t) disjoint in each coordinate from both. Choose t in U adjacent to b and different from the two specified U-vertices (at least h−3 choices), then choose s in V minus b avoiding both specified V-vertices and the possible missing neighbour of t (at least h−4 choices). The bridge construction exhibits paths for every intermediate class used here. Applying it twice suffices. Finally use induction in the target class to reach the given target. This proves the alternating assertion.

To join any two paths of G, use Part A separately on each, connect the alternating results by Part B, and undo the normalization of the target in reverse using the same pivots. This proves Theorem 1. The script implements these steps recursively and emits every pivot and resulting path for a supplied instance. The route need not be shortest.

### A finite-base extension for a fixed number of missing neighbours

Let each vertex miss at most d vertices across a balanced cut, with d≥1 fixed. Two parts of the same argument survive.

1. Normalization still works whenever h>3d. If no opposite-part defect can be removed directly, fix one such defect z,w. Every opposite-part neighbour y of the front f has a predecessor g in the front's part, since otherwise the defect ending at y would be removable. There are at least h−d distinct predecessors. At most 2d miss z or w. Choose a predecessor adjacent to both. It is automatically different from f, since f misses w. Use the neutral move to y and then target the later of z,w, exactly as in Part A.
2. The alternating induction step works for h≥4d+2. Indeed r=h−2≥4d, and the bipartite assignment in Part B now has degree at least r−2d≥r/2 on both sides. An intermediate label avoiding two old labels still exists: there are at least h−d−2 choices for t and at least h−3−d choices for s after t. Removing the two suffix vertices never increases the maximum number of missing cross neighbours.

Consequently, for each fixed d, connectedness of alternating paths for all such pure cross graphs at the **single base h=4d+1**, for every anchor, would imply full anchored connectedness at every h≥4d+1 even with arbitrary within-part edges. The d=1 base is proved above. No base for d≥2 is assumed true here. This supplies a finite target for extending the near-bipartite branch while keeping the distinction between normalization and connectivity.

## Proposition 2. A reduction for a common penultimate vertex, including |C|=1

Let n=2h with h ≥ 5, let δ(G) ≥ h, let bv be an edge, and assume FE(2h−2) for graphs of minimum degree at least h−1. Put H=G−{b,v}. If δ(H) ≥ h−1, all Hamiltonian paths of G ending in (v,b) belong to one component of R_b(G). The walk may temporarily change the penultimate vertex. For a reversal twin with a nonempty tail, v is its last vertex.

If two paths also agree on their antepenultimate vertex y (always the case when |C|≥2), simply lift a walk in R_y(H) by appending (v,b). Each move is precisely the lifted move from Part B. When |C|=1 the antepenultimate vertices can differ. Here is the missing argument for that case.

Write r=h−1 and S=N_G(v) minus {b}, a subset of V(H) with size at least r. Make the graph Γ[S] whose edges y f mean that H has a Hamiltonian path from y to f. Each attainable ending triple (y,v,b) gives a connected class by FE(2h−2). In fact every y in S is attainable: the Dirac graph H has a Hamiltonian cycle, and cutting it at an incident edge produces a path ending at y. Given an edge y f in Γ[S], orient a witnessing path in H from f to y and write it (f,D,y). In the class ending (y,v,b), reach (f,D,y,v,b). The move

    (f,D,y,v,b)  [f → v]  (y,Dᴿ,f,v,b)

is legal because f belongs to S. It joins the two classes. Thus connected Γ[S] suffices.

For clarity we record the boundary case omitted by the |S|≥r+1 bound of Theorem 2 in §7 of the public paper. On a Dirac graph H of order 2r with r≥4 and |S|≥r, if Γ[S] is disconnected, its complement of vertices I=V(H) minus S is an independent r-set. This follows from Lemma 8 of that section as follows.

* A pair with no Hamiltonian path between its ends is either the separating pair in Lemma 8(A), or avoids an independent r-set as in Lemma 8(B). If case (A) occurs, deleting the pair leaves two cliques of size r−1, both ends adjacent to every remaining vertex. H then has independence number at most two and only this pair can satisfy (A): deleting any other pair leaves a connected graph. Removing one edge from the complete graph on S cannot disconnect it since |S|≥4.
* Otherwise all missing edges of Γ are of type (B). Distinct independent r-sets are disjoint: a vertex common to them would have all its at least r neighbours in the intersection of their r-element complements, forcing equality. If there are two distinct sets, they partition H, which by the degree bound is K_{r,r}. Here Γ joins all pairs on opposite sides, and a disconnected S of size at least r must be one whole side. The complement I is the other side.
* If the independent r-set I is unique, a vertex of I has a Hamiltonian path to every other vertex by Lemma 8. Thus a disconnected S misses I. Size forces S=V(H) minus I. If there are no independent r-sets either, Γ is complete.

In the disconnected case I contains no neighbour of v. Consequently I ∪ {v} is independent in G and has size h. Every vertex of this h-set must be adjacent to all h vertices outside it, by δ(G)≥h. Theorem 1 with the empty missing matching connects the two original paths, and completes the proof.

Equivalently, the degree hypothesis on H fails precisely when some x∈N(b)∩N(v) has d_G(x)=h. A vertex can lose at most two neighbours on deletion, and only a degree-h vertex losing both falls below h−1. Thus in a minimum-order counterexample (where the smaller-order hypothesis is available) to RL with a nonempty tail ending at v, the edge vb must lie in a triangle whose third vertex has degree exactly h. This is a necessary filter, not a sufficient obstruction. This proof leaves open the general case, already at |C|=1.

## Checks, scope and usage

No global degree slack is needed for Theorem 1. It allows a missing matching of any size, but it requires a balanced cut with at most one missing cross edge at each vertex. The public near-bipartite experiments may include graphs outside that class. Neither result provides a certificate for any particular unpublished root without the corresponding hypotheses.

Run the finite base, plus reproducible tests of the constructive walks at h=5,6,7,8:

    python3 check_walks.py

To output and recheck every step on an instance of Theorem 1, use integer vertex labels and a JSON object with keys parts (an array of the two parts), edges (the list of all undirected edges), start and goal (the two ordered paths). An example is included:

    python3 check_walks.py --input example.json

For the two walks quoted in the research request, including their shortest distances and the test with a frozen suffix:

    python3 check_prompt.py

The base enumeration is part of the proof. The 80 larger random route tests are supplemental and are not invoked for the inductive step. The general FE conjecture is not assumed in Theorem 1. The second proposition is an induction step, conditional on T5 as specified. No claim of literature priority or of a general proof is made.

Public reference: Efe Çam, Backbite reconfiguration of Hamiltonian paths, §7 (Lemma 8), commit 88039b1, https://github.com/the-arma-of-owl/kazazi-backbite-asymptotic/blob/88039b10a304e1100c0a51978414a4ac38877d9a/paper/asymptotic_threshold.md#L377 .
