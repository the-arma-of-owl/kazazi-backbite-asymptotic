# Backbite reconfiguration of Hamiltonian paths: the minimum-degree threshold is asymptotically $n/2$

*Efe Çam — with AI assistance (see "How this was produced" at the end). Version 1.11, 30 November 2026. v1.2 added precision fixes from an independent audit and a complete Lean formalization. v1.3 added §7, partial results on the anchored backbite conjecture. v1.4 added §8, Conjecture 7.8 at $\delta\ge(n-1)/2$ for odd $n$ (computer-assisted). v1.5 added §9, switches of size 4 on Hamiltonian cycles. v1.6 added §10, the anchored conjecture above $2n/3$. v1.7 added §11, exact thresholds for small $n$, and computations for §9. v1.8 added $t(14)$ and the $n=11$ switch data. v1.9 added Proposition 3$'$, switches of size 3 for $\delta\ge(2n-1)/3$. v1.10 added Hamiltonian graphs with linear minimum degree and disconnected $R$ (§11). v1.11 adds Theorem KD-Ore (§8), the 2-switch threshold (§9), and $t(6)$; see `CHANGELOG.md`.*

## Abstract

A *backbite* on a Hamiltonian path $w_1w_2\cdots w_n$ of a graph $G$ chooses an endpoint, say $w_1$, and an index $k\ge 3$ with $w_1w_k\in E(G)$, adds the edge $w_1w_k$ and deletes $w_{k-1}w_k$. The result $w_{k-1}\cdots w_1w_k\cdots w_n$ is again a Hamiltonian path. Let $R(G)$ be the graph on the Hamiltonian paths of $G$ (a path and its reversal being identified) in which two paths are adjacent when a single backbite carries one to the other. Kazazi [K] proved that $R(G)$ is connected whenever $\delta(G)\ge\lceil (2n-1)/3\rceil$, using the Fan–Kierstead theorem on spanning squared paths [FK]. For every $n\ge 8$ he constructed graphs with $\delta(G)=\lfloor n/2\rfloor-3$ and disconnected $R(G)$, and he conjectured that $\delta(G)\ge n/2$ suffices (Conjecture 7.8 of [K]).

We prove the conjecture asymptotically:

> **Theorem 1.** For every $\gamma>0$ there is $n_0(\gamma)$ such that every graph $G$ on $n\ge n_0(\gamma)$ vertices with $\delta(G)\ge(1/2+\gamma)n$ has a connected backbite reconfiguration graph $R(G)$.

Together with Kazazi's construction, the minimum-degree threshold for connectivity of $R(G)$ is therefore $n/2+o(n)$. The whole proof of Theorem 1 has been formalized in Lean 4 and is checked by the Lean kernel, using only the standard axioms (`lean/` in the repository). The main new tool is a *vertex-extension lemma* (Lemma 3). It says that connectivity of $R$ survives adding one vertex of large degree to a graph of minimum degree a little above half its order. We also report computations:

- Conjecture 7.8 holds for all $n\le 12$.
- Hamiltonicity alone does not imply connectivity of $R(G)$.
- A natural Bondy–Chvátal-type closure approach fails.

We also propose a stronger conjecture, in which one endpoint is held fixed:

> **Anchored backbite conjecture.** If $\delta(G)\ge n/2$, then for every vertex $b$ the Hamiltonian paths of $G$ ending at $b$ are connected by backbites at the other end alone (Pósa rotations).

It implies Conjecture 7.8. For odd $n$ it even implies Conjecture 7.8 for graphs with $\delta\ge(n-1)/2$ (Proposition 2). It holds for all $n\le 13$ and fails just below the Dirac threshold. It suffices to prove it for even $n$ (§7).

**One below the Dirac threshold (§8, added 30 November 2026).** For odd $n$, minimum degree $(n-1)/2$ already suffices for Conjecture 7.8. The proof is computer-assisted: 4486 finite cases are certified and checked independently. Together with the theorem of [Es] for $\delta\ge n/2$, minimum degree $\lfloor n/2\rfloor$ suffices for every $n$.

**Switch chains on Hamiltonian cycles (§9, added 30 November 2026).** Connectivity of $R(G)$ under Ore's condition implies that any two Hamiltonian cycles are joined by switches of size at most 4. Kleer, Patel and Stroh had size 10 at $\delta\ge n/2+7$ and asked for the smallest size.

**The anchored conjecture above $2n/3$ (§10, added 30 November 2026).** For every $\gamma>0$ and $n$ large, $\delta(G)\ge(2/3+\gamma)n$ implies that $R_b(G)$ is connected for every $b$. This is the anchored analogue of Kazazi's $2n/3$ theorem.

**Exact thresholds for small $n$ (§11, added 30 November 2026).** The least minimum degree that forces connectivity of $R(G)$ is 3, 3, 3, 4, 4 for $n=7,\dots,11$ (exhaustive), and 4 and 5 for $n=12,13$ (computer-assisted reduction). We conjecture that it equals $\lfloor n/2\rfloor-2$ for $n\ge14$, which would make Kazazi's construction sharp.

**Priority and later work (note added 29 November 2026).** Version 1.1 of this note became public on 26 November 2026 at 04:23 UTC (GitHub server time; commit `6e5e894`). It contained Theorem 1 and the anchored backbite conjecture. Two later works overlap with it:

- On 27 November 2026 at 04:00 UTC, A. Garib posted a proof of the same asymptotic statement [Ga]. It also proves the exact case for graphs that contain a spanning $K_{\lfloor n/2\rfloor,\lceil n/2\rceil}$.
- On 27–28 November 2026, Estereg posted a computer-assisted proof of the exact case $\delta\ge n/2$, formalized in Lean 4 [Es]. It credits this note for the asymptotic theorem and for the anchored backbite conjecture. We have not verified [Es] independently.

Neither work proves the anchored backbite conjecture. Section 7, added 30 November 2026, contains new partial results on it. The diameters in §6, item 7 agree with the exact formula of Yonezu [Y], which predates this note.

## 1. Definitions and elementary facts

All graphs are finite and simple. For a Hamiltonian path $P=w_1\cdots w_n$ and $3\le k\le n$ with $w_1w_k\in E(G)$, write $\mathrm{bb}(w_1,w_k)$ for the backbite at the endpoint $w_1$ with target $w_k$. By definition $\mathrm{bb}(w_1,w_k)$ produces $w_{k-1}\cdots w_1w_k\cdots w_n$. Backbites at the other end are symmetric.

Three facts are immediate from the definition:

- A backbite at one endpoint never moves the other endpoint. This holds even when the target is the other endpoint.
- A backbite is invertible: $\mathrm{bb}(w_{k-1},w_k)$ undoes $\mathrm{bb}(w_1,w_k)$.
- A backbite deletes exactly one edge and adds exactly one edge.

**Cycles.** Let $C$ be a Hamiltonian cycle and $xy\in E(C)$. In the path $C-xy$, the backbite $\mathrm{bb}(x,y)$ adds $xy$ and deletes the other edge of $C$ at $y$. Repeating such *rotations* moves the missing edge around $C$. Hence all $n$ paths $C-e$, $e\in E(C)$, lie in one component of $R(G)$. Two Hamiltonian cycles are called **equivalent** if their edge-deletions lie in the same component of $R(G)$.

**Fact A (crossings).** Let $P=w_1\cdots w_h$ be a Hamiltonian path of a graph $F$ on $h$ vertices whose endpoints $a=w_1$ and $b=w_h$ are non-adjacent. Then there are at least $d_F(a)+d_F(b)-(h-1)$ indices $i$ with $aw_{i+1},\,bw_i\in E(F)$.

For each such index, $2\le i\le h-2$. The backbite $\mathrm{bb}(a,w_{i+1})$ deletes $w_iw_{i+1}$ and yields a path with adjacent endpoints $w_i,b$. Symmetrically, $\mathrm{bb}(b,w_i)$ keeps $a$ fixed and yields a path with adjacent endpoints $a,w_{i+1}$. In both cases the deleted edge is $w_iw_{i+1}$.

This is the classical crossing argument of Dirac, Ore and Pósa [D, O].

*Proof.* Let $S=\{i: aw_{i+1}\in E\}$ and $T=\{i: bw_i\in E\}$. Both are subsets of $\{1,\dots,h-1\}$, with $|S|=d_F(a)$ and $|T|=d_F(b)$, so $|S\cap T|\ge|S|+|T|-(h-1)$. Non-adjacency of $a$ and $b$ excludes $i=1$ and $i=h-1$. $\square$

In particular, if $n\ge 3$ and $d(x)+d(y)\ge n$ for all non-adjacent $x,y$ (Ore's condition), then every Hamiltonian path is cyclic (has adjacent endpoints) or is one backbite away from a cyclic path. So under Ore's condition, $R(G)$ is connected if and only if all Hamiltonian cycles are equivalent.

**Fact B (interval reversal).** Let a Hamiltonian cycle contain the segment $a,u_1,\dots,u_t,b$ with $t\ge 2$ and $a\ne b$, and suppose $au_t,\,u_1b\in E(G)$. Then the cycle obtained by reversing $u_1\cdots u_t$ is equivalent to the original.

*Proof.* Delete $au_1$. This leaves a path from $u_1$ to $a$ which, read from $a$, ends $\ldots,b,u_t,\ldots,u_1$. The backbite $\mathrm{bb}(a,u_t)$ deletes $bu_t$ and adds $au_t$. Its result has endpoints $b,u_1$, and closing it with the edge $u_1b$ gives the reversed cycle. $\square$

**Forcing graphs.** A graph $J$ is **forcing** if:

- (i) $R(J)$ is connected; and
- (ii) from every ordering (permutation) of $V(J)$, regarded as a Hamiltonian path of the complete graph on $V(J)$, some sequence of backbites, each adding an edge of $J$, reaches a Hamiltonian path of $J$.

**Lemma 1.** If $G$ contains a forcing graph $J$ as a spanning subgraph, then $R(G)$ is connected.

*Proof.* Let $P$ be a Hamiltonian path of $G$. A backbite that adds an edge of $J\subseteq G$ produces a Hamiltonian path of $G$. By (ii), $P$ is therefore joined in $R(G)$ to a Hamiltonian path of $J$. By (i), all Hamiltonian paths of $J$ are joined in $R(J)\subseteq R(G)$. $\square$

The square of a Hamiltonian path is forcing. For (ii), apply [K, Cor. 3.4] with $J=K_n$, stopping each rotation pass at the first deletion of a bad edge, so that every added edge lies in $P_n^2$. For (i), use [K, Prop. 5.1]. We need a forcing graph that a dense graph contains on a bounded number of vertices. Its edge set is a blow-up of a short path ending in a triangle.

## 2. A forcing blow-up

For $k\ge4$, let $T_k$ be the path $1,2,\dots,k$ together with the edge $\{k-2,k\}$. Let $s_1,\dots,s_k$ be positive integers. The graph $J=J(s_1,\dots,s_k)$ is defined as follows:

- each vertex $i$ of $T_k$ is replaced by an independent set $W_i$ with $|W_i|=s_i$;
- each edge $ij$ of $T_k$ is replaced by the complete bipartite graph between $W_i$ and $W_j$.

Vertices in the same class $W_i$ have identical neighbourhoods ("twins").

**Lemma 2.** If $1\le s_1<s_2<\cdots<s_{k-2}<s_{k-1}=s_k$, then $J(s_1,\dots,s_k)$ is forcing.

*Proof.* **Property (ii).** The argument follows [K, Lemma 3.1–Cor. 3.4] closely: the bad-edge potential, free-endpoint advancing, then close-and-rotate. Only the advancing rule is new. Consider an arbitrary ordering of $V(J)$. Call an edge of it *bad* if it is not an edge of $J$, and let $\beta$ be the number of bad edges. We use only backbites adding edges of $J$. Such a backbite never increases $\beta$, and it decreases $\beta$ exactly when the deleted edge is bad.

*Advancing.* Fix one endpoint and suppose the other ("free") endpoint $x$ lies in $W_i$ with $i\le k-2$. Read the ordering from $x$.

- Every vertex of $W_{i+1}$ has a predecessor, and distinct vertices have distinct predecessors. Since $s_{i+1}>s_i$, some $y\in W_{i+1}$ has its predecessor $z$ outside $W_i$.
- In particular $y$ is not the second vertex, and $xy\in E(J)$, so $\mathrm{bb}(x,y)$ is a $J$-adding backbite. It deletes $zy$.
- If $zy$ is bad, $\beta$ drops.
- Otherwise $z$ lies in a class $W_m$ with $m$ adjacent to $i+1$ in $T_k$ and $m\ne i$. Every such $m$ exceeds $i$, because $i$ is the smallest neighbour of $i+1$ in $T_k$. The new free endpoint is $z$.

Repeat. Either $\beta$ drops, or after fewer than $k$ steps the free endpoint lies in $W_{k-1}\cup W_k$. Then fix this endpoint, free the other one and repeat. Either $\beta$ drops or both endpoints lie in $W_{k-1}\cup W_k$.

*Closing.* If the endpoints lie in different classes among $W_{k-1},W_k$, they are adjacent in $J$.

Suppose both lie in the same class $L\in\{W_{k-1},W_k\}$, and let $L'$ be the other one. Consider the backbites from one endpoint $x\in L$ with targets in $L'\cup W_{k-2}$; all of these are edges of $J$.

- These $|L'|+s_{k-2}$ targets have distinct predecessors.
- Since $|L'|=|L|$ and $s_{k-2}>s_{k-3}$, there are more targets than vertices in $L\cup W_{k-3}$. So some target $y$ has predecessor $z\notin L\cup W_{k-3}$; in particular $y$ is not the second vertex.
- If $zy$ is bad, $\beta$ drops.
- Otherwise $zy\in E(J)$. Look at the neighbours of $y$ in $T_k$: if $y\in L'$ they are $\{k-2\}$ and the class of $L$; if $y\in W_{k-2}$ they are $k-3,k-1,k$. Since $z\notin L\cup W_{k-3}$, in either case $z\in W_{k-2}\cup L'$.
- Both $W_{k-2}$ and $L'$ are complete to $L$, which contains the other endpoint. The new endpoints are therefore adjacent in $J$.

*Descending.* We have reached an ordering whose endpoints are joined by an edge $e\in E(J)$, unless $\beta$ already dropped. Close it into a cyclic sequence $C$ with the missing edge $e$. If $\beta>0$, rotate $C$, moving the missing edge around, until a bad edge is deleted for the first time. Each rotation adds the previously missing edge, which is $e$ or an edge deleted earlier, hence an edge of $J$. At the first deletion of a bad edge, $\beta$ drops.

Iterating gives $\beta=0$, i.e. a Hamiltonian path of $J$. This proves (ii). Applied to Hamiltonian paths of $J$ themselves, the same procedure (Advancing and Closing, all moves inside $J$) shows that every Hamiltonian path of $J$ is joined in $R(J)$ to an edge-deletion of a Hamiltonian cycle of $J$.

**Property (i): all Hamiltonian cycles of $J$ are equivalent.** For a Hamiltonian cycle $C$ of $J$ and $ij\in E(T_k)$, let $m_{ij}$ be the number of edges of $C$ between $W_i$ and $W_j$. Since every vertex of $W_i$ has two cycle edges, $\sum_{j\sim i}m_{ij}=2s_i$. Along the path $1,\dots,k-2$ these equations determine $m_{12},m_{23},\dots,m_{k-3,k-2}$ successively. The three remaining equations prescribe the three pairwise sums of the triangle multiplicities, hence determine them. So the multiplicities do not depend on $C$.

Projecting $C$ onto the classes gives an Euler circuit of a fixed multigraph $M$ on $V(T_k)$ with $m_{ij}$ parallel edges $ij$. Label the parallel edges and assign labels to traversals arbitrarily.

*Claim.* Any two Euler trails of a multigraph with the same start, the same end and the same labelled edges are related by reversals of closed subtrails.

*Proof of the claim.* Let the desired first edge be $e=xy$, traversed from $x$ to $y$.

- If the current trail traverses $e$ from $y$ to $x$, the prefix ending with $e$ is a closed trail at $x$; reversing it makes the trail start with $e$ in the right direction.
- If the trail already starts with $e$ in the right direction, nothing needs to be done.
- Otherwise the trail is $A\,e\,B$, where $A$ is a non-empty closed trail at $x$ and $B$ starts at $y$. In the target trail, the edges of $A\cup B$ form a single trail from $y$, so $V(A)\cap V(B)\neq\emptyset$ (when $B$ is empty, read $V(B)=\{y\}$). Pick a common vertex $z$ and split $A=A_1A_2$, $B=B_1B_2$ at $z$. Reversing the closed trail $A_2eB_1$ makes $e$ traversed towards $x$, which is the first case.

Recurse on the suffix after $e$. $\square$

Cut both circuits at the same vertex $x_0\in W_1$; the realisations below only reverse intervals strictly between two cycle positions, so $x_0$ never moves. A reversal of the whole closed trail (which case 1 of the claim can produce) is the same cycle read backwards and needs no move. Each reversal of a proper closed subtrail can be realised up to equivalence:

- The subtrail runs between two occurrences of the same class $W_i$. These are distinct cycle vertices $x,y\in W_i$.
- Reversing the cycle interval strictly between them changes exactly the two boundary adjacencies, and the new adjacencies exist because $x$ and $y$ are twins. Fact B applies (intervals of length $\le 1$ are trivial).

Reversing the entire circuit only reverses the orientation of the same unoriented Hamiltonian cycle, so it changes nothing. So any Hamiltonian cycle of $J$ is equivalent to one with any prescribed cyclic class sequence of $M$. Finally, two vertices $x,y$ of the same class can be swapped while keeping the class sequence:

- Write the cycle as $x\,U\,y\,V$.
- Reverse $xUy$, then reverse the interior $U^R$.
- Both reversals have their boundary edges because $x$ and $y$ are twins, so Fact B applies to each. If $V$ is a single vertex, the first reversal is a reversal of the whole cycle and changes nothing.

Hence all Hamiltonian cycles of $J$ are equivalent. Together with the last sentence of the proof of (ii), this gives (i). $\square$

## 3. Vertex extension

**Lemma 3 (vertex extension).** Let $H$ be a graph on $h$ vertices with $\delta(H)\ge h/2+2$ and $R(H)$ connected. Let $G$ be obtained by adding a vertex $v$ with $d:=|N(v)\cap V(H)|\ge h/2+2$. Then $R(G)$ is connected.

*Proof.* **Attachments.** Let $D$ be a Hamiltonian cycle of $H$. An *attachment* to $D$ at $a$ is a path $v,a,\dots,b$ with the following properties:

- $va\in E(G)$;
- $b$ is a neighbour of $a$ on $D$;
- the part $a,\dots,b$ traverses $D$ from $a$ to $b$ omitting the edge $ab$.

All attachments to $D$ lie in one component of $R(G)$:

- *Same attachment point, other direction.* In $(v,a,\dots,b)$, the backbite from $b$ with target $a$ (an edge of $D$) deletes the edge between $a$ and its other $D$-neighbour. It produces the attachment at $a$ in the other direction.
- *Moving to another attachment point $c\ne a$.* Let $c\in N(v)$. Writing the attachment at $a$ as $(v,a,A,c,B,b)$ (where $A,B$ may be empty), the backbite from $v$ with target $c$ gives $(A^R,a,v,c,B,b)$. Then the backbite from $b$ with target $a$ (the edge $ab$ of $D$) gives $(v,c,B,b,a,A)$. This is an attachment at $c$.
- *The case $c=b$.* The same two moves turn $(v,a,A,b)$ into $(A^R,a,v,b)$ and then into $(v,b,a,A)$.

For every edge $xy$ of $D$ with $x,y\in N(v)$, let $D_{xy}$ be the Hamiltonian cycle of $G$ obtained by inserting $v$ between $x$ and $y$. Deleting $vy$ from $D_{xy}$ gives an attachment at $x$. So all these cycles are equivalent to the attachments of $D$; call this component the *attachment component of $D$*.

**Lifts.** Let $P$ be a Hamiltonian path of $H$.

- An edge of $P$ is *eligible* if both its ends lie in $N(v)$. Inserting $v$ into an eligible edge $e$ gives a Hamiltonian path $P_e$ of $G$, a *lift* of $P$.
- The $d$ neighbours of $v$ form at most $h-d+1$ runs along $P$. Hence $P$ has at least $d-(h-d+1)=2d-h-1\ge 3$ eligible edges.

*(a) All lifts of $P$ lie in one component.*

- If the endpoints of $P$ are adjacent, then $D=P+(\text{endpoint edge})$ is a Hamiltonian cycle of $H$. Each lift $P_e$ is an edge-deletion of $D_e$, so all lifts lie in the attachment component of $D$.
- Otherwise, let $e,f$ be eligible. By Fact A in $H$ there are at least $(h/2+2)+(h/2+2)-(h-1)=5$ crossing indices, each deleting a different edge of $P$. Choose one whose deleted edge is neither $e$ nor $f$.
  - The corresponding backbite $P\to P'$ is also a valid backbite $P_e\to P'_e$ and $P_f\to P'_f$: the target and its predecessor are unchanged, since $v$ sits in a retained edge.
  - $P'$ has adjacent endpoints, so by the first case $P'_e$ and $P'_f$ are in one component, and hence so are $P_e$ and $P_f$.

*(b) Lifts of $R(H)$-adjacent paths are joined.* Let $P\to Q$ be a backbite in $H$ at an endpoint $p$ with target $t$; it deletes the edge between $t$ and its predecessor $t^-$. Since $P$ has at least three eligible edges and only one edge is deleted, some eligible edge $e\ne t^-t$ survives. The same backbite is valid on $P_e$ and gives $Q_e$:

- $t$ is at position at least $3$ in $P_e$, because inserting $v$ only increases positions;
- the predecessor of $t$ in $P_e$ is still $t^-$, because $e\ne t^-t$;
- if $e$ lies in the reversed prefix, $v$ moves with it and stays between the ends of $e$. Since $R(H)$ is connected, (a) and (b) put all lifts of all Hamiltonian paths of $H$ in a single component $\mathcal K$ of $R(G)$.

**Every path reaches $\mathcal K$.** We have $\delta(G)\ge h/2+2>(h+1)/2$. Let $Q$ be any Hamiltonian path of $G$.

1. By Fact A (in $G$), $Q$ is joined to an edge-deletion of a Hamiltonian cycle $C$ of $G$.
2. Rotating, we reach $C$ minus an edge at $v$: a path $(v,a,\dots,b)$ whose part $a\cdots b$ is a Hamiltonian path of $H$.
3. If $ab\notin E$, Fact A in $H$ (at least five crossings) gives a backbite from the $b$-end, keeping $a$ fixed. It turns $a\cdots b$ into a Hamiltonian path of $H$ with adjacent endpoints and does not touch $v$. We now have an attachment to a Hamiltonian cycle $D$ of $H$.
4. Since $|N(v)\cap V(D)|=d>h/2$, two neighbours $x,y$ of $v$ are consecutive on $D$. The cycle $D_{xy}$ is in the attachment component of $D$.
5. Deleting from $D_{xy}$ any edge $g$ not incident with $v$ gives the lift $(D-g)_{xy}\in\mathcal K$.

Hence $R(G)=\mathcal K$ is connected. $\square$

## 4. A typical core

Besides Dirac's theorem [D], we use two standard tools.

**Hoeffding [H, §6].** Let $X$ be the number of marked elements in a uniform random sample without replacement of size $q\ge 1$ from a finite population. Then $\Pr[X\le\mathbb E X-u]\le e^{-2u^2/q}$ for every $u\ge 0$.

**Erdős [E].** For all $k,L$ and $c>0$ there is $n_1$ such that, for $n\ge n_1$, every family of at least $cn^k$ ordered $k$-tuples from $[n]^k$ contains a box $D_1\times\cdots\times D_k$ with $|D_i|=L$ for all $i$. This is the statement that complete $k$-partite $k$-graphs have Turán density $0$, applied to the $k$-partite $k$-graph on $k$ copies of $[n]$.

If all tuples in the family have pairwise distinct coordinates, the sets $D_i$ are pairwise disjoint.

Fix $0<\alpha\le 1/32$.

**Lemma 4.** Let $G$ have $n$ vertices and $\delta(G)\ge(1/2+16\alpha)n$, and let $s^*$ be any constant. For $n$ sufficiently large (depending on $\alpha,s^*$) there is $S\subseteq V(G)$ with the following properties:

- $s^*\le|S|=s\le s^{**}(\alpha,s^*)$;
- $R(G[S])$ is connected;
- $d_S(x)\ge(1/2+8\alpha)s$ for every $x\in S$;
- $d_S(x)\ge(1/2+8\alpha)s$ for all but at most $\alpha n/2$ vertices $x\in V(G)$.

*Proof.* **Good tuples.** Let $k$ be large (depending on $\alpha$). Call an ordered $k$-tuple of distinct vertices with underlying set $Q$ *good* if:

- $\delta(G[Q])\ge(1/2+12\alpha)k$; and
- at most $\alpha^2n$ vertices $x$ of $G$ have $d_Q(x)<(1/2+12\alpha)k$.

We show that a uniformly random such tuple is good with probability at least $1/2$.

- *First condition.* Condition on the vertex $x$ in a fixed position. The other $k-1$ entries form a uniform sample from $V\smallsetminus\{x\}$, in which a proportion of at least $1/2+16\alpha$ are neighbours of $x$. So $\mathbb E\,d_Q(x)\ge(1/2+16\alpha)(k-1)\ge(1/2+12\alpha)k+3\alpha k$ for $k\ge 1/\alpha$. Hoeffding bounds the failure probability by $e^{-18\alpha^2k}$. Taking a union bound over the $k$ positions gives less than $1/4$.
- *Second condition.* For each fixed $x$, $\mathbb E\,d_Q(x)=d(x)k/n\ge(1/2+16\alpha)k$, so $\Pr[d_Q(x)<(1/2+12\alpha)k]\le e^{-32\alpha^2k}$. By Markov's inequality the probability of more than $\alpha^2n$ such $x$ is at most $e^{-32\alpha^2k}/\alpha^2<1/4$.

Hence, for large $n$, at least $n^k/4$ ordered tuples are good.

**A box.** By pigeonhole, some labelled graph $F$ on $[k]$ is induced (position-wise) by at least $c\,n^k$ good tuples, where $c=2^{-\binom k2}/4$. By Erdős's theorem with $L$ fixed below, there are pairwise disjoint $D_1,\dots,D_k$, $|D_i|=L$, such that every transversal is a good tuple inducing $F$. In particular:

- $\delta(F)\ge(1/2+12\alpha)k$;
- $G[D_i,D_j]$ is complete bipartite whenever $ij\in E(F)$;
- every transversal is good.

**$F$ contains $T_k$ (relabelling).** Take an edge $ab$ of $F$. Since $\delta(F)>k/2$, $a$ and $b$ have a common neighbour $c$. The graph $F-\{b,c\}$ has minimum degree at least $\delta(F)-2\ge(k-2)/2$ (as $12\alpha k\ge 1$). By Dirac's theorem it has a Hamiltonian cycle; delete a cycle edge at $a$ to get a Hamiltonian path ending at $a$, then append $b,c$. This path together with the edge $ac$ is a copy of $T_k$ in $F$. Relabel so that it is $T_k$ itself.

**Choice of $S$.** Let $t\ge\max(k/\alpha,s^*)$ be an integer, and put $s_i=t+i$ for $i<k$ and $s_k=t+k-1$; take $L=t+k$. Choose $S_i\subseteq D_i$ with $|S_i|=s_i$ and let $S=\bigcup S_i$, so $s^*\le s=\sum s_i\le k(t+k)$.

- $G[S]$ contains $J(s_1,\dots,s_k)$ as a spanning subgraph. By Lemmas 1 and 2, $R(G[S])$ is connected.
- For $x\in S_i$: $d_S(x)\ge d_F(i)\min_j s_j\ge(1/2+12\alpha)k(t+1)$. Since $(t+1)/(t+k)\ge 1-\alpha$, this is at least $(1/2+8\alpha)s$.

**Most outside vertices are typical.** Let $p(x)=\frac1k\sum_i d_{S_i}(x)/s_i$. For a random transversal $Q'$ with independent uniform $y_i\in S_i$, we have $\mathbb E\,d_{Q'}(x)=k\,p(x)$. Let $\pi_x=\Pr[d_{Q'}(x)<(1/2+12\alpha)k]$. Then $p(x)\ge(1-\pi_x)(1/2+12\alpha)$.

- If $p(x)<1/2+10\alpha$, then $\pi_x\ge 2\alpha$ (using $\alpha\le 1/24$).
- Every transversal is good, so $\sum_x\pi_x\le\alpha^2n$. Hence at most $\alpha n/2$ vertices have $p(x)<1/2+10\alpha$.
- For all other $x$: $d_S(x)\ge k\,p(x)\min_i s_i\ge(1/2+10\alpha)k(t+1)\ge(1/2+10\alpha)(1-\alpha)s\ge(1/2+8\alpha)s$. $\square$

## 5. Proof of Theorem 1

We may assume $\gamma\le 1/2$; put $\alpha=\gamma/16$. Choose $s^*$ such that both
$$4\alpha s^*\ge 3 \qquad\text{and}\qquad \sum_{j\ge 1}(s+j+1)e^{-32\alpha^2(s+j)}<1 \ \text{ for all } s\ge s^*.$$
Let $S$ be given by Lemma 4, and let $n$ be large enough that $s\le\alpha n/2$.

Put:

- $B=\{x\notin S: d_S(x)<(1/2+8\alpha)s\}$, so $|B|\le\alpha n/2$;
- $U=V\smallsetminus(S\cup B)$, with $M=|U|$.

For every $x\in V$ we then have $d_U(x)\ge(1/2+16\alpha)n-s-|B|\ge(1/2+14\alpha)n\ge(1/2+14\alpha)M$.

**A good order.** Order $U$ uniformly at random as $u_1,\dots,u_M$ and let $U_j=\{u_1,\dots,u_j\}$. We claim that with positive probability, for all $0\le j<M$,
$$d_{S\cup U_j}(x)\ \ge\ \frac{s+j}2+2\qquad\text{for every }x\in S\cup U_{j+1}. \tag{1}$$

- **$j=0$.** This holds because $d_S(x)\ge(1/2+8\alpha)s\ge s/2+2$ for $x\in S\cup U$ (as $8\alpha s\ge 6$).
- **$x\in S$, $j\ge1$.** $d_{U_j}(x)$ is a sample count with mean at least $(1/2+14\alpha)j$.
- **$x=u_r$, $r\le j+1$, $j\ge1$.** Conditioned on this, $U_j\smallsetminus\{x\}$ is a uniform sample of size $j-1$ or $j$ from $U\smallsetminus\{x\}$, a population with neighbour proportion at least $1/2+14\alpha$. So the mean is at least $(1/2+14\alpha)j-1$. If the sample is empty, the count is deterministic and the bound below holds directly.
- **The tail bound.** In all cases the mean of $d_{S\cup U_j}(x)$ exceeds the right side of (1) by at least $8\alpha s+14\alpha j-3\ge 4\alpha(s+j)$. Hoeffding bounds the failure probability by $\exp(-32\alpha^2(s+j)^2/j)\le e^{-32\alpha^2(s+j)}$.
- **Union bound.** Summing over the $s+j+1$ choices of vertex or position and over $j\ge 1$, the total failure probability is less than $1$ by the choice of $s^*$.

Fix such an order.

**Adding $U$.** Let $H_j=G[S\cup U_j]$. We know $R(H_0)$ is connected. By (1), $\delta(H_j)\ge|H_j|/2+2$ and $u_{j+1}$ has at least $|H_j|/2+2$ neighbours in $H_j$. So Lemma 3 gives, inductively, that $R(G[S\cup U])$ is connected.

**Adding $B$.** Add the vertices of $B$ one at a time. If $A$ is the current vertex set, $|V\smallsetminus A|\le\alpha n/2$. Every vertex has at least $(1/2+16\alpha)n-\alpha n\ge|A|/2+2$ neighbours in $A$ for large $n$, so Lemma 3 applies at each step. Hence $R(G)$ is connected. $\square$

**Remarks.**

1. Since $s^*$, $k$, $t$ and $L$ depend only on $\alpha$, the bound $n_0(\gamma)$ is a (very large) function of $\gamma$ alone. Through Erdős's theorem it is doubly exponential: $n_0(\gamma)=\exp\exp\big(O(\gamma^{-2}\log^2(1/\gamma))\big)$.
2. The method cannot reach the exact threshold. Lemma 3 needs every intermediate induced subgraph to have minimum degree above half its order. This fails for bipartite graphs such as $K_{n/2,n/2}$, and for graphs close to them, since induced subgraphs of a bipartite graph are bipartite. For the related switch chain on Hamiltonian cycles, irreducibility with switches of size at most 10 is known for $\delta\ge n/2+7$ [KPS].

## 6. Computational results

All code is in `code/` and all raw outputs are in `data/`. Graphs were generated with `geng` (nauty). $R(G)$ was computed by exhaustive enumeration of Hamiltonian paths with union–find, in C.

1. **Conjecture 7.8 for $n\le 12$.**

   | Class | Graphs | Contain spanning $P_n^2$ (Kazazi) | Checked directly | Result |
   |---|---|---|---|---|
   | $n=10$, $\delta\ge5$ | 108,376 | 107,296 | 1,080 | all connected |
   | $n=11$, $\delta\ge6$ | 868,311 | 868,030 | 281 | all connected |
   | $n=12$, $\delta\ge6$ | 495,369,040 | all contain a spanning $P_{12}^2$, ladder $P_6\square K_2$, or $d_{13}$ (see item 6) | 0 | all connected |

   For $n=12$ no graph needed a direct check. Every one contains a spanning $P_{12}^2$ (forcing by [K]), a spanning ladder, or a spanning graph $d_{13}$ with edges $v_iv_{i+1},v_iv_{i+3}$. The ladder and $d_{13}$ were verified to be forcing at $n=12$ by exhaustive search over all $239{,}500{,}800$ orderings (item 6). The containment tests were cross-checked against brute force on 400 random graphs with $n=8$ (`code/check_skeleton_containment.py`). An independent audit (`verification/audit_2026-11-29/`) repeated the containment test with its own code on all $495{,}369{,}040$ graphs: $495{,}145{,}864$ contain a spanning $P_{12}^2$ and the remaining $223{,}176$ contain a spanning ladder, so $d_{13}$ is not needed. Together with earlier checks for $n\le 9$, the conjecture holds for all $n\le 12$.

2. **Far below the threshold.** Every graph with $n=10,\ \delta\ge 4$ (1,249,973 graphs) and every graph with $n=9,\ \delta\ge3$ (84,245 graphs) that has a Hamiltonian path has connected $R(G)$. Every graph satisfying Ore's condition with $n\le 9$ has connected $R(G)$.

3. **Hamiltonicity is not sufficient.** All disconnected examples in [K] are non-Hamiltonian. Take $C_{10}$ on $0,\dots,9$ together with the edges of the path $0,1,7,8,9,4,3,2,6,5$. This graph is Hamiltonian with $\delta=2$, and $R(G)$ has two components, with 18 and 4 paths. All 20 orderings in item 6 give isomorphic graphs, so up to isomorphism this family contains a single graph. Five labelled copies (graph6) are listed in `data/hamiltonian_disconnected.txt`.

4. **A stronger fixed-endpoint property: the anchored backbite conjecture.** For a vertex $b$, let $R_b(G)$ be the graph on Hamiltonian paths with endpoint $b$, with backbites only at the other end (Pósa rotations). Then:

   - For every graph with $n\le10$ and $\delta\ge n/2$ (all 108,376 graphs at $n=10$), $R_b(G)$ is connected for every $b$.
   - A deterministic sample of 18,031 graphs with $n=11$ and $\delta\ge6$ (the `geng` res/mod slices $0,5,\dots,35$ of 400) shows no failure either.
   - The property fails for some graphs with $\delta=(n-1)/2$ ($n=5$: 2 graphs, $n=7$: 9 graphs, $n=9$: 12 graphs).
   - Connectivity of all $R_b(G)$ implies connectivity of $R(G)$ for Hamiltonian $G$. Walk around a Hamiltonian cycle: $C-bb^+$ has endpoints $b$ and $b^+$.

   We conjecture that $\delta(G)\ge n/2$ implies $R_b(G)$ connected for every $b$. This is the anchored backbite conjecture of the abstract. It would imply Conjecture 7.8. Section 7 extends the verification to all $n\le 13$.

   *Equivalent form.* Let $G^b$ be $G$ with a new pendant vertex $z$ attached to $b$. Every Hamiltonian path of $G^b$ ends with $b,z$, and no backbite is possible at $z$, so $R(G^b)\cong R_b(G)$. The fixed-endpoint conjecture therefore says that Kazazi's conjecture survives the addition of one pendant vertex. Two pendant vertices can destroy everything: in Kazazi's graphs $H_t$ the graph $R$ has no edges. We checked $R_b(G)\cong R(G^b)$ on 150 random graphs.

5. **Closure fails.** "$R(G+uv)$ connected $\Rightarrow$ $R(G)$ connected whenever $d(u)+d(v)\ge n+1$" has no counterexample for $n\le 8$ but fails for $n=9$ (8 instances; `data/closure_n9.txt`). With threshold $n$ it already fails at $n=7$. So a Bondy–Chvátal-type closure argument does not work for general graphs.

6. **Forcing skeletons.** The plain cycle $C_n$ is forcing for $n\le 9$ but not for $n=10$ or $n=11$. At $n=10$ there are 20 orderings, counted up to reversal, from which no sequence of $C_n$-adding backbites reaches a Hamiltonian path of $C_n$; at $n=11$ there are 264. These graphs are forcing at every order tested:

   - the ladder $P_m\square K_2$ ($n=8,10,12$);
   - the prism $C_m\square K_2$ ($n=8,10,12$);
   - the bipartite graph $d_{13}$ with edges $v_iv_{i+1},v_iv_{i+3}$ ($n=8,\dots,12$);
   - its cyclic version, with edges $v_iv_{i\pm1},v_iv_{i\pm3}$ modulo $n$ ($n=8,\dots,12$);
   - the $3\times 3$ grid ($n=9$).

   The $3\times 4$ grid ($n=12$) is **not** forcing: from the ordering $0,3,4,5,2,1,7,10,9,6,8,11$ (vertex $3i+r$ in column $i$, row $r$), only four orderings are reachable by grid-adding backbites, and none is a Hamiltonian path of the grid. Its $R$ is nevertheless connected (62 paths). Instances of Lemma 2 were also verified to be forcing: $(1,2,3,3)$, $(1,2,4,4)$ and $(1,3,4,4)$.

7. **Diameter of $R(P_n^2)$.** Kazazi asks for the exact number of backbites needed. The exact diameters of $R(P_n^2)$ for $n=4,\dots,18$ are:

   $$3,3,5,6,7,8,10,11,12,14,15,16,18,19,21.$$

   These values agree with the exact formula of Yonezu [Y], posted before this note. For $n\ge10$ the diameter is $\max\{2n+2-2\lceil2\sqrt n\rceil,\ 2n+1-2\lceil2\sqrt{n-2}\rceil,\ 2n-2\lceil2\sqrt{n-4}\rceil\}$.

## 7. The anchored backbite conjecture: partial results

*Section added 30 November 2026.*

Write $\mathrm{FE}(n)$ for this statement: every graph $G$ on $n$ vertices with $\delta(G)\ge n/2$ has $R_b(G)$ connected for every vertex $b$. Here $R_b(G)$ is as in §6, item 4. Its vertices are the Hamiltonian paths $w_1\cdots w_n$ with $w_n=b$, and its moves are the backbites at $w_1$.

**Proposition 1.** $\mathrm{FE}(n)$ holds for every $n\le 12$.

This is an exhaustive computation in C over the output of `geng`.

- $n=11$: all 868,311 graphs with $\delta\ge6$ and every $b$, a total of 9,551,421 pairs.
- $n=12$: all 495,369,040 graphs with $\delta\ge6$ and every $b$, a total of 5,944,428,480 pairs.
- Most pairs are settled by a spanning skeleton that is forcing for the anchored moves:
  - the square of a Hamiltonian path, anchored at one of its three end vertices on either side;
  - the circulant $C_n(1,3)$, anchored anywhere.

  Both skeletons were verified to be forcing in this sense by exhaustive search for $n=7,\dots,12$.
- The remaining 557,522 pairs at $n=12$ were checked directly.
- The pruned and unpruned computations agree for $n=7,8,9$. An independent audit recomputed $n\le10$ with separate code.

Code and logs are in `verification/anchored/`.

**Lemma 5 (decomposition).** Fix $c\in V(G)$. For $p\in N(c)$ let $X_p$ be the set of Hamiltonian paths of $G$ ending with $p,c$.

- (i) Deleting $c$ is an isomorphism from the subgraph of $R_c(G)$ induced by $X_p$ onto $R_p(G-c)$.
- (ii) Every other move of $R_c(G)$ has target $c$. It maps $Pc\in X_p$ to $P^{R}c\in X_f$, where $P$ is a Hamiltonian path of $G-c$ from some $f\in N(c)$ to $p$.

Hence $R_c(G)$ is connected if two conditions hold:

- (a) $R_p(G-c)$ is nonempty and connected for every $p\in N(c)$;
- (b) the graph $\Gamma_c$ on $N(c)$ is connected. In $\Gamma_c$, $p\sim f$ when $G-c$ has a Hamiltonian $p$–$f$ path.

*Proof.* A backbite at $w_1$ with target $w_k$, $k\le n-1$, keeps the edge $w_{n-1}w_n$. On $w_1\cdots w_{n-1}$ it acts as a backbite of $G-c$ at the free end, and conversely. A backbite with target $w_n=c$ requires $w_1\sim c$ and reverses $w_1\cdots w_{n-1}$. $\square$

The "if" part of Lemma 5 is formalized in Lean, in the folder `lean-anchored/`.

**Lemma 6.** Let $X$ have $2k+1$ vertices and $\delta(X)\ge k\ge1$. If $X$ is not Hamiltonian, then $\alpha(X)\ge k+1$ or $X\cong K_1\vee 2K_k$.

This is Theorem 2 of [BGOS]; we include a short proof.

*Proof.*

- Every component of $X$ has at least $k+1$ vertices, so $X$ is connected.
- *$X$ has a cut vertex $z$.* Every component of $X-z$ has at least $k$ vertices. So there are exactly two components, and $X\cong K_1\vee 2K_k$.
- *$X$ is 2-connected.* By Dirac's theorem [D], $X$ has a cycle $c_1\cdots c_{2k}$. Let $x$ be the vertex off it.
  - The neighbours of $x$ lie on the cycle, and no two of them are consecutive. So $N(x)=\{c_1,c_3,\dots,c_{2k-1}\}$.
  - Suppose $c_{p+1}\sim c_{q+1}$ for some odd $p<q$. Then $x\,c_p\cdots c_1\,c_{2k}\cdots c_{q+1}\,c_{p+1}\cdots c_q\,x$ is a Hamiltonian cycle.
  - So $\{x,c_2,c_4,\dots,c_{2k}\}$ is independent. $\square$

**Lemma 7.** Let $F$ be $r$-regular on $2r+s$ vertices, with $s\ge2$. Then $F$ can be covered by at most $s-1$ vertex-disjoint paths, except in two cases: $r=0$, or $s=2$ and $F\cong2K_{r+1}$.

*Proof.* Let $r\ge1$.

- *$F$ has no independent set $I$ of size $r+s$.* The $r(r+s)$ edges leaving $I$ would end on the other $r$ vertices, which have only $r^2$ edge-ends.
- *$s\ge3$.* Let $Y=K_{s-1}\vee F$ and $k=r+s-1$.
  - $Y$ has $2k+1$ vertices, $\delta(Y)=k$ and $\alpha(Y)\le k$.
  - $Y$ has at least two universal vertices, so $Y\not\cong K_1\vee 2K_k$.
  - By Lemma 6, $Y$ is Hamiltonian. Removing the $s-1$ clique vertices from a Hamiltonian cycle leaves at most $s-1$ paths covering $F$.
- *$s=2$ and $F$ connected.* Add a vertex adjacent to all of $F$. The result has $2r+3$ vertices and minimum degree $r+1$, and it is not $K_1\vee 2K_{r+1}$. By Lemma 6 it is Hamiltonian, so $F$ has a Hamiltonian path.
- *$s=2$ and $F$ disconnected.* Each component has at least $r+1$ vertices, so $F\cong 2K_{r+1}$. $\square$

**Lemma 8.** Let $h\ge2$, let $G'$ have $2h$ vertices with $\delta(G')\ge h$, and let $u\ne v$. Then $G'$ has no Hamiltonian $u$–$v$ path if and only if one of these holds:

- (A) $G'-\{u,v\}\cong 2K_{h-1}$, and $u$ and $v$ are adjacent to all other vertices;
- (B) $G'$ has an independent set of size $h$ containing neither $u$ nor $v$.

Lemma 8 is essentially known. Its "only if" direction is closely related to Theorem 1.5 of [LL], which is stated for degree sums at least $n$. [SSK] characterize the graphs that satisfy Ore's condition but are not Hamiltonian-connected, and the regular case is due to Tomescu [To]. We include a self-contained proof of the exact form we use.

*Proof.*

- *Sufficiency.* Under (A), $G'-\{u,v\}$ is disconnected. Under (B), the $h$ independent vertices would need pairwise non-consecutive interior positions, and there are at most $h-1$ of these.
- *Setup.* Let $X=G'+w$ with $N(w)=\{u,v\}$. A Hamiltonian $u$–$v$ path of $G'$ is the same as a Hamiltonian cycle of $X$.
- *Closure.* Let $K$ be the closure of $X$ [BC]: repeatedly join non-adjacent vertices whose degree sum is at least $2h+1$. Then $X$ is Hamiltonian if and only if $K$ is.
- *Structure of $K$.*
  - Every vertex of $G'$ with $K$-degree at least $h+1$ is adjacent in $K$ to all of $V(G')$. Let $U$ be the set of these vertices, $s=|U|$, and $W=V(G')\smallsetminus U$.
  - $U$ contains $u$ and $v$, so $s\ge 2$.
  - If $w$ had $K$-degree at least $h+1$, it would be joined to every vertex and $W$ would be empty. So assume $W\ne\emptyset$.
  - Each $z\in W$ has $K$-degree exactly $h$ and $G'$-degree at least $h$, so no edge at $z$ was added. Hence $N_K(z)=N_{G'}(z)$, which contains $U$ and not $w$.
  - Hence $F=G'[W]$ is $(h-s)$-regular on $2h-s$ vertices, and $N_K(w)\subseteq U$.
- *Counting paths.* A Hamiltonian cycle of $K$ passes through $w$ and two vertices of $U$. Between consecutive vertices of $U$ it covers $W$ by at most $s-1$ paths of $F$.

  Conversely, such a cover gives a Hamiltonian cycle. Its ends can be taken to be $u$ and $v$, because $U$ is complete to $V(G')$.
- *Conclusion.* There is no Hamiltonian $u$–$v$ path if and only if $W\ne\emptyset$ and $F$ needs at least $s$ paths. By Lemma 7 this happens exactly in two cases:
  - $h=s$: then $W$ is an independent $h$-set, which is (B);
  - $s=2$ and $F\cong 2K_{h-1}$: this is (A). $\square$

**Theorem 2.** Let $G'$ have $2h$ vertices with $\delta(G')\ge h$, and let $S\subseteq V(G')$ with $|S|\ge h+1$. Then the graph $\Gamma[S]$ on $S$ is connected. In $\Gamma[S]$, $p\sim f$ when $G'$ has a Hamiltonian $p$–$f$ path.

*Proof.* For $h\le 2$ this is a finite check, so let $h\ge3$. Suppose $S=A\sqcup B$, with $A$ and $B$ nonempty and no Hamiltonian path between $A$ and $B$.

- *Some pair is of type (A).* Then $G'$ has no independent set of size $h$. Moreover, $u$ and $v$ are its only universal vertices. So $\{u,v\}$ is the only pair without a Hamiltonian path, and $|S|=2$, a contradiction.
- *Every pair is of type (B).*
  - Two different independent $h$-sets force $G'=K_{h,h}$. In $K_{h,h}$ a Hamiltonian path joins any two vertices on opposite sides, and $S$ meets both sides.
  - Otherwise the independent $h$-set $W$ is unique, and $S\subseteq V\smallsetminus W$ has at most $h$ vertices, a contradiction. $\square$

Lemma 8 and Theorem 2 were also checked by exhaustive computation for all graphs with $2h\le 12$, with no mismatch. That includes 495,369,040 graphs at $2h=12$.

**Theorem 3 (odd step).** $\mathrm{FE}(2h)$ implies $\mathrm{FE}(2h+1)$ for every $h\ge1$.

Consequently $\mathrm{FE}(13)$ holds, and the anchored backbite conjecture holds for all $n$ if and only if it holds for all even $n$.

*Proof.* Let $G$ have $n=2h+1$ vertices and $\delta(G)\ge n/2$, so $\delta(G)\ge h+1$. Fix $c\in V(G)$.

- $G-c$ has $2h$ vertices and minimum degree at least $h$.
- $G-c$ is Hamiltonian [D], so every $R_p(G-c)$ is nonempty. By $\mathrm{FE}(2h)$, every $R_p(G-c)$ is connected.
- $|N(c)|\ge h+1$, so $\Gamma_c=\Gamma[N(c)]$ is connected by Theorem 2.
- Lemma 5 gives that $R_c(G)$ is connected. $\square$

**Proposition 2 (universal anchor).** If $c$ is adjacent to every other vertex of $G$, then $R_c(G)$ and $R(G-c)$ have the same number of components.

Consequently, $\mathrm{FE}(n+1)$ implies Conjecture 7.8 for every graph on $n$ vertices with $\delta\ge(n-1)/2$. For odd $n$ this is below the Dirac threshold. The implication is also noted in [Es]. In particular, by Proposition 1, every graph on 11 vertices with $\delta\ge5$ has connected $R(G)$.

*Proof.* Write $H=G-c$.

- The paths of $G$ ending at $c$ are the oriented Hamiltonian paths of $H$, followed by $c$.
- A move with target in $H$ is a backbite of $H$ at its front end. The move with target $c$ is always available and reverses the path.
- A backbite of $H$ at its back end is a reversal, followed by a front backbite, followed by a reversal.
- So the components of $R_c(G)$ are closed under reversal, and they correspond one-to-one to the components of $R(H)$.
- For the consequence, apply this to $G=K_1\vee H$. $\square$

**Remark (what remains).** The even step $\mathrm{FE}(2h+1)\Rightarrow\mathrm{FE}(2h+2)$ is open. At a universal anchor it contains Conjecture 7.8 for graphs of odd order $2h+1$ with $\delta\ge h$, which is also open: the crossing lemma of [Es] needs degree sum at least $n$. So a proof of the anchored backbite conjecture for all $n$ must go below the Dirac threshold in Kazazi's conjecture. Section 8 does this.

## 8. One below the Dirac threshold for odd n

*Section added 30 November 2026.*

**Theorem KD.** Let $m$ be odd and let $H$ be a graph on $m$ vertices with $\delta(H)\ge(m-1)/2$. Then $R(H)$ is connected.

[Es] proved, with computer assistance, that $\delta\ge n/2$ suffices, and lists the case $\delta\ge(n-1)/2$ as open. Combining the two results, minimum degree $\lfloor n/2\rfloor$ suffices for Conjecture 7.8 for every $n$. Kazazi's examples have $\delta=\lfloor n/2\rfloor-3$.

The proof is computer-assisted. The full text is in `kd/KD_PROOF.md`, with code and certificates in `kd/`. Outline:

1. By Proposition 2, $R(H)$ is connected if and only if $R_b(H+b)$ is connected, where $b$ is a new vertex adjacent to all of $H$. Note that $\delta(H+b)\ge (m+1)/2$.
2. *Edge-deletion induction.* Delete the non-edges of $H+b$ from $K_{m+1}$ one at a time, never touching $b$. Each step needs an anchored version of the "exit" argument of [Es]. Exits exist because only the degree sum $d(u)+d(v)\ge m+1$ is needed, and it holds in $H+b$. Each step also needs an anchored Key Lemma.
3. *Finite reduction.* The anchored Key Lemma reduces to 4486 finite "worlds". A world has at most 10 named vertices and 9 segments of unnamed vertices, so all worlds already occur for $m+1\le 19$.
4. *Derivations.* Each world has a derivation in a sound calculus with three rules:
   - the split rule of [Es], built on their Lemma 1 (after Flandrin, Li and Shu);
   - single anchored backbites;
   - a rotation rule. It is valid because the anchor is universal: then all edge-deletions of a Hamiltonian cycle of $H$, continued to $b$, lie in one component of $R_b$. This is a two-move argument.
5. *Certificates.* The 4486 derivations, with 1,040,047 steps and split depth at most 4, were found by computer. A checker independent of the prover verified them, and the list of worlds is regenerated from scratch.

*Status.* The proof is computer-assisted and not refereed. A second agent carried out an independent audit with its own world generator, its own checker and 41,688 semantic replays on concrete graphs. It found no flaw (`kd/audit/AUDIT.md`). There is no Lean formalization yet. The skeleton (edge-deletion induction, exits, finite worlds, split rule) follows [Es], re-implemented from their text. The anchored setting, the universal-anchor rotation rule, the world list and the certificates are new; see `kd/KD_PROOF.md` §7.

**Theorem KD-Ore.** Let $H$ be a graph on $m$ vertices with $d(u)+d(v)\ge m-1$ for every pair of distinct non-adjacent vertices $u,v$. Then $R(H)$ is connected.

This contains Theorem KD: for odd $m$, $\delta\ge(m-1)/2$ gives $\sigma_2\ge m-1$. It also contains the Ore form of the theorem of [Es], $\sigma_2\ge m$, and so Conjecture 7.8 itself. The new cases include graphs with vertices of small degree, of either parity, since only non-adjacent pairs are constrained.

The proof is that of Theorem KD with three changes:

- $H+b$ satisfies Ore's condition, because adding the universal vertex $b$ adds 2 to every degree sum.
- Ore's condition is preserved under adding edges, so the edge-deletion induction goes through.
- The split rule uses Lemma 1 only for distinct non-adjacent pairs; this is the Ore variant of [Es]. One world also needs a pure naming split ("Rule N"), whose soundness is a case distinction on the length of a segment.

All 4486 worlds have certificates under these rules: 5033 splits, 925,634 steps, no finite leaves. They pass the checker, and coverage is complete. The write-up is `kd/ore/ORE_PROOF.md`, and the certificates and code are in `kd/ore/`.

*Sharpness.* $\sigma_2\ge m-3$ does not suffice. For $m=7$ the graphs `FCXf_` and `FCXkw` have $\sigma_2=4$, a Hamiltonian path, and disconnected $R$. The case $\sigma_2=m-2$ is open; every graph with $m\le9$ and $\sigma_2\ge m-2$ that has a Hamiltonian path has connected $R$.

In the language of §7, Theorem KD settles the universal-anchor case of the even step. What remains for the anchored backbite conjecture is the anchored Key Lemma for edges at the anchor, which needs a cycle lemma for a non-universal anchor.

## 9. A consequence for switch chains on Hamiltonian cycles

*Section added 30 November 2026.*

Following Kleer, Patel and Stroh [KPS], a switch of size $k$ replaces $k$ edges of a Hamiltonian cycle by $k$ other edges of $G$. The set $\mathcal H_G$ of Hamiltonian cycles is *$k$-switch irreducible* if any two Hamiltonian cycles are joined by a sequence of Hamiltonian cycles in which consecutive cycles differ by a switch of size at most $k$. That is, $|E(H)\triangle E(H')|\le 2k$.

[KPS] proved three things:

- $\mathcal H_G$ is 10-switch irreducible if $\delta(G)\ge n/2+7$;
- for some graphs with $\delta(G)\ge 2n/3-1$, switches of size 2 do not suffice;
- for each $k\ge4$, some graphs with $\delta(G)\ge(n-3k-4)/2$ are not $k$-switch irreducible.

They asked for the smallest $k$ that works for all graphs with $\delta(G)\ge n/2+c$, $c$ a small constant.

**Proposition 3.** Let $G$ be a graph on $n\ge3$ vertices with $d(u)+d(v)\ge n$ for all non-adjacent $u,v$. If $R(G)$ is connected, then $\mathcal H_G$ is 4-switch irreducible.

*Proof.* For a Hamiltonian path $Q=q_1\cdots q_n$, define a Hamiltonian cycle $\kappa(Q)$:

- If $q_1\sim q_n$, put $\kappa(Q)=Q+q_1q_n$.
- Otherwise, the sets $\{i:q_1\sim q_{i+1}\}$ and $\{i:q_n\sim q_i\}$ lie in $\{1,\dots,n-1\}$ and have sizes adding up to $d(q_1)+d(q_n)\ge n$, so they intersect. For $i$ in the intersection, put $\kappa(Q)=Q-q_iq_{i+1}+q_1q_{i+1}+q_nq_i$.

In both cases $|E(\kappa(Q))\triangle E(Q)|\le 3$, and $\kappa(C-e)=C$ for every Hamiltonian cycle $C$ and edge $e\in C$.

Let $C$ and $C'$ be Hamiltonian cycles, and pick edges $e\in C$, $e'\in C'$. Since $R(G)$ is connected, there are Hamiltonian paths $C-e=Q_0,Q_1,\dots,Q_T=C'-e'$, consecutive ones differing by one backbite, so $|E(Q_t)\triangle E(Q_{t+1})|=2$. The cycles $\kappa(Q_0)=C,\kappa(Q_1),\dots,\kappa(Q_T)=C'$ then satisfy $|E(\kappa(Q_t))\triangle E(\kappa(Q_{t+1}))|\le 3+2+3=8$. $\square$

**Corollary 4.**

- (i) For every $\gamma>0$ there is $n_0$ such that $\mathcal H_G$ is 4-switch irreducible for every $G$ on $n\ge n_0$ vertices with $\delta(G)\ge(1/2+\gamma)n$. This follows from Theorem 1, which is formalized in Lean.
- (ii) $\mathcal H_G$ is 4-switch irreducible for every graph with $\delta(G)\ge n/2$, and more generally for every graph satisfying Ore's condition. This follows from the computer-assisted theorem of [Es] that $R(G)$ is connected under these conditions.
- (iii) For $n\le 12$ and $\delta(G)\ge n/2$, it follows from the computations of §6, item 1.

So, granting [Es], the answer to the question of [KPS] for $c=0$ is $k\in\{3,4\}$: the 2-switch examples of [KPS] rule out $k=2$ for every constant $c$. Compared with [KPS], this lowers the switch size from 10 to 4 and the degree condition from $n/2+7$ to $n/2$. It gives irreducibility only, not the stronger notion used for their mixing-time bounds, and it does not decide whether switches of size 3 suffice.

**Proposition 3$'$ (switches of size 3 above $2n/3$).** If $\delta(G)\ge(2n-1)/3$, then $\mathcal H_G$ is 3-switch irreducible. This needs no computer assistance.

*Proof.* By Kazazi's theorem [K], $R(G)$ is connected. Follow the proof of Proposition 3, but choose the cycles more carefully. Let $Q\to Q'$ be one backbite with common end $b$, say $Q=a\cdots c\,d\cdots b$ and $Q'=c\cdots a\,d\cdots b$, and assume first that neither path is closable ($a,c\not\sim b$). Let $s$ and $s'$ be the successor maps towards $b$ on $Q$ and $Q'$. The sets $N(b)$, $s^{-1}(N(a))$ and $s'^{-1}(N(c))$ lie in $V\smallsetminus\{b\}$, which has $n-1$ elements, and their sizes add up to $d(a)+d(b)+d(c)\ge 3\delta\ge 2n-1$. So they have a common element $x$. Then $x$ gives a Pósa crossing for $Q$ and for $Q'$, and both closures contain the edge $bx$. The closures therefore differ in at most $2+2+2=6$ edges. If $Q$ or $Q'$ is closable, close it by its end edge instead; the bound $1+2+3$ is again at most 6. $\square$

The 2-switch examples of [KPS] have $\delta=2n/3-1$, just below this range.

**Switches of size 2.** [KPS] also asked for the smallest $\gamma$ such that 2-switches suffice for $\delta\ge\gamma n+c$. Their Example 3.5 extends to every $n\ge6$.

- *The graphs.* Take cliques $A_1=K_p$ and $A_3=K_r$ and an independent set $A_2$ of size $q$, with all $A_1A_2$ and $A_2A_3$ edges.
- *The invariant.* Every 4-cycle contains an even number of edges inside $A_1$. So the parity of the number of cycle edges inside $A_1$ is invariant under 2-switches.
- *Both parities occur.* The sizes $(m,m,m)$, $(m,m+1,m)$ and $(m,m+1,m+1)$ give graphs with $\delta=\lceil(2n-1)/3\rceil-1$ and Hamiltonian cycles of both parities. The prism covers $n=6$.

In the other direction, for $6\le n\le11$ every graph with $\delta\ge\lceil(2n-1)/3\rceil$ is 2-switch irreducible (exhaustive), as are all tested graphs at $n=12$. We conjecture that $\lceil(2n-1)/3\rceil$ is the exact 2-switch threshold, i.e. $\gamma=2/3$.

*A limit of the method of Proposition 3.* Below $2n/3$ the closures of consecutive paths can be at 3-switch distance exactly 3. An example is $K_{3,3,2}$ minus a perfect matching (graph6 `GEhf~w`). So switches of size 3 for all $\delta\ge n/2$ would need a global argument.

**Computations.** For every graph with $\delta\ge n/2$ and $n\le11$, $\mathcal H_G$ is 3-switch irreducible. This covers all 868,311 graphs at $n=11$, with 29,334,595,212 Hamiltonian cycles. At $n=12$ it was also checked for all 6-regular graphs and for all 325,575 graphs with $\delta\ge6$ and 37 edges. A SAT search found no graph with $\delta\ge n/2$ and even $n\le30$ having a Hamiltonian cycle with no 3-switch neighbour.

- *Method.* All Hamiltonian cycles were enumerated, with union–find over all 2- and 3-switch neighbours. For $n\le8$ the result was cross-checked against an independent brute force.
- *Switches of size 2 already fail at the Dirac threshold.* Examples:
  - the prism $C_3\square K_2$, where $n=6$ and none of its three Hamiltonian cycles has a 2-switch neighbour;
  - $K_{3,4}$ plus a matching on the larger side, $n=7$;
  - 10, 3, 90 and 21 graphs for $n=8,9,10,11$.

  All of them are 3-switch irreducible.

We conjecture that switches of size 3 suffice for every graph with $\delta\ge n/2$. Code and logs are in `verification/switch/`.


## 10. The anchored conjecture above $2n/3$

*Section added 30 November 2026.*

For a graph $H$ and $c\in V(H)$:

- $\mathcal P^*_c(H)$ is the statement that $R_c(H')$ is connected for every spanning supergraph $H'$ of $H$;
- $F_c(H)$ is the set of first vertices of Hamiltonian paths of $H$ that end at $c$.

**Lemma 9 (vertex extension with closure).** Let $H$ have $h\ge2$ vertices, let $c\in V(H)$, and let $G=H+v$, where the new vertex $v$ has neighbourhood $N\subseteq V(H)$. Suppose that

- $\mathcal P^*_c(H)$ holds,
- $|N|\ge h/2+1$, and
- $F_c(H)\cap N\neq\emptyset$.

Then $\mathcal P^*_c(G)$ holds and $F_c(G)\supseteq F_c(H)\cup\{v\}$.

*Proof.* Let $G'$ be a spanning supergraph of $G$, and put $H'=G'-v$ and $N'=N_{G'}(v)\supseteq N$. By hypothesis $R_c(H')$ and $R_c(H'+xy)$ are connected for every pair $xy$.

Call an edge of a Hamiltonian path $P=p_1\cdots p_h$ of $H'$ ending at $c$ *eligible* if both its ends lie in $N'$.

- The vertices of $N'$ form at most $h-|N'|+1$ runs along $P$, so $P$ has at least $2|N'|-h-1\ge1$ eligible edges.
- Inserting $v$ into an eligible edge $e$ gives a *lift* $P_e$.
- If $p_1\in N'$, prepending $v$ gives the *front attachment* $(v,P)$.

We prove four claims.

- *(1) If $p_1\in N'$, then $(v,P)$ is joined in $R_c(G')$ to every lift of $P$.*
  - The move from $v$ with target $p_2$ gives $P_{p_1p_2}$.
  - For an eligible edge $p_jp_{j+1}$ with $j\ge2$: the move from $v$ with target $p_{j+1}$, followed by the move from $p_j$ with target $v$, gives $P_{p_jp_{j+1}}$.
- *(2) If a move of $R_c(H')$ takes $P$ to $Q$ and deletes $g=p_{k-1}p_k$, then every lift of $P$ is joined to some lift of $Q$.*
  - For $e\neq g$, the same move applied to $P_e$ is legal and gives $Q_e$.
  - $P_g$ is taken by the same move to the front attachment $(v,Q)$, which is joined to every lift of $Q$ by (1).
- *(3) All lifts lie in one component $K$, which contains every front attachment.* Take $P^*$ with front in $N$. All its lifts are joined by (1). A walk in $R_c(H')$ from any $P$ to $P^*$, combined with (2), joins the lifts of $P$ to them.
- *(4) Every Hamiltonian path $Q$ of $G'$ ending at $c$ lies in $K$.*
  - If $v$ is first, $Q$ is a front attachment.
  - Otherwise let $x,y$ be the neighbours of $v$ on $Q$. If $xy\in E(H')$, then $Q$ is a lift.
  - Otherwise $O=Q-v$ is a Hamiltonian path of $H'+xy$. Walk in $R_c(H'+xy)$ from $O$ to a path of $H'$. Until the move that first deletes $xy$, each move is legal on the path with $v$ kept between $x$ and $y$. The added edge is not $xy$, since $xy$ is still on the path. The move deleting $xy$ produces a front attachment.

Finally, lifts keep their first vertex, and $(v,P^*)$ has first vertex $v$. $\square$

Lemma 9 is the anchored analogue of Lemma 3. It needs no minimum-degree condition on $H$, because the closure hypothesis $\mathcal P^*$ is inherited.

**Theorem 5.** For every $\gamma\in(0,1/3]$ there is $n_1(\gamma)$ such that every graph $G$ on $n\ge n_1$ vertices with $\delta(G)\ge(2/3+\gamma)n$ has $R_b(G)$ connected for every vertex $b$.

*Proof.* Let $Z=N[b]$.

- *Density of $N(b)$.* For $v\in N(b)$ we have $d_{N(b)}(v)\ge|N(b)|-(1/3-\gamma)n$. Since $|N(b)|\ge(2/3+\gamma)n$, this is at least $(1/2+\gamma)|N(b)|$.
- *The base.* Let $H'$ be any spanning supergraph of $G[Z]$. Then $b$ is adjacent to everything in $H'$, and $H'-b$ satisfies the hypothesis of Theorem 1. So $R(H'-b)$ is connected for $n$ large, and Proposition 2 shows that $R_b(H')$ is connected. Hence $\mathcal P^*_b(G[Z])$ holds.
- *Fronts.* $G[N(b)]$ is Hamiltonian-connected by Ore's theorem, so $F_b(G[Z])\supseteq N(b)$.
- *Adding the rest.* Add the non-neighbours of $b$ one at a time, in any order. If $H\supseteq Z$ is the current set, the next vertex has at least $|H|-(1/3-\gamma)n\ge|H|/2+1$ neighbours in $H$.
- *The front condition.* By induction $|F_b(H)|\ge|H|/2$, so it meets this neighbourhood.
- Lemma 9 applies at every step. $\square$

Theorem 5 is the anchored analogue, for large $n$, of Kazazi's $\lceil(2n-1)/3\rceil$ theorem.

**Remark (limits of the method).** The method "dense base containing $b$, then add vertices that see more than half of the current set" cannot reach the threshold $n/2$. Consider $X\cup Y_1\cup Y_2$ with:

- $X$ independent, $Y_1$ and $Y_2$ cliques, all of size $m$;
- $X$ complete to $Y_1\cup Y_2$;
- $b\in Y_1$.

This graph has $\delta=2n/3-1$. No base inside $N[b]$, and no complete tripartite base containing $b$, can ever admit a vertex of $Y_2$. The reason: along the process, $|X\cap H|\le|Y_1\cap H|$ is maintained, whereas the first vertex of $Y_2$ would need $|X\cap H|\ge|Y_1\cap H|+2$. Nevertheless $R_b$ of these graphs is connected for $m\le4$. Going below $2n/3$ needs a *global* anchored structure. For balanced blow-ups of Dirac graphs, the problem is the anchored analogue of the Euler-tour core of [Ga].

## 11. Exact thresholds for small n

*Section added 30 November 2026.*

Let $t(n)$ be the least $d$ such that every graph on $n$ vertices with $\delta\ge d$ and a Hamiltonian path has $R(G)$ connected. By Theorem KD and [Es], $t(n)\le\lfloor n/2\rfloor$. Kazazi's graphs, which have $\delta=\lfloor n/2\rfloor-3$ and disconnected $R$, give $t(n)\ge\lfloor n/2\rfloor-2$ for $n\ge8$.

| $n$ | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 |
|---|---|---|---|---|---|---|---|---|---|
| $t(n)$ | 2 | 3 | 3 | 3 | 4 | 4 | 4* | 5* | 5* |

**$n\le11$: exhaustive.** We used `geng` and computed $R(G)$ connectivity exactly with our own C code, cross-checked against an independent program for $n\le9$.

- $n=7,8$: the data of §6 and [Es].
- $n=9$: all 197,867 graphs with $\delta\ge2$. There are 773 disconnected ones, all with $\delta=2$.
- $n=10$: all 5,203,135 graphs with $\delta\ge3$. There are 21 disconnected ones, all with $\delta=3$ and a cut vertex.
- $n=11$: all 187,095,840 graphs with $\delta\ge4$ have $R(G)$ connected. Hamiltonian graphs were pruned exactly with the 264 bad orderings of $C_{11}$ (§6, item 6); the others were searched in full.

**Lower bounds.** They come from gluing at a cut vertex.

- $K_{3,4}$ glued at a vertex of the larger side to $K_4$: $n=10$, $\delta=3$, three components.
- The same with $K_5$: $n=11$, $\delta=3$.
- $K_{4,5}$ glued to $K_5$: $n=13$, $\delta=4$, graph6 `LsaBzx{@?G_b@F`, four components of 3456 paths each.

In general this gives graphs with $\delta=\lfloor(n-1)/3\rfloor$ and disconnected $R(G)$.

**$n=12,13,14$ (marked \*).** These values come from a computer-assisted reduction. The full write-up is in `verification/threshold/REDUCTION.md`. The coordinating session checked its lemmas and the soundness and completeness of the search line by line. The code has internal cross-checks: the bad orderings of $C_{12}$ agree with an independent program, the branch-and-bound has two implementations, and $R(G)$ is computed by two programs. An independent reimplementation is still pending. By Jung's theorem [Ju], a 1-tough graph on $n\ge11$ vertices with $\sigma_2\ge n-4$ is Hamiltonian. So a graph with $\delta\ge(n-4)/2$ and disconnected $R(G)$ is either Hamiltonian or not 1-tough.

- *Hamiltonian case.* With respect to a Hamiltonian cycle, a component of $R(G)$ that avoids its edge-deletions consists of bad orderings of $C_n$. An exact branch-and-bound over sets of bad orderings shows that Hamiltonian graphs with disconnected $R(G)$ have $\delta\le2$ for $n=10,\dots,13$. There are 3240 and 35,061 bad orderings up to reversal for $n=12$ and $13$. At $n=14$ the maximum is 3, attained for example by `MxCXwCBKxc_@?B{f_`.
- *Non-1-tough case.* If $c(G-S)=|S|+1$, then every Hamiltonian path avoids $S$ at its ends, uses no $S$–$S$ edge, and crosses each component of $G-S$ in one piece. So $S$ may be made a clique without changing $R(G)$. For $|S|=1$, $R(G)$ is the Cartesian product of two anchored graphs $R_b(X_i)$. The finitely many types were enumerated with `geng`, and all have $R(G)$ connected.

The results are $t(12)=4$ (Kazazi's $\delta=3$ example is sharp at $n=12$), $t(13)=5$, and $t(14)=5$. For $n=14$, Kazazi's $\delta=4$ example is sharp.

**Hamiltonian graphs with linear minimum degree and disconnected $R$.** This strengthens §6, item 3. Take $K_6$ on $\{0,\dots,5\}$ and four disjoint cliques ("ears") $E_{01},E_{02},E_{34},E_{35}$ of sizes $r_1,\dots,r_4\ge1$, where every vertex of $E_{xy}$ is joined to $x$ and $y$.

- The graph is Hamiltonian: take the cycle $0\,E_{01}\,1\,4\,E_{34}\,3\,E_{35}\,5\,2\,E_{02}\,0$.
- Its minimum degree is $\min r_i+1$.
- Consider the Hamiltonian paths of the form $[E_{01}]\,1\,2\,[E_{02}]\,0\,3\,[E_{34}]\,4\,5\,[E_{35}]$, where the ears may be in any order and each half may be swapped, e.g. $[E_{02}]\,2\,1\,[E_{01}]\,0$. This family is closed under backbites, because an end in $E_{01}$ has all its neighbours $E_{01}\cup\{0,1\}$ in its own half.
- It contains no edge-deletion of the Hamiltonian cycle above, so $R$ is disconnected.

With balanced ears this gives Hamiltonian graphs with $\delta=\lfloor(n-2)/4\rfloor$ and disconnected $R(G)$. We checked it by computer for $n=10,\dots,18$ and $n=22$. For $10\le n\le14$ this is the maximum over Hamiltonian graphs. We conjecture that $\lfloor(n-2)/4\rfloor$ is the maximum minimum degree of a Hamiltonian graph with disconnected $R(G)$ for every $n\ge10$.

**Conjecture.** For $n\ge6$, $t(n)=\max(\lfloor n/2\rfloor-2,\ \lfloor(n-1)/3\rfloor+1)$. In particular $t(n)=\lfloor n/2\rfloor-2$ for $n\ge14$: Kazazi's construction would be sharp, and Conjecture 7.8 would hold with $n/2$ replaced by $\lfloor n/2\rfloor-2$.

Code and logs are in `verification/threshold/`.

## References

- [K] A. Kazazi, *Connectivity of the reconfiguration graph of Hamiltonian paths*, arXiv:2610.05068 (2026).
- [E] P. Erdős, On extremal problems of graphs and generalized graphs, *Israel J. Math.* 2 (1964), 183–190.
- [H] W. Hoeffding, Probability inequalities for sums of bounded random variables, *J. Amer. Statist. Assoc.* 58 (1963), 13–30.
- [D] G. A. Dirac, Some theorems on abstract graphs, *Proc. London Math. Soc.* (3) 2 (1952), 69–81.
- [O] O. Ore, Note on Hamilton circuits, *Amer. Math. Monthly* 67 (1960), 55.
- [FK] G. Fan, H. A. Kierstead, Hamiltonian square-paths, *J. Combin. Theory Ser. B* 67 (1996), 167–182.
- [KPS] P. Kleer, V. Patel, F. Stroh, Switch-based Markov chains for sampling Hamiltonian cycles in dense graphs, *Electron. J. Combin.* 27(4) (2020), #P4.29; arXiv:2011.09726.
- [Y] R. Yonezu, *Exact Backbite Diameter of Squared Paths*, v0.4, Zenodo, 22 October 2026, doi:10.5281/zenodo.23548698.
- [Ga] A. Garib, *Backbite connectivity above the Dirac threshold*, GitHub repository `Repla09/solved-conjectures`, folder `results/backbite-dirac`, commit `dd680f4`, 27 November 2026.
- [BC] J. A. Bondy, V. Chvátal, A method in graph theory, *Discrete Math.* 15 (1976), 111–135.
- [To] I. Tomescu, On Hamiltonian-connected regular graphs, *J. Graph Theory* 7 (1983), 429–436.
- [BGOS] Y. Büyükçolak, D. Gözüpek, S. Özkan, M. Shalom, A simple extension of Dirac's theorem on Hamiltonicity, arXiv:1606.03687 (2016).
- [LL] Y. Li, R. Luo, Ore's theorem for rainbow Hamiltonian-connected graphs, arXiv:2512.12143 (2025).
- [SSK] Y.-K. Shih, H. Su, S.-S. Kao, On the Hamiltonian-connectedness for graphs satisfying Ore's theorem, in: *Advances in Intelligent Systems and Applications*, Vol. 1, Springer (2013), 25–31.
- [Ju] H. A. Jung, On maximal circuits in finite graphs, *Ann. Discrete Math.* 3 (1978), 129–144. See also D. Bauer, H. Broersma, E. Schmeichel, Toughness in graphs — a survey, *Graphs Combin.* 22 (2006), 1–35.
- [Es] Estereg, *Kazazi's Conjecture 7.8: backbite connectivity at minimum degree n/2*, GitHub repository `Estereg/math-results`, folder `kazazi-backbite-conjecture`, 27–28 November 2026.

## How this was produced

This note was produced with AI assistance and then checked.

- **Human direction.** Efe Çam directed the work.
- **Proof.** The proof of Theorem 1 (Lemmas 2–4 and the ordering argument) was proposed by OpenAI's GPT-6.2 Astra (via Codex), prompted with the problem and our computational findings.
- **Computations, checking and write-up.** Anthropic's Claude (Claude Code) did the following:
  - designed and ran all computations;
  - checked the proof line by line;
  - filled in details (e.g. the multiplicity and Euler-trail argument and the probability estimates);
  - wrote this text.
- **Independent checks.** A separate Claude instance, with no access to the reasoning above, refereed v1 adversarially and re-ran the computations with its own code; see `VERIFICATION.md`. GPT-6.2 Sol refereed v1 independently; see `REVIEW_GPT-6.2-Sol.md`. Both found the proof of Theorem 1 correct.
- **Audit of v1.1 (29 Nov 2026).** A further Claude (Opus) instance re-derived the proof of Theorem 1 step by step and recomputed every figure of §6 with its own code, including the full $n=12$ containment test. It found no mathematical error, only the precision fixes listed for v1.2 in `CHANGELOG.md`; see `verification/audit_2026-11-29/`.
- **Proposition 3$'$ (30 Nov 2026).** A Claude (Opus 5.5) agent found it; the coordinating session checked it.
- **Section 11 and the computations in §9 (30 Nov 2026).** Claude (Opus 5.5) agents wrote the enumeration and search code and ran it. The reduction for $n=12,13$ is pending independent verification.
- **Section 10 (30 Nov 2026).** A Claude (Opus 5.5) agent found Lemma 9 (with its closure hypothesis), Theorem 5 and the obstruction in the Remark, and checked Lemma 9 on about 56,000 test cases with its own code. The coordinating Claude session checked the proofs line by line.
- **Section 9 (30 Nov 2026).** The coordinating Claude session derived Proposition 3 after a literature scan by a Claude (Sonnet) agent pointed to the open question of [KPS].
- **Section 8 (30 Nov 2026).** A Claude (Opus 5.5) agent found the universal-anchor route and wrote the generator, prover, checker and certificates. It re-implemented the framework of [Es] from their text. The coordinating Claude session checked the written parts (`kd/KD_PROOF.md` §2–§5) and re-ran the checker, the coverage check and the world generation. A second agent audited the proof independently and found no flaw (`kd/audit/`).
- **Section 7 (30 Nov 2026).** Claude (Opus 5.5) agents ran the exhaustive computations and found and proved Lemmas 6–8, Theorem 2 and Theorem 3. The coordinating Claude session checked the proofs line by line.
- **Lean formalization.** Claude (Opus 5.5) agents formalized Theorem 1 and every lemma it uses in Lean 4 with Mathlib (`lean/`). The Lean kernel checks the whole proof, using only the standard axioms. The coordinating Claude session checked that the Lean statement of Theorem 1 and the underlying definitions match this paper.Their minor fixes, and the corrections they found in §6 and the remarks, are incorporated in v1.1 (`CHANGELOG.md`).

Errors are possible. Corrections are welcome via GitHub issues.
