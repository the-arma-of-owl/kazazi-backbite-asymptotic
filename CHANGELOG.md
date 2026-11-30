# Changelog

## Research record (30 Nov 2026, evening; the paper is unchanged)

- **[`research/`](research/):** all working folders of the project, published by the author's decision. They contain agent reports, proof notes, code, certificates, data and logs, with certificates, data and logs stored as `.tar.xz`.
- **[`research/STATUS_ANCHORED.md`](research/STATUS_ANCHORED.md): status of the anchored backbite conjecture.** It is not proved.
  - **Proved:** the Cycle Lemma (every n, `attack/CL3/notes/CL_PROOF.md`) and the Reversal Lemma at the anchor (`attack/CL3/klb/notes/RL_B_PROOF.md`).
  - **Certificates:** KL_b holds for 145 of the 156 needed worlds unconditionally, and for 148 assuming the general Reversal Lemma.
  - **Open:** the Reversal Lemma for even n with a nonempty tail, and certificates for 8 worlds.
- **[`research/astra_2026-11-30/`](research/astra_2026-11-30/): partial results by GPT-6.2 Astra.** The anchored conjecture holds in a near-bipartite class, and the Reversal Lemma is reduced to a triangle configuration. The base case was re-checked independently.
- **[`sealed/archives/`](sealed/archives/):** the three sealed archives are released, so their SHA-256 commitments can be checked.

## v1.11 (30 Nov 2026)

- **§8, Theorem KD-Ore.** $\sigma_2\ge n-1$ implies that $R(G)$ is connected, for every $n$. It contains Theorem KD and the Ore form of [Es].
  - Computer-assisted: the same 4486 worlds, Lemma 1 only for distinct non-adjacent pairs, and one pure naming split.
  - The certificates and code are in [`kd/ore/`](kd/ore/). An independent audit passed.
- **§9, 2-switch threshold.** The KPS parity example extends to every $n\ge6$ with $\delta=\lceil(2n-1)/3\rceil-1$. Every graph with $\delta\ge\lceil(2n-1)/3\rceil$ and $6\le n\le11$ is 2-switch irreducible. Conjecture: $\gamma=2/3$.
- **§11.** Added $t(6)=2$ and the conjecture $h(n)=\lfloor(n-2)/4\rfloor$. `REDUCTION.md` is updated.

## v1.10 (30 Nov 2026)

- **§11: Hamiltonian graphs with $\delta=\lfloor(n-2)/4\rfloor$ and disconnected $R(G)$.** The construction is a $K_6$ core with four clique ears. It is exact (maximum over Hamiltonian graphs) for $10\le n\le14$.
- `verification/threshold/REDUCTION.md` is updated with independent sampled checks of the type lists and sparse-class checks of the Hamiltonian bound.
- The commit `b2a0bad` carrying this message contained only the verification files, because the edit script failed. The text is in the next commit.

## v1.9 (30 Nov 2026)

- **§9, Proposition 3′.** If $\delta\ge(2n-1)/3$, the Hamiltonian cycles are 3-switch irreducible. The proof is unconditional: Kazazi's theorem plus a common Pósa crossing for consecutive paths. Compare Kleer–Patel–Stroh: 10-switches at $\delta\ge n/2+7$, and 2-switches fail at $\delta=2n/3-1$.

## v1.8 (30 Nov 2026)

- **§11.**
  - Added $t(14)=5$; Kazazi's $\delta=4$ example is sharp at $n=14$.
  - The reduction behind $t(12),t(13),t(14)$ is written up in `verification/threshold/REDUCTION.md` and was reviewed line by line.
- **§9.** 3-switch irreducibility now covers all Dirac graphs with $n\le11$ (868,311 graphs, $2.9\cdot10^{10}$ Hamiltonian cycles), plus checks at $n=12$ and a SAT search up to $n=30$.

## v1.7 (30 Nov 2026)

- **New §11: exact thresholds $t(n)$ for small $n$.**
  - Exhaustive for $n\le11$: $t=3,3,3,4,4$ for $n=7,\dots,11$; 187,095,840 graphs at $n=11$, $\delta\ge4$.
  - Via a reduction through Jung's theorem, pending independent verification: $t(12)=4$ (Kazazi's example is sharp) and $t(13)=5$.
  - Lower bounds by cut-vertex gluing.
  - Conjecture: $t(n)=\lfloor n/2\rfloor-2$ for $n\ge14$.
- **§9 computations.** 3-switch irreducibility holds for all graphs with $\delta\ge n/2$ and $n\le10$. There are small Dirac graphs that are not 2-switch irreducible, the smallest being the prism.
- New folders `verification/threshold/` and `verification/switch/` hold the code and logs.

## v1.6 (30 Nov 2026)

- **New §10: the anchored conjecture above $2n/3$.**
  - Lemma 9: vertex extension with the closure hypothesis $\mathcal P^*_c$; no minimum-degree condition is needed.
  - Theorem 5: $\delta\ge(2/3+\gamma)n$ and $n$ large imply that $R_b(G)$ is connected for every $b$. The proof uses the neighbourhood of $b$ as a base, via Theorem 1 and Proposition 2, then Lemma 9.
  - Remark: this method cannot go below $2n/3$; a three-part example is given.

## v1.5 (30 Nov 2026)

- **New §9: switch chains on Hamiltonian cycles.**
  - Proposition 3: under Ore's condition, connectivity of $R(G)$ implies that the Hamiltonian cycles are 4-switch irreducible. The proof uses one crossing per path, so consecutive cycles differ in at most $3+2+3=8$ edges.
  - Corollary 4: 4-switch irreducibility unconditionally for $\delta\ge(1/2+\gamma)n$ and $n$ large (Theorem 1), and for all $\delta\ge n/2$ granting Estereg's theorem.
  - This improves Kleer–Patel–Stroh (size 10, $\delta\ge n/2+7$). By their 2-switch examples, the smallest size is 3 or 4.
- (The commit `093a7f7` carrying this message contained only a rebuilt PDF, because the edit script failed. The content is in the next commit.)

## v1.4 (30 Nov 2026)

- **New §8 and [`kd/`](kd/): Theorem KD.** For odd $n$, $\delta\ge(n-1)/2$ implies $R(G)$ connected.
  - Computer-assisted: edge-deletion induction with a universal anchor; 4486 finite worlds (at most 10 named vertices and 9 segments, $n\le19$); derivations checked by an independent checker (1,040,047 steps).
  - Together with Estereg's $\delta\ge n/2$ theorem, minimum degree $\lfloor n/2\rfloor$ suffices for every $n$.
  - The framework follows Estereg's, re-implemented from their text. The anchored setting, the universal-anchor rotation rule, the worlds and the certificates are new.
  - Not refereed. An independent audit passed: a second agent wrote its own generator, checker and semantic replay (41,688 concrete replays) and found no flaw; see [`kd/audit/`](kd/audit/).

## v1.3 (30 Nov 2026)

- **New §7: partial results on the anchored backbite conjecture.**
  - Proposition 1: exhaustive verification for $n\le 12$ (5,944,428,480 graph–anchor pairs at $n=12$).
  - Lemma 5: decomposition lemma, also formalized in Lean in [`lean-anchored/`](lean-anchored/).
  - Lemma 8: characterization of the pairs without a Hamiltonian path when $|G|=2h$ and $\delta\ge h$. It is essentially known; see [LL], [SSK], [To]. We give a self-contained proof.
  - Theorem 2: Hamiltonian-path connectivity of large vertex sets.
  - Theorem 3: the odd step FE(2h) ⇒ FE(2h+1), hence $n=13$.
  - Proposition 2: FE implies Conjecture 7.8 at $\delta\ge(n-1)/2$; in particular Kazazi's conjecture holds for $n=11$, $\delta\ge5$.
  - Remark: the even step contains Conjecture 7.8 below the Dirac threshold.
- **New [`verification/anchored/`](verification/anchored/):** code, summaries and logs for §7.
- **New [`lean-anchored/`](lean-anchored/):** a separate Lake project with the anchored definitions, the pendant-vertex isomorphism $R_b(G)\cong R(G^b)$, FE ⇒ Kazazi for Hamiltonian graphs, and the decomposition lemma. It uses only the standard axioms.

## v1.2 (29 Nov 2026)

None of these changes affects the mathematics.

- **Lean: Theorem 1 is fully formalized.** [`lean/KazaziLean/Thm1/`](lean/KazaziLean/Thm1/) proves Theorem 1 (`theorem1`, and `theorem1_connected`, which also asserts that $R(G)$ is nonempty) and everything it uses that was not formalized before: Lemma 2, the Erdős box theorem, Hoeffding's inequality for sampling without replacement, Dirac's theorem, Lemma 4 and the §5 assembly. It uses only the standard axioms. The formalization found no error in the proof; [`lean/THM1_PLAN.md`](lean/THM1_PLAN.md) §1 lists minor remarks.
- **Independent audit.** [`verification/audit_2026-11-29/`](verification/audit_2026-11-29/) re-derived the proof of Theorem 1 and recomputed every figure of §6 with its own code, including the containment test on all 495,369,040 graphs at $n=12$. It found no mathematical error. The text fixes below come from it.

- **§6.1.** The 400-graph brute-force cross-check of the containment test was at $n=8$; the text now says so. The audit's full $n=12$ rerun is reported: $P_{12}^2$ and the ladder already cover every graph, so $d_{13}$ is not needed.
- **§6.4.** The $n=11$ sample is the deterministic `geng` res/mod slices $0,5,\dots,35$ of 400, not a random sample. The fixed-endpoint property also fails at $n=5$, $\delta=2$ (2 graphs).
- **Remark 2.** [KPS] proves irreducibility with switches of size at most 10.
- **§4.** Dirac's theorem, used in Lemma 4, is now named next to the two standard tools.
- **Abstract, How this was produced.** Added the Lean formalization and the audit.
- **Priority and later work.** The abstract and the README now give the public timestamps:
  - this note: 26 Nov 2026, 04:23 UTC;
  - A. Garib's asymptotic proof: 27 Nov;
  - Estereg's computer-assisted proof of the exact case: 27–28 Nov.

  New references [Ga] and [Es].
- **The anchored backbite conjecture.** The fixed-endpoint conjecture of §6.4 now has a name and is stated in the abstract.
- **§6.7.** Our diameters agree with Yonezu's exact formula (Zenodo, 22 Oct 2026), now cited as [Y].

## After v1.1 (26 Nov 2026)

None of these changes affects the mathematics.

- **§6.4.** Added an $n=11$ sample for the fixed-endpoint property: 18,031 graphs, no failures.
- **`VERIFICATION.md`.** The referee's independent $n=11$ check finished: 281/281 connected.
- **Citation.** Added [`CITATION.cff`](CITATION.cff) and a BibTeX entry in the README.
- **Third independent check.** Added GPT-6.2 Astra's verification package and our re-run of it ([`verification/astra/`](verification/astra/)). Every figure agrees.
- **Lean.** Added a Lean 4 formalization in [`lean/`](lean/). It covers the definitions, Lemma 1, Facts A and B, Lemma 3 (fully proved) and §6 item 3. Theorem 1 itself is not formalized.

## v1.1 (26 Nov 2026)

v1.1 incorporates the two independent reviews of v1: [`VERIFICATION.md`](VERIFICATION.md) (Claude) and [`REVIEW_GPT-6.2-Sol.md`](REVIEW_GPT-6.2-Sol.md). Both found **no mathematical error in the proof of Theorem 1**. The v1 text is kept as `paper/.v1_reviewed.md`.

### Corrections

- **§6.6, error.** v1 listed "the 3×m grid" as forcing. Only the 3×3 grid is forcing. The 3×4 grid is not: the explicit ordering `0 3 4 5 2 1 7 10 9 6 8 11` cannot reach a grid path. Our own data already showed this (`data/forcing_skeletons.txt`); the text was wrong. The orders tested for each skeleton are now stated.
- **Remark 1, error.** The bound $n_0(\gamma)$ is doubly exponential, $\exp\exp(O(\gamma^{-2}\log^2(1/\gamma)))$, not tower-type.
- **Remark 3, removed.** It stated without proof that Lemma 3 (then Lemma 4) holds with weaker constants. Both referees found a gap in the "same proof" claim. The remark was not used anywhere.
- **§6.3, wording.** The five listed graph6 codes are one graph up to isomorphism, and the text now says so.

### Gaps closed (none affects correctness)

- **Lemma 2(i), degenerate cases.** Both circuits are cut at a fixed vertex of $W_1$. Reversing the whole closed trail is trivial. The twin swap is trivial when $|V|=1$. Fact B now states $a\ne b$.
- **Fact A.** The corollary now assumes $n\ge 3$.
- **Lemma 4 (then Lemma 5).** $t$ is an integer, and Hoeffding's bound is stated for $u\ge 0$.

### Attribution

- **Squared paths.** The forcing property of $P_n^2$ is now attributed to the proof of [K, Cor. 3.4, Prop. 5.1], not to the statement of [K, Thm 1.1].
- **Lemma 2(ii).** The proof is said to follow [K, §3] closely.
- **Fact A.** Attributed to Dirac, Ore and Pósa.
- **References.** [D] and [O] were added, and [FK] and [KPS] are now cited in the text.

### Numbering

- Facts 2, 3 → Facts A, B.
- Lemmas 4, 5 → Lemmas 3, 4.
- "Property (F)" → "forcing".
- In Remark 2, $K_{n/2,n/2}$ is now called bipartite, not near-bipartite.

### Additions

- **§6.1.** Conjecture 7.8 also holds for $n=12$. All 495,369,040 graphs with $\delta\ge6$ contain a spanning $P_{12}^2$, a spanning ladder, or a spanning $d_{13}$, and all three are forcing at $n=12$. The containment code was cross-checked against brute force.
- **§6.4.** The fixed-endpoint property is equivalent to connectivity of $R(G+\text{pendant vertex at }b)$. This was checked on 150 random graphs.
