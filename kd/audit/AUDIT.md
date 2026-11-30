# Independent audit of Theorem KD (30 Nov 2026)

**Verdict: AUDIT-PASS. No flaw found.**

A second Claude (Opus 5.5) agent audited the KD proof, independently of the agent that wrote it. All of the auditor's code is in `code/`; none of the prover's code was imported.

- **World list.** `dworlds.py` is a world generator written from the definitions in `../KD_PROOF.md`.
  - It reproduces `../data/ku_worlds.txt` exactly: 4486 worlds, the same set for every bound $n\le15,\dots,19$.
  - 88,179 random abstract configurations with $n=20,\dots,60$ all fall into the list.
- **Certificates.** `dcheck.py` is an independent checker. It accepts all 4486 roots of `../certs/kd_certs.json.gz`, with finite leaves forbidden.
  - The statistics are identical to the prover's: 5250 splits, 124,319 cases, 1,040,047 steps, of which 106,658 are rotations.
  - `dcover.py` gives coverage 4486/4486.
  - `dmutate.py` checks that mutated certificates are rejected: dropped children, deleted or truncated chains, swapped $c\leftrightarrow c'$, strengthened children, and all roots when the universal-anchor rule is switched off.
- **Semantic replay.** `dreplay.py` and `dreplay_pw.py` use no symbolic case enumeration. At each split they find, by brute force, a child that the concrete instance models. Every leaf step runs as a genuine front backbite in the concrete graph, with rotations expanded. In total, 41,688 concrete replays were all OK:
  - every world in 5 random models with length-1 segments: 22,430/22,430;
  - every world in 3 models with segments inflated to lengths 1–4: 13,458/13,458. The world was unchanged in every case, an empirical check of Lemma 4.6;
  - random configurations with $n=8,\dots,24$: 5,800/5,800.

  Negative controls, with the anchor not universal or the graph not Dirac, are caught.
- **Written part.** The auditor re-derived Lemmas 2.1–2.3, 3.2, Proposition 3.5, Theorem 3.6, Lemmas 4.2–4.6 and Rules L, R (Lemma 5.2), K3 and S, and found all of them correct. The proof uses Lemma 1 and the method of [Es], not their theorem.
- **Direct checks.** For $m=13$, $\delta=6$, no counterexample to Ore was found: about 4,500 structured, near-extremal, random edge-minimal and near-regular graphs, all with $R(H)$ connected. For $m=15$, every graph checked so far has $R(H)$ connected.
- **Text fixes.** The auditor suggested three. They are applied in `../KD_PROOF.md` and none affects validity:
  - $p_{j-1}$ is always named;
  - the facts recorded by the generator;
  - "at least 3 items" in Rule R.

Not refereed by a human. No Lean formalization yet.
