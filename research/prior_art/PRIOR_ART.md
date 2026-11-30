# Prior-art arastirmasi: Kazazi backbite (29 Kasim 2026)

## OZET (Turkce)

**Sonuc 1 (asimptotik, delta >= (1/2+gamma)n):** Oncelik BIZDE, ama YALNIZ asimptotik haliyle, ve sonuc artik subsumed durumda.
- Bizim v1.1 (asimptotik makale + n<=12 dogrulama): repo olusturma 26 Kas 2026 04:23 UTC (commit 6e5e894). Bu, bulabildigimiz en erken kamusal kayit.
- Repla09 / Alpar Garib (Claude x GPT-6.2 Astra ile) ayni asimptotik teoremi iddia ediyor: commit dd680f4, 27 Kas 2026 04:00 UTC (repo 26 Kas 23:32 UTC'de acilmis), yani bizden ~24 saat sonra. Yontem farkli (Euler turlari + Abrham-Kotzig, descent lemma). Lean kaniti YOK (README'deki Lean rozeti bu sonuca ait degil). Ek olarak "n/2 + dengeli tam iki parcali altgraf iceren" ailede TAM esik, ve n<=11 dogrulama.
- Estereg/math-results (bilgisayar destekli, YZ ile uretilmis, insan hakemi yok) **tam Varsayim 7.8'in (delta >= n/2, Ore'ya da genisletilmis) kanitini ve Lean 4 formalizasyonunu** iddia ediyor: ilk commit 27 Kas 2026 16:31 UTC, Lean 28 Kas 11:35 UTC. Bizim reponun #1 issue'sunda 28 Kas 16:04 UTC'de duyurmus; kendi makalesi bizim asimptotik sonucumuzu kredilendiriyor. Bu dogruysa bizim Teorem 1 mantiksal olarak daha zayif (ama bizim kanitimiz farkli: vertex-extension + blow-up + Erdos box + rastgele siralama; onlarinki 3304 sonlu "world" sertifikasi).
- Dolayisiyla: "Varsayim 7.8'in asimptotik hali ilk kez bizim tarafimizdan kamuya acildi" demek dogru gorunuyor; "Varsayim 7.8 acik/ilk kanit" demek DOGRU DEGIL (Estereg tam kanit iddia ediyor, dogrulanmamis). Kendi Lean'imiz icin: Dirac teoremi, Erdos kutu teoremi, ornekleme-iadesiz Hoeffding'in Lean'de bagimsiz ilk formalizasyonu iddiasi korunabilir (baska yerde bulunamadi); "backbite'in Lean'de ilk formalizasyonu" iddiasi YANLIS olur (Estereg + bizim 26 Kas Lean commit'imiz).

**Sonuc 2 (sabit uclu / anchored backbite varsayimi):** Dogrudan prior art BULUNAMADI. Estereg'in lit-audit'i (28 Kas) da bunu bizim reponun varsayimi olarak kredilendiriyor ve "acik" birakiyor. Ilgili ama farkli: Wu-Peng'in (28 Kas 2026) kubik Cayley graflarinda iki-uclu Posa tuzaklari (bir tepe silinince backbite grafi baglantisiz; seyrek, Dirac degil). Not: Estereg/Repla09 sonuclari Sonuc 2'yi gerektirmez (pendant tepe eklemek Dirac'i bozar).

**Alinti yok:** 2610.05068'in kendisinin tek surumu (v1) var; Semantic Scholar/OpenAlex/Google Scholar bu bilgisayardan kullanilamadi (rate limit), ama arXiv'de ona atif yapan baska makale bulunamadi. MO/Math.SE/X/Reddit/blog'da tartisma bulunamadi.

---

# Details (English)

Scope/limits: searched 29 Nov 2026 (read-only). arXiv API, GitHub (`gh`), Mathlib via GitHub, WebSearch. Semantic Scholar API: HTTP 429. OpenAlex: keyless daily budget exhausted for one query (a first search worked). Google Scholar, X/Twitter, Lean Zulip archive: not reachable/searchable from this environment (not searched effectively). Third-party AI-written reviews quoted below are data, not verified by me. Rest of Lean repos were not built or run by me.

## A. Direct prior art / overlapping results

### A1. Estereg/math-results — full Conjecture 7.8 (and Ore form) + Lean 4  [affects Result 1: subsumes it if correct]
- URL: https://github.com/Estereg/math-results/tree/main/kazazi-backbite-conjecture (repo created 2026-11-27 04:45 UTC; owner account created 2022-07-21; 0 stars/forks)
- Dates (commit log for that folder): first proof commit 2026-11-27 16:31 UTC; "full Lean formalization (Dirac and Ore)" 2026-11-28 11:35; "third Lean proof, via (L3)" 2026-11-28 13:12; credit audit 2026-11-28 16:30.
- Repo description: "AI-produced and AI-reviewed only; no human peer review."
- README claim: "Status: written argument plus computer-checked coverage and certificates, formalized in Lean 4" (3304 finite worlds, `decide +kernel`).
- LEAN_STATUS.md: "Conjecture 7.8 is proved in Lean 4 ... with no hypothesis left." Main theorem `Kazazi.kazazi_conjecture_7_8`, also `kazazi_ore`. Statement shape checked by me in the file; sorry-freeness NOT independently checked.
- Mentions us: issue https://github.com/the-arma-of-owl/kazazi-backbite-asymptotic/issues/1 (2026-11-28 16:04 UTC, user Estereg): "Your repo was one of the things we looked at." Their README credits our v1.1 (asymptotic threshold, fixed-end conjecture, one-edge-closure counterexamples).
- Their review-lit/REVIEW.md (28 Nov): "no prior art found" for exact Dirac; says our work "leaves the exact case open"; lists Garib's partial results; says the "fixed-end conjecture" is proposed by us "reports tests through order 10" (we later added n=11).
- Caveat: their key crossing lemma is attributed to Flandrin-Li-Shu (Discrete Math 307 (2007) 1291-1297). Unreviewed by humans; certificate-based.

### A2. Repla09/solved-conjectures (Alpar Garib) — asymptotic Theorem + exact bipartite family  [same result as Result 1, later than us]
- URL: https://github.com/Repla09/solved-conjectures/tree/main/results/backbite-dirac ; repo created 2026-11-26 23:32 UTC; commits 2026-11-27 04:00 UTC ("Add result 2: backbite connectivity above the Dirac threshold").
- README: "For every fixed epsilon > 0 there is n_0(epsilon) such that ... delta(G) >= (1/2+epsilon) n ... connected." (Theorem 1). Also Theorem 2 (exact, if G has a spanning K_{floor(n/2),ceil(n/2)}), Theorem 3 (all graphs n <= 11, nauty), quantitative surplus K n logloglog n / sqrt(loglog n).
- Method: descent to minimal Dirac subgraph, balanced blow-up core via Euler tours + Abrham-Kotzig, lifting lemma; written proof only. Repo says "Machine-checked (Lean 4) proofs" in general, but this result is a written proof + Python checks.
- "Still open": exact delta >= n/2. No mention of us found in the README. Fixed-endpoint: no mention found.
- Priority: our repo (26 Nov 04:23 UTC) precedes theirs by about 19 h by public timestamps (repo creation) / 24 h (their commit). Independent discovery cannot be excluded.

### A3. the-omega-institute/trureturing issue #20137 — preregistration + partial reduction
- URL: https://github.com/the-omega-institute/trureturing/issues/20137 ; created 2026-10-22 00:17 UTC ("Preregister: Kazazi Conjecture 7.8 ... open").
- Registers the conjecture as open; per Estereg's audit it also contains a reduction (path can be pushed into a spanning Dirac subgraph). Not a proof. I only skimmed the body.

### A4. Kazazi himself
- arXiv:2610.05068, https://arxiv.org/abs/2610.05068 : only v1 (4 Oct 2026 09:10 UTC); no comments/journal ref. Abstract: "conjectures that minimum degree at least n/2 suffices". Proves square-of-Hamiltonian-path => connected, O(n^2) backbites; (2n-1)/3 via Fan-Kierstead; examples with at least (n-2m-4)! components.
- Other Kazazi arXiv papers: 2601.06749 (Hamiltonian Paths and Cycles in Rectangular Grid Graphs, 11 Jan 2026), 2601.06731 (Cycles in rectangular grids). Grid-only; not about the degree threshold.
- No paper found citing 2610.05068 (arXiv API full text for "2610.05068" returns only the paper itself and the grid paper; OpenAlex first query: cited_by_count 0).

Answer to Q1: apart from A1/A2 (GitHub, non-peer-reviewed, AI-assisted), no paper/preprint proves Conj. 7.8 or any threshold below (2n-1)/3. Backbite/R(G) formalized in a proof assistant: yes, by A1 (28 Nov) and by us (26 Nov, Lemma 3, Lemma 1, Facts A, B: commit 0833e1a 2026-11-26 13:09 UTC; Theorem 1 fully in Lean 29 Nov).

## B. Closely related results (not the same statement)

- Wu and Peng, "Two-ended Posa rotations can get stuck in cubic Cayley graphs", 28 Nov 2026. https://github.com/PEIWEIWU-AYS/cubic-posa-rotation-traps ; Zenodo https://doi.org/10.5281/zenodo.24621624. README: "Deleting any vertex v ... disconnected backbite reconfiguration graph". Cubic, not Dirac. Related companion repo https://github.com/PEIWEIWU-AYS/cubic-posa-exchange-distance (Lean 4, Posa rotations + edge exchange on cubic graphs, updated 29 Nov). Relevant to Result 2 only as sparse negative evidence on rotations with prescribed structure.
- Kleer, Patel, Stroh, "Switch chain mixing times and triangle counts..." / Hamiltonian cycle switch chain, EJC 27(4) P4.29 (2020), arXiv:2011.09726: cycles connected by switches of size <= 10 for delta >= n/2 + 7. Different moves and states (cycles).
- Draganic, Keevash, "Posa rotation through a random permutation", arXiv 2502.00489 (Feb 2025): rotations for Hamiltonicity, not reachability.
- Nishat, Srinivasan, Whitesides, Hamiltonian path graph for simple s,t paths in grids, arXiv:2205.08025: grids only.
- Bousquet et al., Algorithmica 85 (2023): spanning-tree reconfiguration with max degree bounds; same components as flip model (per Kazazi intro), no dense threshold.
- Mansfield (1982) J. Chem. Phys. 77:1554; Oberdorf-Ferguson-Jacobsen-Kondev, PRE 74:051801 (arXiv cond-mat/0508094): polymer backbite; ergodicity only numerical, no proof (per Estereg's audit; I did not re-read these).
- Pósa/fixed-endpoint rotation lemmas (endpoint sets END(a), |N(END)| < 2|END|): generic, e.g. arXiv 2606.11992 (bipartite Dirac hitting time), arXiv 2309.12607. They give expansion/Hamiltonicity, no theorem that all Hamiltonian paths are rotation-connected.
- Estereg also lists Yonezu, "Exact Backbite Diameter of Squared Paths" (Zenodo 10.5281/zenodo.23548698). I could NOT find this record via search; unverified, diameter of squared paths only.

## C. Nothing found (negative results; honest "no prior work found" scope)

Result 2 (fixed-endpoint / anchored backbite, R_b(G), pendant-vertex form):
- arXiv API: all:"Posa rotation", all:"Pósa rotation", "rotation graph"+Hamiltonian, "switch chain"+Hamiltonian, Hamiltonian paths+reconfiguration, abs backbite: no hit stating or proving it. 
- GitHub repos/code/issues: "fixed-endpoint Hamiltonian backbite", "Hamiltonian path rotation graph connected Dirac", "backbite connectivity Dirac", "Posa rotation": only A1, A2, Wu-Peng and our repo. Estereg's PROOF.md uses "fixed endpoint" only as a proof step inside the main argument (a move sequence), not as a conjecture or theorem. Repla09's PROOF mentions no fixed-end statement.
- Web search (standard + extended): none. Estereg's own audit: "The manuscript proposes the fixed-end conjecture" credited to us.
- Verdict: no prior statement or proof found. Not searched effectively: Google Scholar, X/Twitter, Lean Zulip, MathOverflow/Math.SE (WebSearch returned no MO/MSE/Reddit/X hits; Estereg's audit also says MO/MSE searched, nothing).

Discussion venues for "Kazazi conjecture"/"backbite conjecture"/our repo: WebSearch (extended) returned only the arXiv paper, our repo, trureturing #20137 and Kazazi's grid papers. Our repo: 0 forks, 0 stars; only issue is Estereg #1. No copies found via `gh search code kazazi-backbite-asymptotic` except Estereg's references. ResearchGate lists the paper (https://www.researchgate.net/publication/415268174), no discussion seen.

## D. Lean / Mathlib (our claim: Dirac, Erdos box, Hoeffding-without-replacement absent in Mathlib v4.37.0-rc1)

- Mathlib master file tree (fetched 29 Nov): Combinatorics/SimpleGraph/Hamiltonian.lean, Hamiltonian/Perm.lean, Extremal/{Turan, TuranDensity, ErdosStoneSimonovits, Zarankiewicz}.lean. No Dirac/Ore Hamiltonicity file; `gh search code` for Dirac only finds measure-theoretic Dirac. docs/1000.yaml lists only "Dirac's theorem on chordal graphs" (Q1322892).
- Ore's theorem: PR https://github.com/leanprover-community/mathlib4/pull/34481 "feat: Ore's Theorem", opened 2026-01-27, closed unmerged 2026-04-17. Related PR "no Hamiltonian cycle if a bridge exists" #31853 (closed 2025-11-20).
- Kovari-Sos-Turan: https://github.com/leanprover-community/mathlib4/pull/25841 (open since 2025-06-13, updated 2026-10-13); #20240 (closed 2024-12-25); #43483 (closed unmerged 2026-09-06). Not in master as KST (Zarankiewicz.lean exists; I did not check its contents). Our "Erdos box theorem" (a different formulation: box/hypergraph) was not found in Mathlib or any other repo.
- Hoeffding: Mathlib has Hoeffding's lemma / sub-Gaussian / Azuma-Hoeffding (e.g. PRs #26744, #22433, merged 2025). Open PR #42820 (2026-08-16) "elementary Chernoff bound for tail sums of binomial coefficients". Nothing for sampling without replacement found.
- Other projects: `gh search repos` for "Dirac theorem Hamiltonian cycle Lean", "Erdos box theorem lean", "Hoeffding without replacement" returned nothing. Other Lean work on rotations: Wu-Peng (above), Estereg (backbite, Dirac-degree route uses Dirac-degree only via counting, not Dirac's theorem as such; not checked).
- Lean Zulip archive: not searched.
- Verdict: no prior or open-PR formalization of Dirac's theorem found; caveat: Mathlib PRs not covered by title search may exist; also another Lean repo may contain Dirac off-index.

## Suggested honest claims
1. "We published (26 Nov 2026) the first asymptotic proof of Kazazi's Conjecture 7.8 that we could find; an independent asymptotic proof (Garib, 27 Nov) and a claimed full computer-assisted Lean proof (Estereg, 27-28 Nov, unreviewed) followed." Do NOT claim the conjecture is open or that ours is the best known.
2. "No prior statement of the fixed-endpoint conjecture found; it is credited to us by Estereg." Still open as far as found; it implies 7.8 so it is not settled by A1.
3. Lean: claim Dirac / Erdos box / Hoeffding-without-replacement independent formalizations, not "first Lean formalization of backbite".
