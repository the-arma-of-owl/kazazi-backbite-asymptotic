# NOVELTY_2: Phi-lemma, esik alti backbite, ankrajli varsayim, Posa (30 Kas 2026)

## OZET (Turkce)
- **Q1 Phi-lemma: KISMEN BILINEN.** Tam "ancak ve ancak" karakterizasyonu (delta >= h, n = 2h, u-v Hamilton yolu yok <=> (A) veya (B)) hicbir kaynakta birebir bulunamadi. En yakini Li-Luo (arXiv:2512.12143, 13 Ara 2025) Teorem 1.5: Ore kosulu sigma_2 >= n altinda "u,v-Hamilton yolu VAR, ya da (B2) iki ayrik klik + u,v hepsine komsu, ya da (B3) n cift ve tam iki parcali bolum, u,v ayni tarafta". Bu YALNIZ gerekli yon ("ya...ya da"), tek-graf ozel halinde bizim (A)'yi aynen verir, (B)'yi ise daha zayif/ince olmayan bir (B3) ile verir (B3 sartiyla yol yok demek degildir). Yani "yoksa A veya B" yonu buyuk olcude bilinen, bizim "A veya B ise yol yok" yonumuz ve kesin iff ifadesi YENI GORUNUYOR. Tomescu (regular durum) ve Shih-Su-Kao (Ore, "iki istisna ailesi", aileler okunamadi) ile iliskili; ikisinin tam metnine ulasilamadi. "Yeni" demeden once Shih-Su-Kao tam metni okunmali.
- **Q1 yardimci olgu (2k+1 kose, delta >= k, Hamilton degil => bagimsiz k+1 veya K_1 v 2K_k): BILINEN.** Buyukcolak-Gozupek-Ozkan-Shalom, arXiv:1606.03687 (12 Haz 2016), Teorem 2. Daha eski orijinal (Nash-Williams/Bondy) bulunamadi; o makale dayanak olarak Nash-Williams 1966 (k-regular, 2k+1 kose Hamilton) gosteriyor.
- **Q2 esik alti: BULUNAMADI.** delta >= (n-1)/2 veya n/2 alti icin calisma yok. delta >= n/2 icin Estereg (GitHub, YZ uretimli, hakemsiz) tam kanit + Lean iddia ediyor (27-28 Kas). 28 Kas sonrasi yeni commit yok.
- **Q3 ankrajli (sabit uclu) varsayim: BULUNAMADI.** Estereg bunu bizim varsayimimiz olarak kredilendiriyor ve acik birakiyor. Baskasinin kanit/karsi ornegi yok.
- **Q4 sabit uclu Posa dondurmeleri ile tum Hamilton yollari: BULUNAMADI.** Klasik teorem bulunamadi; yalniz Posa lemmasi (ulasilabilir uc kumesi buyuklugu) bilinen.
- **Rakip hareketi (28 Kas sonrasi):** Estereg/math-results son commit 28 Kas 16:45Z (Kazazi'ye dokunan son: 28 Kas 16:30Z), sonrasi YOK. Repla09/solved-conjectures: 28 Kas'tan beri commit yok (son 27 Kas 04:02Z). trureturing #20137: acik, son guncelleme 22 Eki, yeni yorum yok (repoda yuzlerce ilgisiz commit var, backbite'a dokunan yok). Bizim reponun #1 sorusu 28 Kas 16:04Z (Estereg), bizim cevap 29 Kas 19:50Z.

---
# Details (English)

Searched 30 Nov 2026, read-only: WebSearch/WebFetch (arXiv abs/pdf), `gh api`. NOT reachable: Google Scholar, Semantic Scholar, MathSciNet/zbMATH, Springer full text (login redirect), Wiley (Tomescu 1983). arXiv API returned a feed but my first title-sorted queries returned empty; arXiv listing sweep for math.CO since Oct 2026 was therefore done only via web search, not exhaustively.

## Q1. Phi-lemma
1. Li, Luo, "Ore's Theorem for rainbow Hamiltonian-connected graphs", arXiv:2512.12143, 13 Dec 2025. Thm 1.5, single-graph case (all G_i = G, sigma_2 >= n): "(B1) rainbow Hamiltonian u,v-path; (B2) ... disjoint cliques, and u and v are adjacent to all"; "(B3) n is even ... G_i[X,Y] is complete bipartite". Necessary-direction only; B3 does not exclude a path, and B2 allows arbitrary clique sizes (with delta >= h this forces sizes h-1). Closest published statement; our iff with the exact independent-set form (B) is not stated there. Their text also cites Sun-Wang-Wei for transversal Hamiltonian-connectedness (not read).
2. Shih, Su, Kao, "On the Hamiltonian-Connectedness for Graphs Satisfying Ore's Theorem", Springer 2013, DOI 10.1007/978-3-642-35452-6_4. Abstract (via search snippet): "hamiltonian-connected unless G belongs to two exceptional families". Families NOT read (paywall). Note Ore-type: sigma_2 >= n (not n+1), so this is the global analogue; the exceptional families probably cover the pair-independent version. Needs full text before claiming novelty. Sequel: Pan, Su, Kao, arXiv:1805.05149 (14 May 2018), 2-vertex fault version, "nine exceptional families" (not read).
3. Tomescu, J. Graph Theory 7 (1983) 429-436, "On Hamilton-connected regular graphs". Cited in Yu-Fan arXiv:1207.6447 (27 Jul 2012) as Lemma 2.3: "Any t-regular graph of order 2t (t >= 3) not isomorphic to K_{t,t} ... is Hamilton-connected." Regular case only (K_{t,t}: pair in same part). Original not read.
4. Ore 1963 / standard: sigma_2 >= n+1 (so delta >= (n+1)/2) => Hamiltonian-connected, confirmed in search snippets; K_{n/2,n/2} shows n/2 insufficient (even n).
5. No source found stating "which pairs fail at delta = n/2" in the iff form. Not found: any hit for the exact phrase combination.

Companion fact: Buyukcolak, Gozupek, Ozkan, Shalom, "A Simple Extension of Dirac's Theorem on Hamiltonicity", arXiv:1606.03687, 12 Jun 2016. Thm 2: "G is Hamiltonian unless G is the graph K_{ceil(n/2)} U K_{ceil(n/2)} with one common vertex or a graph (independent set of size ceil(n/2)) v G_{floor(n/2)} for odd n". That is exactly our companion (K_1 v 2K_k, independent set k+1). Proof there uses Nash-Williams 1971 independence-number theorem. Earlier origin (Nash-Williams, Bondy) NOT located; cite 1606.03687 as the earliest found, hedge as "classical-style, in literature since at least 2016".

## Q2. Below Dirac
- Kazazi arXiv:2610.05068: only v1, 4 Oct 2026 09:10 UTC; "We conjecture that delta(G) >= n/2 suffices for connectivity." No later version seen.
- No paper, repo or issue found treating delta >= (n-1)/2 or lower. `gh search repos/issues` for "Kazazi backbite", "backbite Hamiltonian path reconfiguration": only our repo, Estereg issue #1, and our issue on Repla09 ("Earlier proof of the asymptotic backbite result (26 Nov 2026)", 29 Nov 19:51Z).
- Commits since 2026-11-28T00:00Z:
  - Estereg/math-results: 14 commits all 28 Nov (latest 16:45:41Z "Union-closed families: credit..."; Kazazi: 16:30:41Z efaf77e5, 13:12 abf7f9de, 11:35 1d8f442d). None after 28 Nov 16:45Z.
  - Repla09/solved-conjectures: none (last 2026-11-27T04:02:34Z).
  - the-omega-institute/trureturing: many commits (to 29 Nov 23:18Z), none about backbite/Kazazi in the returned titles; issue #20137 open, last update 2026-10-22T00:45:41Z.
  - Related: PEIWEIWU-AYS/cubic-posa-rotation-traps (Wu-Peng, cubic Cayley graphs, 28 Nov) and cubic-posa-exchange-distance updated to 29 Nov 15:43Z: sparse cubic, not Dirac.
- Estereg claims delta >= n/2 (Dirac and Ore) with Lean 4 (kazazi_conjecture_7_8): https://github.com/Estereg/math-results/tree/main/kazazi-backbite-conjecture ; AI-produced, no human review; their review-lit says Lemma 1 follows from Flandrin-Li-Shu (LRI RR 1341, Lemma 3.2). Nothing below n/2.

## Q3. Anchored conjecture
Estereg REVIEW.md: credits us for "the fixed-end conjecture" and counterexamples to one-edge closure; says Fact B "need not realize the analogous reversal inside a prescribed open path". Repla09 README: no mention. No issue/commit/paper by others found. Wu-Peng cubic "traps" (deleting a vertex disconnects the backbite graph) are sparse and different. Note: pendant-vertex trick breaks Dirac, so Estereg/Garib results do not imply it.

## Q4. Fixed-endpoint rotations
No classical theorem found that all Hamiltonian paths with a fixed end are rotation-connected under Dirac/Ore. Found only: Posa's lemma (MathWorld: "|N(R(P))| <= 2|R(P)| - 1" for endpoints reachable with one end fixed); random-graph uses (Draganic-Keevash arXiv:2502.00489); Wu-Peng cubic preprint (fixed-end lower bound). Hamiltonian cycle switch/reconfiguration: Kleer et al. arXiv:2011.09726; Takaoka PSPACE-completeness (Algorithms 11(9):140, 2018). Brualdi/Thomason exchange graphs: search returned nothing relevant; not verified either way.
