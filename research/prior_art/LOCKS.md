# LOCKS: baska acik problemler icin literatur taramasi (30 Kas 2026)

## OZET (Turkce)
Tarama salt-okunur, ~45 dk, WebSearch/WebFetch + gh api. Negatif sonuclar durustce belirtilmistir.

Siralama (olabilirlik x deger):
1. **Ore-eksi-bir (sigma_2 >= n-1) icin R(G) baglantisi**: Literaturde HIC calisma bulunamadi. Kazazi'nin makalesinde Ore yok. Estereg'in repo'su 28 Kas 16:45'ten sonra commit almamis. Onemli not: n-1 kosulu sac "tek n, delta=(n-1)/2" Teorem KD ile ortusur ama sigma_2 hali daha genel; once karsi-ornek aramak gerekir (Kazazi'nin kurdugu delta=floor(n/2)-3 karsi-ornekleri sigma_2'yi n-1'in cok altinda tutuyor). Olabilirlik: orta-yuksek; deger: orta.
2. **Hamilton CEVRIMLERI icin k-switch irreducibility, delta >= n/2 (+c)**: ACIK. Kleer-Patel-Stroh: n/2+7 icin k=10; k>=4 icin delta >= (n-3k-4)/2 karsi-ornek; 2-switch delta>=2n/3-1 icin bile basarisiz. Sorulan acik soru (KPS 1.1): "smallest k ... delta(G) >= n/2 + c". Bizim anchor/rotasyon + edge-deletion araclari dogrudan uyarlanabilir (cevrim -> yol silme indirgemesi, Estereg/bot da onu not etmis). Olabilirlik: orta; deger: YUKSEK (en gorunur).
3. **Giant component / phase transition (Kang & Legrand-Duchesne Conj 7.2, Problem 7.4)**: Perfect matching 2-switch grafi icin ACIK. Problem 7.4 acikca "spanning structure"lar (Hamilton cevrimi dahil) icin soruyor. Olabilirlik: dusuk-orta (matching, yol degil); deger: orta.
4. **Anchored (sabit uclu) backbite varsayimi**: Dogrudan prior art yok (onceki PRIOR_ART.md). Bizim kendi problemimiz; Teorem KD tekniginin dogal devami.
5. **Dikgraf / iki-parcali analoglar**: Hic reconfiguration literaturu bulunamadi (bos alan = hem fırsat hem "belki ilgisiz" riski). Bipartite: Moon-Moser (delta>n/4) icin yol-reconfiguration sorusu kimse tarafindan sorulmamis, dolayisiyla "kendi varsayimimizi koyma" firsati. Olabilirlik: dusuk (yeni teori gerekir); deger: orta.

Rekabet: Yeni aktivite YOK. Estereg son commit 2026-11-28T16:45:41Z (gh api ile since=2026-11-29 bos dondu). Bot kaynakli GitHub issue (the-omega-institute/trureturing #20137, 22 Eki 2026) Conj 7.8'i "preregister" etmis, cozum yok, "Ore-closure simulation is unproved" diyor.

---
## Details (English)

### Q1 Ore minus one
- Command `gh api repos/Estereg/math-results/commits?since=2026-11-29T00:00:00Z` returned an empty list (no commits after 28 Nov). Latest: 2026-11-28T16:45:41Z "Union-closed families: credit Polymath11 sources after a literature audit"; 2026-11-28T16:30:41Z "Kazazi 7.8: credit and wording after an independent literature audit".
- Repo tree has kazazi-backbite-conjecture/{README.md,LEAN_STATUS.md,proof/PROOF.md,...}; no path names about (n-1)/2, sigma_2>=n-1, fixed-end, anchored (file-name grep only; contents not read).
- Searches for backbite + Ore / degree sum: nothing. Kazazi abstract (https://arxiv.org/abs/2610.05068, v1 4 Oct 2026) has no Ore/bipartite/digraph/fixed-end; only conjecture: "We conjecture that δ(G)≥n/2 suffices for connectivity."
- Kazazi (search snippet of full text): graphs with delta=m, "for every n≥8 and every 1≤m≤⌊n/2⌋−3" disconnected R(G). Sharpness gap between floor(n/2)-3 and n/2 is thus open (we closed (n-1)/2 for odd n).
- Bot issue: https://github.com/the-omega-institute/trureturing/issues/20137 (22 Oct 2026): "The full registered conjecture remains unresolved."; "An Ore-closure simulation is unproved."
- Any Hamiltonian reconfiguration under sigma_2>=n-1: none found.

### Q2 Hamiltonian cycles at Dirac
- KPS, arXiv:2011.09726 (19 Nov 2020), EJC 27(4) P4.29: "We prove that HG is 10-switch irreducible if δ(G) ≥ ½n + 7."
- Same paper: "For each k ≥ 4, we give examples of graphs G satisfying δ(G) ≥ (n−3k−4)/2 for which HG is not k-switch irreducible." and (iii) delta >= 2n/3 - 1 with H_G not 2-switch irreducible.
- Open questions posed by KPS (Sec 1.1): "what is the smallest k for which the k-switch Markov chain is (strongly) irreducible for dense graphs with δ(G) ≥ n/2 + c" and the smallest gamma in (2/3,1) for 2-switch. Also Dyer-Frieze-Jerrum's question on rapidly mixing chain.
- KPS note: "Reconfiguration problems about Hamiltonian cycles have not been widely considered." Takaoka (2-switch irreducibility, complexity; unit interval and monotone graphs); Lignos (different Hamiltonian reconfiguration).
- Rotation / backbite on cycles at exactly n/2: not found. Post-2020 Hamilton-cycle switch results: not found (only Kang & Legrand-Duchesne remark "a related work [31] for Hamiltonian cycles").
- Bousquet et al.: no relevant dense-graph Hamilton reconfiguration paper found (search did not surface any).
- Exact open statement (ours to state, derived): for which k is H_G k-switch connected for all G with delta>=n/2? Known: k>=10 at n/2+7, fails k<=... at (n-3k-4)/2.

### Q3 Bipartite
- Complexity: "PSPACE-complete for bipartite graphs with maximum degree 6" (Hamiltonian Cycle Reconfiguration, ResearchGate 327708735, Takaoka 2018).
- Kang & Legrand-Duchesne arXiv:2604.17911 (20 Apr 2026) treat balanced bipartite graphs for perfect-matching switch graphs; Conj 7.1: "δ^connect_{k,reg}(n) ∈ [2n/(k+1) − c, 2n/(k+1) + c]"; Conj 7.2: "H2(G) contains a component of size at least |H2(G)|/c" for delta >= n/2+eps.
- No backbite/path reconfiguration at Moon-Moser, Ore, Chvatal, Fan, Bondy, Nash-Williams found. Gap.

### Q4 Digraphs
- No reconfiguration of Hamiltonian paths/cycles in digraphs found. Results hit were only existence (Ghouila-Houri, powers of cycles arXiv:2412.18336, 2607.13831). Gap.

### Q5 Other open problems (with "open"/"conjecture")
- KLD (2604.17911), Problem 7.4: "when does there exists an integer k = O(1) such that the geometry of Hk(G) undergoes a phase transition ... close to δn ?" Applies to any spanning structure.
- KLD Conj 7.3: "δ^k_noiso(n) ∈ [n/k − c, n/k + c]" (ties to Caccetta-Haggkvist).
- KLD intro: "it remains open as to whether some 'large' component in H2(G) is guaranteed."
- Spanning tree reconfiguration with degree constraint (arXiv:2201.04354): connectivity iff path between large(T_s), large(T_t); no Dirac-threshold question stated. 2-factor reconfiguration with min-degree: none found.
- Kazazi Sec 5: "determining the exact worst-case number is left open" (number of backbites, O(n^2) upper bound) - possible easy target.

### Limits
Semantic Scholar/Scholar not used; search engine is US-only snippet-based; Kazazi Sec 7 and KLD Sec 7 read via local text extraction/HTML. Section 7 of Kazazi: only Conj 7.8 per HTML fetch.
