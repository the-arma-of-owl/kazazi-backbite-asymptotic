# Fixed-endpoint (Pósa-rotation) conjecture — results

## Türkçe özet

**Sanı (FE).** δ(G) ≥ n/2 ise her b için R_b(G) bağlantılıdır. Burada R_b(G), b ile biten Hamilton yollarından oluşur ve hamleler yalnız diğer uçtaki backbite'lardır (Pósa rotasyonu). R_b(G) ≅ R(G^b) olduğundan FE, Kazazi'nin Sanı 7.8'ini Hamilton graflar için gerektirir.

**Hesap (hepsi kendi C kodumla, tam ve kesin):**
- **n = 11, δ ≥ 6.** 868.311 grafın hepsi, her b için (9.551.421 (G,b) çifti) R_b bağlantılı. Hiç başarısızlık yok.
- **n = 12, δ ≥ 6.** 495.369.040 grafın hepsi, her b için (5.944.428.480 çift) R_b bağlantılı; başarısızlık yok. Hesap 8 çekirdekten azıyla yaklaşık 1 saat 53 dakika sürdü.
- **n = 13, δ ≥ 7 (yeni, tümevarımla).** Yeni bir ayrıştırma lemması var: R_c(G), R_p(G−c) bloklarına ve bir Γ grafına ayrılıyor. Buradan "FE(m) + Γ(m) ⇒ FE(m+1)" çıkıyor (m çift). Γ(12) koşulunu 495.369.040 grafın hepsinde doğruladım; başarısızlık 0. Sonuç: **n = 13, δ ≥ 7 olan her grafta, her b için R_b bağlantılı.** Bu sonuç FE(12) hesabı ile Γ(12) hesabının ve kanıtlanmış (Lean'de de var) ayrıştırma lemmasının birleşimidir; n = 13 grafları tek tek sayılmadı.
- **Karşı örnek avı (n = 13–24).** Yapısal aileler (yakın-iki parçalı, K_s∨(K_a∪K_b), iki klik + eşleme, dolaşımlı graflar, şişirmeler, apex'li iki parçalı graflar, rastgele δ = ⌈n/2⌉) ve hedefli yerel arama denendi. **Karşı örnek bulunmadı.**
  - 6.382 graf örneklemeyle tarandı. 6.343'ünde örneklenen her yol referansa bağlandı (OK). 38'i çözülemedi (UNRESOLVED; bu bir karşı örnek değil, sezgisel aramanın başarısızlığı). 1'i zaman aşımına uğradı (K12,12).
  - Kesin "kopuk" sertifikası 0.
  - n ≤ 16'da 441 graf kesin olarak denendi: 64'ü bütün b'lerde kesin bağlantılı, kalanlar yol sayısı sınırını aştı. Başarısızlık 0.
  - n = 13'te rastgele "gömülü iki parçalı" 300 graf kesin olarak bağlantılı.
  - Çözülemeyen 26 graf neredeyse hep K_{m,m} türü, K_m ∨ bağımsız küme ya da K_2 ∨ (K_a ∪ K_a). Örneklemeli arama bu yapılarda zayıf. K_{7,7} ve K_2 ∨ (K_6 ∪ K_6) kesin hesapla bağlantılı çıktı.
- **Budama.** Pósa-zorlayıcı iskeletler kullanıldı: P_n²'nin uçtaki 3+3 tepesi ve C_n(1,3)'ün her tepesi, n = 7–12 için tam BFS ile "iyi" çıktı. Lemma 2'nin J(s_1,…,s_k) şişirmeleri de denenen her örnekte her tepede Pósa-zorlayıcı. Budamanın doğruluğu n = 7, 8, 9'da budamasız sonuçla birebir karşılaştırıldı; başarısız çiftler aynı çıktı.

**Lean** (`~/matematik/kazazi/conj_lean`) derleniyor; sorry, axiom ve native_decide yok, aksiyomlar yalnız propext, Classical.choice ve Quot.sound.
- FE sanısının kesin ifadesi yazıldı.
- (i) kanıtlandı: Hamilton çevreli G'de her R_b bağlantılıysa R(G) bağlantılı.
- (ii) kanıtlandı: R_b(G) ≃g R(G^b), tam graf izomorfizması.
- Ayrıştırma lemması kanıtlandı.
- FE ⇒ Sanı 7.8'in tam hali kanıtlanmadı, çünkü Lean'de Dirac teoremi yok; Hamilton çevre varsayımı açık bırakıldı.

**Teori (asimptotik FE).** Tam kanıt **yok**. Kanıtlananlar:
- ayrıştırma lemması;
- tek basamak "FE(m) + Γ(m) ⇒ FE(m+1)";
- Lemma 3'ün "yeni tepe sabit uç" durumu;
- "eski tepe" durumunda bütün kaldırmaların (lift) tek bileşende olması ("ön-ek tutturma" hilesiyle).

İki boşluk kaldı, ikisi de işaretli:
- (G1) Lemma 2'nin sabit uçlu sürümü (hesapla destekleniyor);
- (G2) "eski tepe" durumunda her yolun kaldırma bileşenine ulaşması.

Bu ikisi kapanırsa makaledeki Lemma 4 ve sıralama argümanı aynen işler ve asimptotik FE teoremi çıkar.

---

## 1. Definitions

A path is written front-to-back, w_1 … w_n with w_n = b fixed. A move (Pósa rotation, a front backbite) picks k ≥ 3 with w_1 w_k ∈ E. It produces w_{k−1} … w_1 w_k … w_n and so never moves b; the target may be b itself (k = n). R_b(G) is the graph on these paths. FE(n) is the statement "every G on n vertices with δ ≥ n/2 has R_b(G) connected for all b".

## 2. Computation

All code is in `code/`, raw outputs in `logs/`, summaries in `data/`. Long runs ran detached (`systemd-run --user --unit=kz-conj-*`), on at most 8 cores in total.

### 2.1 Tools
- `rbconn.c` is the exact checker, for n ≤ 16. It enumerates every Hamiltonian path ending at b, sorts them, and finds components by BFS with binary-search lookup.
  - Option `-s` (default) skips (G,b) when G contains a spanning skeleton whose image of b is a verified "good" vertex (see 2.2).
  - `-x` disables pruning. `-m` caps the number of paths.
  - Validation, unpruned: n=7 δ≥3 gives 9 failing graphs and n=9 δ≥4 gives 12, matching the paper. n=8 δ≥3 gives 136 failing graphs (359 failing pairs).
  - Validation, pruned versus unpruned on the same inputs: identical failure lists for n=7, 8, 9.
  - n ≤ 10, δ ≥ n/2, reproduced: 0 failures (`data/fe_n7_10_summary.txt`).
- `bforce.c` tests the fixed-endpoint forcing property. It runs a backward BFS over all (n−1)! orderings that end at b, using only J-adding front backbites.
  - b is **good** for J if every ordering ending at b reaches one fixed J-path ending at b.
  - Then every G ⊇ J (spanning, with b ↦ b) has R_b(G) connected. Every J-adding move is a G-move, and all states remain Hamiltonian paths of G.
- `gamma.c` checks Lemma Γ (§3.2) by Bondy–Chvátal closure, with a subset dynamic program as fallback.
- `rbsample.c` is a sampling and steering tester for n ≤ 32 (§2.5).
- `lsearch.c` is the local search (§2.6).
- `families.py` and `planted.py` generate the structured families.

### 2.2 Pósa-forcing skeletons (`data/skeleton_posa_forcing_n11_12.txt`, `data/blowup_J_posa_forcing.txt`)

| J | n | good vertices |
|---|---|---|
| P_n² (v_i~v_{i+1},v_{i+2}) | 7–12 | exactly the 3 vertices at each end: {0,1,2,n−3,n−2,n−1}; middle vertices BAD |
| C_n(1,3) | 7–12 | all (vertex-transitive; checked b=0) |
| C_n² | 11,12 | all (b=0); contains P_n² anchored at an end anyway |
| prism C_{n/2}□K_2 | 10 good; 8, 12 bad | |
| ladder, d13, C_n | 7–12 | all bad |
| Lemma-2 blow-ups J(1,2,2), J(1,3,3), J(2,3,3), J(1,2,3,3), J(2,4,4), J(1,2,4,4), J(3,4,4), J(1,3,4,4) | 5–12 | **all vertices good** |

The last row is the computational support for gap (G1).

### 2.3 n = 11, δ ≥ 6: complete
- All 868,311 graphs (geng `-d6 11`, 8 shards) were checked for every b, 9,551,421 pairs in total.
- 9,546,878 pairs were skipped by an anchored P_11², 1,818 by C_11(1,3), and 2,725 were checked directly (at most 1,177,344 paths).
- Result: **R_b(G) is connected for every pair.** See `data/fe_n11_summary.txt` and `logs/n11_d6/`.

### 2.4 n = 12, δ ≥ 6
- Plan: geng `res/mod` with mod 4000, 6–8 workers, pruning as in 2.1, and the rest checked exactly. A timing sample gave about 2·10⁻⁵ CPU-s per graph; the real cost is dominated by the directly checked pairs (about 0.2% of pairs, up to about 10⁶ paths each).
- Wall time: 21:16–23:09, i.e. 1 h 53 min, with 6–8 workers.
- **Result: all 495,369,040 graphs, all 5,944,428,480 pairs (G,b): R_b(G) is connected. 0 failures.**
  - 5,940,944,329 pairs were skipped by an anchored P_12² and 2,926,629 by C_12(1,3).
  - 557,522 pairs were checked exactly, with at most 739,584 paths each.
  - Every graph has a Hamiltonian path ending at each b.
- Files: `data/fe_n12_summary.txt`, `logs/n12_d6/out/*.txt` (4000 shard outputs, each ending in a SUMMARY line).
- **Consequence (§3.2): FE(13) holds**, i.e. every graph with n = 13 and δ ≥ 7 has all R_b connected. This uses FE(12), Γ(12) and the decomposition lemma.

### 2.5 Counterexample hunt, n = 13–24 (`data/families_13_24.txt`, `logs/hunt_*.log`)
- There are 6,382 structured graphs, all asserted to have δ ≥ ⌈n/2⌉.
  - near-bipartite: K_{a,n−a} for a = t−2..t, plus a matching, cycle or C(1,2) inside the large side, and optionally a matching on the small side;
  - K_s ∨ (K_a ∪ K_b) (s ≤ 4), with and without a matching between the cliques;
  - two cliques plus a 1-, 2- or 3-regular-ish bipartite join;
  - all circulants C_n(S) with δ ≥ ⌈n/2⌉ (checked at b = 0);
  - C_5[K_q];
  - complete multipartite graphs;
  - C_{2m}, K_{m,m} or K_{m,m}−PM plus 1–4 apexes;
  - the lifted failing type K_m ∨ (matching or cycle on m+1);
  - random graphs pushed down to δ = ⌈n/2⌉.
- Exact checks (`rbconn -x`, path cap 5·10⁶ per b) for n ≤ 16. Sampling (`rbsample`) for all n.
- `rbsample` takes 24 random Hamiltonian paths per b and tries to connect each one to the first by suffix-matching search, using exact BFS inside the sub-reconfiguration graph that fixes the common suffix.
  - If that fails, it runs a BFS of the whole component with a cap of 2·10⁶. A component that closes without containing the reference path is an **exact certificate** of disconnection.
  - Validation: on all n=8 δ≥3 graphs it reported exactly the 359 failing pairs, with no false "UNRESOLVED". On the first 3,000 n=9 δ≥4 graphs it reported the same 55 failing pairs as the exact code.
  - Weakness: on bipartite-like graphs (K_{7,7}) its suffix greedy often fails. Sub-problems of type K_{a,a+1} with the fixed end on the big side are genuinely disconnected. Such cases are reported "UNRESOLVED", and I resolved them exactly where possible. For example, K_{7,7} at b=2 is connected, with 3,628,800 paths.
- A bug was found and fixed. The first hunt runs read graph6 strings through `sh read`/`echo`, which mangled backslashes. That produced 3 "DISCONNECTED" reports, which belonged to corrupted (low-degree) graphs, not the family graphs. Those logs are kept as `logs/*BUGGY_backslash.log`, and the hunts were rerun with `read -r` and `printf`.
- **Result: no counterexample.** There were 0 exact disconnection certificates, whether from sampling or from exact runs (`logs/hunt_sample_ALL.log`, `logs/hunt_exact.log`, `data/hunt_exact_pergraph.txt`).
  - Sampling: 6,343/6,382 graphs OK (every sampled path joined to the reference path), 38 UNRESOLVED and 1 timeout (K_{12,12}, 300 s cap).
  - A stronger re-run (branch 4, budget 2·10⁵, up to 3 seeds; `logs/resolve_round1.log`) turned 12 of the 23 round-1 unresolved graphs into OK.
  - Exact for n ≤ 16 (path cap 5·10⁶ per b): 465 (G,b) pairs exactly connected. 64 graphs were fully verified for all b (or b=0 for circulants); the rest exceeded the cap.
    - Exactly verified: K_{7,7}, C_14(1,3,5,7) (=K_{7,7}), K_2∨(K_6∪K_6), and \bar K_7∨K_7 on the independent side.
  - Still unresolved (`data/unresolved_final.txt`, 26 graphs). All are K_{m,m} (= C_{2m}(1,3,5,…)), K_{m,m}+apex, K_{m,m+1}+cycle, \bar K_m∨K_m, K_2∨(K_a∪K_a) and Kmulti(m,2,m−1), for n = 15–24. These are *not* evidence against FE. The suffix-greedy steering is known to fail on such graphs, because sub-problems of type K_{a,a+1} with the fixed end on the big side are genuinely disconnected. Their fate is open beyond the exactly checked sizes.
- Planted near-bipartite random graphs (`code/planted.py`), exact: n=13, 300 graphs, all 3,900 pairs connected (at most 1,427,787 paths). The n=14 batch was still running at report time (`logs/extra.log`).
- Cross-check of pruning at n=11: on 85 graphs (geng shard 0/2000), unpruned and pruned runs agree, with 0 failures.

### 2.6 Local search (`code/lsearch.c`)
- Simulated annealing over graphs with δ ≥ ⌈n/2⌉, using edge swaps, delete+add, and delete moves.
- The objective is lexicographic: first maximise the number of components of R_b over b, then minimise the estimated spectral gap of the lazy walk on R_b.
- **Honest negative calibration:** below threshold (n=9, δ≥4, where 12 failing graphs exist) six runs of 10⁵ steps did **not** rediscover a failing graph. The spectral gap is a poor guide toward the rare structured failures (independent set of size (n+1)/2 joined to the rest).
- I therefore put the compute into structured families and queued the local search last, after the planted runs (`logs/extra.log`). It had **not yet produced results** at report time, so it contributes nothing to the conclusions.

## 3. Theory

### 3.1 Decomposition lemma (proved; also in Lean, `rbConnected_of_decomposition`)
Fix c. Partition the paths ending at c by the predecessor p of c, giving classes X_p.
- A move with target position k ≤ n−1 keeps w_{n−1} = p. Restricted to the prefix, it is exactly an R_p(G−c) move, so R_c(G)[X_p] ≅ R_p(G−c).
- A move with target c (k = n, front f ~ c) reverses the whole prefix. It joins X_p and X_f precisely when G−c has a Hamiltonian p–f path.
- Hence: **if R_p(G−c) is connected for every p ∈ N(c), and the graph Γ_c on N(c) (p ~ f iff G−c has a Hamiltonian p–f path) is connected, then R_c(G) is connected.** The components of R_c(G) are in fact exactly the components of the quotient.

### 3.2 Odd step: FE(m) + Γ(m) ⇒ FE(m+1) for even m (proved, given Γ(m))
- Let n = m+1 be odd and δ(G) ≥ (n+1)/2. Then G−c has m vertices and δ(G−c) ≥ m/2, so FE(m) gives R_p(G−c) connected for every p.
- **Lemma Γ(m)** says: for G′ on m vertices with δ ≥ m/2 and any S with |S| ≥ m/2+1, the Hamiltonian-path graph Γ[S] is connected. This is used with S = N(c), where |N(c)| ≥ m/2+1.
- Γ(m) is verified for **m = 4, 6, 8, 10, 12**: all graphs, all such S, 0 failures. At m = 12 this covered all 495,369,040 graphs; 495,360,883 have a complete (13)-closure and are therefore Hamiltonian-connected, and only 158 have any pair without a Hamiltonian path (`data/gamma_lemma_summary.txt`).
- Γ(m) in general is **open**. Bipartite K_{m/2,m/2} and two K_{m/2+1} sharing two vertices are tight for the hypothesis and satisfy it.
- Consequences:
  - FE(10) ⇒ FE(11), consistent with the direct run;
  - **FE(12) ⇒ FE(13)**.
- The even step fails: G−c then has δ = (m−1)/2, where FE is false.

### 3.3 Towards an asymptotic FE theorem (δ ≥ (1/2+γ)n ⇒ all R_b connected)
Plan: follow the paper with the induction hypothesis 𝒫(H) = "R_c(H) connected for all c ∈ V(H)". The paper's argument at (1) gives slack (1/2+2α)|H_j| instead of |H_j|/2+2, since the Hoeffding margin is linear. Any constant additive slack C is also available.

- **Lemma 1_b (forcing): trivial and proved.** If J ⊆ G is spanning and b is good for J, then R_b(G) is connected.
- **Lemma 2_b (gap G1).** Claim: J(s_1,…,s_k) with s_1 < … < s_{k−1} = s_k has every vertex good. The evidence is the table in 2.2, where every instance tested is good at every vertex.
  - The paper's *Advancing* phase works verbatim with b fixed, because it only moves the free end.
  - *Closing* (both ends in W_{k−1} ∪ W_k) and *Descending* (rotating a closed cyclic sequence) move the b-end, so they need replacing.
  - A Fact B_c analogue is available: reversals of cycle intervals that begin at c.
  - Not proved.
- **Lemma 3_b (vertex extension), H → G = H+v, with δ(H) ≥ h/2+2, d_H(v) ≥ h/2+2 and 𝒫(H):**
  - *Case c = v (proved).* Apply the decomposition at v. Each R_a(H), a ∈ N(v), is connected by 𝒫(H). δ(H) ≥ (h+1)/2 gives Ore's condition for Hamiltonian-connectedness, so Γ_v is complete.
  - *Case c ∈ V(H), lifts (proved).* An edge of an H-path is eligible if both ends are in N(v); every H-path has at least 3 eligible edges. Inserting v into an eligible edge gives a lift.
    - (b_c) An R_c(H) move keeps an eligible edge other than the deleted one, so it lifts to a move between the corresponding lifts. This is the paper's argument, which uses only front moves.
    - (a_c) *Front-attachment trick.* Suppose Q = q_1 … q_h ends at c and q_1 ∈ N(v). Then (v,Q) is a G-path. For an eligible q_{k−1}q_k with k ≥ 3, the move with target q_k followed by the move with target v turns (v,Q) into Q with v inserted at q_{k−1}q_k. The first edge is handled by the single move with target q_2. So all lifts of Q are joined.
    - If q_1 ∉ N(v), count the indices k ∈ [3,h] with q_1 ~ q_k and q_{k−1} ∈ N(v); there are at least 4. One of them gives an R_c(H) move that keeps both chosen eligible edges e, f and creates a front in N(v).
    - Hence all lifts of all H-paths ending at c lie in one component K_c.
  - *Case c ∈ V(H), reaching K_c (gap G2).* It remains to show that every G-path ending at c reaches K_c.
    - Proved sub-cases:
      - v is the front;
      - v's path neighbours are adjacent;
      - the front is adjacent to the vertex after v (one move gives v-front);
      - one preliminary rotation produces such a front.
    - Reformulation: from an H-ordering ending at c with exactly one non-edge (bridged by v), H-adding front moves must eventually delete that non-edge. This is a one-bad-edge, fixed-endpoint version of Kazazi's potential argument.
    - Single-step counting gives only about (3ε − 1/2)n witnesses. That is enough when δ > (2/3)n but not near n/2.
    - A multi-step Pósa-type argument is needed; I did not complete it.
- **Lemma 4 and §5 of the paper.** These are unchanged once Lemma 2_b holds, since the core S then satisfies 𝒫(G[S]) by Lemma 1_b. Adding U and B then needs Lemma 3_b in both cases.

**Status:** the asymptotic fixed-endpoint theorem follows from (G1) + (G2). I have **not** proved it.

## 4. Lean (`~/matematik/kazazi/conj_lean/`, separate Lake project; `.lake/packages` is a symlink to the repo's packages; the repo's `lean/` was not touched)
- `FixedEndpointConjecture : Prop` (`ConjLean/FixedEndpoint.lean`): ∀ finite G, `card V ≤ 2 * G.minDegree → ∀ b, RbConnected G b`. It is a definition, not an axiom.
- (i) `rConnected_of_rbConnected (hc : HasHamCycle G) (h : ∀ b, RbConnected G b) : RConnected G`, and `kazazi_of_fixedEndpoint_hamiltonian`. Dirac's theorem is not formalised, so the Hamiltonian-cycle hypothesis stays explicit.
- (ii) `rbIsoPendant G b : RbGraph G b ≃g RGraph (pendant G b)` is a full graph isomorphism, and `rbConnected_iff_pendant` follows from it.
- The decomposition lemma `rbConnected_of_decomposition` (`ConjLean/Decomposition.lean`) is proved in the "if" direction.
- `lake build` succeeds. `lake env lean Axioms.lean` shows that every listed theorem depends only on [propext, Classical.choice, Quot.sound]. A grep finds no sorry, admit, native_decide or axiom.
