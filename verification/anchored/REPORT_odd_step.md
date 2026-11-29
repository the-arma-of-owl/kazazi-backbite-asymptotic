# Attack A (induction route): FINAL REPORT

Agent A finished on 30 Nov 2026 at about 02:15. The coordinator saved this report because the agent's file writes are blocked.
Code, logs and data are in this folder: code/, logs/, data/.

## Türkçe özet

**Durum.** Γ(m) her çift m için kanıtlandı. Tek basamak artık koşulsuz. Çift basamak açık kaldı, ama iki ifadeye indirgendi ve engeli belgelendi. **FE tüm n için kanıtlanmadı.**

- **Γ(m): KANITLANDI.** Kanıtın çekirdeği yeni bir *Φ-lemması*. G′ 2h tepeli ve δ ≥ h olsun. u–v Hamilton yolu yoktur ⇔ şu ikisinden biri doğrudur:
  - (A) G′−{u,v} ≅ 2K_{h−1} ve diğer her tepe hem u'ya hem v'ye komşu;
  - (B) u ile v'yi içermeyen h elemanlı bir bağımsız küme var.
- Kanıtta yalnız Bondy–Chvátal kapanışı ve Dirac'ın 1952 uzun-çevre teoremi kullanılıyor.
- Φ-lemması m = 4…12 için tüm graflarda doğrulandı: m = 12'de 495.369.040 graf, 0 uyumsuzluk.
- Sonuç: **FE(2h) ⇒ FE(2h+1) her h için.** FE'nin her n için doğruluğu, çift n'ler için doğruluğuna denk.
- **Çift basamak: AÇIK.** Kalan boşluk, tek m ≥ 13 için iki ifade:
  - W*_kirli: Hamilton H'de, derece-h komşusu olan çapa için R_p(H) bağlantılı;
  - L_kirli: kapanışta derece-h bir tepe Γ-evrensel.
  - İkisi de m ≤ 11 için tam doğrulandı.
- **Engel:** FE(2h+2), evrensel çapada şuna denk: tek mertebeli ve δ ≥ (n−1)/2 olan her H için Kazazi'nin R(H) grafı bağlantılı. Bu, Estereg'in kanıtladığından güçlü. Çift basamak için yeni bir bileşen gerekiyor: ya kenar silme lemması (B'nin yolu) ya da pay (C'nin yolu).

## English report

### 0. Status

| statement | status | verification range |
|---|---|---|
| Φ-lemma (Lemma 2.4) | PROVED | all graphs, m = 4,…,12 (m = 12: 495,369,040 graphs, 0 mismatches) |
| Γ(m), all even m (Thm 2.6) | PROVED | m ≤ 12 |
| odd step FE(2h) ⇒ FE(2h+1), all h | PROVED | — |
| Lemma 2.2 (odd order 2k+1, δ ≥ k, non-Hamiltonian ⇒ α ≥ k+1 or K_1∨2K_k) | PROVED (classical) | m = 5,7,9,11 all graphs |
| Lemma 2.3 (regular remainder) | PROVED | all r-regular F on ≤ 13 vertices, plus cubic graphs on 14 |
| endpoint lemma (odd order) | PROVED | m = 5…11 all graphs |
| FE′: clean anchors give connected R_p(H) | PROVED given FE(2h) | m = 5…11 |
| clean vertices are Γ-universal | PROVED | m = 5…11 |
| gluing for non-Hamiltonian H (𝓔_1 = α ≥ h+1, 𝓔_2 = K_1∨2K_h) | PROVED | component counts confirmed for m ≤ 11 |
| E10: even step when no triangle c–p–x with d(x) = n/2 | PROVED given FE(2h) | — |
| monotonicity in N(c) | PROVED | — |
| universal-anchor lemma | PROVED | all connected graphs with n ≤ 8; all δ ≥ 4 graphs with n = 9 |
| conditional even step (E4) | PROVED | — |
| W* (R_p(H) connected, H Hamiltonian, order 2h+1, δ ≥ h) | CONJECTURED | m = 5, 9, 11 exhaustive; FALSE at m = 7 (4 graphs, "FCZ"); 75 test graphs at m = 13 |
| Γ_odd | CONJECTURED (necessary for FE(m+1)) | m ≤ 11 exhaustive |
| Lemma L (vertices of closure-degree h are Γ-universal) | CONJECTURED; proved for closure-clean vertices | h = 4, 5 exhaustive; false for h ≤ 3 |
| **even step / FE for all n** | **OPEN** | reduces to W*_dirty and L_dirty for odd m ≥ 13 |

### 1. Γ(m)

Throughout, m = 2h, δ(G′) ≥ h, and Φ(G′) is the set of pairs without a Hamiltonian path; Γ is its complement.

**Lemma 2.1 (Bondy–Chvátal).** Let |X| = N, x ≁ y and d(x)+d(y) ≥ N. Then X is Hamiltonian ⇔ X+xy is. Hence X is Hamiltonian ⇔ its closure is.

**Lemma 2.2.** Let |X| = 2k+1, k ≥ 1, δ ≥ k, and X non-Hamiltonian. Then α(X) ≥ k+1 or X ≅ K_1∨2K_k.
- X is connected.
- If X has a cut vertex z, X−z has exactly two components, each a K_k joined to z.
- If X is 2-connected, Dirac's 1952 theorem gives a longest cycle c_1…c_{2k} and a vertex x off it.
  - N(x) = {c_1, c_3, …, c_{2k−1}}.
  - If c_{p+1} ~ c_{q+1} for odd p < q, then x c_p…c_1 c_{2k}…c_{q+1} c_{p+1}…c_q x is a Hamiltonian cycle.
  - So {x, c_2, …, c_{2k}} is independent. ∎
- Cf. arXiv:1606.03687.

**Lemma 2.3.** Let F be r-regular on 2r+s vertices, s ≥ 2. Then pc(F) ≤ s−1, except when r = 0, or when s = 2 and F ≅ 2K_{r+1}.
- (i) For r ≥ 1, F has no independent set of size r+s.
- (ii) s ≥ 3. Then Y = K_{s−1}∨F has 2k+1 vertices with k = r+s−1 and δ(Y) = k.
  - Y has at least 2 universal vertices, so Lemma 2.2 makes Y Hamiltonian.
  - On that cycle the F-runs are separated by the s−1 clique vertices, so pc(F) ≤ s−1.
- (iii) s = 2 and F connected. Then F+z is Hamiltonian, so F is traceable.
- (iv) s = 2 and F disconnected. Then F = 2K_{r+1}. ∎

**Lemma 2.4 (Φ-lemma).** Let h ≥ 2. There is no Hamiltonian u–v path ⇔ (A) or (B).
- *(⇐)* In (A), G′−{u,v} is disconnected. In (B), the h vertices of W need h pairwise non-adjacent inner positions, but only h−1 are available.
- *(⇒)* Let X = G′+w with N(w) = {u,v}, and let K be its closure at threshold 2h+1.
  1. u and v become adjacent in K to all of V(G′).
  2. Let U be the set of vertices universal in V(G′), s = |U|, W = V−U.
     - For z ∈ W: d_K(z) = h, z ≁ w, N_K(z) = N_{G′}(z), and U ⊆ N(z).
     - So F = G′[W] is (h−s)-regular on 2h−s vertices, and N_K(w) ⊆ U.
  3. Hence: no Hamiltonian u–v path ⇔ W ≠ ∅ and pc(F) ≥ s.
  4. Lemma 2.3 then gives (B) when r = 0, or (A) when s = 2 and F ≅ 2K_{h−1}. ∎

**Lemma 2.5.** Two different independent h-sets force G′ = K_{h,h}.

**Theorem 2.6 (Γ(m)).** For every S with |S| ≥ h+1, Γ[S] is connected.
- Equivalently, Φ contains no biclique with |A|+|B| ≥ h+1.
- Φ is one of four shapes: empty; a single type-(A) pair; all pairs inside V−W when the independent h-set W is unique; or 2K_h when G′ = K_{h,h}. ∎

**Computation** (code/philemma.c, logs/philemma_m4_to_m12.log):

| m | graphs | Φ ≠ ∅ | mismatches | max biclique |
|---|---|---|---|---|
| 4 | 3 | 2 | 0 | 2 |
| 6 | 19 | 6 | 0 | 3 |
| 8 | 424 | 13 | 0 | 4 |
| 10 | 108,376 | 36 | 0 | 5 |
| 12 | 495,369,040 | 158 | 0 | 6 |

- At m = 12 the dynamic program ran on the 8,157 graphs whose closure is not complete.
- Literature: the regular case of Lemma 2.4 is Tomescu's theorem (J. Graph Theory 7 (1983) 429–436). An Ore-type global version is attributed to Shih–Su–Kao (DOI 10.1007/978-3-642-35452-6_4); it was not read.
- **NOVELTY OF THE Φ-LEMMA: UNCHECKED.**

**Corollary.** FE(2h) ⇒ FE(2h+1) for every h.

### 2. The even step

**Setting.** n = 2h+2 and δ(G) ≥ h+1. H = G−c has 2h+1 vertices and δ(H) ≥ h. S = N(c) ⊇ D_H, where D_H is the set of H-vertices of degree h, and |S| ≥ h+1. R_c(G) is the quotient of the R_p(H), p ∈ S, glued along Hamiltonian paths of H with both ends in S. p is *clean* if no H-neighbour of p has H-degree h.

**Proved parts.**
- **E1.** Every component of every X_p contains a path whose front is in S.
- **Endpoint lemma.** v is an end of some Hamiltonian path of H iff H is not K_1∨2K_h with v its centre, and no independent (h+1)-set avoids v.
- **E3: non-Hamiltonian H.**
  - 𝓔_1 (α ≥ h+1): R_p(H) has h components; the quotient is K_{h+1} × K_h, which is connected.
  - 𝓔_2 = K_1∨2K_h: R_p(H) has (h−1)! components; the quotient is complete bipartite.
- **FE′.** If p is clean, α(H) ≤ h and h ≥ 3, then R_p(H) is connected. Clean vertices are also Γ-universal.
- **E10.** Assume FE(2h) and n ≥ 8, and suppose no vertex of N(c) is adjacent to a vertex of N(c) of degree h+1. Then R_c(G) is connected.
- **Monotonicity.** If N(c) ⊆ N′(c), connectivity of R_c passes to the larger neighbourhood.
- **Universal-anchor lemma.** If c is universal, then R_c(G) and Kazazi's R(G−c) have the same number of components.

**Theorem E4 (conditional).** Let h ≥ 3 and assume FE(2h). Then FE(2h+2) follows from:
- W*(2h+1) for non-clean p;
- Γ_odd when S contains no clean vertex. This also follows when some vertex of closure-degree h is Γ-universal, which holds for closure-clean vertices.

**Remaining gap.** FE holds for all n if, for every odd m = 2h+1 ≥ 13 and every Hamiltonian H of order m with δ ≥ h:
- W*_dirty holds;
- L_dirty holds: if every vertex of L(C) has an L(C)-neighbour, then some vertex of L(C) is Γ-universal.

FE(2h+2) implies Γ_odd(2h+1). It also implies "Kazazi-deficient": R(H) is connected for every H of odd order with δ ≥ (|H|−1)/2.

**Verification.**
- **m = 11:** all 22,849,510 graphs with δ ≥ 5; 251,344,610 pairs (H,p).
  - 35 failing graphs: 34 are K_{5,6}+edges with 5 components, and 1 is K_1∨2K_5 with 24 components. All are non-Hamiltonian.
  - Endpoint lemma, Γ_odd, Lemma 2.2 and clean universality: 0 failures.
  - Level-1 gluing is connected for every Hamiltonian H and every p.
  - Lemma L never fails at a vertex of closure-degree h.
- **m = 9:** 12 failing graphs.
- **m = 7:** W* fails for 4 Hamiltonian graphs (FCZvo, FCZvw, FCZ~o, FCZ~w; anchor 4).
- **m = 13:** W*, Γ_odd and Lemma L pass on 75 samples: 9 near-extremal graphs, 20 circulants and 46 random edge-minimal graphs (598 pairs).
- **n = 14:** K_1∨K_{6,7} gives a connected R_c (3,628,800 paths), so R(K_{6,7}) is connected.

### 3. Obstruction

- **O1.** The even step at a universal anchor is equivalent to Kazazi-deficient (R(H) connected for every H of odd order with δ ≥ (n−1)/2). This goes beyond Estereg's theorem: the crossing count is n−1, so no crossing is forced.
- **O2.** Peeling the anchor costs one unit of ⌈n/2⌉−δ at every even→odd step. Any class closed under the decomposition therefore contains blocks with factorially many components.
- **O3.** At m = 9, 1,230 Hamiltonian pairs (H,p) have R_p(H) connected but some block R_q(H−p) disconnected, with up to 6 components. At m = 7 there are 171. Example: K_2∨(K_4∪K_3).
- **O4.** Deficiency-1 census:
  - n = 8, δ ≥ 3: 136 failing graphs, 104 of them Hamiltonian;
  - n = 10, δ ≥ 4: 96 failing graphs and 578 failing pairs; 6 are Hamiltonian, from a two-hub family generalising FCZ.
- **O5.** Every proved case avoids triangles through vertices of degree n/2.
- **Conclusion:** a new ingredient is needed, either an edge-deletion lemma (B's route) or slack (C's route).

### 4. Files

- **Code** in code/: phi.c, philemma.c, rbcomp.c, oddcheck.c, gammaodd.c, pccheck.c, decomp.c, statgl.c, closedL.c, oddphi.c, ucheck.c, failcheck.py, nearext.py, randmin.py, run_*.sh.
- **Logs** in logs/: philemma_m4_to_m12, rb11_d5_{0..3}, failcheck_m5_to_m11, oddcheck_*, oddphi_*, closedL_all, statgl_*, decomp_blocks_*, def1_n8_d3, def1_n10_d4, nearext_m13, randmin_m13, ucheck_8_9, k1_k67_n14, pccheck_lemma23.
- **Data:** data/m12_closure_incomplete_*.g6, data/samples_m13.g6.
- Estereg: only their README and PROOF text were read; none of their code was read or run.
- Nothing was pushed or posted.
