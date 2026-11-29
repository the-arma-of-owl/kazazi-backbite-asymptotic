# Bağımsız denetim: Kazazi backbite makalesi (v1.1)

Denetlenen: `~/matematik/kazazi/yayin`, commit `61cc337` (denetim başında; 29 Kas 2026, 21:06).
Makale: `paper/asymptotic_threshold.md` (md5 `4b7957fa…`; denetim boyunca değişmedi).
Tüm kod ve loglar bu klasörde (`code/`, `data/`, `logs/`). Repoda hiçbir şeyi değiştirmedim.

## Türkçe özet

**Karar.** Teorem 1'in ispatında (Lemma 1–4, §5) **kritik hata bulmadım.** Her adımı, her niceleyiciyi ve her sabiti
(α, γ, s\*, k, t, L, n₀) kendim yeniden türettim. Kullanılan dış teoremler (Hoeffding §6, Erdős 1964 kutu teoremi,
Dirac, Fan–Kierstead, [K]'nın Cor. 3.4 / Prop. 5.1 / Thm 7.1 / Conj. 7.8) doğru ifade edilmiş ve kullanıldıkları
şekilde uygulanabiliyor. Tanımlar (backbite, R(G), ters çevirme özdeşliği) Kazazi'nin arXiv:2610.05068v1 metniyle birebir aynı.
§6'daki, e-postada geçen bütün sayıları kendi kodumla yeniden hesapladım; hepsi tuttu. Lean derlemesi başarılı ve
yalnızca standart aksiyomlar kullanılıyor. E-postada **iki ifade düzeltilmeli** (aşağıda E1, E2). Birkaç küçük ifade
sorunu daha var; matematiği etkilemiyorlar.

**Kritik (CRITICAL):** yok.

**Küçük (MINOR):**
- **M1 (e-posta).** "n₀(γ) is doubly exponential" demek yanlış. Doğrusu: *elde ettiğimiz üst sınır* iki katlı üstel.
  Gerçek n₀ çok daha küçük olabilir. Makaledeki Remark 1 de "the bound" diyerek bunu doğru söylüyor.
- **M2 (e-posta).** "An exhaustive computer search confirms … n ≤ 12" fazla güçlü. Doğrudan R(G) hesabı yalnız bir
  kısım graf için yapıldı. Kalan graflar Kazazi'nin Thm 1.1'ine (P_n² içerenler) ve n=12'de Lemma 1 ile bilgisayarla
  doğrulanmış zorlayıcı iskeletlere (merdiven) dayanıyor. Önerilen ifade: "computer-assisted, exhaustive over all
  graphs (via your Theorem 1.1 and computer-verified forcing subgraphs)".
- **M3 (makale §6.1).** "cross-checked against brute force on 400 random graphs" cümlesi n=12 testiyle ilgili
  gibi okunuyor. Repodaki veriye göre (`data/n12_d6_summary.txt`) bu çapraz kontrol **n=8**'de yapılmış. Bunu açıkça
  yazmak gerek. (Ben n=12 içerme testini baştan sona bağımsız olarak tekrarladım; sonuç aynı.)
- **M4 (makale §6.4).** "A random sample of 18,031 graphs" rastgele örnek değil. Bunlar geng res/mod dilimleri
  (0,5,…,35 / 400), yani deterministik bir örneklem. "random" yerine "deterministic sample (geng slices)" yazılmalı.

**Kozmetik (COSMETIC):** C1: n=12'de d₁₃ hiç gerekmiyor (her graf P₁₂² veya merdiven içeriyor). C2: [KPS] sonucu
"boyutu ≤10 olan switch'lerle" indirgenemezlik; bu nitelik eksik. C3: Sürüm etiketi "1.1", ama metinde 1.1 sonrası
eklemeler var (n=11 örneklemi). C4: §6.4'te n=5'teki 2 başarısızlık da anılabilir. C5: Lean'de `RConnected`
= `Preconnected`, yani boşluk durumu dışarıda (STATEMENTS.md bunu zaten açıklıyor). C6: P_n²'nin genel n için
zorlayıcı olduğu, [K]'nın ispatından türetiliyor ve ayrıntısı verilmiyor. Teorem 1'de kullanılmıyor; n≤12 için
bilgisayarla doğruladım.

**Yeniden hesaplama (kendi C kodum, belirlenimci, geng):**
- (a) n=10, δ≥5: 108.376 grafın **hepsinde doğrudan** R(G) bağlantılı. Toplam 5,54·10⁹ Hamilton yolu tarandı.
  Bunlardan 107.296'sı P₁₀² içeriyor, 1.080'i içermiyor (makaleyle aynı).
- (b) n=11, δ≥6: 868.311 graf; 868.030'u P₁₁² içeriyor. İçermeyen 281'in hepsi doğrudan bağlantılı. Ayrıca P₁₁²'nin
  zorlayıcı olduğunu kendim doğruladım.
- (c) R_b: n≤10, δ≥⌈n/2⌉ olan her graf ve her b için bağlantılı (n=10'da 108.376 grafın tamamı). δ=(n−1)/2'de
  başarısız graf sayısı n=7'de **9**, n=9'da **12** (makaleyle aynı); n=5'te 2, n=3'te 0. Başarısız grafların hepsinde
  δ tam olarak (n−1)/2.
- (d) C₁₀ örneği: δ=2, Hamiltonyen, 22 yol, bileşenler **18 + 4**. Zorlanamayan 20 sıralamanın verdiği 20 graf tek
  izomorfizma sınıfı (labelg).
- (e) n=12: ladder, d₁₃ ve P₁₂²'nin zorlayıcılığını 12! sıralamanın hepsi üzerinde (ters çevirme modunda
  239.500.800) doğruladım; R(J) de bağlantılı. Örneklemle yetinmedim: **495.369.040 grafın tamamında** içerme testini
  yaptım. 495.145.864'ü P₁₂², 223.176'sı merdiven içeriyor; hiçbiri yalnız d₁₃'e kalmıyor; hiçbiri dışarıda kalmıyor.
  Ek olarak doğrudan R(G) hesabı yaptım: 7.849 adet 6-düzenli grafın hepsi ve bir geng diliminden (0/20000) P₁₂² içermeyen 116 grafın hepsi bağlantılı (toplam yaklaşık 2,6·10⁹ yol).
- Diğer: Ore n≤9 (5/21/68/503/4942 graf) ✓; n=9 δ≥3 (84.245; 29'unda Hamilton yolu yok) ✓; n=10 δ≥4 (P₁₀² içermeyen
  288.280 graf doğrudan; 12'sinde Hamilton yolu yok, gerisi bağlantılı) ✓; C_n zorlayıcılığı (n≤9 evet; n=10: 20, n=11:
  264 zorlanamayan) ✓; 3×4 ızgara zorlayıcı değil (verilen sıralamadan tam 4 sıralamaya ulaşılıyor) ✓; Lemma 2 örnekleri ✓;
  diam R(P_n²), n=4..18 ✓; §6.5'teki 8 kapanış karşıörneği ✓ ("n≤8'de karşıörnek yok" iddiasını kontrol etmedim).

**Lean.** `kz-setup` bitti: `lake build` → "Build completed successfully (18315 jobs)". `Axioms.lean`'ı kendim
çalıştırdım: 28 teoremin hepsi yalnız `[propext, Classical.choice, Quot.sound]` kullanıyor. sorry, admit,
native_decide veya axiom yok. (Not: kz-setup'ın "build exit=0" satırı `tail`'in çıkış kodunu gösteriyor; yine de
derleme mesajı başarılı. Axioms çıktısı journal'a düşmemişti, bu yüzden elle çalıştırdım: `logs/lean_axioms.log`.)
Lemma 3, Lemma 1, Fact A ve Fact B'nin Lean ifadeleri makaleyle örtüşüyor; gizli bir zayıflatma bulmadım. Fark olarak
yalnız Preconnected (C5) ve örnekte 18/4 ayrımının kanıtlanmamış olması var; ikisi de STATEMENTS.md'de açıklanmış.
**Uyarı:** Denetim sırasında başka bir oturum repoya commit atıyordu (21:27–21:43; `lean/KazaziLean/Thm1/*`, Teorem 1
formalizasyonu, `sorry` içeriyor). Bu dosyaları denetlemedim. E-postada Lean ile ilgili iddia değişecekse yeniden
kontrol edilmeli.

**E-posta düzeltmeleri:**
- E1: "n₀(γ) is doubly exponential" → "our bound on n₀(γ) is doubly exponential".
- E2: "An exhaustive computer search confirms Conjecture 7.8 for all n ≤ 12" → "A computer-assisted check over all
  graphs confirms Conjecture 7.8 for n ≤ 12 (directly for the graphs without a spanning P_n², via your Theorem 1.1 for
  the rest, and via computer-verified forcing subgraphs at n = 12)".
- E3 (öneri): İlk cümlede niceleyici açık olmalı: "for every γ > 0 there is n₀(γ) such that …".
- Diğer cümleler (eşik (1/2+o(1))n, Lean'de tam formalize edilmiş vertex-extension lemması ve standart aksiyomlar,
  10 köşeli Hamiltonyen karşıörnek, sabit uç sanısının n≤10'da doğru olup n/2'nin hemen altında bozulması) doğru.

---

## Details (English)

### 0. Scope and method

- I read Kazazi arXiv:2610.05068v1 (HTML) for the definitions (§1–2), Lemma 3.1, Cor. 3.2–3.4, Prop. 5.1,
  Cor. 1.2(a), Thm 7.1 and Conj. 7.8.
- I re-derived every step of §1–§5 by hand.
- I wrote my own C code (`code/force.c`, `code/rg.c`, `code/contain.c`) and small Python checks. Graphs come from
  nauty `geng`, and `labelg` was used for isomorphism. I compared with the repo only afterwards.
- Long runs were started as `systemd-run --user` units `kz-audit-*`, using at most 6 cores each.
- I read the earlier reports (VERIFICATION.md, REVIEW_GPT-6.2-Sol.md) but did not rely on them.

### 1. Definitions vs. Kazazi

- **Backbite.** [K, §1] defines it as: endpoint w₁, index k ≥ 3, w₁w_k ∈ E, add w₁w_k, delete w_{k-1}w_k, result
  w_{k-1}…w₁w_k…w_n. The paper's definition is identical.
- **R(G).** Its vertices are the Hamiltonian paths, with "a Hamiltonian path and its reversal are the same vertex".
  Two paths are adjacent when one backbite carries one to the other. R(G) is undirected because backbites are invertible.
  The paper's definition is identical.
- **Rotations.** The paper's description matches [K, §2].
- **Forcing.** This is the paper's own notion. It is used consistently: (ii) is about backbites in K_n whose added edge
  lies in J, and Lemma 1 needs exactly that.
- **[K, Cor. 3.4].** Here J is any supergraph of P_n² on the same vertex set, β counts the path edges outside P_n², and
  advancing only adds P_n² edges. The final rotation adds edges of C ⊆ J. So the paper's remark ("J = K_n; stop each
  rotation pass at the first bad deletion, so every added edge is in P_n²") is a correct adaptation. The same applies to
  [K, Prop. 5.1] for (i).
- **Thm 7.1.** It gives δ = m for 1 ≤ m ≤ ⌊n/2⌋−3 and n ≥ 8, with R disconnected and at least (n−2m−4)! ≥ 2 components.
  The paper quotes it correctly.
- **Conjecture 7.8.** "δ(G) ≥ n/2 ⇒ R(G) connected." The paper quotes it correctly.
- **Cor. 1.2(a).** δ ≥ ⌈(2n−1)/3⌉, proved via Fan–Kierstead (δ ≥ (2n−1)/3 ⇒ spanning P_n²). The paper quotes it
  correctly.

### 2. Proof audit (all steps checked; only issues are listed as numbered items)

**§1 Fact A.** S and T are subsets of {1,…,h−1} with |S| = d(a) and |T| = d(b). Non-adjacency of a and b excludes i = 1
and i = h−1. Positions: from a, the target w_{i+1} is at position i+1 ≥ 3; from b, the target w_i is at position
h−i+1 ≥ 3. The new endpoint pairs are adjacent. The Ore corollary needs n ≥ 3, which is stated. ✓

**§1 Fact B.** Read from a, the path is (a, c_r, …, c_1, b, u_t, …, u_1), with u_t at position r+3 ≥ 3. The backbite
gives (b, c_1, …, c_r, a, u_t, …, u_1), and closing with u_1b gives the reversed cycle. a ≠ b is needed and stated. ✓

**Lemma 1.** A J-adding backbite on a Hamiltonian path of G yields a Hamiltonian path of G, and R(J) ⊆ R(G). ✓

**Lemma 2 (ii).**
- *Advancing.* The neighbourhoods in T_k are N(1) = {2}, N(i) = {i±1} for 2 ≤ i ≤ k−3, N(k−2) = {k−3, k−1, k},
  N(k−1) = {k−2, k} and N(k) = {k−2, k−1}. For i ≤ k−2, the smallest neighbour of i+1 is i. Hence m > i.
- The inequality s_{i+1} > s_i holds for all i ≤ k−2, including s_{k−1} > s_{k−2}. Since z ∉ W_i, z ≠ x, so the target
  is at position ≥ 3.
- z is a predecessor, so it is never the fixed endpoint. The fixed endpoint may be the target, which is harmless.
- *Closing.* We have |L'| + s_{k−2} > |L| + s_{k−3} (this needs k ≥ 4). The other endpoint x' ∈ L is neither a target
  nor a predecessor. The case analysis giving z ∈ W_{k−2} ∪ L' is correct.
- *Descending.* Each rotation adds the previously missing edge, which is good up to the first bad deletion. At that
  deletion β drops by exactly 1. ✓

**Lemma 2 (i).**
- *Multiplicities.* m₁₂ = 2s₁, then the m_{i,i+1} follow successively. The triangle is determined by its three pairwise
  sums. All values are positive, so M is connected and a Hamiltonian cycle exists. I checked this; the paper does not
  need it.
- *Claim (Euler trails).* All three cases check out, including the degenerate choices z = x, A₁ = ∅ and B₁ = ∅.
- *Realisation.* A reversal strictly between two positions p, q (other than (0, n)) uses twins x ≠ y, so Fact B applies.
  The class sequence of the new cycle is the reversed subtrail.
- *Twin swap.* The |V| = 1 case is handled. |U| ≥ 1 holds automatically, since classes are independent. ✓

**Lemma 3.** All move positions check out:
- same point, other direction: target at position h;
- c ≠ a: positions |A|+3 and then |B|+4;
- c = b: positions h+1 and then 3.

The run count gives ≤ h−d+1 runs, hence ≥ 2d−h−1 ≥ 3 eligible edges. Fact A in H gives ≥ 5 crossings with distinct
deleted edges. Lifting commutes with the backbite whenever the edge holding v is not the deleted one.

Steps 1–5 of "every path reaches 𝒦":
- Fact A in G gives ≥ 4 crossings.
- Fact A in H from the b-end leaves v untouched.
- d > h/2 forces two consecutive neighbours of v on D.
- D_xy − g is a lift.

Also h ≥ 6 is implied by δ(H) ≥ h/2+2. ✓ (This matches the Lean formalization.)

**§4 Hoeffding.** The lower tail for sampling without replacement, e^{−2u²/q}, is Hoeffding 1963 §6 (Thm 4 together
with Thm 1). ✓

**§4 Erdős.** ex(N, K^{(k)}(L,…,L)) = o(N^k) [Erdős 1964]. The reduction from ordered tuples works: in a k-partite
k-graph on k copies of [n], each part of a copy of K^{(k)}(L,…,L) lies inside one copy, otherwise two edges with the same
other k−1 vertices would use different sets of copies. Distinct coordinates then give disjoint D_i (this needs L ≥ 1). ✓

**Lemma 4.**
- (1/2+16α)(k−1) − (1/2+15α)k = αk − 1/2 − 16α ≥ 0 for k ≥ 1/α and α ≤ 1/32.
- The Hoeffding exponents are 18α²k and 32α²k. Markov gives the second condition. (n)_k ≥ n^k/2 for large n.
- Pigeonhole gives c = 2^{−C(k,2)}/4.
- T_k ⊆ F: 2δ(F) > k gives a common neighbour. F−{b,c} has minimum degree ≥ (k−2)/2 because 12αk ≥ 1, and Dirac applies.
- Sizes: (t+1)/(t+k) ≥ 1−α because αt ≥ k. Then (1/2+12α)(1−α) ≥ 1/2+8α and (1/2+10α)(1−α) ≥ 1/2+8α.
- π_x > 2α/(1/2+12α) ≥ 2α for α ≤ 1/24. Σπ_x ≤ α²n because every transversal is good.
- Quantifier order: k(α), then t(k, α, s\*), then L = t+k, then Erdős's n₁(k, L, c). ✓

**§5.**
- α = γ/16 ≤ 1/32. s\* exists because the series is decreasing in s. |B| ≤ αn/2 and s ≤ αn/2.
- d_U(x) ≥ (1/2+15α)n; the paper states the weaker 14α.
- (1) at j = 0: 8αs ≥ 6.
- The conditional samples have size j−1 or j. For the empty sample (j = 1, x = u₁), we need 8αs ≥ 2.5.
- Slack: 8αs + 14αj − 3 ≥ 4α(s+j). Hoeffding with q ≤ j gives ≤ e^{−32α²(s+j)}.
- The union bound has s + (j+1) events for each j ≥ 1.
- (1) is exactly the hypothesis of Lemma 3 for H_j → H_{j+1}.
- Adding B: (1/2+15α)n ≥ |A|/2 + 2 for n ≥ 2/(15α). ✓

**Remark 1.** k = Θ(γ^{−2}log(1/γ)) and L = Θ(k/α). Erdős needs n ≳ c^{−L^{k−1}}, so the bound is
log log n₀ = O(γ^{−2}log²(1/γ)). ✓ *As an upper bound.* See M1.

**Novelty check.** For γ < 1/6, G = K_{a,a,n−2a} with a = ⌈n/3⌉+1 has δ ≥ (1/2+γ)n for large n. But α(G) = a > ⌈n/3⌉,
so it has no spanning P_n². Hence Theorem 1 is not implied by [K]. ✓

**Numbered issues.**

| # | Severity | Location | Issue | Fix |
|---|---|---|---|---|
| M1 | MINOR | email; Remark 1 is fine | "n₀(γ) is doubly exponential": only the *bound* is. | "our bound on n₀(γ) is doubly exponential" |
| M2 | MINOR | email; §6.1 abstract bullet | "exhaustive computer search": R(G) is computed directly only for 1,080 + 281 graphs (plus n≤9). The rest relies on [K, Thm 1.1] or on Lemma 1 with computer-verified forcing. All statements are correct; the wording overstates. | describe it as computer-assisted |
| M3 | MINOR | §6.1 | "cross-checked against brute force on 400 random graphs": this was n=8 (`data/n12_d6_summary.txt`, last line), not n=12 | state n=8 (or cite this audit's exhaustive n=12 rerun) |
| M4 | MINOR | §6.4 | "random sample of 18,031 graphs" is geng res/mod slices 0,5,…,35 of 400 (`data/fixed_endpoint_summary.txt`) | "deterministic sample" |
| C1 | COSMETIC | §6.1 | d₁₃ is never needed at n=12: 495,145,864 graphs contain P₁₂², and the remaining 223,176 contain the ladder | may simplify |
| C2 | COSMETIC | Remark 2 | [KPS] proves irreducibility of the chain with switches of size ≤ 10 for δ ≥ n/2+7 | add "with switches of size ≤ 10" |
| C3 | COSMETIC | header | "Version 1.1", but §6.4 has the post-1.1 n=11 sample | bump to 1.2 or note it |
| C4 | COSMETIC | §6.4 | the property also fails at n=5, δ=2 (2 graphs); n=8, δ=3 has 136 failures per VERIFICATION.md (I did not rerun n=8, δ=3) | optional |
| C5 | COSMETIC | Lean | `RConnected` = `Preconnected` (an empty R counts as connected). lemma3's conclusion therefore omits nonemptiness, which is trivial by Dirac. Already disclosed | none needed |
| C6 | COSMETIC | §1 | "The square of a Hamiltonian path is forcing" for all n is derived from [K]'s proof without details. It is not used by Theorem 1, and I verified it computationally for n ≤ 12 | optional |
| C7 | COSMETIC | [FK] reference | the content of the Fan–Kierstead theorem is right; I did not verify the volume and page numbers (JCTB 67 (1996) 167–182) | check bibliographic data |

I found no CRITICAL issue.

### 3. Recomputation (own code)

Code:
- `code/force.c` is a reverse BFS over all n! permutations, using bitsets and OpenMP. Predecessors of Q under a
  J-adding front backbite are rev(q₁..q_j)q_{j+1}… for every j ≥ 2 with q_jq_{j+1} ∈ J; the back end is symmetric.
- `code/rg.c` counts Hamiltonian paths by bitmask DP, then runs BFS from one path in R(G) (canonical modulo reversal)
  or in R_b (b fixed at the end, front rotations only). Connected iff reached = count. A `comp` mode enumerates all
  components.
- `code/contain.c` is a backtracking spanning-subgraph test. I checked it against a brute force over all 8! maps for
  all 2,590 graphs with n=8, δ≥3 (identical output).

| Check | Result | Paper |
|---|---|---|
| geng counts n=10 δ≥5 / n=11 δ≥6 / n=12 δ≥6 | 108,376 / 868,311 / 495,369,040 | ✓ |
| (a) n=10, δ≥5, **direct** R(G) for all graphs | 108,376 connected, 0 without a Hamiltonian path; 5,540,611,569 paths | ✓ |
| n=10 without spanning P₁₀² | 1,080 | ✓ |
| (b) n=11 without spanning P₁₁² | 281, all connected (direct) | ✓ |
| P_n² forcing (ii), n=4..12; R(P_n²) connected | holds | ✓ |
| n ≤ 9, δ ≥ ⌈n/2⌉, direct | n=2..9: 1,1,3,3,19,29,424,1165 (n=9 via δ≥3 run); all connected | ✓ |
| (c) R_b, n=3..9, δ ≥ ⌈n/2⌉, all b | 0 failures | ✓ |
| (c) R_b, n=10, δ≥5, all 108,376 graphs, all b | 0 failures, no empty R_b | ✓ |
| (c) R_b at δ=(n−1)/2 | n=3: 0; n=5: 2; **n=7: 9; n=9: 12**. All failures have δ exactly (n−1)/2 (the δ≥(n+1)/2 runs have 0) | ✓ |
| (d) C₁₀ + path 0,1,7,8,9,4,3,2,6,5 | 13 edges, δ=2, Hamiltonian, 22 paths, components **18, 4** | ✓ |
| (d) the 20 C₁₀-unreachable orderings | 20 (mod reversal), 1 isomorphism class (`I?_XIUOWG`), each 18+4 | ✓ |
| (e) forcing at n=12 (all 479,001,600 permutations) | ladder ✓, d₁₃ ✓, P₁₂² ✓ (12 BFS levels); R(J): 32, 321, 235 paths, connected | ✓ |
| (e) n=12 containment, **all** 495,369,040 graphs | P₁₂²: 495,145,864; ladder (no P₁₂²): 223,176; d₁₃ only: 0; none: **0** | ✓ |
| (e) n=12 direct R(G) | all 7,849 6-regular graphs (geng -d6 -D6) and all 116 graphs without spanning P₁₂² in geng slice 0/20000: connected (≈2.6·10⁹ paths) | (extra, consistent) |
| C_n forcing | n=4..9 ✓; n=10: 20, n=11: 264, n=12: 3,240 unreachable (mod reversal) | ✓ (n=12 not in paper) |
| 3×4 grid | not forcing: 48 unreachable orderings (mod reversal); the given ordering reaches exactly 4 orderings, none a grid path; R connected (62) | ✓ |
| prism n=8,10,12; ladder n=8,10; d₁₃ / cyclic d₁₃ n=8..12; 3×3 grid; J(1,2,3,3), J(1,2,4,4), J(1,3,4,4) | all forcing, R(J) connected | ✓ |
| n=9, δ≥3, direct | 84,245 graphs: 29 without a Hamiltonian path, the rest connected | ✓ |
| n=10, δ≥4 | 1,249,973 graphs; 961,693 contain P₁₀²; remaining 288,280: 12 without a Hamiltonian path, 288,268 connected (direct) | ✓ |
| Ore, n=3..9 | 1, 3, 5, 21, 68, 503, 4,942 graphs, all connected | ✓ |
| diam R(P_n²), n=4..18 | 3,3,5,6,7,8,10,11,12,14,15,16,18,19,21 | ✓ |
| §6.5: the 8 listed n=9 closure instances | each: uv a non-edge, d(u)+d(v)=10, R(G) has 2 components, R(G+uv) connected | ✓ (the claim "none for n ≤ 8" was **not** checked) |

Not checked: the n=11 fixed-endpoint sample (18,031); "R_b ≅ R(G^b) on 150 random graphs" (the argument is trivially
correct); the closure statements beyond the 8 instances. Like every computation here, all of the above relies on nauty
`geng` being correct.

Comparison with the repo (afterwards): every number agrees with `data/*.txt`, including the forcing BFS path counts in
`data/forcing_skeletons.txt` and the 288,268 + 12 split at n=10, δ≥4.

### 4. Lean

- The build (kz-setup, 21:06–21:10) printed "Build completed successfully (18315 jobs)". Mathlib v4.37.0-rc1 came from
  the cache.
- The journal shows no axioms output, so I ran `lake env lean KazaziLean/Axioms.lean` myself (`logs/lean_axioms.log`).
  All 28 listed theorems (lemma3, lemma1, factA, factB, crossings_bounds, crossing_front, hamiltonian_not_sufficient,
  exG_not_RConnected, …) depend only on `[propext, Classical.choice, Quot.sound]`.
- Searching for `sorry`, `admit`, `native_decide`, `implemented_by`, `axiom`, `unsafe` and `extern` in the committed
  files finds nothing. The only `set_option`s are linter options and one `quotPrecheck false` for notation, which is
  harmless.

Statement fidelity:
- **Definitions.** `bbFront l j = (take j).reverse ++ drop j` with 2 ≤ j and `Adj l[0] l[j]` is exactly bb(w₁,w_{j+1})
  with k = j+1 ≥ 3. `bbBack` with j+2 < n is the mirror image. The quotient by reversal and `StepRep`, which quantifies
  over both orientations, match R(G).
- **Lemma 3.** `h+4 ≤ 2·deg_H(x)` for all x and `h+4 ≤ 2·|N(v)∖{v}|` are exactly δ(H) ≥ h/2+2 and d ≥ h/2+2, where
  H = G.induce {v}ᶜ. The hypothesis `RConnected H` (Preconnected) is no stronger than the paper's. The conclusion is
  Preconnected (C5). No hidden weakening.
- **Lemma 1 / forcing.** `IsForcing` is RConnected J together with: every ordering reaches a J-path under `BBStep J`,
  which is exactly the J-adding backbites of K_n. `lemma1` takes `J ≤ G`. ✓
- **Fact A.** The degree-sum inequality without truncated subtraction, index bounds 1 ≤ i ∧ i+3 ≤ n (0-based), and the
  front backbite giving a cyclic path. The symmetric backbite is not stated separately (disclosed). ✓
- **Fact B.** The cycle is written as a cyclic path from a, with t = |mid|+2 ≥ 2; a ≠ b comes from Nodup. ✓
- **Example.** Lean proves Hamiltonicity and disconnectedness, not the 18/4 split (disclosed). I computed 18/4 above.

**Concurrent modification.** During the audit, another process committed `lean/KazaziLean/Thm1/*`, `Thm1Axioms.lean`
and `THM1_PLAN.md` (commits f32b77f…77f1bf1, 21:27–21:43). This is a work-in-progress Theorem 1 formalization; its
first commit says "(sorry)". The files above (Defs, Lemmas, Forcing, FactA, Lemma3*, Example) are unchanged since
61cc337. I did not audit the Thm1 files, and the build/axioms results above refer to the 61cc337 files.

### 5. Email draft, sentence by sentence

1. *"every graph G on n ≥ n₀ vertices with minimum degree at least (1/2+γ)n has a connected R(G)"*: correct, provided
   the sentence says "for every γ > 0 there is n₀(γ)". (E3)
2. *"Together with your constructions near n/2, this places the threshold at (1/2+o(1))n"*: correct. His Thm 7.1 gives
   δ = ⌊n/2⌋−3 with R disconnected, so the threshold lies in (n/2 − 3, n/2 + o(n)].
3. *"The key new ingredient is a vertex-extension lemma … fully formalized in Lean 4 (standard axioms only)"*: correct
   (Lemma 3; axioms verified). *"The main theorem itself is a written proof"*: correct; the in-progress Thm1 Lean files
   contain `sorry`. *"n₀(γ) is doubly exponential"*: **imprecise**, only our bound is (E1/M1).
4. *"An exhaustive computer search confirms Conjecture 7.8 for all n ≤ 12"*: the conclusion is correct and was
   independently re-verified here, but "exhaustive computer search" overstates the method (E2/M2).
5. *"Hamiltonicity alone is not enough: there is a counterexample on 10 vertices"*: correct (δ=2; 18+4). Optionally
   mention that it has δ=2 and that his examples are all non-Hamiltonian.
6. *"a stronger 'fixed-endpoint' conjecture … holds for n ≤ 10 and fails just below n/2"*: correct. All graphs with
   n ≤ 10 and δ ≥ n/2 pass; at δ = (n−1)/2 it fails (n=5: 2, n=7: 9, n=9: 12 graphs).
