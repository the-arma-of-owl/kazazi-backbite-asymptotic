# Saldırı B: Estereg sertifika yönteminin sabit uçlu (anchored) sanıya uyarlanması

## Türkçe özet (durum: ÇALIŞIYOR — 30 Kas 2026 02:15)

**Hedef.** FE: δ(G) ≥ n/2 ⇒ her b için R_b(G) bağlantılı. Yöntem: Estereg'in (github.com/Estereg/math-results,
kazazi-backbite-conjecture/) Sanı 7.8 için verdiği bilgisayar destekli kanıtın sabit uçlu sürümü.

**Çalışan kısım (KANITLANDI, kağıt üstünde; Estereg'in iskeleti):**
- Kenar silme tümevarımı sabit uçlu da çalışıyor: "sabit uçlu çıkışlar" (b-ucunu oynatmayan exit'ler, c ≤ n−1),
  sabit uçlu Lemma 3 (çıkış her zaman var; hatta d(u)+d(v) ≥ n yetiyor), sabit uçlu Önerme 4, taban R_b(K_n).
- **δ ≥ n/2 sınıfı için FE ⟺ (L4^b)**: "b'de biten, en çok 4 kenarda farklı iki Hamilton yolu R_b-bağlantılı".
  (L1^b) her grafta doğru (tek ön backbite).
- review2'deki not: "fixed-end statement would imply the (n−1)/2 version": FE(n+1), G'ye evrensel bir z ekleyip
  z'yi uç sabitleyince R(G)'nin bağlantılılığını verir, yani FE ⇒ Sanı 7.8'in δ ≥ (n−1)/2 hâli. Onların
  Lemma 1'i (c = c′ için 2d(c) ≥ n) bu eşikte çöktüğü için yöntemleri bunu doğrudan veremez.

**Kırılan kısım (hesapla gösterildi):** Kendi sabit uçlu sertifika üretecimi yazdım (Python; Estereg'in hesabının
bağımsız yeniden yazımı: dünyalar, Lemma-1 bölmeleri, makro yapraklar; sadece ön hamle, rotasyon yok). Ek olarak
yeni bir kural ekledim: **ortak son ek üzerinde tümevarım (SI)**.
- Seviye 2 (L2^b) saf dünyalar: 34 dünyanın 25'i kanıtlandı; 9'u split derinliği 3'e çıksa da kapanmıyor.
- Sabit uçlu Key Lemma dünyaları: 2050 dünya; derinlik ≤1'de 914 kapandı, 1136 açık.
- Teşhis: Estereg'in kanıtında her şeyi kurtaran adım "uçlar komşuysa çevre üzerinde döndür" (F2). Sabit uçta bu
  yok: bilgi hep **ön uçla** ilgili ve her hamle yeni, hakkında bilgi olmayan bir ön uç üretiyor. Bulunan
  açık dünyalar birbirine bağımlı (2-opt ⇒ çift ters çevirme ⇒ ...), döngüsel bir gerileme var.
- Ama somut modellerde (rastgele minimal Dirac grafları, n ≤ 15) X→X' için gereken "kırılan X-kenarı" sayısı
  κ ≤ 4. Yani sınırlı yerel bir kanıt **olabilir**; Lemma-1 bölmeleri doğru noktaları isimlendiremiyor.

**Motorun doğrulanması (önemli):** Aynı motoru "sabitsiz" (Estereg'in) ortamına çevirdim (iki uçta hamle +
döndürme). Estereg'in sayılarını **birebir** üretti: (L2) 65 saf dünya → 57 bölmesiz, 7 derinlik-1, 1 derinlik-2;
(L3) 1014 → 971 / 39 / 4. Yani sabit uçlu başarısızlıklar motor hatası değil, ortamın kendisinden.

**Yeni bulgu:** Lemma 1'i sabit uçlu olmayan sıralamalara (b ortada; geçerli yolların döngüsel kaydırmaları)
uygulamak işe yarıyor: dünya 12 (ön uç segmentli komşu yer değiştirme) derinlik 2'de kanıtlandı. Kalan 8 seviye-2
dünyası (2-opt, çift ters çevirme, blok takası; hepsi "ön uç bilgisiz" türünden) derinlik 3'te deneniyor.

**R_b uzaklıkları:** kenar-uzaklığı 2 olan (ortak son eki yalnız b olan) çiftler arasındaki en büyük R_b uzaklığı
n = 8, 10, 11, 12'de 7–8 (sabitsiz kontrol: n = 6, 7, 8'de 4, 5, 5). Büyüme görünmüyor: "sınırsız uzaklık"
türünden bir engel yok.

**Güncel (00:30):** Hızlandırılmış prover (çocuklar tembel üretiliyor, boş bölmeler atlanıyor) + kaydırılmış
sıralamalar + derinlik 3 ile dünya 17 (sabit uçlu "çift ters çevirme") de **kanıtlandı** (25 bölme, 347 yaprak).
Seviye-2'de 34 dünyanın 27'si için sertifika var; **bağımsız denetleyicim** (verify_cert.py, anch.py'yi
kullanmıyor) hepsini kabul etti; mutasyon testlerinin hepsini reddetti (çocuk silme 25/25, c↔c′ 9/9, zincir
kesme 23/23). Kalan 7 dünya (2-opt ve blok takası türleri) derinlik 4'te deneniyor.

**Yeni indirgeme (KANITLANDI, kağıt üstünde):** b'ye bütün kenarları ekleyip sonra teker teker silmek:
FE(n) ⟺ [Kazazi 7.8, n−1 tepeli H için δ(H) ≥ ⌈n/2⌉−1] ∧ [sadece e ∋ b olan sabit uçlu Key Lemma (KL_b)].
n tekse ilk koşul Estereg'in teoremi. Yani **KL_b sertifikaları (354 dünya) ⇒ tek n için FE**; çift n için
FE ⟺ Kazazi'nin (m−1)/2 sürümü (m = n−1 tek). KL_b dünyaları derinlik 3'te deneniyor (ilk 75: hepsi kapandı).

**01:25 (çökme sonrası):** 01:00 civarı süreç öldü; dosyalar sağlam. Kaybolan Python koşuları yerine
C'de yazdığım aynı-anlambilimli prover (code/c/cprove.c) kullanılıyor: ~100 kat hızlı; ürettiği sertifikaları
bağımsız Python denetleyicisi kabul ediyor (seviye-2'den 20 kök, KL_b'den 80 kök). Ara sonuçlar:
- Seviye 2: 34 dünyanın 27'si kanıtlı (doğrulanmış). Dünya 16 (ön ucu segment olan 2-opt) derinlik 4'te çıkmadı;
  parçaları: P1 (U = 2 nokta) derinlik 3'te kanıtlandı; U içinde segment olan W2 açık.
- KL_b: ilk 80 dünya derinlik ≤ 3'te kanıtlandı ve doğrulandı; derinlik 3'te bazıları (ör. #114) açık.
- Şimdi `systemd-run` ile 4 iş: kz-atkB-klb (KL_b, derinlik 4), kz-atkB-L2c (seviye 2, derinlik 6, SI),
  kz-atkB-kl0/kl1 (tam sabit uçlu KL, 2050 dünya, derinlik 3).

**01:15 — engelin çekirdeği bulundu (W2N).** Üç yolun (seviye-2 hiyerarşisi, KL_b, tam KL) hepsi aynı dünyada
takılıyor: **W2N** = sabit uçlu 2-opt, ön blok U = (s, A, u) içinde segment A var:
X = (s, A, u, m1, M, m2, b), X′ = (s, A, u, m2, M^R, m1, b), u ~ m2, m1 ~ b, s ≁ b. (KL_b dünyası #114 tam olarak
budur; seviye-2 dünyası 16 buna indirgeniyor.) C-prover, en üst bölmede **bütün** sıralamaları (987 840 aday)
denese bile derinlik ≤ 3'te türetme bulamadı. Teşhis: en iyi bölmelerin hepsinde kapanmayan çocuklar, W2N'nin
A'sının bir tepesi daha adlandırılmış hâli (W(k) → W(k+1) gerilemesi): Lemma 1'in bir şıkkı zaten bilinen bir
yol kenarıyla sağlandığı için bölme bilgi vermiyor. Sebep: X − b ile X′ − b, G − b içinde **tek bir arka-uç
backbite** ile ilişkili; sabit uçta bunu ancak "ön uç b'ye komşu" bir yol bulup (Pósa) taklit edebiliyoruz; bu
küresel bir olgu, Lemma 1'in yerel bilgisiyle sonlu adımda yakalanmıyor. Estereg'de bunu (F2) döndürme
(uçlar komşuysa her tepe uca gelir) yerel olarak çözüyor.

**01:30 — W2N'den kaçış: çıkış kümesini daraltmak.** Önerme 4'te S(P) olarak *bütün* çıkışlar yerine
"c ≥ 1 olan çıkışlar" alınabilir (e = ub için her P'de böyle bir çıkış var: sayma, I ∪ I′ ⊆ [1, n−2]).
Gereken KL_b dünyaları: (c1, c2 ≥ 1) ve (j = 2, biri 0 öbürü ≥ 1). 354 dünyadan **302'si** gerekli;
W2N (#114) ve diğer E_0–E_0 eşleşmeleri **gerekmiyor** (KANITLANDI: şema Önerme 4'ü aynen veriyor).
Derinlik-3 koşusunda şu ana kadarki 7 başarısızlığın 5'i gereksiz kümede; kalan 2 gerekli dünya (#90 = |A| = 3
olan çift ters çevirme, #139 bir seviye-3 deseni) daha derin aranacak.

**01:40 — kanonik çıkış şeması (KANITLANDI).** S(P) = {E_{c*}(P)}, c* = P'nin c ≥ 1 olan **en büyük** çıkış
indisi. Eğer c* ≥ j (hamlenin hedefi p_j) ise P′'nün de en büyük çıkışı c*'dır ve E_{c*}(P) → E_{c*}(P′) tek
bir ön backbite'tır (hedef p_j). Böylece K2 tamamen düşüyor; gereken KL_b dünyaları: j ≥ 3 için 1 ≤ c1, c2 ≤ j−1
ve j = 2 için {0, c}. **156 dünya.** Derinlik-3'te şimdilik gereken kümede açık kalanlar: #90 (|A| = 3 olan çift
ters çevirme), #139, #141, #174 (blok takası), #175 — hepsi "bilgisiz ön blok" türünden; derinlik 5 ve en üstte
tüm sıralamalar deneniyor.
**Uçtan uca tekrar (replay):** sertifikalar rastgele Dirac graflarında (n = 6–10) 530 somut konfigürasyonda
yürütüldü: her bölmede eşleşen çocuk bulundu, her yaprak adımı gerçek bir ön backbite (1399 hamle); hata 0.

**02:15 — engelin temiz hâli: "sabit uçlu döndürme" = Döngü Lemması (CL).** G Dirac, C, G − b'nin bir Hamilton
çevresi; b'nin her komşusu x için F_x = (C'yi x⁺'dan başlayıp x'te bitir, sonra b). **CL: bütün F_x'ler aynı
R_b-bileşeninde.** Estereg'deki (F2) döndürme bunun sabitsiz hâli ve orada önemsiz (çevre boyunca n−1 backbite).
- KANITLANDI: CL ⟺ sabit uçlu blok takası (bütün örnekleri) ⟺ sabit uçlu çift ters çevirme. Yani Estereg'in
  (L2) için Lemma 1 gerektiren üç deseninden ikisi tam olarak CL.
- "3 hamlelik" basit bağlantılar (ardışık komşular, x⁺~y⁺, x⁻~y⁻) n ≤ 9'da her zaman yetiyor (n = 9: 1,9 milyon
  (G,b,C)), ama **n = 10'da yetmiyor**: 5-düzenli IZVYTEVio, b = 2, C = (0,7,9,6,4,1,3,5,8); b'nin komşuları iki
  koşuya ({0,7,9}, {1,3}) bölünüyor ve bunlar ancak çevreyi terk eden ≥ 6 hamlelik yollarla birleşiyor.
  Yani CL özünde küresel (Pósa türü) bir önerme — sınırlı yerel sertifikanın tam takıldığı yer.
- Deney: CL'yi aksiyom (yeni yaprak kuralı Rot_b) olarak eklersem, derinlik-3'te açık kalan 24 gerekli KL_b
  dünyasının 11'i derinlik ≤ 2'de kapanıyor (bağımsız denetleyici kabul etti; Rot_b olmadan reddediyor).
  Tüm 156 gerekli dünya Rot_b ile koşuyor.

(Bu bölüm her saat güncellenecek.)

---

# English details (work in progress; statements labelled PROVED / VERIFIED-COMPUTATIONALLY / CONJECTURED)

## 1. Estereg's proof (summary; all credit to Estereg/math-results, kazazi-backbite-conjecture)
- **Lemma 1** (crossing lemma; credited by them to Flandrin–Li–Shu 2007): δ(F) ≥ n/2, any ordering y_1..y_n of V(F),
  any c, c' (c = c' allowed): c ~ y_1, or c' ~ y_n, or ∃ i: c ~ y_{i+1} and c' ~ y_i. Only d(c)+d(c') ≥ n is used;
  for c = c' this is 2d(c) ≥ n. This is the ONLY place where δ ≥ n/2 enters (also through Lemma 3).
- **Induction on non-edges** from K_n. F with δ ≥ n/2, u ≁ v, J = F + uv, 𝒫_e = Ham paths of J through e = uv.
  **Exits** E_c(P): with e at positions (m, m+1) of P, reverse the block between e and boundary c (two-sided
  adjacency conditions); they are Ham paths of F. **Lemma 3**: exits exist (Lemma 1 for (v, u)).
- **Key Lemma**: for P ∈ 𝒫_e and a backbite P → P' at p_1 with target p_j (j ≠ m+1; j = 2 means P' = P), every
  exit of P is ≈_F every exit of P'. ⇒ (K1) for backbites at either end (mirror), (K2) all exits of one P are ≈.
  ⇒ **Prop. 4**: a walk in R(J) between paths of F lifts to R(F) (replace each path through e by its exit set).
- **Finite reduction**: the configuration (n, m, j, c1, c2) only matters through positions; the marked boundaries cut
  P into ≤ 5 pieces → 84 classes × shapes → 3304 "worlds" (items: named points and unnamed segments; facts E, N;
  claim X ≈ X' in every model). Each world has a derivation: leaves = chains of backbites at both ends and
  rotations (F2: if the ends are adjacent, all rotations are ≈); splits = Lemma 1 for an ordering Y and (c, c').
  Depth ≤ 3. Checked by two Python checkers and in Lean.
- **Second proof** (research-k3): (L_k): paths at edge distance ≤ k are ≈. Theorem A: Key Lemma ⇐ (L3) (finite
  table); Theorem C: (L1) ⇒ (L2) ⇒ (L3) with 69 splits in the macro calculus M_k (leaf = chain of valid arrangements
  with junction distance ≤ k). Remark (review2): for δ ≥ n/2 the conjecture is equivalent to (L4).

## 2. Which ingredients survive with a fixed endpoint b
| ingredient | anchored version | status |
|---|---|---|
| R(K_n) connected | R_b(K_n) connected (longest common suffix; prefix reversals = pancake flips) | PROVED |
| exits | anchored exits: all exits except c = n (b-last orientation) | — |
| Lemma 3 | anchored exits exist if d(u)+d(v) ≥ n: if y ≁ p_1 then I (|I| = d(y)) and I' (|I'| ≥ d(x)−1) lie in [1,n−1]∖{m} (n−2 elements) | PROVED; VERIFIED all connected graphs n ≤ 8 |
| backbite removing e | at the front it gives E_0(P), an anchored exit | PROVED |
| (K2) from Key Lemma | j = 2 if m ≥ 2; if m = 1 any front move (p_1 has an F-neighbour at position ≥ 3) | PROVED |
| Prop. 4, induction | unchanged (only front moves) | PROVED |
| (F2) rotation | **lost** (rotating moves b); only "front ~ b ⇒ prefix reversal" | — |
| back-end backbites, mirror principle | **lost** | — |
| Lemma 1 splits | still valid for any ordering Y (also Y with b in the middle) | PROVED |
| d(X,X') ≤ 4 for KL exits | unchanged | PROVED |
- **(L4^b)**: Ham paths X, X' ending at b with |E(X)∖E(X')| ≤ 4 are R_b-connected. **For the class δ ≥ n/2:
  FE ⟺ (L4^b) for all graphs and all b** (PROVED: ⇐ via anchored Key Lemma + Prop. 4 + induction).
  **(L1^b) holds in every graph** (PROVED: the only Ham paths ending at b at distance 1 from X are single front
  backbites of X).
- **review2's remark** ("agentB's fixed-end statement would imply the (n−1)/2 version"): adding a universal vertex z
  to G and fixing it as the end gives R_z(G+z) ≅ oriented R(G) (target z = reversal). So FE(n+1) ⇒ Conjecture 7.8
  for δ(G) ≥ (n−1)/2 (n odd), where their Lemma 1 fails (degree sum n−1). PROVED.
- **New reduction R1 (PROVED).** Let KL_b(n) = anchored Key Lemma restricted to non-edges e = ub (m = n−1).
  Then **FE(n) ⟺ [7.8 for all H on n−1 vertices with δ(H) ≥ ⌈n/2⌉−1] ∧ KL_b(n)**.
  Proof: G^+ = G + all edges at b has R_b(G^+) ≅ oriented R(G−b); delete the added edges at b one by one with the
  anchored Prop. 4 (every intermediate graph contains G, so is Dirac). Converse: G = H + universal b.
  For n odd the first condition is Estereg's theorem (|H| even, δ(H) ≥ |H|/2). For n even it is Conjecture 7.8 at
  δ ≥ (m−1)/2, m = n−1 odd — exactly the case review2 calls open.

## 2b. Exit schemes (PROVED)
Prop. 4 only needs, for each P ∈ 𝒫_e, a NON-EMPTY set S(P) of F-paths ending at b such that (i) S(P) lies in
one R_b(F)-component, (ii) S(P) and S(P') meet a common component for every front move P → P' keeping e, (iii)
E_0(P) (the result of the backbite that removes e) lies in the component of S(P).
For e = ub (KL_b) take **S(P) = {E_c(P) : c ≥ 1 an anchored exit}**. Non-empty: if b ~ p_1 then
I = {i ≤ n−2 : b ~ p_{i+1}} has d(b)−1 elements and I' = {i ≤ n−2 : u ~ p_i} has d(u) elements (u ≁ b), so
|I|+|I'| ≥ n−1 > n−2 and I ∩ I' ≠ ∅; if b ≁ p_1 the count is ≥ n. Hence KL_b needs only the worlds with
(c1 ≥ 1, c2 ≥ 1) or (j = 2 and {c1, c2} = {0, c ≥ 1}): **302 of the 354 KL_b worlds**. In particular all pairs
(E_0(P), E_0(P')) with j ≥ 3 — among them W2N, see §5 — are not needed.
(For general e the analogous count gives only |I|+|I'| ≥ n−2, so the scheme needs care there.)
**Canonical scheme (PROVED).** Take S(P) = {E_{c*}(P)} with c*(P) the largest anchored exit index ≥ 1. For a front
move P → P' with target p_j (3 ≤ j ≤ n−1): positions ≥ j are unchanged, so for c ≥ j the exit conditions of P
and P' at c coincide; hence if c*(P) ≥ j then c*(P') = c*(P) and E_{c*}(P) → E_{c*}(P') is one front backbite
(p_1 ~ p_j, the prefix p_1..p_j is intact in E_{c*}(P)). Otherwise c*(P), c*(P') ∈ [1, j−1]. So KL_b needs only
K1: j ≥ 3, 1 ≤ c1, c2 ≤ j−1 (c2 indexed in P'); K0: j = 2, {c1, c2} = {0, c ≥ 1}. **156 of the 354 worlds.**

## 3. Anchored calculus (own implementation; credit Estereg for the calculus)
Code: `code/anch.py` (worlds, refinement, Lemma-1 cases, valid anchored arrangements, leaves), `code/prover.py`
(search), `code/worldgen.py` (pure worlds), `code/klgen.py` (anchored KL worlds), `code/klb.py` (KL_b worlds),
`code/verify_cert.py` (independent checker, imports nothing from the prover).
- arrangement = signed permutation of the items ending with the anchor item forward; valid if every junction is a
  known port pair; leaf of level k = chain with junction distance ≤ k (k = 1: single front backbites).
- **Validation of the engine**: switched to the unanchored setting (both ends + rotation via junction distance ≤ 1 up
  to reversal) it reproduces Estereg's counts exactly: (L2) 65 worlds → 57 / 7 / 1 at depth 0 / 1 / 2;
  (L3) 1014 → 971 / 39 / 4.
- **New rules** (both PROVED sound):
  - SI (suffix induction): inside a level-k derivation, a step of distance ≤ k is allowed when, in every model, the
    common suffix of the two arrangements is strictly shorter than the root pair's (strong induction on μ = common
    suffix length). Implemented via T0 = parts of the root common suffix: T'∖T0 only points, |T'∖T0| < |T0∖T'|,
    preceding items distinct.
  - finite leaf: a world with only points and r ≤ 12 is true by FE(r) (our exhaustive computation n ≤ 12).
  - Lemma-1 orderings Y: besides arrangements reachable from X or X', all cyclic shifts of them (b in the middle).
    This was the decisive change: e.g. world 12 and world 17 (anchored double reversal) became derivable.

## 4. Tests (labels)
- Lemma 3_b (anchored exits exist when d(u)+d(v) ≥ n): VERIFIED for all connected graphs n ≤ 8, all such pairs, all
  P (12.1·10⁶ paths at n = 8). PROVED.
- (L1^b) in every graph: VERIFIED for all connected graphs n ≤ 7 (352 834 pairs at n = 7). PROVED.
- Anchored Key Lemma at vertex level (exits exist, are F-paths ending at b, and lie in one R_b(F)-component):
  VERIFIED for all Dirac graphs n ≤ 8, all non-edges (1.8·10⁸ configurations at n = 8) and separately for e ∋ b.
  n = 9: all 1165 Dirac graphs, e ∋ b: 1.27·10⁹ configurations; all non-edges: 8.2·10⁹ configurations; no failure. Note: for n ≤ 12 this is implied by FE(n); the test checks the definitions.
- Engine validation (unanchored mode): reproduces Estereg's (L2) and (L3) statistics exactly.
- Independent checker `verify_cert.py`: accepts all produced certificates so far; rejects all mutations
  (dropped child 25/25, c ↔ c' 9/9, shortened chain 23/23, wrong level 1/1).
- R_b-distances (edge-distance-2 pairs with common suffix {b}): max 7–8 for n = 8–12 (sampled); κ (number of
  X-edges that must be broken) ≤ 4 in all random/adversarial models tried (n ≤ 15). So there is no
  "unbounded distance" obstruction; the obstruction is in the case analysis.

## 5. The obstruction W2N (computational, with a structural explanation)
W2N: X = (s, A, u, m1, M, m2, b), X' = (s, A, u, m2, M^R, m1, b) (A, M segments), u ~ m2, m1 ~ b, s ≁ b.
It is KL_b world #114 (configuration n = 7, m = 6, j = 4, c1 = c2 = 0) and level-2 world 16 reduces to it.
- No derivation of split depth ≤ 3 in the anchored calculus, even when the top split ranges over ALL 987 840
  (ordering, c, c') triples (C prover, `logs/w2n_top_d3.log`).
- Diagnosis (`logs/diag_w2n_*.log`): the splits whose children all close are exactly those in which one Lemma-1
  disjunct is a known path edge (e.g. Y = (s,u,m1,M,m2,b,A^R), c = last of Y = successor a of s, c' = s:
  "a ~ s"). Such a split gives no information; its only open children are W2N with one more vertex of A named.
  This is a regress W(k) → W(k+1). Every non-vacuous split leaves ≥ 6 open children.
- With the prefix fully named, W2N(0) (U = (s,u)) closes at depth 3; W2N(1) is being tried at depth 4.
- Why: X − b and X' − b differ by ONE back backbite in G − b (at m2, target u). In R_b(G) it can only be
  simulated through a path whose front is adjacent to b ("reverse, front move, reverse" = the 3-move pancake
  identity). Finding such a front is a Pósa-type global statement about the rotation class of the prefix
  U = (s, A, u); Lemma 1 gives one crossing at an uncontrolled position. In Estereg's calculus this is exactly
  what (F2) supplies locally: once the ends are adjacent, every vertex can be rotated to the end.
- Structural reason it must be hard: FE(n+1) ⇒ 7.8 at δ ≥ (n−1)/2 (universal anchor), where Lemma 1 fails.

