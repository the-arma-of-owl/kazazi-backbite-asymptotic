# Saldırı B: Estereg'in sertifika yönteminin sabit uçlu sanıya (FE) uyarlanması

## Türkçe özet (durum: 30 Kas 2026 08:35 — son)

**1. KD kanıtlandı — D'nin bağımsız denetiminden geçti ve yayımlandı** (`~/matematik/kazazi/yayin-main/kd/`,
commit 148715f; denetim `kd/audit/AUDIT.md`). Teorem: tek m ve δ(H) ≥ (m−1)/2 ise R(H) bağlı. Estereg'in
teoremiyle birlikte **her n için δ ≥ ⌊n/2⌋ yeter**. Yöntem: R(H) ⟺ R_b(H + evrensel b); b'ye dokunmadan K_n'den
kenar silme; sabit uçlu Key Lemma → 4486 sonlu dünya (n ≤ 19; ≤ 10 adlı tepe, ≤ 9 segment); 4486/4486 sertifika
bağımsız denetleyiciden geçti (sonlu yaprak yok, SI yok, derinlik ≤ 4). D'nin üç metin düzeltmesi
(p_{j−1} hep adlı; üreticinin kaydettiği olgular; Kural R'de "en az 3 öğe") benim kopyama da işlendi.

**2. Yeni doğrudan kontroller (bağımsız kaba kuvvet, `code/kdcheck/rconn.c`):** R(H) bağlı — m = 5 (11 graf),
m = 7 (150), m = 9 (15 471, δ ≥ 4); m = 11 projenin FE(12) hesabından Lemma 2.1 ile. **Eşik keskin:** m = 7,
δ = 2'de R(H) bağlı olmayan 2 graf var (graph6 `FCXf_`, `FCXkw`; 8 yol, 2 bileşen). **Çift n'de δ ≥ n/2 − 1:**
n = 6 (61 graf) ve n = 8 (2589 graf) için Hamilton yolu olan her grafta R bağlı — yani çift n'de eşik n/2 − 1
olabilir (açık; n = 10 örneklemi koşuyor).

**2b. KD-Ore — TAMAM (30 Kas 08:33):** σ₂(H) ≥ m − 1 ⇒ R(H) bağlı (her m; KD'yi ve Estereg'in Ore teoremini
kapsar). Aynı 4486 dünya; bölme kuralı Estereg'in Ore kuralı S_O (Lemma 1 yalnız farklı, komşuluğu bilinmeyen ya
da komşu olmayan c, c′ için; ek durum "c ~ c′"), artı tek bir dünyada bir kez kullanılan saf adlandırma kuralı N
(koordinatör onayladı; derece koşulu yok, Rule S'nin 0. adımı). Bağımsız denetleyici: `VERIFIED roots=4486`
(5033 Ore bölmesi, 1 adlandırma, 107 210 durum, 925 634 adım; sonlu yaprak yok), kapsama 4486/4486. Rastgele Ore
graflarında tekrar: 1920/1920 (240 grafın 199'u KD'nin dışında); mutasyonlar reddedildi; kaba kuvvet m ≤ 9.
`ore_release/certs/ore_certs.json.gz` sha256 = 702f3c138aa6f6d246a534b0e0f7049a604a37de42e88292fd1d4aac0ef3ee9a.
Yazı: `ORE_PROOF.md`; paket: `ore_release/`. D'nin Rule N dahil son denetimi bekleniyor.

**3. FE (sabit uçlu sanı) — engel belgelendi.** KD + Estereg + R1 + A'nın Γ(m) sonucu ⇒ **FE ⟺ her çift n için
KL_b(n)** (yalnız b'ye değen kenarlar için Key Lemma). KL_b 156 dünyaya iniyor: CL (Döngü Lemması) varsayılarak
**141/156**, CL'siz **107/156** sertifikalı (son ikisi bağımsız denetleyiciden geçti). Kalan 15: 2'si derinlik 4'te
başarısız (`data/klb_cl_miss_1.txt` dünya 0, 1: b ucunda üç blok ters çevirme A B C → C B A), 13'ü derinlik 4'te hiç
denenmedi (`data/q_klb_d4/`, çalıştırıcı `code/run_klb_queue.sh`, 6G); kullanıcı isteğiyle durduruldu. FE ⟹ CL,
yani her FE kanıtı CL'yi de kanıtlamak zorunda. CL, Estereg'in (F2) döndürmesinin sabit uçlu karşılığı;
hesap sisteminde türetilemiyor (blok değiş-tokuş ve çift ters çevirme dünyaları — CL'nin iki biçimi — derinlik
≤ 3'te kapanmıyor, derinlik 4 1,5 GB'ı aşıyor; mekanizma: boş bölme gerilemesi W(k) → W(k+1)); n = 10'da yerel hamlelerle CL'nin yetmediğine örnek var.
Temiz yeniden ifade (§6b): G' = G − b, S = N(b); FE ⟺ "en az bir ucu S'de olan Hamilton yollarında, karşı uç
S'deyken o uçta backbite" grafı bağlı. S = V(G') durumu tam olarak KD/Estereg.

**4. Sonlu sertifikayla FE kanıtı:** bugünkü kurallarla **mümkün görünmüyor**. Eksik tek parça CL (küresel,
Pósa türü bir sabit-uç teoremi); yeni bir fikir gerekiyor. CL verilirse kalan iş 16 büyük dünyanın derinlik ≥ 4
araması (dünya başına dakikalar–saatler, 4–6 GB bellek; bazıları derinlik 4'te başarısız, derinlik 5 gerekebilir).

---

# English details
 (work in progress; statements labelled PROVED / VERIFIED-COMPUTATIONALLY / CONJECTURED)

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


## 6. The anchored rotation lemma (Cycle Lemma, CL) — the precise obstruction
**Statement (CONJECTURED in general; implied by FE, so VERIFIED for n ≤ 12).** G with δ ≥ n/2, b ∈ V, C a
Hamiltonian cycle of G − b. For x ∈ N(b) let F_x = (x⁺, x⁺⁺, …, x⁻, x, b) and B_x = (x⁻, …, x⁺, x, b).
CL: all F_x, B_x (x ∈ N(b)) lie in one component of R_b(G).
- F_x ≈ B_x always (front x⁺, target x: x⁺ ~ x is a cycle edge). PROVED.
- **CL ⟺ anchored block swap ⟺ anchored double reversal (all block lengths).** PROVED: the block swap
  (A, B, b) → (B, A, b) with last(B) ~ first(A), last(A) ~ b is exactly F_{last B} vs F_{last A} on the cycle
  (A, B); the double reversal (A, B, b) → (Aᴿ, Bᴿ, b) with first(A) ~ last(B), first(B) ~ b is F_{last B} vs
  B_{first B} on the same cycle. These are two of the three patterns that need Lemma 1 already in Estereg's (L2).
- Three explicit local connections: consecutive b-neighbours x, x⁺ (F_x → reversal = B_{x⁺}); x⁺ ~ y⁺
  (F_x → [x⁺→y⁺] → [y→b] = one backbite of F_y); x⁻ ~ y⁻ (mirror). Let H be the graph they define on N(b).
  VERIFIED: H connected for all Dirac graphs n ≤ 9 and all (b, C) tried (n = 9: 1 896 649 triples, ≤ 300
  cycles per (G,b)); **FALSE at n = 10**: 59 of 349 518 random triples, e.g. the 5-regular graph `IZVYTEVio`
  (graph6), b = 2, C = (0,7,9,6,4,1,3,5,8): N(b) on C forms runs {0,7,9} and {1,3}; F_0 and F_1 are at
  R_b-distance 6 and every shortest walk leaves the family of cycle-cuts of C (`logs/`, `code/cyclelemma_test.py`).
  So CL is not a consequence of a bounded set of local moves on the cycle: it is a Pósa-type global statement.
- In Estereg's calculus the unanchored analogue is (F2) rotation, a triviality. This is the single ingredient
  whose loss breaks the transfer.
- **Rot_b rule** (sound assuming CL): two valid anchored arrangements whose prefixes close into the same known
  cycle (equal up to rotation/reflection) are ≈. Implemented in `code/c/cprove.c` (env ROTB) and checked by
  `verify_cert.py ... rotb` (rejects these certificates without the flag).

## 6b. A clean reformulation of FE (PROVED) — the open problem in one line
Put G' = G − b (N = n − 1 vertices), S = N(b), T = V(G') ∖ S. Then |S| ≥ (N+1)/2, d_{G'}(v) ≥ (N−1)/2 on S and
d_{G'}(v) ≥ (N+1)/2 on T. A Hamiltonian path of G ending at b is a Hamiltonian path of G' with its b-side end in S,
a front backbite is a backbite at the free end, and the move with target b is a reversal (allowed when both ends
are in S). Hence, forgetting orientation:
**FE ⟺ for all such (G', S): the graph U(G', S) on Hamiltonian paths of G' with at least one end in S, where a
backbite at an end is allowed iff the other end lies in S, is connected.**
- S = V(G') gives U = R(G'): this is KD (N odd) and Estereg's theorem (N even). So FE is the common
  generalisation, and the whole difficulty is the restriction "the fixed end must lie in S".
- In this language CL says: for a Hamiltonian cycle C of G', the paths C − f (f ∈ E(C), f ∩ S ≠ ∅) lie in one
  component. C − f and C − f' are adjacent when f, f' share a vertex of S, so each maximal S-run of C gives one
  class; CL asks to join the runs, which no bounded set of moves on C does (n = 10 example in §6).
- Local fact (Lemma 1 with c = the T-end, c' = b): a path with ends t ∈ T, s ∈ S always has a backbite at t
  whose new end is in S (d(t) + |S| ≥ N + 1). So T-ends are never stuck, but the moves at the S-end are lost.

## 7. Conclusions
- FE(n) ⟺ 7.8(n−1, ⌈n/2⌉−1) ∧ KL_b(n) (R1); with KD (§7b) and Estereg: **FE(n) ⟺ KL_b(n)**.
  KL_b(n) ⟸ 156 worlds (canonical scheme).
- With Rot_b (CL assumed), 140 of the 156 worlds have certificates (139 at depth ≤ 3, 1 at depth 4; the other 16
  are being searched at depth 4). Without CL: 107/156 (depth-4 searches on the other 49 are running).
  Hence: **FE ⟸ CL + 16 worlds**, and FE ⟹ CL.
- Without CL the anchored calculus stalls; W2N (§5) is the smallest stuck world, the W(k) → W(k+1) regress is
  the mechanism, and CL is the missing statement that would break it.

## 7b. The universal-anchor case (coordinator's question; A's obstruction O1)
- **The KL_b route does not cover it.** R1 starts from R_b(G⁺) ≅ oriented R(G − b) (b universal), so for even n it
  *assumes* KD(n−1): R(H) connected for |H| = m odd, δ(H) ≥ (m−1)/2. Precisely: FE(n) ⟺ KD(n−1) ∧ KL_b(n) (n even).
  This is A's O1 seen from the edge-deletion side.
- **The general anchored KL does cover it.** For G = H + universal b, delete the edges of K_n ∖ G (none touches b);
  every intermediate F has b universal, so only the anchored KL for e ∌ b in universal-b models is needed. In these
  models: anchored exits exist (Lemma 3_b, degree sum in G ≥ n; note Estereg's own Lemma 3 also only needs n−1);
  CL holds trivially (every cycle vertex is a b-neighbour: F_x → reversal = B_{x⁺} → one move = F_{x⁺}), so the
  rotation rule Rot_b is sound with no hypothesis; and every port is adjacent to b (rule UNIVB). Lemma 1 itself
  degenerates: with b last in Y the case "c' ~ b" is always true; with b inside Y it becomes "crossing in H, or
  c' ~ y_{j−1}, or c ~ y_{j+1}" — the degree-sum-(m−1) regime where Estereg's crossing gives nothing.
- **Worlds:** `code/klu.py` = the KL worlds with e ∌ b, b named and known adjacent to all named points. 4486
  worlds (stable from n = 15 to n = 19; the reduction bound is n ≤ 19). Certificates for all of them ⇒ KD(m) for
  all odd m (PROVED implication: induction from K_n with the anchored Prop. 4).
- **Status (30 Nov 02:50): DONE.** All 4486 worlds certified (split depth ≤ 4; UNIVB + Rot_b, no finite leaves,
  no SI); `verify_cert.py ... univb nofinite` → VERIFIED roots=4486; coverage 4486/4486; regeneration with
  n ≤ 19 identical. (Correction: the generator also names p_{j−1}, the free end of the edge h = p_{j−1}p_j removed
  by the move, so ≤ 10 named vertices, ≤ 9 segments, bound n ≤ 19; the list is stable from n = 15.)
  **Theorem KD (computer-assisted): for odd m and δ(H) ≥ (m−1)/2, R(H) is connected.** With Estereg's theorem:
  δ(G) ≥ ⌊n/2⌋ suffices for every n. Write-up `KD_PROOF.md`, package `kd_release/`.
- Consequence for FE: FE(n) ⟺ KL_b(n) for every n (R1 + KD for even n, R1 + Estereg for odd n), and by A's
  Γ(m) it suffices to take n even.

## 7c. The third pattern: the anchored 2-opt is a second, CL-independent obstruction
With Rot_b (CL assumed), level-2 worlds 28 (double reversal) and 29 (block swap) close at depth 0, but world 16
(2-opt (U, M, b) → (U, Mᴿ, b) with a segment in U) still has no derivation of depth ≤ 3. The canonical KL_b scheme
avoids the 2-opt world W2N, so for KL_b only CL and the 17 large open worlds remain.

## 7d. KD-Ore (coordinator's priority after KD)
Target: σ₂(H) ≥ m − 1 ⇒ R(H) connected, every m (contains KD and Estereg's Ore theorem σ₂ ≥ m).
- Reduction: identical to KD (G = H + b has σ₂(G) ≥ n with b universal; supergraphs stay Ore; Lemma 3.2 needs only
  d(x) + d(y) ≥ n for the deleted non-edge). Same 4486 worlds. Only change: Rule S_O (Estereg's Ore split,
  PROOF.md §9.2): Lemma 1 for distinct c, c′ not known to be adjacent; extra case "c ~ c′"; c ≁ c′ recorded.
  Write-up `ORE_PROOF.md` (delta to KD_PROOF.md), package `ore_release/`.
- Prover `code/c/cprove_ore.c` (ORE=1; HINTS = KD split nodes with c ≠ c′, tried first), checker
  `code/verify_cert_ore.py` (mode `ore`).
- 2507 KD certificates are Ore-valid as they are; the other 1979 worlds were searched again (depth ≤ 2 for most;
  the KD-hard ones at depth 3 in a shared queue, one process per world).
- Tests: Ore checker mutations all rejected (dropped child, adjacency case removed, c′ := c, KD certificates
  with c = c′; Ore certificates rejected by the KD rule); replay on random Ore graphs (126/150 with a vertex of
  degree < (m−1)/2): 1174 OK, 0 errors (partial set); brute force σ₂ ≥ m − 1, m ≤ 9: R(H) connected.
- Sharpness: σ₂ = m − 3 fails (m = 7: FCXf_, FCXkw); σ₂ ≥ m − 2: no counterexample for m ≤ 9 (open).

## 8. Files (all own code; nothing of Estereg's was run or copied — their documents are in `estereg_docs/`)
- `code/anch.py`, `code/prover.py` — Python world calculus and prover (SI, co-SI, finite leaves, shifted orderings,
  best-first); `code/worldgen.py` (pure worlds), `code/klgen.py` (anchored KL worlds), `code/klb.py` (KL_b),
  `code/klb_scheme*.py` (exit schemes; `data/klb_needed3_keys.pkl` = the 156 worlds, identical for n ≤ 13 and 17).
- `code/c/cprove.c` — C re-implementation (same semantics, ~100× faster), options for all-orderings top split,
  diagnostics, and the CL-dependent Rot_b rule (env ROTB=1). Binaries: `cprove`, `cprove_topall`, `cprove_diag`,
  `cprove_rotb`.
- `code/verify_cert.py` — independent checker (imports nothing from the provers); `rotb` flag for Rot_b steps.
- `code/mutate_test.py`, `code/replay.py`, `code/modelcheck.py` — mutation tests, end-to-end replay on concrete graphs.
- Vertex-level tools: `code/klbtest.c` (Lemma 3_b + anchored KL), `code/l1btest.py`, `code/minbreak.c` (κ),
  `code/rbdist.c`, `code/rdist.c` (R_b / R distances), `code/cyclelemma_test.py` (H-connectivity for CL).
- Certificates: `certs/*.json` (format read by verify_cert.py). Logs: `logs/`.
