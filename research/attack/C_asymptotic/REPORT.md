# Saldırı C — asimptotik çapalı (anchored) backbite teoremi

## Türkçe özet (durum: 30 Kas 2026, 04:00)

**Teorem A (δ ≥ (1/2+γ)n için) henüz KANITLANMADI.** Tam yazım: `PROOF.md`.

**Kanıtlananlar**
- **Teorem A′:** δ(G) ≥ (2/3+γ)n ve n büyükse her b için R_b(G) bağlantılı.
- **G2 KAPANDI** (Lemma E). ~56.000 test çifti, 0 hata.
- **Lemma RP (rastgele faz).** Sabit boyutlu ve "toplamsal tipik" bir önek yetiyor; geri kalan tepeler rastgele sırayla eklenebiliyor. Makalenin §5'ine gerek kalmıyor.
- **Teorem B.** Garib'in örnekleme argümanının çapalı uyarlaması (Repla09, metin okundu). Sonuç: b'yi içeren, tipik, şişirme (blow-up) yapılı bir çekirdek.
- **Teorem C.** Teorem A, sabitler dışında, şu önermeye denk: "dengeli şişirmelerin F(m) her tepesinde kapanış özelliği" (G1-blow). Bu graflarda her tepenin ≥ 1/ε − 1 ikizi var.

**Yeni engel (kanıtlı) — Önerme OB:** "yerel taban + çoğunluk büyümesi" yöntemi 2n/3'ün altında İŞLEMEZ.
- Örnek G_trap: X bağımsız, Y_1 ve Y_2 iki klik, aralarında kenar yok, X ikisine de tam bağlı. δ = 2n/3 − 1.
- b ∈ Y_1 ise hiçbir yerel tabandan Y_2'ye tek tepe bile eklenemiyor.
- Sonuç: Teorem A′ bu yöntemin tam sınırı. Koordinatörün (MG)/"erken dalga" fikri yetmiyor (cebiri doğru, ama yönlendirme yapamıyor).
- R_b(G_trap) küçük durumlarda bağlantılı ve hatta Pósa-iyi. Yani engel teoreme değil, yönteme.

**Lemma HP (kanıtlı).** "Hamilton-bağlantılı + her tepede kapanış" özelliği, yarıdan fazlasını gören tepe eklendikçe korunuyor. Böylece çapa (b) tabanın seçiminde hiç rol oynamıyor, sonuç tüm b'ler için birden çıkıyor. Fakat OB çapasız (anchor-free) biçimde de geçerli: taban Y_1 ile Y_2'nin ikisine de değmeli.

**Bölge düzeyi kanıt (r ≤ 10, δ(F) > r/2 olan tüm 4.794 graf):** üçgenden büyüme yalnız 5 grafta başarısız. Bu 5 grafın beşi de tam OB yapısında. Yani küçük durumlarda tek engel OB.

**Öz-indirgeme (not):** Teorem A(γ) tüm n için, tek bir pencerede [n_0, 2n_0] Teorem A(γ/2)'den çıkıyor. Büyütme kısmı sorun değil; **eksik olan yalnızca küresel bir taban.**

**YENİ (04:00) — Teorem D (kanıtlı):** Teorem A, tamamen ekstremal bir önermeye, **(BL-star)**'a indirgendi.
- Önerme: indirgenmiş graf F'de (δ(F) ≥ (1/2+ε)r) bir "yıldız" tabandan ağırlıkların çoğunluk büyümesi tipik bir ağırlığa ulaşır. Yıldız taban: merkez sınıf + komşuları.
- Hamilton yolu yok, iniş (descent) yok, Euler turu yok.
- Anahtar: **Lemma KB (kanıtlı).** K_{a,a} + v_0 Hamilton-bağlantılı ve her tepede kapanışlı. Bağımsız taraf ağırlığın tam yarısını taşıdığı için OB engelini aşıyor.
- **Kanıt (bilgisayarla):** r ≤ 10 olan, δ(F) > r/2 koşulunu sağlayan TÜM 4.794 grafta en az bir merkez çalışıyor.
  - OB tipindeki 5 grafta çalışan merkezler tam olarak ayırıcı bağımsız küme X.
  - Sağlam (margin ≥ 2) sürüm de 4.794 grafın hepsinde doğrulandı: r ≤ 8 için tam BFS, r = 9, 10 için açık sertifika takvimleri.
  - Daha büyük r (14–18) için sezgisel arama: rastgele graflarda tüm merkezler, OB graflarında tam X-merkezleri çalışıyor.
- **Koordinatörün 3-hamle özdeşliği DOĞRU** (558 örnek). Ancak Euler-turu planı yalnız (i) özelliğini veriyor; (ii) iniş eksik kalıyor. Teorem D bu ihtiyacı tamamen ortadan kaldırıyor.

**G1: AÇIK.** Kalan tek şey (BL-star)'ın kanıtı (ekstremal, sonlu boyutlu ağırlık dinamiği). Diğer adaylar:
- **(G1-blow):** F(m) şişirmesinde çapalı kapanış. Garib'in Lemma 3'ünün (Euler turları) çapalı karşılığı gerekiyor.
- **(G1-top):** J(s) yapısında b en üst sınıfta.
- **(PG):** δ ≥ (1/2+ε)n olan her grafta her tepe Pósa-iyi (Fact 1 ile doğrudan Teorem A'yı verir).
- Küçük durumlarda hepsi doğru: F(2) (r = 5, 6, n ≤ 12) her tepede Pósa-iyi; 130 rastgele yoğun graf (n = 9, 10) her tepede Pósa-iyi.

## Details (English)

See `PROOF.md`: §2 (Lemmas D, DF, RF), §3 (Lemma E = G2 closed, verification; §3.2 dense bases KAA, CM),
§4 (Lemma UA, bases (B1)–(B4), Theorem R, **Theorem A′ for δ ≥ (2/3+γ)n**, **Proposition OB** (local growth
is capped at 2/3), **Lemma RP** (random phase), **Theorem B** (anchored typical core, after Garib),
**Theorem C** (Theorem A ⟺ closure at every vertex of twin-rich blow-ups F(m)), Lemma Top, Corollary R′),
§5 (what is missing; evidence), §6 (index of computations).

Timeline of this session (30 Nov): coordinator's G1 idea (1) confirmed and recorded (Lemma Top), (2) does not
close (top-only recursion never shrinks the path part). Coordinator's (a): (B2) indeed impossible for
K_4-free G; (B4) repairs K_{n/3,n/3,n/3}. Coordinator's (b): averaging is correct but cannot steer; this
led to Proposition OB, which kills every local-base growth argument below 2n/3. Lemma RP and Theorems B, C
then give the cleanest remaining formulation (G1-blow).

### Computations (own code, all in `code/`, outputs in `logs/`, `data/`)
- `rbc.c` exact R_c components; validated: n=5 δ≥2: 2 graphs; n=7 δ≥3: 9 graphs/26 pairs; n=8 δ≥3:
  136 graphs/359 pairs; n=8 δ≥4: 0.
- `test_ext.py` (Lemma E with (E1),(E2)): 20,752 + 4,720 pairs, 0 failures (`logs/test_ext_*`).
- `test_ext2.py weak` (Lemma E as stated): 31,149 pairs (27,564 with δ(G')<|G'|/2), 0 failures;
  control d∈{2,3}: 63/935 failures (`logs/test_ext2_*`).
- `test_g2.py`: 6,978 G2 states, all translations valid.
- `pgood.c` exhaustive Pósa-goodness/reach (n ≤ 12): `logs/batch1.log`, `logs/batch2.log`,
  `logs/reach_tests.log`, `data/gtable_n3_10.txt` (all J(s), |s| ≤ 10, k = 3..6, one vertex per class),
  `data/ctable_n4_11_*.txt` (cycle blow-ups).
- `cmchain.py`, `derive.py`, `derive2.py`: symbolic recursions; `boot2.py`, `bootstrap_sim.py`: bootstrap
  experiments.
- `test_ua.py`: Lemma UA on 400 random graphs (n ≤ 9): 0 mismatches.
- `pgood` on K_{1,t,t} (singleton anchor), t ≤ 5: GOOD (`logs/k155.log`: 3,628,800/3,628,800).
- `gbl.c`: region-level bootstrap, every triangle, all F with δ(F) > r/2, r ≤ 10 (4,794 graphs): exactly
  5 failing graphs, all with the structure of Proposition OB (`logs/gbl_r*.log`).
- `gtrap.py` + `rbc`: conn_b(G_trap(x,y1,y2)) for n ≤ 12: all connected.
- `run_blowjobs.py`: Pósa-goodness at every class of F(2) for all F (r = 5, 6, δ(F) > r/2) and at X, Y_1 of
  G_trap(3,3,3), G_trap(4,4,4): all GOOD (`logs/blowjobs.log`).
- `dense_posa.py`: random graphs n = 9, 10 with δ ∈ {4,5,6}: every vertex Pósa-good (130 graphs, all anchors).
- `gbl_star.c`, `gbl_star_m.c`, `heur_all.py`, `bl_heur.py`: (BL-star) for all F with r ≤ 10 (strict and robust
  rules) and samples with r = 12–18. Every graph has a successful star centre; for OB graphs, exactly the
  X-centres succeed (`logs/gbl_star_r*.log`, `logs/gbl_starm2_r*.log`, `logs/heur_all_r*.log`,
  `logs/bl_heur_*.log`).
- `star_lp.py`: the one-segment criterion fails at every centre for 16 graphs with r ≤ 10, so
  multi-phase schedules are needed (`logs/star_lp_r*.log`).
- `test_identity.py`: coordinator's 3-move identity 558/558; steering 30/31.
