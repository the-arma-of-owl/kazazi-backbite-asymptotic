# Attack H, final report (30 Nov 2026). Saved by the coordinator, condensed from the agent's handback.

## Türkçe özet
- **(BL-star)(ε) ÇÜRÜTÜLDÜ: her 0 < ε < 1/30 için yanlış.**
  - Sertifikalı aile F_s: 15s−7 tepeli, (8s−4)-düzenli.
  - Her yıldız merkezi bir ileri-değişmez çokyüzlü tuzağa düşüyor: OB tuzakları ya da yeni "çift tuzakları".
  - Sonuç: C'nin Teorem D yolu γ < 1/240 için Teorem A'yı veremez. Bu, yöntemin sınırı; teoreme karşı örnek değil.
- **Onarım: Teorem D′ (KANITLI).** S tarafı birkaç sınıfa (I), T tarafı I'ya tam bağlı J'ye yayılan iki-parçalı tabanlarla (BL-bip) ⇒ Teorem A.
- **(BL-bip): SANI.**
  - Katı kuralla 375 yıldız-başarısız örneğin hepsinde sağlanıyor; sağlam kuralla 365'inde.
  - Tek segment yetmiyor; çok fazlı programlar gerekiyor.

## 1. Counterexample family F_s(t), s ≥ 2 (PROVED, certified)
- **Classes (independent twin sets):**
  - K_1..K_s, each of size 2t;
  - P and Q, each of size (3s−1)t;
  - Z, of size (5s−3)t;
  - L_1 and L_2, each of size (s−1)t.
- **Edges:** K_l–K_l' (l ≠ l'), K–P, K–Q, Z–P, Z–Q, L_1–Z, L_1–P, L_2–Z, L_2–Q.
- **Parameters:** r = (15s−7)t, (8s−4)t-regular, δ/r = 1/2 + (s−1)/(2(15s−7)) → 8/15. For s = 2 the pattern is FCurW with sizes (2,1,1,2,5,5,7), r = 23, 12-regular.
- **Theorem.** No star base reaches a typical state, under any of the robust, strict or continuous rules. The traps are:
  - OB traps with C = K, which catch the centres in Z∪L_1∪L_2;
  - OB traps with C = Z∪L_1∪L_2, which catch the centres in K;
  - pair traps T_P = {W(L_2) = 0, m_{L_2}+m_Z ≤ 0, m_{L_2}+m_Q ≤ 0}, which catch the centres in P; they use the identity m_Z + m_Q = 2W(L_2);
  - the symmetric pair trap T_Q, which catches the centres in Q.
- **Certificates.** Exact LP certificates for s = 2..12 (code/verify_family.py) and vertex-level certificates for F_2 and F_3 (code/verify_unweighted.py).
- **HCQuuxm** (sizes (2,2,1,2,2,8,3,3,8), r = 31) is another certified star counterexample. Its centres 5 and 8 need a generated trap type (code/trapgen.py).

## 2. Theorem D′ (PROVED)
- **Base:** classes I, J with I×J ⊆ E(F), integer vectors α on I and β on J with |α| = |β| ≥ 2, and a class l adjacent to supp α and to some class of supp β.
- **Realisation:** K_{a,a} with S spread over B_i (i ∈ I) and T over B_j (j ∈ J), plus v_0 ∈ B_l.
- Lemma KB applies, and Steps 2–4 of Theorem D are unchanged. So (BL-bip)(8γ) ⇒ Theorem A for δ ≥ (1/2+16γ)n.

## 3. Evidence for (BL-bip)
- **Hub family s = 2..11:** the base K_l = 1, P = Q = s+1, Z = s+2 succeeds under the robust rule at A_0 = 3. An explicit schedule for s = 2 is checked by schedule.py.
- **All 375 star-failing instances found:**
  - every one succeeds under the strict rule;
  - 365 are confirmed under the robust rule with the v_0 condition; the other 10 were stopped at wrap-up.
- No biclique union supports a typical distribution on any counterexample (LP value exactly 1/2), so a proof must handle multi-phase schedules.

## 4. Structure (PROVED unless noted)
- (BL-star) for large r is equivalent to the weighted version on small graphs, because blow-ups embed it.
- **Segment lemma:** feeding along a straight line is allowed iff every fed class is positive at both endpoints.
- **Farkas lemma for monotone growth:** a monotone step adding k to the positive set P exists iff there is no distribution π on P∪{k} with π_k > 0 and π(N(j)) ≤ 1/2 for all j ∈ P.
- **OB-trapped** ⟺ the triangle-bootstrap closure of N[a] is not V.
- **Observed for h ≤ 10:** some centre always escapes every OB trap (VERIFIED).

## 5. Open
- (BL-bip) for every ε > 0, or a counterexample.
- The threshold ε* of (BL-star) satisfies 1/30 ≤ ε*. If ε* < 1/12, Theorem D would still improve Theorem A′ (2n/3).

Code and logs: code/ and logs/ in this folder.
