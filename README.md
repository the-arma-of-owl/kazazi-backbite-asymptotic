# Backbite reconfiguration: Kazazi's conjecture holds asymptotically

**Paper:** [`paper/asymptotic_threshold.md`](paper/asymptotic_threshold.md) · **Independent verification:** [`VERIFICATION.md`](VERIFICATION.md), [`REVIEW_GPT-6.2-Sol.md`](REVIEW_GPT-6.2-Sol.md), [`verification/astra/`](verification/astra/) · **Lean:** [`lean/`](lean/) · **Code:** [`code/`](code/) · **Data:** [`data/`](data/)

> **Update, 8 Dec 2026: Conjecture 7.8 is now proved without a computer.** A. Kazazi, [*Backbite reconfiguration of Hamiltonian paths under Ore's condition*](https://arxiv.org/abs/2612.06842), arXiv:2612.06842 (4 Dec 2026), proves that $R(G)$ is connected with diameter at most $174n+6$ for every Ore graph, and that Hamiltonian cycles of Ore graphs are joined by at most $174m$ switches of size at most 4. It cites this repository (v1.11, commit `57096f4`) twice: for the computer-assisted extension to degree sum $n-1$ (Theorem KD-Ore, paper §8), and for the passage from Hamiltonian paths to Hamiltonian cycles in its Theorem 1.2(ii), which it credits to this work (our Proposition 3, paper §9). The asymptotic Theorem 1 below is superseded by the exact result. Still open and not addressed there: the anchored backbite conjecture, a computer-free proof at degree sum $n-1$, and the exact thresholds $t(n)$ below $n/2$.

> **Research record, 30 Nov 2026 (evening).** All working material of the project is now public in [`research/`](research/): agent reports, proof notes, code and certificates. **Status of the anchored backbite conjecture:** [`research/STATUS_ANCHORED.md`](research/STATUS_ANCHORED.md). It is not proved. For even n it reduces to one open lemma, a reversal lemma, plus 8 uncertified finite cases. Two new results are proved there: the Cycle Lemma, and the Reversal Lemma at the anchor. The sealed archives of [`sealed/`](sealed/) are released.

> **Newest: Theorem KD-Ore (paper §8, [`kd/ore/`](kd/ore/)).** If $d(u)+d(v)\ge n-1$ for all non-adjacent $u,v$, then $R(G)$ is connected, for every $n$. This contains Theorem KD and Estereg's Ore theorem. It is computer-assisted (4486 certified worlds), and an independent audit passed.
>
> **New, 30 Nov 2026: Kazazi's conjecture one below the Dirac threshold.** For odd $n$, every graph with $\delta\ge(n-1)/2$ has connected $R(G)$. This is a computer-assisted proof in [`kd/`](kd/): 4486 certified finite cases, two independent checkers, and an independent audit that passed (`kd/audit/AUDIT.md`). Together with Estereg's theorem for $\delta\ge n/2$, minimum degree $\lfloor n/2\rfloor$ suffices for every $n$. Kazazi's examples have $\delta=\lfloor n/2\rfloor-3$. Paper §8.

> **Also new (paper §11): exact thresholds.** The least minimum degree forcing $R(G)$ connected is $t(n)=3,3,3,4,4$ for $n=7,\dots,11$ (exhaustive), and $t(12)=4$, $t(13)=5$, $t(14)=5$ (computer-assisted reduction via Jung's theorem, reviewed; independent reimplementation pending). Conjecture: $t(n)=\lfloor n/2\rfloor-2$ for $n\ge14$, so Kazazi's construction would be sharp. Also in §9: switches of size 3 suffice for every Dirac graph with $n\le11$, and for every graph with $\delta\ge(2n-1)/3$. The latter is proved, unconditionally.
>
> **Also new (paper §10): the anchored conjecture above $2n/3$.** For $\delta\ge(2/3+\gamma)n$ and $n$ large, $R_b(G)$ is connected for every $b$. This is the anchored analogue of Kazazi's $2n/3$ theorem. It comes from a new vertex-extension lemma with a closure hypothesis.
>
> **Also new (paper §9): switch chains on Hamiltonian cycles.** If $R(G)$ is connected and $G$ satisfies Ore's condition, any two Hamiltonian cycles are joined by switches of size at most 4. With Estereg's theorem this holds for every graph with $\delta\ge n/2$; with our Theorem 1 it holds unconditionally for $\delta\ge(1/2+\gamma)n$, $n$ large. Kleer–Patel–Stroh (2020) had size 10 at $\delta\ge n/2+7$ and asked for the smallest size. Since size 2 is known not to suffice, the answer is 3 or 4.

## Result

A *backbite* on a Hamiltonian path picks an endpoint $u$, adds an edge $uv$ of the graph, and deletes the path edge at $v$ that keeps the result a Hamiltonian path. This is the "rotation" from Pósa's rotation–extension method and the move behind backbite Monte Carlo sampling of polymers. $R(G)$ is the graph whose vertices are the Hamiltonian paths of $G$, two paths being adjacent when one backbite turns one into the other.

A. Kazazi ([arXiv:2610.05068](https://arxiv.org/abs/2610.05068), Oct 2026) proved that $R(G)$ is connected when $\delta(G)\ge\lceil(2n-1)/3\rceil$. He built graphs with $\delta(G)=\lfloor n/2\rfloor-3$ whose $R(G)$ is disconnected, and conjectured that $\delta(G)\ge n/2$ suffices (**Conjecture 7.8**).

> **Theorem.** For every $\gamma>0$ there is $n_0(\gamma)$ such that every graph $G$ on $n\ge n_0(\gamma)$ vertices with $\delta(G)\ge(1/2+\gamma)n$ has connected $R(G)$.

So the minimum-degree threshold is $n/2+o(n)$. This improves the proven ratio from $2/3$ to the conjectured $1/2$, asymptotically. When this repository went public, the exact conjecture ($\delta\ge n/2$ for every $n$) was open. A computer-assisted proof of the exact case was posted about 36 hours later by another group; see [*Priority and related work*](#priority-and-related-work).

> **New: the anchored backbite conjecture.** If $\delta(G)\ge n/2$, then for every vertex $b$ the Hamiltonian paths ending at $b$ are connected by backbites at the other end alone (Pósa rotations, with $b$ fixed). It is stronger than Conjecture 7.8 and implies it. It holds for all $n\le 13$: exhaustively for $n\le12$, and for $n=13$ by an induction step. It fails just below $n/2$. It suffices to prove it for even $n$ (paper §7, added 30 November 2026). It implies Kazazi's conjecture even at $\delta\ge(n-1)/2$ for odd $n$. It was first stated here, on 26 November 2026. Equivalently, Kazazi's conjecture survives attaching one pendant vertex.

**Key new tool: the vertex-extension lemma.** If $\delta(H)\ge |H|/2+2$ and $R(H)$ is connected, then adding a vertex with at least $|H|/2+2$ neighbours in $H$ keeps $R$ connected. **The whole proof is machine-checked.** Theorem 1 and every lemma it uses are fully proved in Lean 4 with Mathlib ([`lean/`](lean/)), using only the standard axioms. These are Lemmas 1–4, the Erdős box theorem, Hoeffding's inequality for sampling without replacement and Dirac's theorem. Facts A and B and the Hamiltonicity example below are formalized too.

The proof has three further ingredients:

- a forcing blow-up structure;
- a sampling argument based on Erdős's box theorem;
- a random vertex ordering.

### Computational findings (see paper §6)

- Conjecture 7.8 holds for every $n\le 12$, checked exhaustively ($n=12$: all 495,369,040 graphs with $\delta\ge 6$).
- Every graph with $n=10,\ \delta\ge4$ (1,249,973 graphs) and every graph with $n=9,\ \delta\ge3$ has connected $R(G)$, so the conjecture is far from tight at small $n$.
- **Hamiltonicity alone is not enough.** A Hamiltonian graph on 10 vertices has disconnected $R(G)$, while all of Kazazi's examples are non-Hamiltonian. Paper §11 strengthens this: there are Hamiltonian graphs with $\delta=\lfloor(n-2)/4\rfloor$ and disconnected $R(G)$, namely a $K_6$ core with four clique ears.
- **The anchored backbite conjecture** (above) was verified for all $n\le 12$; at $n=12$ that is 5.9 billion graph–anchor pairs. Via the new odd step FE(2h) ⇒ FE(2h+1), it also holds for $n=13$. It fails just below $n/2$.
- **Kazazi's conjecture below the Dirac threshold, $n=11$.** Every graph on 11 vertices with $\delta\ge5$ has connected $R(G)$ (paper, Proposition 2).
- A Bondy–Chvátal-style closure lemma fails ($n=9$).
- The exact diameter of $R(P_n^2)$ is computed for $n\le 18$. It agrees with Yonezu's exact formula ([Zenodo, 22 Oct 2026](https://doi.org/10.5281/zenodo.23548698)).

## Priority and related work

Times are GitHub server timestamps (UTC) unless marked as commit dates.

| Date | Event |
|---|---|
| 4 Oct 2026 | Kazazi posts [arXiv:2610.05068](https://arxiv.org/abs/2610.05068) with Conjecture 7.8. |
| 22 Oct 2026 | R. Yonezu posts the exact diameter of $R(P_n^2)$ on Zenodo ([doi:10.5281/zenodo.23548698](https://doi.org/10.5281/zenodo.23548698)). Our §6 item 7 values agree with it. |
| **26 Nov 2026, 04:23** | **This repository goes public** (commit `6e5e894`). It contains Theorem 1 (the asymptotic Conjecture 7.8), the computations for $n\le 12$, and the anchored backbite conjecture. |
| 27 Nov 2026, 04:00 | A. Garib posts a proof of the same asymptotic statement, with a partly different method, and the exact case for graphs containing a spanning $K_{\lfloor n/2\rfloor,\lceil n/2\rceil}$ ([`Repla09/solved-conjectures`](https://github.com/Repla09/solved-conjectures/tree/dd680f435556c50fff5f8797b1d3ab5552adb676/results/backbite-dirac), commit `dd680f4`). It does not cite this repository. |
| 27 Nov 2026, 16:31 (commit date) | Estereg posts a computer-assisted proof of the exact case $\delta\ge n/2$ and of the Ore form ([`Estereg/math-results`](https://github.com/Estereg/math-results/tree/main/kazazi-backbite-conjecture)). The Lean formalization follows on 28 Nov. It credits this repository for the asymptotic theorem and for the anchored ("fixed-end") conjecture. We have not verified it independently. |
| 29 Nov 2026 | Theorem 1 is fully formalized in Lean here, and an independent audit is added (v1.2). |
| **30 Nov 2026, later still** | **Switches of size 4 suffice for Hamiltonian cycles in Dirac/Ore graphs (paper §9, v1.5).** This answers the question of Kleer–Patel–Stroh up to $k\in\{3,4\}$, granting Estereg's theorem. |
| **30 Nov 2026, later** | **Theorem KD (paper §8, v1.4, [`kd/`](kd/)):** Conjecture 7.8 holds at $\delta\ge(n-1)/2$ for odd $n$, by a computer-assisted proof. This case is listed as open by Estereg, whose method stops at degree sum $n$. |
| **30 Nov 2026, evening** | **Research record published ([`research/`](research/)).** It includes a proof of the Cycle Lemma for the anchored conjecture, sealed at 08:18 UTC ([`sealed/`](sealed/)), and the Reversal Lemma at the anchor. It also contains the reduction of the anchored conjecture, for even n, to a general reversal lemma plus 8 finite cases, and partial results by GPT-6.2 Astra. |
| **30 Nov 2026** | **Partial results on the anchored backbite conjecture (paper §7, v1.3).** It is checked exhaustively for $n\le12$. The odd step FE(2h) ⇒ FE(2h+1) is proved via a characterization of the pairs without a Hamiltonian path in graphs with $\delta\ge n/2$, which gives $n=13$. FE implies Conjecture 7.8 at $\delta\ge(n-1)/2$, so Kazazi's conjecture holds for $n=11$, $\delta\ge5$. |
| **4 Dec 2026** | **Kazazi posts [arXiv:2612.06842](https://arxiv.org/abs/2612.06842):** a computer-free proof of connectivity for all Ore graphs, with diameter at most $174n+6$, and strong 4-switch irreducibility for Hamiltonian cycles. It cites this repository for the extension to degree sum $n-1$ and credits it with the passage from Hamiltonian paths to Hamiltonian cycles used in its Theorem 1.2(ii). |

As far as we know, this repository contains the first public proof of the asymptotic form of Conjecture 7.8 and the first statement of the anchored backbite conjecture. The exact conjecture is now proved (Estereg, computer-assisted; Kazazi, arXiv:2612.06842, without a computer). None of these works proves the anchored backbite conjecture.

## Özet (Türkçe)

**Güncelleme (8 Aralık 2026):** Kazazi, [arXiv:2612.06842](https://arxiv.org/abs/2612.06842) makalesinde sanıyı bilgisayarsız kanıtladı: her Ore grafında $R(G)$ bağlantılı ve çapı en çok $174n+6$. Makale bu depoyu iki yerde kaynak gösteriyor: derece toplamı $n-1$ uzantısı (Teorem KD-Ore) ve Hamilton yollarından Hamilton çevrelerine geçiş (Önerme 3), ki Teorem 1.2(ii) bu geçişi kullanıyor. Asimptotik Teorem 1 artık tam sonuçla aşıldı. Çapalı backbite sanısı hâlâ açık.

Kazazi (Ekim 2026) Hamilton yollarının "backbite" hamleleriyle yeniden yapılandırma grafiği $R(G)$ için şu sanıyı ortaya attı: $\delta(G)\ge n/2$ ise $R(G)$ bağlantılıdır. Kendisi bunu yalnızca $\delta\ge(2n-1)/3$ için kanıtlamıştı.

**Yeni (30 Kasım 2026):** Kazazi sanısı tek $n$ için $\delta\ge(n-1)/2$'de de doğru, yani Dirac eşiğinin bir altında. Kanıt bilgisayar destekli ve `kd/` klasöründe. Estereg'in $\delta\ge n/2$ sonucuyla birlikte her $n$ için minimum derece $\lfloor n/2\rfloor$ yeter.

**Araştırma kaydı (30 Kasım 2026 akşamı):** Projenin bütün çalışma malzemesi artık `research/` klasöründe açık. Çapalı sanının güncel durumu `research/STATUS_ANCHORED.md` dosyasında. Sanı kanıtlanmadı: çift n için bir açık lemmaya (genel ters çevirme lemması) ve sertifikası olmayan 8 sonlu duruma indirgendi. Yeni ve kanıtlı iki sonuç var: Döngü Lemması ve çapa önündeki ters çevirme.

**Öncelik:** Bu depo 26 Kasım 2026'da, 04:23 UTC'de yayımlandı. Sanının asimptotik hâlinin bilinen ilk kamusal kanıtı ve Çapalı Backbite Sanısı'nın ilk ifadesi buradadır.

Bu depoda sanının **asimptotik** halini kanıtlıyoruz: her $\gamma>0$ için, yeterince büyük $n$'de $\delta\ge(1/2+\gamma)n$ yeterlidir. Kazazi'nin $\lfloor n/2\rfloor-3$'teki karşı örnekleriyle birlikte bu, eşiğin $n/2+o(n)$ olduğunu gösterir. Bu depo yayımlandığında tam sanı ($\delta\ge n/2$, her $n$ için) açıktı. Yaklaşık 36 saat sonra başka bir grup bilgisayar destekli bir tam kanıt yayımladı (ayrıntılar: *Priority and related work*).

Ayrıca bilgisayarla şunları gösterdik:

- Sanı $n\le 12$ için doğrudur ($n=12$'de 495 milyon graf tarandı).
- Hamilton döngüsü olması tek başına yetmez; $n=10$'da bir örnek var.
- **Yeni sanımız: Çapalı Backbite Sanısı.** Bu, Kazazi sanısından daha güçlü, sabit uçlu bir sürüm. $n\le 13$'te doğrudur: $n\le12$'de bütün graflarda hesapla, $n=13$'te yeni bir tümevarım adımıyla. $n/2$'nin hemen altında bozulur. Sanıyı yalnız çift $n$'ler için kanıtlamak yetiyor (makale §7). İlk kez burada, 26 Kasım 2026'da ortaya atıldı.

Sonlu hesapları GPT-6.2 Astra da kendi koduyla ve kısmen farklı yöntemlerle yeniden doğruladı (`verification/astra/`). Teorem 1'in ispatı, kullandığı bütün lemmalarla birlikte Lean 4'te eksiksiz kanıtlandı ve yalnız standart aksiyomları kullanıyor. Bu lemmalar Lemma 1–4, Erdős kutu teoremi, örneklemede Hoeffding eşitsizliği ve Dirac teoremi. Olgu A, Olgu B ve "Hamilton yetmez" örneği de Lean'de doğrulandı (`lean/`).

## How this was produced

- **Direction.** Efe Çam directed the work.
- **Proof.** The proof idea and first draft of the proof came from **GPT-6.2 Astra** (OpenAI, via Codex), prompted with the problem and our computational findings.
- **Computations, checking and write-up.** **Claude** (Anthropic, via Claude Code) wrote and ran all computations, checked the proof line by line, filled in the details and wrote the paper.
- **Independent verification.** A separate Claude instance with no access to the above reasoning refereed the write-up adversarially; see [`VERIFICATION.md`](VERIFICATION.md). A second review came from GPT-6.2 Sol ([`REVIEW_GPT-6.2-Sol.md`](REVIEW_GPT-6.2-Sol.md)). Both reviews were of v1; their minor fixes are in v1.1 (see [`CHANGELOG.md`](CHANGELOG.md)). An independent audit of v1.1 re-derived the proof and recomputed every figure; it found no mathematical error, and its precision fixes are in v1.2 ([`verification/audit_2026-11-29/`](verification/audit_2026-11-29/)).
- **Third check (GPT-6.2 Astra).** Working from this repository at commit `9178b05`, GPT-6.2 Astra re-derived the finite results with its own code and partly different methods:
  - Burnside counts of the graphs;
  - a structural proof that every graph with $n=12$ and $\delta\ge6$ contains one of the three skeletons, via edge-minimal spanning subgraphs;
  - a descent over all $12!/2$ orderings showing that the ladder and $d_{13}$ are forcing.

  It does not referee the written proof of Theorem 1. The package and our re-run are in [`verification/astra/`](verification/astra/).
- **Lean.** Claude (Opus 5.5) agents wrote the Lean 4 formalization in [`lean/`](lean/) in two steps. The first covered the definitions, Lemmas 1 and 3, Facts A and B and the Hamiltonicity example. The second, on 29 Nov 2026, covered Theorem 1 itself: Lemma 2, the Erdős box theorem, Hoeffding, Dirac, Lemma 4 and §5 ([`lean/KazaziLean/Thm1/`](lean/KazaziLean/Thm1/)). The coordinating Claude session audited both parts:
  - compared the definitions and statements with the paper;
  - checked the code for `sorry`, extra axioms and `native_decide`;
  - rebuilt it from scratch.

Errors are possible. Please open an issue if you find one.

## Reproducing the computations

Requirements: `gcc`, `python3`, `geng` (nauty).

```bash
cd code
gcc -O3 -o bbconn bbconn.c && gcc -O3 -o forcing forcing.c && gcc -O3 -o sabituc sabituc.c
geng -q -d5 10 | ./bbconn -s        # Conjecture 7.8, n = 10 (graphs containing P_n^2 are skipped: Kazazi's theorem)
python3 aday.py c1 10 | ./forcing   # the cycle C_10 is not "forcing"
python3 blowup.py 1,2,3,3 | ./forcing
```

Some output labels are in Turkish:

| Label | Meaning |
|---|---|
| `BAGLANTISIZ` | disconnected |
| `incelenen` | checked |
| `kare_yol_atlanan` | skipped: contains $P_n^2$ |
| `baglantisiz` | number disconnected |
| `ZORLAYICI` | forcing |
| `DEGIL` | not |
| `ulasilan` | reached |
| `bilesen` | components |

## Citation / Atıf

```bibtex
@misc{cam2026backbite,
  author       = {{\c{C}}am, Efe},
  title        = {Backbite reconfiguration of {H}amiltonian paths: the minimum-degree threshold is asymptotically $n/2$},
  year         = {2026},
  month        = nov,
  howpublished = {\url{https://github.com/the-arma-of-owl/kazazi-backbite-asymptotic}},
  note         = {Version 1.11}
}
```

The same metadata is in [`CITATION.cff`](CITATION.cff), which GitHub uses for its “Cite this repository” button. Atıf için bu BibTeX kaydını ya da GitHub'daki “Cite this repository” düğmesini kullanabilirsiniz.

## License

Text: CC BY 4.0. Code: MIT.
