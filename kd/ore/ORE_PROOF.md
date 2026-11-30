# KD-Ore: Kazazi's backbite graph is connected when σ₂(H) ≥ |H| − 1

> **Türkçe not.** Bu belge `KD_PROOF.md`'ye bir ektir (delta). Teorem: m tepeli H'de birbirine komşu olmayan
> her iki tepenin derece toplamı en az m − 1 ise, R(H) bağlıdır. Bu, hem KD'yi (tek m, δ ≥ (m−1)/2) hem de
> Estereg'in Ore teoremini (σ₂ ≥ m) kapsar. Kanıt KD'ninkiyle aynıdır; tek fark, Lemma 1'in yalnız komşu olmayan
> farklı iki tepe için kullanılmasıdır (Estereg'in Ore kuralı), artı tek bir dünyada saf adlandırma kuralı N.
> Durum: 4486/4486 sertifika bağımsız denetleyiciden geçti; kapsama tam (§2).

Status labels as in `KD_PROOF.md`: **PROVED** (written argument here or in KD_PROOF.md), **VERIFIED-BY-CHECKER**
(finite statement checked by `src/verify_cert_ore.py`), **TESTED** (independent computation, not part of the proof).

## 0. Result

For a graph H on m vertices let σ₂(H) = min{d(x) + d(y) : x ≠ y, xy ∉ E(H)} (σ₂ = ∞ for complete graphs).

**Theorem KD-Ore (computer-assisted).** If σ₂(H) ≥ m − 1, then R(H) is connected.

- σ₂(H) ≥ m − 1 implies that H has a Hamiltonian path (Ore-type theorem for paths), so R(H) ≠ ∅.
- It contains **Theorem KD** (odd m, δ(H) ≥ (m−1)/2 gives σ₂ ≥ m − 1) and **Estereg's Ore theorem**
  (σ₂ ≥ m, which contains Kazazi's Conjecture 7.8). New cases: all H with σ₂(H) = m − 1, of either parity,
  including graphs with vertices of small degree (only the non-adjacent pairs are constrained).
- **Sharpness (TESTED, `code/kdcheck/`):** σ₂ ≥ m − 3 does not suffice: for m = 7 the graphs `FCXf_` and `FCXkw`
  (graph6) have σ₂ = 4, a Hamiltonian path, and R(H) disconnected (8 paths, 2 components). The case σ₂ = m − 2 is
  open; by brute force, every connected H with σ₂ ≥ m − 2 and m ≤ 9 is traceable with R(H) connected
  (m = 9: 44 231 graphs). Our method does not reach it: with σ₂(H + b) ≥ n − 1 the anchored exits of Lemma 3.2
  are no longer guaranteed (the counting gives |I| + |I′| ≥ n − 2 in a set of n − 2 indices).

## 1. The proof: what changes relative to KD_PROOF.md

Everything in `KD_PROOF.md` is used verbatim except the points below.

**§2 (universal anchor).** Lemma 2.1 (R(H) connected ⟺ R_b(H + b) connected) uses no degree condition. For
G = H + b (n = m + 1) and non-adjacent x, y ∈ V(H): d_G(x) + d_G(y) = d_H(x) + d_H(y) + 2 ≥ m + 1 = n, and b is
adjacent to all vertices. Hence **σ₂(G) ≥ n**, b universal. Lemmas 2.2, 2.3 are unchanged. PROVED.

**§3 (anchored exits, Proposition 3.5, Theorem 3.6).**
- Lemma 3.2 only uses d_F(x) + d_F(y) ≥ n for the deleted non-edge e = xy of F; this holds when σ₂(F) ≥ n.
- Proposition 3.5 is unchanged (its case m = 1 uses p_1 ~ p_n = b, available since b is universal).
- **Theorem 3.6′ (PROVED).** If KL(F, e, b) holds for every F with σ₂(F) ≥ n in which b is universal and every
  non-edge e of F, then Theorem KD-Ore holds. *Proof:* as Theorem 3.6. Delete the non-edges of G = H + b from
  K_n one at a time (none contains b): K_n = F_0 ⊋ … ⊋ F_t = G. Each F_i ⊇ G on the same vertex set, so a
  non-adjacent pair of F_i is non-adjacent in G and has at least the same degrees: σ₂(F_i) ≥ σ₂(G) ≥ n; b stays
  universal. Apply Proposition 3.5 step by step and Lemma 2.1. ∎

**§4 (worlds).** Configurations and worlds do not involve the degree condition, so the world list is the same:
the **4486 worlds** of `data/ku_worlds.txt` (Lemma 4.5 holds for the new model class; Lemma 4.6 unchanged).

**§5 (calculus).** *Definition 5.1′:* a model is as in Definition 5.1 with "σ₂(F) ≥ n" in place of
"δ(F) ≥ n/2" (b universal as before). Rules L, R, K3 are unchanged: their soundness uses only port
identification, Lemma 2.3 and that b is universal (Lemma 5.2). Rule S is replaced by Rule S_O, and Rule N
(below) is added.

**Lemma 1′ (Estereg, PROOF.md §9.2).** If d(c) + d(c′) ≥ n (c = c′ allowed), y_1..y_n is any ordering of V(F),
then c ~ y_1, or c′ ~ y_n, or c ~ y_{i+1} and c′ ~ y_i for some i. (The proof of Lemma 1 uses only
d(c) + d(c′) ≥ n.) In a model, d(c) + d(c′) ≥ n holds for distinct non-adjacent c, c′.

**Rule S_O (Ore split; Estereg's Ore variant, PROOF.md §9.2).** Data: an ordering Y of the items and two tokens
c ≠ c′, each a point or "first/last vertex of Y". Step 0 (naming) is that of Rule S; in each naming case
(*stage*) the tokens are points c₁, c₁′.
- If c₁ = c₁′ or c₁ ~ c₁′ is a fact of the stage, the rule is **not applicable** (the checker rejects).
- If c₁ ≁ c₁′ is a fact of the stage, the cases of the stage are those of Rule S (steps 1–3).
- Otherwise the cases of the stage are: (i) the stage plus the fact c₁ ~ c₁′; (ii) the cases of Rule S for the
  stage plus the fact c₁ ≁ c₁′.
Cases with E ∩ N ≠ ∅ are dropped; a certificate child may be weaker than a case (as before).

*Soundness (PROVED).* A model of W is a model of some stage (naming is a case distinction on the length of a
segment). In a model of a stage, either c₁ ~ c₁′ — it is a model of case (i) — or c₁ ≁ c₁′; then c₁ ≠ c₁′ are
non-adjacent, d(c₁) + d(c₁′) ≥ n by σ₂(F) ≥ n, and Lemma 1′ makes it a model of one of the Rule-S cases of the
stage plus c₁ ≁ c₁′ (the derivation of these cases from Lemma 1 in KD_PROOF.md §5 uses nothing else). ∎
Remarks: pairs containing b give no information (b is adjacent to everything), and c = c′ is not allowed; the
prover never proposes either. Theorem 5.3 (derivable worlds hold) is unchanged.

**Rule N (pure naming split; added for the last world, approved by the coordinator).** Data: a segment S of W and
an end ("first" or "last" vertex of S in the direction of X). Children: (i) W with S replaced by a single point;
(ii) W with S replaced by a new point followed by a segment (for "first"; a segment followed by a new point for
"last"), all facts carried over. *Soundness (PROVED):* this is exactly step 0 of Rule S. In a model, S is assigned
a nonempty vertex sequence; if it has one vertex, the model is a model of (i) (the point is that vertex); otherwise
it is a model of (ii) (the point is the first, resp. last, vertex and the rest is nonempty). No degree condition
and no Lemma 1 is used. In the checker it is a separate node kind (`"t": "name"`), and each of the two computed
worlds must imply a supplied child, as for splits. (KD's depth-4 certificate of the last world starts with a
Lemma-1 split with c = c′ whose only effect is this naming; Rule S_O cannot express that split.)

## 2. Certificates, checker, tests

**Certificates.** `certs/ore_certs.json.gz`: one certificate per world, same JSON format as KD. 2507 of them are
KD certificates that already satisfy Rule S_O (2506 without any split, 1 whose only split uses the non-edge uv);
the other 1979 were searched again by `src/cprove_ore.c` (env `ORE=1`; it never proposes c = c′, a pair containing
b or a known edge, generates the Rule-S_O cases, and, with `HINTS`, first tries the KD split of a world with the
same items, X′ and edge facts when that split is admissible). No finite leaves, no suffix induction. The prover
is not trusted; only the checker is. Exactly one certificate (the 15-item world X′ = (C, B, A, Dᴿ, T), which also
needed split depth 4 in KD) uses Rule N, once, at its root; its two children have Rule-S_O derivations of depth 3.

**Checker.** `src/verify_cert_ore.py` is the KD checker (`verify_cert.py`, audited by agent D) plus the Ore
split: in mode `ore` every split node is checked under Rule S_O (the naming stages are computed as before; the
rule raises if a stage has c₁ = c₁′ or a known edge c₁c₁′; otherwise the adjacency case and the N-fact are added
exactly as above). The rest of the checker is unchanged. (A pair containing b is accepted by the checker — the
case split is still exhaustive, hence sound — but it is useless and never occurs in the certificates.) KD certificates that use c = c′ or other pairs are
rejected in this mode, and Ore certificates are rejected by the KD checker (they contain the extra N-facts).

<!--STATS-->
**Statistics (VERIFIED-BY-CHECKER, `logs/verify_ore.log`, `logs/coverage_ore.log`).** 4486 certificates
(split depth: 0: 2919, 1: 524, 2: 733, 3: 310). 5033 Ore splits with 107210 recomputed cases, 106654 leaves, 925634 leaf steps (91033 of them Rule R). No finite
leaves, no suffix induction. Checker: `VERIFIED roots=4486 {'leaf': 106654, 'finite': 0, 'split': 5033, 'cases': 107210, 'steps': 925634, 'rotb': 91033, 'ore_splits': 5033, 'name': 1}`. Coverage: `universal-anchor worlds 4486 covered 4486 missing 0 roots not in list 0`.

**Tests (TESTED).**
- Replay on random Ore graphs H + universal b (`src/replay.py` mode `kuore`; edge-minimal H with σ₂(H) ≥ m − 1,
  most with a vertex of degree < (m−1)/2, i.e. outside KD): `replay outcomes {'ok': 1920} {'nodes': 2059, 'splits': 139, 'leaves': 1920, 'finite': 0, 'moves': 3326, 'si_steps': 349, 'ore_graphs': 240, 'ore_graphs_lowdeg': 199}`.
- Mutation tests of the Ore checker (`src/mutate_ore.py`): `mutation tests: {'unmutated accepted': '20/20', 'dropped child rejected': '20/20', 'adjacency case removed rejected': '5/5', "c' := c rejected": '20/20', "KD certificate with c = c' rejected in ore mode": '10/10', 'same certificate accepted in KD mode': '10/10', 'Ore certificate rejected by the KD rule': '10/10'}`.
- Brute force with independent code (`src/rconn.c`, `src/ore_filter.py`): R(H) is connected for every H with
  σ₂(H) ≥ m − 1, m = 4, …, 9 (4, 12, 35, 178, 1214, 18 316 graphs).
- Agent D's independent Ore checker accepted the first 3540 roots; its audit of the final set (with Rule N) is
  pending.
<!--/STATS-->

## 3. What is taken from Estereg, and what is new
- From Estereg/math-results (PROOF.md §9.2): the Ore form of the method — Lemma 1′ and the Ore split with the
  extra case "c ~ c′" and the recorded fact c ≁ c′; the observation that Ore's condition is preserved under
  adding edges, so the edge-deletion induction goes through. Their theorem (σ₂ ≥ m ⇒ R connected) is the
  even-more-slack version of the statement here.
- New here: the universal-anchor reduction of `KD_PROOF.md` applied under the Ore condition, which gains one
  in σ₂ (m − 1 instead of m) because adding the universal vertex b adds 2 to every degree sum; the 4486-world
  certificate set under Rule S_O.

## 4. Caveats
As in KD_PROOF.md §8: computer-assisted, checker and prover by the same agent (the KD checker part was audited
independently; the Ore delta of the checker is ≈ 20 lines and is described above), not refereed by a human, no
Lean formalisation.
