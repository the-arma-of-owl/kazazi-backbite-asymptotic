# KD-Ore release: R(H) is connected when σ₂(H) ≥ |H| − 1

Claim (computer-assisted, not yet refereed): for every m and every graph H on m vertices with
d(x) + d(y) ≥ m − 1 for all distinct non-adjacent x, y, Kazazi's backbite reconfiguration graph R(H) is connected.
This contains Theorem KD (odd m, δ ≥ (m−1)/2) and Estereg's Ore theorem (σ₂ ≥ m). The proof is `ORE_PROOF.md`,
a delta to `../kd_release/KD_PROOF.md` (also published as `yayin-main/kd/KD_PROOF.md`).
Published 30 Nov 2026 in github.com/the-arma-of-owl/kazazi-backbite-asymptotic (paper §8). Author: Efe Çam, with AI assistance.

<!--STATUS-->
Status (30 Nov 2026 08:33): `VERIFIED roots=4486`; `universal-anchor worlds 4486 covered 4486 missing 0 roots not in list 0`.
<!--/STATUS-->

## Contents
- `ORE_PROOF.md` — what changes relative to KD_PROOF.md (degree condition, Rule S_O, soundness, credits).
- `data/ku_worlds.txt` — the same 4486 universal-anchor worlds as for KD.
- `certs/ore_certs.json.gz` — one derivation certificate per world, valid under the Ore split rule S_O
  (one certificate also uses Rule N, the pure naming split, once).
- `src/` — checker `verify_cert_ore.py` (= the audited KD checker + Rule S_O in mode `ore` + Rule N), `coverage_ku.py`,
  world generator (`gen_worlds.py`, `klu.py`, `klgen.py`, `worldgen.py`, `anch.py`, `export_worlds.py`),
  prover `cprove_ore.c` (env `ORE=1`), tests (`replay.py` mode `kuore`, `mutate_ore.py`, `rconn.c` +
  `ore_filter.py` for the brute-force check of small m).
- `logs/` — outputs of the commands below.

## How to re-run the check (Python 3, standard library; minutes). Run from this folder.
1. World list (same as KD): `python3 src/gen_worlds.py 19` → `4486 worlds`, `identical ...: True`.
2. Certificates under the Ore rule (finite leaves forbidden):
   `python3 src/verify_cert_ore.py certs/ore_certs.json.gz 1 univb nofinite ore` → `VERIFIED roots=4486 ...`.
3. Coverage: `python3 src/coverage_ku.py certs/ore_certs.json.gz` → `covered 4486 missing 0`.
Optional:
4. Prover: `gcc -O2 -o cprove_ore src/cprove_ore.c`, then
   `UNIVB=1 ROTB=1 ORE=1 ./cprove_ore data/ku_worlds.txt out.json 4 1 0 1 0 1 12 0 20000`.
5. Replay on random Ore graphs H (σ₂(H) ≥ m − 1, edge-minimal, often with a vertex of degree < (m−1)/2) plus a
   universal b: `zcat certs/ore_certs.json.gz > /tmp/ore.json; cd src; python3 replay.py /tmp/ore.json kuore 5 10 40 8 31`.
6. Mutation tests: `cd src; python3 mutate_ore.py /tmp/ore.json ../../kd_release/certs/kd_certs.json.gz /tmp/m.json`.
7. Brute force for small m: `gcc -O2 -o rconn src/rconn.c; geng -q 9 | python3 src/ore_filter.py | ./rconn`.

## Trust base
As for KD (paper lemmas of KD_PROOF.md with the changes of ORE_PROOF.md §1; world generator), plus the checker
`src/verify_cert_ore.py` in mode `ore` and `src/coverage_ku.py`. The prover is not trusted.

## Credit
The Ore form of the method (Lemma 1 for distinct non-adjacent pairs, the split with the extra case c ~ c′) is due to
Estereg/math-results (kazazi-backbite-conjecture, PROOF.md §9.2), as are the edge-deletion method and the world
calculus. Their code was neither read nor run; everything here is an independent implementation.
