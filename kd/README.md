# KD release: Kazazi's backbite conjecture at δ ≥ (n−1)/2 for odd n

Status (30 Nov 2026, 02:50): **all checks pass** — `VERIFIED roots=4486`, coverage 4486/4486, world list
reproduced with n ≤ 19. **Independent audit: PASS** (`audit/AUDIT.md`).

Claim (computer-assisted, not yet refereed): for every odd m and every graph H on m vertices with
δ(H) ≥ (m−1)/2, Kazazi's backbite reconfiguration graph R(H) is connected. The written proof is
`KD_PROOF.md` (also in the parent folder); this folder contains everything needed to re-check the finite part.
Published 30 Nov 2026 in github.com/the-arma-of-owl/kazazi-backbite-asymptotic (paper §8). Author: Efe Çam, with AI assistance.

## Contents
- `KD_PROOF.md` — the proof (reduction, calculus, soundness, credits, caveats).
- `data/ku_worlds.txt` — the 4486 universal-anchor worlds (one per line; format below).
- `certs/kd_certs.json.gz` — one derivation certificate per world (no finite leaves, no suffix induction).
- `src/` — world generator (`klu.py`, `klgen.py`, `worldgen.py`, `anch.py`, `export_worlds.py`, `gen_worlds.py`),
  independent checker (`verify_cert.py`, `coverage_ku.py`), prover (`cprove.c`), tests (`replay.py`,
  `modelcheck.py`, `gengraphs.py`, `l1btest.py`, `klbtest.c`).
- `logs/` — outputs of the commands below.

## How to re-run the check (Python 3, standard library only; ~minutes)
Run from this folder.
1. Regenerate the worlds from all abstract configurations with n ≤ 19 (the bound of Lemma 4.6) and compare:
   `python3 src/gen_worlds.py 19`  → `n <= 19: 4486 worlds`, `identical to data/ku_worlds.txt: True`
   (a few minutes; already n ≤ 15 gives the same 4486 worlds).
2. Check every certificate with the independent checker (rules L, R, S, K3; finite leaves forbidden):
   `python3 src/verify_cert.py certs/kd_certs.json.gz 1 univb nofinite`  → `VERIFIED roots=4486 ...`.
3. Check that the certified roots are exactly the generated worlds:
   `python3 src/coverage_ku.py certs/kd_certs.json.gz`  → `covered 4486 missing 0`.
Optional:
4. Recompute certificates: `gcc -O2 -o cprove src/cprove.c` then
   `UNIVB=1 ROTB=1 ./cprove data/ku_worlds.txt out.json 4 1 0 1 0 1 12 0 20000`
   (arguments: input, output, max split depth, leaf step, SI off, shifted orderings, all-arrangements off,
   best-first, best-first cutoff, finite-leaf size 0 = off, arrangement cap). The released certificates were
   produced in several runs with depth ≤ 3 (see `logs/`); any certificate set that passes steps 2–3 suffices.
5. Concrete replay on random graphs H + universal b: `python3 src/replay.py certs/<file>.json ku 6 10 25 6 3`.
6. Vertex-level tests: `geng -q -c -d5 9 | ./klbtest` after `gcc -O2 -o klbtest src/klbtest.c`;
   `geng -q -c 7 | python3 src/l1btest.py`.

## World format (`data/ku_worlds.txt`)
`r kinds x'_1..x'_r |E| pairs |N| pairs |T0| items` — r items numbered in X-order, kinds a string of P/S,
X' as signed items (i forward, ~i = −i−1 reversed), E/N point pairs, T0 empty for KD. The last item is the
anchor b (a point).

## Certificate format
JSON: `{"roots": [{"world": W, "cert": node}, …]}` with W = [kinds, X', E, N, T0] and node one of
`{"w": W, "t": "leaf", "chain": [arrangement, …]}` or
`{"w": W, "t": "split", "Y": ordering, "c": c, "cp": c', "ch": [node, …]}`
(c, c' are point indices or "F"/"L" = first/last vertex of Y).

## Trust base
Paper part: Lemmas 2.1–2.3, 3.2, Proposition 3.5, Theorem 3.6, Lemmas 4.2–4.6, soundness of the rules (§5).
Code part: `src/gen_worlds.py` + `klu.py` + `klgen.py` + `worldgen.py` + `anch.py` (world list) and
`src/verify_cert.py` + `src/coverage_ku.py` (checking). The prover is not trusted.

## Credit
The edge-deletion method, exits, Lemma 1 (crossing lemma, credited by them to Flandrin–Li–Shu), the world
calculus and the macro-leaf/port ideas are due to Estereg/math-results (kazazi-backbite-conjecture). Their code
was neither read nor run; everything here is an independent implementation. See KD_PROOF.md §7.
