# Research record (raw working material), published 30 November 2026

This folder holds the project's working folders as of the evening of 30 November 2026: agent reports, proof notes, code, certificates, data and logs. Until now most of it was kept private, and only SHA-256 commitments were published in [`../sealed/`](../sealed/). By the author's decision everything is now public.

**Current status of the anchored backbite conjecture: [`STATUS_ANCHORED.md`](STATUS_ANCHORED.md).** It is not proved. It reduces to one open lemma (the Reversal Lemma for even n) plus 8 uncertified finite cases. New and proved here: the Cycle Lemma and the Reversal Lemma at the anchor.

## Contents

| folder | topic |
|---|---|
| `attack/A_induction/` | induction route: the odd step FE(2h) ⇒ FE(2h+1) (Φ-lemma, Γ(m)) and the obstruction for the even step |
| `attack/B_certificates/` | reduction R1, anchored calculus, Theorem KD certificates (published in [`../kd/`](../kd/)), KD-Ore, the 141 KL_b certificates |
| `attack/C_asymptotic/` | anchored asymptotics: δ ≥ (2/3+γ)n (paper §10), and the reduction of (1/2+γ)n to an extremal statement |
| `attack/CL3/` | **proof of the Cycle Lemma** (`notes/CL_PROOF.md`), plus the KL_b closure in `klb/`: RL_b proof, partial results on RL, certificates, checker, verification output |
| `attack/D_deficient/` | independent audit of Theorem KD; KD-Ore release |
| `attack/E_threshold/` | exact thresholds t(n) (paper §11) |
| `attack/F_cyclelemma/`, `attack/F2_cl/` | earlier work on the Cycle Lemma: Lemma J, and counterexamples to simpler routes |
| `attack/G_switch/` | switch chains on Hamiltonian cycles (paper §9) |
| `attack/H_blstar/` | the extremal statement (BL-star) disproved; repaired reduction Theorem D′; conjecture (BL-bip) |
| `attack/KLB_final/` | plain depth-4 KL_b runs (all failed or ran out of memory) |
| `prior_art/` | novelty and literature scans |
| `working_2026-11-29/` | earlier working copies: anchored-conjecture computations, Lean, audit |
| `astra_2026-11-30/` | GPT-6.2 Astra's partial results on the Reversal Lemma, with our request |
| `coordinator_2026-11-30/` | small experiments of the coordinating session on the Reversal Lemma |

## Layout

- Every `certs/`, `data/` and `logs/` directory is stored as a deterministic `<dir>.tar.xz`, and so are the two `*_release/` folders of attack B. To unpack all of them, run from the repository root:

      find research -name '*.tar.xz' -execdir tar -xJf {} \;

  `attack/CL3/klb/certs/final/` and `final_rl/` (the certificates behind the counts in the status file) are also kept unpacked.
- Exact duplicates are not stored twice. [`OMITTED.txt`](OMITTED.txt) lists them, with their SHA-256 and the place of the identical file.
- Not included:
  - third-party documents (copies of documents from Estereg's repository, and a literature PDF);
  - compiled binaries and caches.
- The local home directory is replaced by `/home/user` in all files.

## Caveats

- These are raw working notes written by Claude (Anthropic, Opus 5.5) agents and the coordinating Claude session, directed by Efe Çam.
- Some notes contain statements that were later corrected; for example, early notes claimed the conditional package "FE ⟸ RL" was complete. Headers that say "private" or "unpublished" date from before this release.
- [`STATUS_ANCHORED.md`](STATUS_ANCHORED.md) is the current summary.
- Errors are possible. Please open an issue if you find one.
