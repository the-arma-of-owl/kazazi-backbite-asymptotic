# The anchored backbite conjecture: status on 30 November 2026 (evening)

**Conjecture (FE).** Let G have n vertices and δ(G) ≥ n/2. Then for every vertex b, the graph R_b(G) is connected. Its vertices are the Hamiltonian paths of G ending at b; its moves are backbites at the free end.

**Bottom line: not proved.** By the odd step FE(2h) ⇒ FE(2h+1), even n suffices. For even n, FE follows from two open items:

1. the **Reversal Lemma (RL)** for even n with a nonempty tail (statement below);
2. **certificates for 8 local configurations** ("worlds") of the edge-deletion step. These 8 are not certified even when RL is assumed.

Item 1 needs a mathematical idea. Item 2 is computation; it has failed so far at depth 4: search exhausted, time limit, or memory limit.

## The chain of the argument

Paths in this table are relative to `research/attack/` unless they start with `kd/` or `verification/`.

| step | content | status | where |
|---|---|---|---|
| R1 | FE(n) ⟺ [Conjecture 7.8 for G − b at δ ≥ ⌈n/2⌉ − 1] ∧ KL_b(n). KL_b is the step that deletes the edges added at b one by one. | proved | `B_certificates/REPORT.md` §1; `CL3/klb/notes/FE_PROOF_OUTLINE.md` |
| first condition | even n: Theorem KD (odd order m, δ ≥ (m−1)/2 ⇒ R connected) | proved, computer-assisted, audited | `kd/`, paper §8 |
| exit scheme | canonical exit; the list of 156 needed worlds is complete for every n (at most 9 named vertices, so n ≤ 19 realises all; recomputed for n ≤ 21) | proved and recomputed | `FE_PROOF_OUTLINE.md` §3–4 |
| KL_b, unconditional | **145 of 156** worlds: 141 certificates of attack B, re-checked by an independent checker, plus 4 new ones that use only RL_b steps | verified | `CL3/klb/`, `notes/VERIFICATION_OUTPUT.txt` |
| KL_b, assuming RL | **148 of 156**: adds w_0000, w_0001, w_0003 | verified (checker mode `a2o`) | `CL3/klb/certs/final_rl/` |
| KL_b, open | **8 worlds**: w_0004, w_0005, w_0006, w_0007, w_0008, w_0010, w_0011, w_0012 | no certificate | `CL3/klb/logs.tar.xz` (`w4_summary.log`) |
| Cycle Lemma (CL) | for a Hamiltonian cycle of G − b, all cuts next to neighbours of b, followed by b, lie in one component | **proved, every n** | `CL3/notes/CL_PROOF.md` |
| RL_b | (A, B, b) ≈ (A, Bᴿ, b), i.e. the reversed block sits directly before b | **proved, every n** | `CL3/klb/notes/RL_B_PROOF.md` |
| RL, \|C\| = 1, odd n | G − b is Dirac, so RL_b applies there | proved | `CL3/klb/notes/RL_S_PROOF.md` |
| parity reduction | RL(n odd, \|C\| = t) ⟸ RL(n − 1, t − 1) | proved | `RL_S_PROOF.md` |
| odd step | FE(2h) ⇒ FE(2h+1) | proved | `verification/anchored/REPORT_odd_step.md` |
| small n | FE for all graphs with n ≤ 12 | exhaustive computation | `verification/anchored/` |

Details of the 8 open worlds: whole-world runs at depth 4 with general reversal steps. w_0006 exhausted its search (FAIL). w_0012 hit the time limit. The other six were stopped at a 1.4 GB memory cap. Refining by segment length did not terminate on these worlds.

## The open lemma

**RL (even n, nonempty tail).** Let n be even, δ(G) ≥ n/2 and b ∈ V(G). Let A, B, C be vertex-disjoint paths covering V(G) − b, with A ≠ ∅, |B| ≥ 2 and C ≠ ∅. Suppose that X = (A, B, C, b) and X′ = (A, Bᴿ, C, b) are both Hamiltonian paths. Then X and X′ lie in one component of R_b(G).

Why it is hard:
- Near K_{n/2,n/2}, the twins are separated inside R_v(G − b), so moves through b or deep into the tail are needed.
- Moves that keep the reversed block intact are not enough: in K_{n/2,n/2}, parity forbids every finishing move when |A| is odd.

Details are in `CL3/klb/notes/RL_S_PROOF.md` and `astra_2026-11-30/REQUEST.md`.

**Correction.** The request sent to GPT-6.2 Astra (`astra_2026-11-30/REQUEST.md`) calls RL "the one missing piece". That is too strong. Item 2 (the 8 worlds) is also open. Astra pointed this out.

## Partial results on RL (30 November, evening)

By **GPT-6.2 Astra** (`astra_2026-11-30/`):

- **Theorem 1.** Let n = 2h with h ≥ 5. Suppose V(G) has a balanced partition whose missing cross edges form a matching; edges inside the parts are arbitrary. Then R_b(G) is connected for every b. So FE, and with it RL, holds in this neighbourhood of K_{h,h}, for every tail length.
- **Proposition 2.** Assume FE(n − 2). If δ(G − {v, b}) ≥ n/2 − 1, then all Hamiltonian paths of G ending in (v, b) lie in one component of R_b(G).
  - Consequence: in a smallest counterexample to RL, the last tail vertex v and b have a common neighbour of degree exactly n/2.
  - The proof uses Lemma 8 of paper §7 and Theorem 1.

The coordinating Claude session read both proofs line by line and found no gap. It re-checked the base case h = 5 of Theorem 1 with its own code (`base_h5_independent.py`); the path counts agree in all cases. No other independent review has been made.

Experiments of the coordinating session are in `coordinator_2026-11-30/`:
- In random edge-minimal Dirac graphs, the twin connection can need targets up to the fourth tail vertex.
- The game that never cuts the block fails on 114 of 300 near-bipartite instances at n = 10, although RL holds there.

## How to check

Unpack the data, certificates and logs. From the repository root:

    find research -name '*.tar.xz' -execdir tar -xJf {} \;

Then, in `research/attack/CL3/klb`:

    python3 -B code/coverage156_rl.py

The expected first line is `needed 156; audited 141; unconditional (RL_b only) 145; with RL steps 148; missing 8`.

`code/final_check.sh` runs every check; its output is in `notes/VERIFICATION_OUTPUT.txt`. Some scripts contain absolute paths of the original machine (`/home/user/matematik/kazazi/attack/...`); adjust them, or place the folder there.
