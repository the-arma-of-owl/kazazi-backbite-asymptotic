# Independent audit of Theorem KD-Ore (30 Nov 2026)

**Verdict: AUDIT-PASS. No flaw found.** The audited file is `../certs/ore_certs.json.gz`, sha256 702f3c138aa6f6d246a534b0e0f7049a604a37de42e88292fd1d4aac0ef3ee9a.

The audit was done by a second Claude (Opus 5.5) agent, the same one that audited Theorem KD (`../../audit/AUDIT.md`), using its own code (`code/`).

- **Checker.** The auditor implemented the Ore split rule S_O and the pure naming split (Rule N) from the written definitions in `../ORE_PROOF.md` §1, without reading the prover's checker.
  - All 4486 roots are accepted. There are 5033 Ore splits and 1 Rule-N node; the 925,634 steps include 91,033 rotation steps.
  - There are no finite leaves and no suffix induction.
  - The statistics are identical to the prover's checker.
- **Coverage.** Coverage is 4486/4486, and the root worlds coincide exactly with the auditor's independently generated world list.
- **Mutations.** Mutated certificates are rejected, including every mutation of the Rule-N node.
- **Soundness.** The auditor re-derived:
  - σ₂(H+b) ≥ n;
  - the edge-deletion induction under Ore's condition (Theorem 3.6′);
  - Lemma 3.2;
  - Proposition 3.5;
  - the soundness of Rules S_O, N, L, R and K3.
- **Semantic replays.** The replays use no symbolic case enumeration: every leaf step is executed as a genuine backbite in a concrete graph. The concrete graphs are random Ore graphs with a universal vertex, most of them outside the range of Theorem KD.
  - 28,256 replays on the first 3532 certified worlds, all OK.
  - 7,632 replays on the 954 worlds certified later, all OK.
  - 300 targeted replays on the world that uses Rule N, all OK.
- **Direct checks.** Every graph with m ≤ 9 and σ₂ ≥ m − 1 has connected R(H). So do 2500 random edge-minimal Ore graphs with m = 10–12.

Not refereed by a human. No Lean formalization.
