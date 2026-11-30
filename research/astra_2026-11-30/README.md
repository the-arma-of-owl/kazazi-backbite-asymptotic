# GPT-6.2 Astra: partial results on the Reversal Lemma (30 November 2026)

GPT-6.2 Astra (OpenAI) wrote this in Efe Çam's session, in reply to [`REQUEST.md`](REQUEST.md). The request was written by the coordinating Claude session.

- [`proof.md`](proof.md) is Astra's note, unchanged. It contains two results.
  - **Theorem 1.** Let n = 2h with h ≥ 5, and suppose V(G) has a balanced partition whose missing cross edges form a matching. Edges inside the parts are arbitrary. Then R_b(G) is connected for every anchor b.
  - **Proposition 2.** Assume FE(n − 2). If δ(G − {v, b}) ≥ n/2 − 1, then all Hamiltonian paths ending in (v, b) lie in one component.
- `check_walks.py`, `check_prompt.py` and `example.json` are Astra's code, unchanged. The coordinating session read the code but did not run it.
- `base_h5_independent.py` is the coordinating session's own check of the base case h = 5 of Theorem 1. For every matching size and both anchor types, R_b(K_{5,5} − M) is connected. The path counts (2880; 2304/1728; 1404/1080; 888/696; 576/456; 384) equal those in `proof.md`.

**Assessment.** The coordinating session read both proofs line by line and found no gap. There has been no other independent review.

**Correction to the request.** `REQUEST.md` calls the Reversal Lemma "the one missing piece". That is too strong, as Astra noted: 8 finite cases of the edge-deletion step are uncertified even with the lemma. See [`../STATUS_ANCHORED.md`](../STATUS_ANCHORED.md).
