# Lean formalization: Theorem 1 (with Lemmas 1–4), Facts A and B, and §6 item 3

The code uses Lean 4.37.0-rc1 and Mathlib v4.37.0-rc1. It has no `sorry`, `admit`, new `axiom` or `native_decide`. Every main theorem, including Theorem 1, depends only on `propext`, `Classical.choice` and `Quot.sound`. Run `lake env lean KazaziLean/Axioms.lean` for §1–§3 and §6 item 3, and `lake build KazaziLean.Thm1Axioms` for Theorem 1 and its parts. [`STATEMENTS.md`](STATEMENTS.md) puts each Lean statement next to the sentence of the paper it formalizes and lists every difference.

| Paper | Lean | Notes |
|---|---|---|
| §1 definitions | `IsHamPath`, `bbFront`, `bbBack`, `RGraph`, `RConnected` (`Defs.lean`) | Paths are lists. A path is identified with its reversal. |
| Backbites are invertible; the rotation fact ("Cycles") | `bbFront_invol`, `bbStep_symm`, `reachable_rotate` (`Lemmas.lean`) | |
| **Fact A** (crossings) | `factA`, `crossings_bounds`, `crossing_front` (`FactA.lean`) | Stated without truncated subtraction. |
| **Fact B** (interval reversal) | `factB` (`Forcing.lean`) | The cycle is written as a cyclic path starting at $a$. |
| Forcing graphs, **Lemma 1** | `IsForcing`, `lemma1` (`Forcing.lean`) | |
| **Lemma 3** (vertex extension), the key new tool | `lemma3` (`Lemma3*.lean`) | Fully proved, with the paper's hypotheses $\delta(H)\ge h/2+2$, $R(H)$ connected, $d\ge h/2+2$. |
| **Lemma 2** (forcing blow-up) | `lemma2`, `forcing_i`, `forcing_ii` (`Thm1/Lemma2*.lean`, `Thm1/Trail.lean`) | 0-based classes; the Euler-trail Claim uses edge multisets instead of labels. |
| Erdős's box theorem | `erdos_box`, `box_disjoint` (`Thm1/Box.lean`) | `box_disjoint` needs nonempty sides (`hne`). |
| Hoeffding without replacement | `hoeffding_wor` (`Thm1/Hoeffding.lean`) | Counting form, constant 2. |
| Dirac's theorem | `dirac` (`Thm1/Dirac.lean`) | |
| **Lemma 4** (typical core) | `lemma4`, `many_good_tuples` (`Thm1/Lemma4*.lean`) | Counting instead of probability; needs $k\ge1/\alpha+1$. |
| §5 | `good_order`, `extend_chain`, `exists_sstar` (`Thm1/GoodOrder.lean`, `Thm1/Extend.lean`, `Thm1/Theorem1.lean`) | Sample of size exactly $j$ for $x=u_r$. |
| **Theorem 1** | `theorem1`, `theorem1_connected`, `theorem1_fin`, `theorem1_fin_connected` (`Thm1/Theorem1.lean`) | `theorem1`: Preconnected; `theorem1_connected`: Connected (nonempty via `dirac`). |
| §6 item 3: Hamiltonicity is not sufficient | `hamiltonian_not_sufficient` (`Example.lean`) | Kernel `decide`. It proves that $R(G)$ is disconnected, but not the exact 18/4 split. |

**Not formalized:** the §6 computations other than item 3.

## The main statements

```lean
theorem theorem1_connected (γ : ℝ) (hγ : 0 < γ) :
    ∃ n₀ : ℕ, ∀ {V : Type v} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], n₀ ≤ Fintype.card V →
      (∀ x, (1 / 2 + γ) * (Fintype.card V : ℝ) ≤ G.degree x) → (RGraph G).Connected
```


```lean
theorem lemma3 (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
    (hH : RConnected (G.induce ({v}ᶜ : Set V)))
    (hδ : ∀ x : ↥({v}ᶜ : Set V),
      Fintype.card ↥({v}ᶜ : Set V) + 4 ≤ 2 * (G.induce ({v}ᶜ : Set V)).degree x)
    (hd : Fintype.card ↥({v}ᶜ : Set V) + 4 ≤
      2 * ((G.neighborFinset v).filter (· ∈ ({v}ᶜ : Set V))).card) :
    RConnected G
```

Here $H$ is `G.induce {v}ᶜ`, the graph $G$ with $v$ removed, and $h=|\{v\}^c|$.

## Building

```bash
cd lean
lake exe cache get                     # prebuilt Mathlib
lake build                             # about 20 s after Mathlib
lake build KazaziLean.Thm1Axioms       # Theorem 1 development + axioms
lake env lean KazaziLean/Axioms.lean   # prints the axioms of every main theorem
```

## How this was produced

- **Writing.** A Claude (Opus 5.5) agent wrote the Lean code.
- **Checking.** The coordinating Claude session then:
  - read the definitions and every main statement and compared them with the paper;
  - checked the files for `sorry`, `axiom`, `native_decide`, `implemented_by` and kernel-skipping options;
  - rebuilt everything from a clean state in this standalone project and confirmed the axioms.

## Theorem 1 files

The proof of Theorem 1 is in `KazaziLean/Thm1/` (about 4,300 lines). It is built separately from the default target: `lake build KazaziLean.Thm1Axioms` builds it and prints the axioms of every component. [`THM1_PLAN.md`](THM1_PLAN.md) records the development: the plan, the correspondence with the paper and the points noted while formalizing.
