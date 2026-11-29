# Theorem 1 in Lean: plan, statements and status

Branch `thm1-lean` (local only, never pushed). Toolchain as in `README.md` (Lean 4.37.0-rc1,
Mathlib v4.37.0-rc1). This file is the hand-over document between sessions: read it first.

* New code lives in `KazaziLean/Thm1/*.lean`; `KazaziLean/Thm1.lean` imports all of it and
  `KazaziLean/Thm1Axioms.lean` prints the axioms of every component.
* The default target (`lake build`) is **unchanged** and still sorry-free. The Theorem 1
  development is built separately:

  ```bash
  cd lean
  lake build KazaziLean.Thm1Axioms      # builds the Thm1 files and prints their axioms
  lake env lean KazaziLean/Thm1/<File>.lean
  ```
  Each file takes 1–5 s after Mathlib; no detached job is needed.
* "Proved" below means: no `sorry`/`admit`/`axiom`/`native_decide`, and `#print axioms` shows
  only `propext`, `Classical.choice`, `Quot.sound`.

---

## 0. Status at a glance

**Theorem 1 is fully formalized.** Every component below is proved: no `sorry`, `admit`,
`axiom`, `native_decide`, `implemented_by` or heartbeat/kernel options in `Thm1/`, and
`lake build KazaziLean.Thm1Axioms` prints `[propext, Classical.choice, Quot.sound]` for every
listed theorem, including `theorem1` and `theorem1_fin`. The default target (`lake build`) is
unchanged and still builds. About 4,200 lines in `Thm1/`.

| Component | Lean name | File | Status |
|---|---|---|---|
| `T_k`, blow-up `J`, class sizes | `tk`, `blowup`, `csize` | `Thm1/Blowup.lean` | definitions |
| Lemma 2 (ii) | `forcing_ii`, `ham_reaches_cycle` | `Thm1/Lemma2Force.lean` | proved |
| Lemma 2 (i), trail claim | `Trail.trail_claim`, `Trail.sum_edges_count` | `Thm1/Trail.lean` | proved |
| Lemma 2 (i), realisation, multiplicities | `ceq_twin_rev`, `ceq_of_revRTG`, `ceq_of_map_eq`, `edges_eq` | `Thm1/Lemma2Cycles.lean` | proved |
| **Lemma 2** | `lemma2`, `forcing_i` | `Thm1/Lemma2.lean` | **proved** |
| Erdős box theorem | `erdos_box`, `box_disjoint` | `Thm1/Box.lean` | proved (see §1, item 6) |
| Hoeffding w/o replacement | `hoeffding_wor` | `Thm1/Hoeffding.lean` | proved, paper's constant 2 |
| Dirac's theorem | `dirac` | `Thm1/Dirac.lean` | proved |
| Iso-invariance of `RConnected` | `rConnected_of_iso` | `Thm1/Iso.lean` | proved |
| Good tuples | `IsGoodTuple`, `many_good_tuples` | `Thm1/Lemma4Good.lean` | proved |
| **Lemma 4** | `lemma4` (+ `exists_tk_relabel`, `typical_count`, `core_of_box`) | `Thm1/Lemma4.lean` | **proved** |
| §5 iterated Lemma 3 | `extend_chain`, `extend_one`, `rConnected_induce_univ` | `Thm1/Extend.lean` | proved |
| §5 claim (1), good order | `good_order` | `Thm1/GoodOrder.lean` | proved |
| §5 choice of `s*` | `exists_sstar` | `Thm1/Theorem1.lean` | proved |
| **Theorem 1** | `theorem1`, `theorem1_fin`; `theorem1_connected`, `theorem1_fin_connected` (`Connected`, via `dirac`) | `Thm1/Theorem1.lean` | **proved** |
| Lemma 1, Lemma 3, Facts A/B | `lemma1`, `lemma3`, `factA`, `factB` | (main branch files) | reused unchanged |

---

## 1. Issues found in the paper's proof

**No gap or error affecting correctness was found.** Every step of Lemma 2, Lemma 4 and §5 was
formalized essentially as written. Points worth recording (none needs a change to the paper;
items 1, 2, 6 could be mentioned as precision remarks):

1. *Lemma 2, Advancing.* The paper says the new class index `m` "exceeds `i`". In fact
   `m ≥ i+2`. Harmless.
2. *Lemma 4, first condition* needs `α(k−1) ≥ 1`, i.e. `k ≥ 1/α + 1`, where the paper writes
   `k ≥ 1/α` (the bound `(1/2+16α)(k−1) ≥ (1/2+15α)k` uses `αk ≥ 1/2 + 16α`). Irrelevant since
   `k` is large.
3. *Lemma 4 uses Dirac's theorem* on `F − {b,c}` (`k − 2 ≥ 3` vertices); Dirac had to be
   formalized (not in Mathlib). The Lean proof starts the cycle at `a` and prepends `b, c`
   instead of deleting a cycle edge — the same `T_k`.
4. *`RConnected` is `Preconnected`* (as in the main branch). Under `δ ≥ (1/2+γ)n` Hamiltonian
   paths exist (`dirac`), so this is no weakening in substance.
5. *Lemma 2 (i), the Euler-trail Claim.* Labels are not needed; "same multiset of unordered class
   pairs" suffices and is what is formalized.
6. *Erdős box, disjointness* (a Lean-statement point, not a paper error): "if all tuples have
   distinct coordinates, the `D_i` are pairwise disjoint" needs the sides to be nonempty
   (otherwise the box has no transversals). `box_disjoint` therefore has the extra hypothesis
   `hne : ∀ i, (D i).Nonempty`; in Lemma 4, `L = t + k ≥ 1`.
7. *§5, a vertex in position `r ≤ j+1`.* The Lean proof conditions on `y ∈ U_{j+1}` and uses the
   sample `U_{j+1} ∖ {y}` of size exactly `j` with `d_{U_j}(y) ≥ d_{U_{j+1}∖{y}}(y) − 1`, instead
   of the paper's sample of size `j−1` or `j`. Same constants (`4αs ≥ 3`).
8. *§5, `hsum`* uses partial sums of the paper's series (implied by the paper's condition).

The paper on `main` is now v1.2 (precision fixes from an audit, no mathematical change); the
statements here match v1.2 as well (checked: the diff v1.1 → v1.2 touches no statement).

## 2. Statements and their correspondence with the paper

General conventions (as in `STATEMENTS.md`): a graph is `G : SimpleGraph V` with
`[Fintype V] [DecidableEq V]`; `n = Fintype.card V`; `d_S(x) = |N(x) ∩ S|` is written
`(S.filter (G.Adj x)).card`; `G[S]` is `G.induce (S : Set V)`; `R(G)` connected is
`RConnected G`. Real-number inequalities are stated in `ℝ` with casts, exactly as in the paper
(no rounding).

### 2.1 `T_k` and `J(s₁,…,s_k)` (`Thm1/Blowup.lean`)

**Paper.** "For `k ≥ 4`, let `T_k` be the path `1,2,…,k` together with the edge `{k−2,k}`. …
each vertex `i` of `T_k` is replaced by an independent set `W_i` with `|W_i| = s_i`; each edge
`ij` of `T_k` is replaced by the complete bipartite graph between `W_i` and `W_j`."

```lean
def tk (k : ℕ) : SimpleGraph (Fin k) :=
  SimpleGraph.fromRel fun i j => (i : ℕ) + 1 = j ∨ ((i : ℕ) + 3 = k ∧ (j : ℕ) + 1 = k)
def blowup {k : ℕ} (f : V → Fin k) : SimpleGraph V := (tk k).comap f
def csize {k : ℕ} (f : V → Fin k) (i : ℕ) : ℕ := (univ.filter fun x => (f x : ℕ) = i).card
```

Differences:
* 0-based: paper class `i` is Lean class `i − 1`. The extra edge `{k−2,k}` becomes `{k−3,k−1}`.
* Instead of building a new vertex set, `J` lives on any finite `V` with a *class map*
  `f : V → Fin k`; `W_i = f⁻¹(i)`, `s_i = csize f i`. `x ~ y` iff `f x ~ f y` in `T_k`, which is
  exactly "independent classes, complete bipartite between adjacent classes". Every
  `J(s₁,…,s_k)` is (isomorphic to) such a `blowup f`, and this form is what Lemma 4 needs
  (`f` = "which `S_i` contains the vertex" on the subtype `S`).

### 2.2 Lemma 2 (`Thm1/Lemma2.lean`)

**Paper.** "If `1 ≤ s₁ < s₂ < ⋯ < s_{k−2} < s_{k−1} = s_k`, then `J(s₁,…,s_k)` is forcing."

```lean
theorem lemma2 {k : ℕ} (hk : 4 ≤ k) (f : V → Fin k) (h1 : 1 ≤ csize f 0)
    (hlt : ∀ i, i + 3 ≤ k → csize f i < csize f (i + 1))
    (heq : csize f (k - 2) = csize f (k - 1)) :
    IsForcing (blowup f)
```

* `hk`: the paper's standing assumption `k ≥ 4` (definition of `T_k`).
* `h1`: `1 ≤ s₁`. `hlt` for `i = 0,…,k−3`: `s₀ < s₁ < ⋯ < s_{k−2}` (paper `s₁ < ⋯ < s_{k−1}`).
  `heq`: `s_{k−2} = s_{k−1}` (paper `s_{k−1} = s_k`).
* `IsForcing` is the main branch's definition (Lemma 1), unchanged.

### 2.3 Erdős's box theorem (`Thm1/Box.lean`)

**Paper.** "For all `k, L` and `c > 0` there is `n₁` such that, for `n ≥ n₁`, every family of at
least `cnᵏ` ordered `k`-tuples from `[n]ᵏ` contains a box `D₁×⋯×D_k` with `|D_i| = L` for all
`i`. … If all tuples in the family have pairwise distinct coordinates, the sets `D_i` are
pairwise disjoint."

```lean
theorem erdos_box (k L : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ n₁ : ℕ, ∀ {α : Type u} [Fintype α] [DecidableEq α], n₁ ≤ Fintype.card α →
      ∀ F : Finset (Fin k → α), c * (Fintype.card α : ℝ) ^ k ≤ F.card →
        ∃ D : Fin k → Finset α, (∀ i, (D i).card = L) ∧
          ∀ g : Fin k → α, (∀ i, g i ∈ D i) → g ∈ F
theorem box_disjoint {k : ℕ} {α : Type u} [DecidableEq α] {F : Finset (Fin k → α)}
    (hinj : ∀ g ∈ F, Function.Injective g) {D : Fin k → Finset α}
    (hne : ∀ i, (D i).Nonempty)
    (hD : ∀ g : Fin k → α, (∀ i, g i ∈ D i) → g ∈ F) :
    Pairwise fun i j => Disjoint (D i) (D j)
```

* `[n]` is any finite type `α` of size `n` (equivalent).
* "contains a box" = every tuple of the box lies in `F`.
* `n₁` depends only on `k, L, c` (it is chosen before `α` and `F`).
* **Mathlib check.** Mathlib v4.37.0-rc1 has `SimpleGraph.zarankiewicz` (the function, with
  monotonicity/`extremalNumber` comparisons) and `ErdosStoneSimonovits.lean` (graph case), but
  no Kővári–Sós–Turán upper bound and no hypergraph box theorem. It does have the power-mean
  inequality `pow_sum_div_card_le_sum_pow` (`Mathlib/Algebra/Order/Chebyshev.lean`), which is the
  only analytic input of the proof (§5.1).

### 2.4 Hoeffding (`Thm1/Hoeffding.lean`)

**Paper.** "Let `X` be the number of marked elements in a uniform random sample without
replacement of size `q ≥ 1` from a finite population. Then `Pr[X ≤ 𝔼X − u] ≤ e^{−2u²/q}` for
every `u ≥ 0`."

```lean
theorem hoeffding_wor {β : Type*} [Fintype β] [DecidableEq β] (N : Finset β) (q : ℕ)
    (hq : 1 ≤ q) (u : ℝ) (hu : 0 ≤ u) :
    ((univ.filter fun a : Fin q ↪ β =>
        ((univ.filter fun i => a i ∈ N).card : ℝ) ≤ q * N.card / Fintype.card β - u).card : ℝ) ≤
      Real.exp (-2 * u ^ 2 / q) * Fintype.card (Fin q ↪ β)
```

* Probability = counting: a uniform sample without replacement of size `q` is a uniform
  injective sequence `Fin q ↪ β` (same law of `X` as an unordered sample); `𝔼X = q|N|/|β|`.
* **Mathlib check.** Mathlib has Hoeffding for *independent* sub-Gaussian variables
  (`ProbabilityTheory.measure_sum_ge_le_of_iIndepFun`) and Hoeffding's lemma
  (`hasSubgaussianMGF_of_mem_Icc`, in `Probability/Moments/SubGaussian.lean`), but nothing for
  sampling without replacement. Planned proof: §5.2.

### 2.5 Dirac (`Thm1/Dirac.lean`) and isomorphism invariance (`Thm1/Iso.lean`)

```lean
theorem dirac (F : SimpleGraph W) [DecidableRel F.Adj] (h3 : 3 ≤ Fintype.card W)
    (hδ : ∀ x, Fintype.card W ≤ 2 * F.degree x) :
    ∃ c : List W, IsHamPath F c ∧ IsCyclic F c
theorem rConnected_of_iso {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    (h : RConnected G) : RConnected G'
```

Dirac: "`m ≥ 3` vertices, `δ ≥ m/2` ⇒ Hamiltonian cycle"; a Hamiltonian cycle is a cyclic
Hamiltonian path (`IsCyclic`, as in the main branch). Iso-invariance is not in the paper (it is
implicit everywhere "`G` obtained by adding a vertex", "`G[S]` contains `J`").

### 2.6 Lemma 4 (`Thm1/Lemma4.lean`)

**Paper.** "Fix `0 < α ≤ 1/32`. Let `G` have `n` vertices and `δ(G) ≥ (1/2+16α)n`, and let `s*`
be any constant. For `n` sufficiently large (depending on `α, s*`) there is `S ⊆ V(G)` with:
`s* ≤ |S| = s ≤ s**(α,s*)`; `R(G[S])` is connected; `d_S(x) ≥ (1/2+8α)s` for every `x ∈ S`;
`d_S(x) ≥ (1/2+8α)s` for all but at most `αn/2` vertices `x ∈ V(G)`."

```lean
theorem lemma4 (α : ℝ) (hα : 0 < α) (hα32 : α ≤ 1 / 32) (sstar : ℕ) :
    ∃ sstarstar : ℕ, ∃ n₁ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      n₁ ≤ Fintype.card V →
      (∀ x, (1 / 2 + 16 * α) * (Fintype.card V : ℝ) ≤ G.degree x) →
      ∃ S : Finset V, sstar ≤ S.card ∧ S.card ≤ sstarstar ∧
        RConnected (G.induce (S : Set V)) ∧
        (∀ x ∈ S, (1 / 2 + 8 * α) * (S.card : ℝ) ≤ (S.filter (G.Adj x)).card) ∧
        ((univ.filter fun x => ((S.filter (G.Adj x)).card : ℝ) < (1 / 2 + 8 * α) * S.card).card
          : ℝ) ≤ α * Fintype.card V / 2
```

Line by line: `s*` ↦ `sstar : ℕ` ("any constant"; a natural number suffices since only
`s* ≤ |S|` is used); `s**(α,s*)` ↦ `sstarstar`, chosen after `α, sstar` and before `G`;
"`n` sufficiently large (depending on `α, s*`)" ↦ `∃ n₁` before `G`, hypothesis
`n₁ ≤ card V`; the four bullets are the four conjuncts. The paper's `α ≤ 1/32` is `hα32`.

### 2.7 §5 and Theorem 1 (`Thm1/Theorem1.lean`)

**Paper.** "**Theorem 1.** For every `γ > 0` there is `n₀(γ)` such that every graph `G` on
`n ≥ n₀(γ)` vertices with `δ(G) ≥ (1/2+γ)n` has a connected backbite reconfiguration graph
`R(G)`."

```lean
theorem theorem1 (γ : ℝ) (hγ : 0 < γ) :
    ∃ n₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], n₀ ≤ Fintype.card V →
      (∀ x, (1 / 2 + γ) * (Fintype.card V : ℝ) ≤ G.degree x) → RConnected G
theorem theorem1_fin (γ : ℝ) (hγ : 0 < γ) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ G : SimpleGraph (Fin n), ∀ [DecidableRel G.Adj],
      (∀ x, (1 / 2 + γ) * (n : ℝ) ≤ G.degree x) → RConnected G
```

**Existential form of `n₀`.** `n₀` is chosen after `γ` only, before the vertex type and the
graph: this is exactly "there is `n₀(γ)`". `δ(G) ≥ (1/2+γ)n` is "every degree is
`≥ (1/2+γ)n`" in `ℝ`. `theorem1_fin` is the same statement for `V = Fin n` and is derived from
`theorem1` (already proved, modulo `theorem1`).

Intermediate §5 statements:

```lean
theorem extend_chain (G : SimpleGraph V) [DecidableRel G.Adj] (A₀ : Finset V) (u : List V)
    (hu : u.Nodup) (hdisj : ∀ x ∈ u, x ∉ A₀) (h0 : RConnected (G.induce (A₀ : Set V)))
    (hstep : ∀ j (hj : j < u.length), ∀ x ∈ insert u[j] (A₀ ∪ (u.take j).toFinset),
      (A₀ ∪ (u.take j).toFinset).card + 4 ≤
        2 * ((A₀ ∪ (u.take j).toFinset).filter (G.Adj x)).card) :
    RConnected (G.induce ((A₀ ∪ u.toFinset : Finset V) : Set V))
theorem good_order (α : ℝ) (hα : 0 < α) (G : SimpleGraph V) [DecidableRel G.Adj]
    (S U : Finset V) (hSU : Disjoint S U) (h4 : 3 ≤ 4 * α * S.card)
    (hsum : ∀ J : ℕ, ∑ j ∈ Icc 1 J,
      ((S.card : ℝ) + j + 1) * Real.exp (-32 * α ^ 2 * (S.card + j)) < 1)
    (hS : ∀ x ∈ S ∪ U, (1 / 2 + 8 * α) * (S.card : ℝ) ≤ (S.filter (G.Adj x)).card)
    (hU : ∀ x ∈ S ∪ U, (1 / 2 + 14 * α) * (U.card : ℝ) ≤ (U.filter (G.Adj x)).card) :
    ∃ u : List V, u.Nodup ∧ u.toFinset = U ∧
      ∀ j < U.card, ∀ x ∈ S ∪ (u.take (j + 1)).toFinset,
        ((S.card : ℝ) + j) / 2 + 2 ≤ ((S ∪ (u.take j).toFinset).filter (G.Adj x)).card
```

* `extend_chain` is "By (1), `δ(H_j) ≥ |H_j|/2+2` and `u_{j+1}` has at least `|H_j|/2+2`
  neighbours in `H_j`. So Lemma 3 gives, inductively, …" and also "Adding `B`". The condition
  `|A|+4 ≤ 2 d_A(x)` is `d_A(x) ≥ |A|/2+2`, as in `lemma3`.
* `good_order` is claim (1) with "with positive probability" replaced by "there exists" — the
  only thing used. `hsum` uses partial sums of the paper's series
  `Σ_{j≥1}(s+j+1)e^{−32α²(s+j)} < 1` (implied by it, since the terms are positive).

---

## 3. Lemma 2: proof plan and status

### 3.1 Property (ii) (`Thm1/Lemma2Force.lean`)

Bad-edge count `badCount J l` = number of consecutive pairs of `l` not adjacent in `J`.
Key identity: for `2 ≤ j < |l|` with `J.Adj l[0] l[j]`,
`badCount (bbFront l j) + [l[j-1] l[j] bad] = badCount l`.
Reachability "up to reversal" `RR l l'` (`RTG (BBStep J)` to `l'` or `l'.reverse`), which is
transitive because `BBStep` commutes with reversal (front ↔ back).

* Counting lemma (`exists_pred_not_mem`): in an ordering with `l[0] ∉ T` and `|B| < |T|`, some
  `j ≥ 1` has `l[j] ∈ T`, `l[j−1] ∉ B` (predecessor map is injective).
* Phase A (advancing, paper "Advancing"): induction on `k − f(head)`.
* Phase B: Phase A on the reversal (the other endpoint).
* Phase C (paper "Closing"): `T = W_{c'} ∪ W_{k−3}`, `B = W_c ∪ W_{k−4}`.
* Phase D (paper "Descending"): rotate a `J`-cyclic ordering until a bad edge is deleted
  (induction on the position of the first bad edge).
* Strong induction on `badCount` gives (ii). With `badCount = 0` phases A–C give the
  "last sentence of (ii)": every Hamiltonian path of `J` reaches a cyclic one in `R(J)`.

### 3.2 Property (i), realisation of reversals (`Thm1/Lemma2Cycles.lean`)

`CEq c c'` = reachability in `R(J)` of two cyclic Hamiltonian paths. Rotation
(`reachable_rotate`) and Fact B (`factB`) give: reversing the interval strictly between two
*twins* (same class), and reversing an interval whose two *end vertices* are twins, preserve
`CEq`. Swap of two twins = the two reversals (paper "Finally, two vertices x,y of the same class
can be swapped").

### 3.3 Property (i), the trail claim (`Thm1/Trail.lean`)

Generic lists `L : List β` with a class map `g : β → α`; `RevStep`: reverse the part strictly
between two positions with equal `g`-value. Edge multiset `E(w)` of a word = multiset of
`s(w_t, w_{t+1})`. Claim: if `L, L'` have the same first and last class and
`E(L.map g) = E(L'.map g)`, then `L →* L''` with `L''.map g = L'.map g`. Proof as in the paper
(cases 1–3 and "recurse on the suffix"), with "same labelled edges" replaced by "same edge
multiset".

### 3.4 Property (i), multiplicities (`Thm1/Trail.lean` and `Lemma2Cycles.lean`)

Degree identity for closed words of cyclic orderings, and solving the `T_k` incidence system
(path from leaf `0`, then the triangle), giving `E` equal for all Hamiltonian cycles of `J`.

### 3.5 Status
All proved (see §0).

---

## 4. Lemma 4: proof outline (as implemented)

Probability replaced by counting over `Fin k ↪ V` (tuples of distinct vertices).

1. **Good tuples.** `IsGood Q` exactly as in the paper. Count bad tuples with `hoeffding_wor`:
   * condition 1, position `i`: fix `a i = x`; the other entries form an injective sequence in
     `V \ {x}` (a bijection `{a : Fin k ↪ V // a i = x} ≃ (Fin (k-1) ↪ {y // y ≠ x})`);
   * condition 2: double counting `Σ_a #{x : d_{Q(a)}(x) < …} = Σ_x #{a : …}` and Markov
     (= the same double count).
   Result: `#good ≥ |Fin k ↪ V| / 2 ≥ nᵏ/4` for `k ≥ k₀(α)`, `n ≥ n₀(k)`.
2. **Box.** Pigeonhole over the `2^{k(k-1)/2}` labelled graphs on `Fin k`
   (`Finset.exists_le_card_fiber_of_mul_le_card`), then `erdos_box`, `box_disjoint`.
3. **`F ⊇ T_k`.** Common neighbour, `dirac` on `F − {b,c}` (a subtype of `Fin k`), relabel by
   a permutation `σ` of `Fin k` (compose `f` with `σ`).
4. **Choice of `S`.** `s_i = t+i+1` (0-based) for `i < k−1`, `s_{k−1} = t+k−1`; `S_i ⊆ D_i`;
   `J = blowup f ≤ G[S]`; `lemma1` + `lemma2` (+ `rConnected_of_iso` is not needed if `J` is
   built directly on the subtype `S`).
5. **Degrees inside `S`** and **most outside vertices are typical**: averaging over the product
   `S₁ × ⋯ × S_k` (`Fintype.piFinset`), all arithmetic in `ℝ`.

## 5. Tools: proof outlines (as implemented)

### 5.1 `erdos_box`
Induction on `k` (`Fin.snoc`). Step: `deg(t) = #{x : snoc t x ∈ F}` for `t : Fin k → α`;
`Σ_t deg(t)^L ≥ n^{k}·(cn)^L / n^{…}` by `pow_sum_div_card_le_sum_pow`; ordered `L`-tuples with
a repeated entry contribute `≤ L² n^{L−1}·n^k`; so some injective `L`-tuple `x` has
`≥ (c^L/2) n^k` common extensions `t`; recurse with `c' = c^L/2` and `D_k = {x₁,…,x_L}`.

### 5.2 `hoeffding_wor`
Exponential moment by counting: for `z > 0` and `p = |N|/|β|`,
`Σ_{a : Fin q ↪ β} z^{X(a)} ≤ |Fin q ↪ β| · (1 − p + p z)^q`.
Induction on `q` (extend an injective sequence by one new element): the step reduces to
`Σ_a z^{X(a)}((q−1)p − X(a)) · (z − 1) ≤ 0`, which holds *pointwise after subtracting the
constant* `z^{(q−1)p}` because `Σ_a ((q−1)p − X(a)) = 0` (symmetry) and
`(z^{X} − z^{m})(m − X)(z−1) ≤ 0`. Then Markov and Hoeffding's lemma
`(1 − p + p e^{−λ}) e^{λp} ≤ e^{λ²/8}` (from Mathlib's `hasSubgaussianMGF_of_mem_Icc` applied to
a two-point measure, or proved directly), with `λ = 4u/q`.

### 5.3 `good_order`
Random ordering = uniform `Fin M ↪ U` bijection (or `List` permutation). For each `j ≥ 1` and
each of the `s + j + 1` "vertex or position" events, count the bad orderings with
`hoeffding_wor` (positions `r ≤ j`: swap positions `1` and `r`, then fix the first entry);
sum and compare with `M!` using `hsum`.

### 5.4 `extend_chain`, `theorem1`
`extend_chain`: induction on `u`, `lemma3` applied to `G[A ∪ {v}]` with `v` the new vertex,
transported along the isomorphism `(G[A ∪ {v}])[{v}ᶜ] ≃g G[A]` (`rConnected_of_iso`).
`theorem1`: constants as in the paper (`α = min γ 1/2 / 16`, `s*` from the two conditions),
`lemma4`, `B`, `U`, `good_order`, `extend_chain` twice, and finally `G[univ] ≃g G`.

---

## 6. Dependency graph

```
theorem1_fin ── theorem1
theorem1 ── lemma4, good_order, extend_chain, rConnected_of_iso, (choice of s*: real analysis)
extend_chain ── lemma3 (done), rConnected_of_iso
good_order ── hoeffding_wor
lemma4 ── lemma1 (done), lemma2, erdos_box, box_disjoint, hoeffding_wor, dirac
lemma2 ── (ii): badCount, phases A–D            [Lemmas.lean, FactA.lean]
       └─ (i): trail claim, multiplicities, twin reversals ── factB, reachable_rotate (done)
dirac ── (longest path + crossing; can reuse the counting in FactA.lean)
```

## 7. Remaining work

Nothing is missing for Theorem 1. Possible follow-ups:
* update `README.md`/`STATEMENTS.md` on the main branch when this branch is merged (the
  default target could then import `KazaziLean.Thm1`);
* an independent review of the new statements (`Thm1Axioms.lean` lists them) against the paper;
* (done) `theorem1_connected`: `(RGraph G).Connected`, nonemptiness from `dirac`;
* clean up deprecation warnings (`if_pos`, `push_neg`, `Real.exp_nat_mul`, …) — cosmetic.
