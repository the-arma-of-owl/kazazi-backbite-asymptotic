# conj_lean — Lean formalisation of the fixed-endpoint conjecture

Separate Lake project (Lean `v4.37.0-rc1`, Mathlib `v4.37.0-rc1`).
`.lake/packages` is a symlink to `../yayin/lean/.lake/packages` (no second download).
`ConjLean/Defs.lean`, `ConjLean/Lemmas.lean` are verbatim copies of the repo's
`KazaziLean/Defs.lean`, `KazaziLean/Lemmas.lean` (only the import path changed).
New material: `ConjLean/FixedEndpoint.lean`.

Build: `export PATH=$HOME/.elan/bin:$PATH; lake build; lake env lean Axioms.lean`

## Definitions
* `RbVert G b` — Hamiltonian paths (lists) of `G` whose last vertex is `b`.
* `RbGraph G b := SimpleGraph.fromRel (fun p q => BBFront G p.1 q.1)` — `R_b(G)`;
  moves are backbites at the free (first) end only (`getLast?_bbFront`: they fix `b`).
* `RbConnected G b := (RbGraph G b).Preconnected`.
* `FixedEndpointConjecture : Prop := ∀ V [Fintype V] [DecidableEq V] (G) [DecidableRel G.Adj],
   Fintype.card V ≤ 2 * G.minDegree → ∀ b, RbConnected G b` (a `def`, not an axiom).
* `KazaziConjecture` — same with `RConnected G`.
* `HasHamCycle G := ∃ c, IsHamPath G c ∧ IsCyclic G c ∧ 3 ≤ c.length`.
* `pendant G b : SimpleGraph (Option V)` — `G^b`, new vertex `none` adjacent only to `some b`.

## Proved (no sorry / axiom / native_decide)
* (i) `rConnected_of_rbConnected (hc : HasHamCycle G) (h : ∀ b, RbConnected G b) : RConnected G`.
* `kazazi_of_fixedEndpoint_hamiltonian : FixedEndpointConjecture → (card V ≤ 2 δ) →
   HasHamCycle G → RConnected G`. (Dirac's theorem is not formalised, so the Hamiltonian-cycle
   hypothesis is kept explicit; with Dirac it gives `FixedEndpointConjecture → KazaziConjecture`
   for `n ≥ 3`.)
* (ii) `rbIsoPendant G b : RbGraph G b ≃g RGraph (pendant G b)` — a full graph isomorphism
   (bijection `liftR : l ↦ [l.map some ++ [none]]` plus exact correspondence of moves), and
   `rbConnected_iff_pendant : RbConnected G b ↔ RConnected (pendant G b)`.

## `#print axioms` (Axioms.lean)
All five main results: `[propext, Classical.choice, Quot.sound]`.

## Decomposition lemma for `R_c` (`ConjLean/Decomposition.lean`)
* `delG G c : SimpleGraph {v // v ≠ c} := G.comap Subtype.val` (this is `G - c`); `card_ne`: it has `n-1` vertices.
* `liftC c l := l.map Subtype.val ++ [c]`; `liftCV hpc l : RbVert G c` for `l : RbVert (delG G c) p`, `hpc : G.Adj p c`.
* `decompose (P : RbVert G c) (hP : P.1 ≠ [c]) : ∃ p hpc l, P = liftCV hpc l` (every element of `X_p` is a lift).
* `bbFront_liftC_of : BBFront (delG G c) l m → BBFront G (liftC c l) (liftC c m)` (inner moves), and
  `reachable_liftCV`: `R_p(G-c)` reachability lifts to `R_c(G)` reachability.
* `bbFront_liftC_reverse (h2 : 2 ≤ m.length) (hf : m.head? = some f) (hfc : G.Adj f c) :
   BBFront G (liftC c m) (liftC c m.reverse)` (cross move with target `c`).
* `GammaVert G c := {p : {v // v ≠ c} // G.Adj p c ∧ ∃ l, IsHamPath (delG G c) l ∧ l.getLast? = some p}`,
  `GammaGraph G c := fromRel (fun p f => ∃ m, IsHamPath (delG G c) m ∧ m.head? = some f ∧ m.getLast? = some p)`.
* **`rbConnected_of_decomposition (c) (h1 : ∀ p, G.Adj p.1 c → RbConnected (delG G c) p)
   (h2 : (GammaGraph G c).Preconnected) : RbConnected G c`** — fully proved (the `n = 1` case included).
  Only the "if" direction is formalised; the converse (and the fact that inner moves are
  the *only* moves inside `X_p`) is not.
