import KazaziLean.Forcing

/-!
# Isomorphism invariance of `RConnected` (infrastructure for §4–§5)

Needed to apply Lemma 3 (stated for `G` and `G.induce {v}ᶜ`) to the induced subgraphs
`G[A ∪ {v}]` of §5, and Lemmas 1–2 to `G[S]` in §4.
-/

namespace Kazazi

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- `R(G)` connectivity is invariant under graph isomorphism. -/
theorem rConnected_of_iso {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    (h : RConnected G) : RConnected G' := by
  sorry

end Kazazi
