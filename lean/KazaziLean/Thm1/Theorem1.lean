import KazaziLean.Thm1.Lemma4
import KazaziLean.Lemma3

/-!
# §5: proof of Theorem 1

Paper: "**Theorem 1.** For every `γ > 0` there is `n₀(γ)` such that every graph `G` on
`n ≥ n₀(γ)` vertices with `δ(G) ≥ (1/2+γ)n` has a connected backbite reconfiguration graph
`R(G)`."
-/

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false

namespace Kazazi

open Finset

universe u

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Iterated Lemma 3 (§5, "Adding U" and "Adding B"). Start from `A₀` with `R(G[A₀])`
connected and add the vertices of the list `u` one at a time. If at each step `j` the new
vertex `u[j]` and every vertex of the current set `A_j = A₀ ∪ {u₀,…,u_{j-1}}` have at least
`|A_j|/2 + 2` neighbours in `A_j`, then `R(G[A₀ ∪ u])` is connected. -/
theorem extend_chain (G : SimpleGraph V) [DecidableRel G.Adj] (A₀ : Finset V) (u : List V)
    (hu : u.Nodup) (hdisj : ∀ x ∈ u, x ∉ A₀) (h0 : RConnected (G.induce (A₀ : Set V)))
    (hstep : ∀ j (hj : j < u.length), ∀ x ∈ insert u[j] (A₀ ∪ (u.take j).toFinset),
      (A₀ ∪ (u.take j).toFinset).card + 4 ≤
        2 * ((A₀ ∪ (u.take j).toFinset).filter (G.Adj x)).card) :
    RConnected (G.induce ((A₀ ∪ u.toFinset : Finset V) : Set V)) := by
  sorry

/-- §5, "A good order": claim (1).  Paper: "Order `U` uniformly at random as `u₁,…,u_M` and
let `U_j = {u₁,…,u_j}`. We claim that with positive probability, for all `0 ≤ j < M`,
`d_{S∪U_j}(x) ≥ (s+j)/2 + 2` for every `x ∈ S ∪ U_{j+1}`."  Here only the existence of such an
order is stated (that is all that is used).  Hypotheses: `hS` is `d_S(x) ≥ (1/2+8α)s` on
`S ∪ U`; `hU` is `d_U(x) ≥ (1/2+14α)M`; `h4`, `hsum` are the choice of `s*` (partial sums of
the paper's series, which is weaker than the paper's condition). -/
theorem good_order (α : ℝ) (hα : 0 < α) (G : SimpleGraph V) [DecidableRel G.Adj]
    (S U : Finset V) (hSU : Disjoint S U) (h4 : 3 ≤ 4 * α * S.card)
    (hsum : ∀ J : ℕ, ∑ j ∈ Icc 1 J,
      ((S.card : ℝ) + j + 1) * Real.exp (-32 * α ^ 2 * (S.card + j)) < 1)
    (hS : ∀ x ∈ S ∪ U, (1 / 2 + 8 * α) * (S.card : ℝ) ≤ (S.filter (G.Adj x)).card)
    (hU : ∀ x ∈ S ∪ U, (1 / 2 + 14 * α) * (U.card : ℝ) ≤ (U.filter (G.Adj x)).card) :
    ∃ u : List V, u.Nodup ∧ u.toFinset = U ∧
      ∀ j < U.card, ∀ x ∈ S ∪ (u.take (j + 1)).toFinset,
        ((S.card : ℝ) + j) / 2 + 2 ≤ ((S ∪ (u.take j).toFinset).filter (G.Adj x)).card := by
  sorry

/-- **Theorem 1.** -/
theorem theorem1 (γ : ℝ) (hγ : 0 < γ) :
    ∃ n₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], n₀ ≤ Fintype.card V →
      (∀ x, (1 / 2 + γ) * (Fintype.card V : ℝ) ≤ G.degree x) → RConnected G := by
  sorry

/-- **Theorem 1**, on the vertex set `Fin n`. -/
theorem theorem1_fin (γ : ℝ) (hγ : 0 < γ) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ G : SimpleGraph (Fin n), ∀ [DecidableRel G.Adj],
      (∀ x, (1 / 2 + γ) * (n : ℝ) ≤ G.degree x) → RConnected G := by
  obtain ⟨n₀, h⟩ := theorem1.{0} γ hγ
  exact ⟨n₀, fun n hn G _ hδ => h G (by simpa using hn) (by simpa using hδ)⟩

end Kazazi
