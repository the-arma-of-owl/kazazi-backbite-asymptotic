import Mathlib

/-!
# Erdős's box theorem [E] (as used in §4)

Paper: "For all `k, L` and `c > 0` there is `n₁` such that, for `n ≥ n₁`, every family of at
least `c nᵏ` ordered `k`-tuples from `[n]ᵏ` contains a box `D₁ × ⋯ × D_k` with `|D_i| = L`
for all `i`."  "If all tuples in the family have pairwise distinct coordinates, the sets `D_i`
are pairwise disjoint."

`[n]` is replaced by an arbitrary finite type `α` with `n = |α|`.  Mathlib (this version) has the
Zarankiewicz *function* (`SimpleGraph.zarankiewicz`) and the Erdős–Stone–Simonovits machinery,
but no Kővári–Sós–Turán bound and no hypergraph box theorem, so it is proved here.
-/

namespace Kazazi

open Finset

universe u

/-- **Erdős's box theorem** (`k`-partite `k`-graphs have Turán density `0`). -/
theorem erdos_box (k L : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ n₁ : ℕ, ∀ {α : Type u} [Fintype α] [DecidableEq α], n₁ ≤ Fintype.card α →
      ∀ F : Finset (Fin k → α), c * (Fintype.card α : ℝ) ^ k ≤ F.card →
        ∃ D : Fin k → Finset α, (∀ i, (D i).card = L) ∧
          ∀ g : Fin k → α, (∀ i, g i ∈ D i) → g ∈ F := by
  sorry

/-- The box of a family of injective tuples has pairwise disjoint sides. -/
theorem box_disjoint {k : ℕ} {α : Type u} [DecidableEq α] {F : Finset (Fin k → α)}
    (hinj : ∀ g ∈ F, Function.Injective g) {D : Fin k → Finset α}
    (hD : ∀ g : Fin k → α, (∀ i, g i ∈ D i) → g ∈ F) :
    Pairwise fun i j => Disjoint (D i) (D j) := by
  sorry

end Kazazi
