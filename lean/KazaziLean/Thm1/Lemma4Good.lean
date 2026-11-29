import KazaziLean.Thm1.Hoeffding

/-!
# Lemma 4, step "Good tuples"

Paper: "Let `k` be large (depending on `α`). Call an ordered `k`-tuple of distinct vertices with
underlying set `Q` *good* if: `δ(G[Q]) ≥ (1/2+12α)k`; and at most `α²n` vertices `x` of `G` have
`d_Q(x) < (1/2+12α)k`. We show that a uniformly random such tuple is good with probability at
least `1/2`. … Hence, for large `n`, at least `nᵏ/4` ordered tuples are good."

For an injective `a : Fin k → V` with `Q = range a`: `d_Q(x) = #{j | x ~ a j}` and the degree of
`a i` in `G[Q]` is `#{j | a i ~ a j}`.
-/

set_option linter.unusedSectionVars false

namespace Kazazi

open Finset

universe u

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A good tuple (§4). -/
def IsGoodTuple (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) {k : ℕ} (a : Fin k → V) :
    Prop :=
  Function.Injective a ∧
    (∀ i, (1 / 2 + 12 * α) * (k : ℝ) ≤ (univ.filter fun j => G.Adj (a i) (a j)).card) ∧
    ((univ.filter fun x => ((univ.filter fun j => G.Adj x (a j)).card : ℝ) <
        (1 / 2 + 12 * α) * k).card : ℝ) ≤ α ^ 2 * Fintype.card V

noncomputable instance (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) {k : ℕ} :
    DecidablePred (IsGoodTuple G α (k := k)) := by
  intro a; unfold IsGoodTuple; classical infer_instance

/-- "For large `n`, at least `nᵏ/4` ordered tuples are good" (for every large `k`). -/
theorem many_good_tuples (α : ℝ) (hα : 0 < α) (hα32 : α ≤ 1 / 32) :
    ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ∃ n₂ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], n₂ ≤ Fintype.card V →
      (∀ x, (1 / 2 + 16 * α) * (Fintype.card V : ℝ) ≤ G.degree x) →
      (Fintype.card V : ℝ) ^ k / 4 ≤
        ((univ.filter fun a : Fin k → V => IsGoodTuple G α a).card : ℝ) := by
  sorry

end Kazazi
