import KazaziLean.Thm1.Lemma2
import KazaziLean.Thm1.Box
import KazaziLean.Thm1.Lemma4Good
import KazaziLean.Thm1.Dirac
import KazaziLean.Thm1.Iso

/-!
# §4: a typical core (Lemma 4)

Paper: "Fix `0 < α ≤ 1/32`. **Lemma 4.** Let `G` have `n` vertices and
`δ(G) ≥ (1/2+16α)n`, and let `s*` be any constant. For `n` sufficiently large (depending on
`α, s*`) there is `S ⊆ V(G)` with the following properties:
* `s* ≤ |S| = s ≤ s**(α,s*)`;
* `R(G[S])` is connected;
* `d_S(x) ≥ (1/2+8α)s` for every `x ∈ S`;
* `d_S(x) ≥ (1/2+8α)s` for all but at most `αn/2` vertices `x ∈ V(G)`."

`d_S(x) = |N(x) ∩ S|` is `(S.filter (G.Adj x)).card`.  The order of quantifiers makes the
dependencies explicit: `s**` depends on `α, s*` only, `n₁` on `α, s*` only.
-/

set_option linter.unusedSectionVars false

namespace Kazazi

open Finset

universe u

/-- **Lemma 4 (a typical core).** -/
theorem lemma4 (α : ℝ) (hα : 0 < α) (hα32 : α ≤ 1 / 32) (sstar : ℕ) :
    ∃ sstarstar : ℕ, ∃ n₁ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      n₁ ≤ Fintype.card V →
      (∀ x, (1 / 2 + 16 * α) * (Fintype.card V : ℝ) ≤ G.degree x) →
      ∃ S : Finset V, sstar ≤ S.card ∧ S.card ≤ sstarstar ∧
        RConnected (G.induce (S : Set V)) ∧
        (∀ x ∈ S, (1 / 2 + 8 * α) * (S.card : ℝ) ≤ (S.filter (G.Adj x)).card) ∧
        ((univ.filter fun x => ((S.filter (G.Adj x)).card : ℝ) < (1 / 2 + 8 * α) * S.card).card
          : ℝ) ≤ α * Fintype.card V / 2 := by
  sorry

end Kazazi
