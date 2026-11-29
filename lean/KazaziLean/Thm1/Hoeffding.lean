import Mathlib

/-!
# Hoeffding's inequality for sampling without replacement [H, §6], counting form

Paper: "Let `X` be the number of marked elements in a uniform random sample without replacement
of size `q ≥ 1` from a finite population. Then `Pr[X ≤ 𝔼X − u] ≤ e^{−2u²/q}` for every `u ≥ 0`."

Population: a finite type `β`; marked set `N`; a uniform sample without replacement of size `q`
is a uniform injective sequence `a : Fin q ↪ β` (the distribution of `X` is the same for ordered
and unordered samples); `X(a) = #{i | a i ∈ N}`, `𝔼X = q |N| / |β|`.  Probabilities are counts
divided by `|Fin q ↪ β|`.
-/

namespace Kazazi

open Finset

/-- **Hoeffding's lower tail for sampling without replacement**, counting form. -/
theorem hoeffding_wor {β : Type*} [Fintype β] [DecidableEq β] (N : Finset β) (q : ℕ)
    (hq : 1 ≤ q) (u : ℝ) (hu : 0 ≤ u) :
    ((univ.filter fun a : Fin q ↪ β =>
        ((univ.filter fun i => a i ∈ N).card : ℝ) ≤
          q * N.card / Fintype.card β - u).card : ℝ) ≤
      Real.exp (-2 * u ^ 2 / q) * Fintype.card (Fin q ↪ β) := by
  sorry

end Kazazi
