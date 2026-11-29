import KazaziLean.Thm1.Blowup

/-!
# Lemma 2: `J(s₁,…,s_k)` is forcing

Paper: "If `1 ≤ s₁ < s₂ < ⋯ < s_{k-2} < s_{k-1} = s_k`, then `J(s₁,…,s_k)` is forcing."
0-based: `1 ≤ s₀ < s₁ < ⋯ < s_{k-2} = s_{k-1}`, `k ≥ 4`.
-/

set_option linter.unusedSectionVars false

namespace Kazazi

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Lemma 2.** -/
theorem lemma2 {k : ℕ} (hk : 4 ≤ k) (f : V → Fin k) (h1 : 1 ≤ csize f 0)
    (hlt : ∀ i, i + 3 ≤ k → csize f i < csize f (i + 1))
    (heq : csize f (k - 2) = csize f (k - 1)) :
    IsForcing (blowup f) := by
  sorry

end Kazazi
