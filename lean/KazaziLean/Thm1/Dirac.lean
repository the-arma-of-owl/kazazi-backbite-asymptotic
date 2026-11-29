import KazaziLean.Lemmas

/-!
# Dirac's theorem [D] (used in §4, "F contains T_k")

"A graph on `m ≥ 3` vertices with minimum degree at least `m/2` has a Hamiltonian cycle."
A Hamiltonian cycle is represented, as everywhere in this project, by a cyclic Hamiltonian path.
Mathlib (this version) has no Dirac theorem.
-/

namespace Kazazi

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- **Dirac's theorem.** -/
theorem dirac (F : SimpleGraph W) [DecidableRel F.Adj] (h3 : 3 ≤ Fintype.card W)
    (hδ : ∀ x, Fintype.card W ≤ 2 * F.degree x) :
    ∃ c : List W, IsHamPath F c ∧ IsCyclic F c := by
  sorry

end Kazazi
