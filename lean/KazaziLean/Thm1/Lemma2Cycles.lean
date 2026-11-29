import KazaziLean.Thm1.Blowup
import KazaziLean.Thm1.Trail

/-!
# Lemma 2, property (i): all Hamiltonian cycles of `J` are equivalent (realisation part)

A Hamiltonian cycle of `J = blowup f` is a cyclic Hamiltonian path `c` of `J`. Two of them are
*equivalent* (`CEq`) if their classes in `R(J)` are joined (by `reachable_rotate`, this is the
paper's "their edge-deletions lie in the same component").
-/

set_option linter.unusedSectionVars false

namespace Kazazi

open List SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (f : V → Fin k)

/-- Equivalence of (representatives of) Hamiltonian cycles of `J`. -/
def CEq (J : SimpleGraph V) (c c' : List V) : Prop :=
  ∃ h : IsHamPath J c, ∃ h' : IsHamPath J c', (RGraph J).Reachable (cls c h) (cls c' h')

/-- Reversal strictly between two twins (paper: "Reversing the cycle interval strictly between
them changes exactly the two boundary adjacencies, and the new adjacencies exist because `x`
and `y` are twins. Fact B applies"). -/
theorem ceq_twin_rev {X U Y : List V} {a b : V}
    (hc : IsHamPath (blowup f) (X ++ a :: (U ++ b :: Y)))
    (hcyc : IsCyclic (blowup f) (X ++ a :: (U ++ b :: Y))) (hab : f a = f b) :
    IsHamPath (blowup f) (X ++ a :: (U.reverse ++ b :: Y)) ∧
      IsCyclic (blowup f) (X ++ a :: (U.reverse ++ b :: Y)) ∧
      CEq (blowup f) (X ++ a :: (U ++ b :: Y)) (X ++ a :: (U.reverse ++ b :: Y)) := by
  sorry

/-- `RevStep`s of the closed vertex sequence `c ++ [x₀]` are realised by equivalences. -/
theorem ceq_of_revRTG {x₀ : V} {c L : List V} (hc : IsHamPath (blowup f) c)
    (hcyc : IsCyclic (blowup f) c) (h0 : c.head? = some x₀)
    (hL : Relation.ReflTransGen (Trail.RevStep f) (c ++ [x₀]) L) :
    ∃ c₁, L = c₁ ++ [x₀] ∧ IsHamPath (blowup f) c₁ ∧ IsCyclic (blowup f) c₁ ∧
      c₁.head? = some x₀ ∧ CEq (blowup f) c c₁ := by
  sorry

/-- Two Hamiltonian cycles with the same start and the same class sequence are equivalent
(paper: "two vertices `x,y` of the same class can be swapped while keeping the class
sequence"). -/
theorem ceq_of_map_eq {c c' : List V} (hc : IsHamPath (blowup f) c)
    (hcyc : IsCyclic (blowup f) c) (hc' : IsHamPath (blowup f) c')
    (hcyc' : IsCyclic (blowup f) c') (h0 : c.head? = c'.head?) (hmap : c.map f = c'.map f) :
    CEq (blowup f) c c' := by
  sorry

/-- The multiplicities `m_ij` do not depend on the Hamiltonian cycle (paper: "Along the path
`1,…,k−2` these equations determine `m₁₂, …` successively. The three remaining equations
prescribe the three pairwise sums of the triangle multiplicities, hence determine them."). -/
theorem edges_eq (hk : 4 ≤ k) {x₀ : V} {c c' : List V} (hc : IsHamPath (blowup f) c)
    (hcyc : IsCyclic (blowup f) c) (hc' : IsHamPath (blowup f) c')
    (hcyc' : IsCyclic (blowup f) c') (h0 : c.head? = some x₀) (h0' : c'.head? = some x₀) :
    Trail.edges ((c ++ [x₀]).map f) = Trail.edges ((c' ++ [x₀]).map f) := by
  sorry

end Kazazi
