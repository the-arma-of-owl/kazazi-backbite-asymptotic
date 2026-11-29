import KazaziLean.Forcing

/-!
# §2: the forcing blow-up `J(s₁,…,s_k)` — definitions and the statement of Lemma 2

Paper (0-based here): `T_k` is the path `0,1,…,k-1` together with the edge `{k-3,k-1}`
(paper: path `1,…,k` plus `{k-2,k}`).  A blow-up is given by a *class map* `f : V → Fin k`;
`W_i = f⁻¹(i)`, `s_i = |W_i|`, and `x ~ y` in `J` iff `f x ~ f y` in `T_k`.
-/

set_option linter.unusedSectionVars false

namespace Kazazi

open List SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `T_k`, 0-based: the path `0 – 1 – ⋯ – (k-1)` plus the edge `{k-3, k-1}`. -/
def tk (k : ℕ) : SimpleGraph (Fin k) :=
  SimpleGraph.fromRel fun i j => (i : ℕ) + 1 = j ∨ ((i : ℕ) + 3 = k ∧ (j : ℕ) + 1 = k)

instance (k : ℕ) : DecidableRel (tk k).Adj := by
  intro i j; unfold tk; simp only [fromRel_adj]; infer_instance

/-- The blow-up of `T_k` along the class map `f`: `x ~ y` iff `f x ~ f y` in `T_k`.
Each class `W_i = f⁻¹(i)` is independent and `W_i, W_j` are complete to each other when
`ij ∈ E(T_k)`. -/
def blowup {k : ℕ} (f : V → Fin k) : SimpleGraph V := (tk k).comap f

instance {k : ℕ} (f : V → Fin k) : DecidableRel (blowup f).Adj := by
  intro x y; unfold blowup; simp only [comap_adj]; infer_instance

/-- The class size `s_i = |W_i| = |f⁻¹(i)|` (0 if `i ≥ k`). -/
def csize {k : ℕ} (f : V → Fin k) (i : ℕ) : ℕ := (univ.filter fun x => (f x : ℕ) = i).card

end Kazazi
