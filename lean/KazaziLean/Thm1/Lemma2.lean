import KazaziLean.Thm1.Lemma2Force
import KazaziLean.Thm1.Lemma2Cycles

/-!
# Lemma 2: `J(s₁,…,s_k)` is forcing

Paper: "If `1 ≤ s₁ < s₂ < ⋯ < s_{k-2} < s_{k-1} = s_k`, then `J(s₁,…,s_k)` is forcing."
0-based: `1 ≤ s₀ < s₁ < ⋯ < s_{k-2} = s_{k-1}`, `k ≥ 4`.

* Property (ii) is `forcing_ii` (`Lemma2Force.lean`).
* Property (i): every Hamiltonian path of `J` reaches a Hamiltonian cycle (`ham_reaches_cycle`);
  rotate both cycles to start at the same vertex `x₀`; their closed class words have the same
  edge multiset (`edges_eq`); the trail claim (`Trail.trail_claim`) and its realisation
  (`ceq_of_revRTG`) give an equivalent cycle with the class word of the second one; the twin
  swaps (`ceq_of_map_eq`) finish.
-/

set_option linter.unusedSectionVars false

namespace Kazazi

open List

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem csize_le_card {k : ℕ} (f : V → Fin k) (i : ℕ) : csize f i ≤ Fintype.card V :=
  Finset.card_filter_le _ _

/-- Rotate a cyclic Hamiltonian path so that it starts at a given vertex. -/
theorem rotate_to {G : SimpleGraph V} {c : List V} (hc : IsHamPath G c) (hcyc : IsCyclic G c)
    (h3 : 3 ≤ c.length) (x₀ : V) :
    ∃ c', ∃ hc' : IsHamPath G c', IsCyclic G c' ∧ c'.head? = some x₀ ∧
      (RGraph G).Reachable (cls c hc) (cls c' hc') := by
  obtain ⟨s, t, rfl⟩ := append_of_mem (mem_of_isOrdering hc.1 hc.2.1 x₀)
  obtain ⟨h', r, cy⟩ := reachable_rotate (x := s) (y := x₀ :: t) hc h3 hcyc
  exact ⟨_, h', cy, by simp, r⟩

/-- **Lemma 2, property (i).** -/
theorem forcing_i {k : ℕ} (hk : 4 ≤ k) (f : V → Fin k) (h1 : 1 ≤ csize f 0)
    (hlt : ∀ i, i + 3 ≤ k → csize f i < csize f (i + 1))
    (heq : csize f (k - 2) = csize f (k - 1)) :
    RConnected (blowup f) := by
  have h3 : 3 ≤ Fintype.card V := by
    have a : csize f 0 < csize f 1 := hlt 0 (by omega)
    have b : csize f 1 < csize f 2 := hlt 1 (by omega)
    have := csize_le_card f 2
    omega
  intro P Q
  induction P using Quotient.ind
  induction Q using Quotient.ind
  rename_i p q
  obtain ⟨l₁, hl₁⟩ := p
  obtain ⟨l₂, hl₂⟩ := q
  have hlen₁ : 3 ≤ l₁.length := by rw [hl₁.2.1]; exact h3
  have hlen₂ : 3 ≤ l₂.length := by rw [hl₂.2.1]; exact h3
  obtain ⟨c₁, hc₁, cy₁, r₁⟩ := ham_reaches_cycle f hk hlt heq l₁ hl₁ (by omega)
  obtain ⟨c₂, hc₂, cy₂, r₂⟩ := ham_reaches_cycle f hk hlt heq l₂ hl₂ (by omega)
  have hlc₁ : 3 ≤ c₁.length := by rw [hc₁.2.1]; exact h3
  have hlc₂ : 3 ≤ c₂.length := by rw [hc₂.2.1]; exact h3
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, c₁.head? = some x₀ := by
    cases c₁ with
    | nil => simp at hlc₁
    | cons a t => exact ⟨a, rfl⟩
  obtain ⟨d₂, hd₂, dy₂, dh₂, s₂⟩ := rotate_to hc₂ cy₂ hlc₂ x₀
  -- the trail claim on the closed class words
  have hE := edges_eq f hk hc₁ cy₁ hd₂ dy₂ hx₀ dh₂
  obtain ⟨L, hL, hLmap⟩ := Trail.trail_claim f (c₁ ++ [x₀]) (d₂ ++ [x₀])
    (by
      cases c₁ with
      | nil => simp at hx₀
      | cons a t =>
        cases d₂ with
        | nil => simp at dh₂
        | cons b u => simp at hx₀ dh₂; simp [hx₀, dh₂])
    (by simp) hE
  obtain ⟨c₃, rfl, hc₃, cy₃, h₃, e₁₃⟩ := ceq_of_revRTG f hc₁ cy₁ hx₀ hL
  have hmap : c₃.map f = d₂.map f := by
    simp only [map_append, map_cons, map_nil] at hLmap
    exact append_cancel_right hLmap
  obtain ⟨_, _, r₁₃⟩ := e₁₃
  obtain ⟨_, _, r₃₂⟩ := ceq_of_map_eq f hc₃ cy₃ hd₂ dy₂ (by rw [h₃, dh₂]) hmap
  exact r₁.trans (r₁₃.trans (r₃₂.trans (s₂.symm.trans r₂.symm)))

/-- **Lemma 2.** -/
theorem lemma2 {k : ℕ} (hk : 4 ≤ k) (f : V → Fin k) (h1 : 1 ≤ csize f 0)
    (hlt : ∀ i, i + 3 ≤ k → csize f i < csize f (i + 1))
    (heq : csize f (k - 2) = csize f (k - 1)) :
    IsForcing (blowup f) :=
  ⟨forcing_i hk f h1 hlt heq, fun l hl => forcing_ii f hk hlt heq l hl⟩

end Kazazi
