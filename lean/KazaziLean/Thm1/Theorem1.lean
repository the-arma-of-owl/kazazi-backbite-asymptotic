import KazaziLean.Thm1.Lemma4
import KazaziLean.Thm1.Extend
import KazaziLean.Thm1.GoodOrder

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

/-- The choice of `s*` (§5): the series `Σ_{j≥1} (s+j+1) e^{-c(s+j)}` has partial sums `< 1`
for all large `s`. -/
theorem exists_sstar (c : ℝ) (hc : 0 < c) : ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ∀ J : ℕ,
    ∑ j ∈ Icc 1 J, ((s : ℝ) + j + 1) * Real.exp (-c * (s + j)) < 1 := by
  set r := Real.exp (-c / 2) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by
    have : Real.exp (-c / 2) < Real.exp 0 := Real.exp_lt_exp.2 (by linarith)
    rwa [Real.exp_zero] at this
  set K : ℝ := max 1 (2 / c) with hK
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK2 : 2 / c ≤ K := le_max_right _ _
  have hKc : 1 ≤ K * c / 2 := by
    have : 2 / c * c / 2 = 1 := by field_simp
    nlinarith
  -- `(m+1) e^{-cm} ≤ K r^m`
  have hterm : ∀ m : ℕ, ((m : ℝ) + 1) * Real.exp (-c * m) ≤ K * r ^ m := by
    intro m
    have h1 : (m : ℝ) + 1 ≤ K * Real.exp (c * m / 2) := by
      have := Real.add_one_le_exp (c * m / 2)
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith
    have h2 : r ^ m = Real.exp (-c * m / 2) := by
      rw [hr, ← Real.exp_natCast_mul]; ring_nf
    have h3 : Real.exp (c * m / 2) * Real.exp (-c * m) = Real.exp (-c * m / 2) := by
      rw [← Real.exp_add]; ring_nf
    calc ((m : ℝ) + 1) * Real.exp (-c * m) ≤ K * Real.exp (c * m / 2) * Real.exp (-c * m) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = K * r ^ m := by rw [mul_assoc, h3, h2]
  obtain ⟨s₀, hs₀⟩ := exists_pow_lt_of_lt_one (show 0 < (1 - r) / K by
    apply div_pos <;> linarith) hr1
  refine ⟨s₀, fun s hs J => ?_⟩
  have hgeom : ∑ j ∈ Icc 1 J, r ^ j ≤ 1 / (1 - r) := by
    calc ∑ j ∈ Icc 1 J, r ^ j ≤ ∑ j ∈ range (J + 1), r ^ j := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro j hj; simp at hj ⊢; omega
          · intro j _ _; positivity
      _ ≤ r ^ 0 / (1 - r) := by
          rw [range_eq_Ico]; exact geom_sum_Ico_le_of_lt_one hr0.le hr1
      _ = 1 / (1 - r) := by simp
  have hrs : r ^ s ≤ r ^ s₀ := pow_le_pow_of_le_one hr0.le hr1.le hs
  calc ∑ j ∈ Icc 1 J, ((s : ℝ) + j + 1) * Real.exp (-c * (s + j))
      ≤ ∑ j ∈ Icc 1 J, K * r ^ s * r ^ j := by
        apply sum_le_sum; intro j _
        have := hterm (s + j)
        push_cast at this
        calc ((s : ℝ) + j + 1) * Real.exp (-c * (s + j)) ≤ K * r ^ (s + j) := this
          _ = K * r ^ s * r ^ j := by rw [pow_add]; ring
    _ = K * r ^ s * ∑ j ∈ Icc 1 J, r ^ j := by rw [mul_sum]
    _ ≤ K * r ^ s * (1 / (1 - r)) := by
        apply mul_le_mul_of_nonneg_left hgeom; positivity
    _ ≤ K * r ^ s₀ * (1 / (1 - r)) := by
        apply mul_le_mul_of_nonneg_right _ (by apply div_nonneg <;> linarith)
        exact mul_le_mul_of_nonneg_left hrs (by linarith)
    _ < K * ((1 - r) / K) * (1 / (1 - r)) := by
        apply mul_lt_mul_of_pos_right _ (by apply div_pos <;> linarith)
        exact mul_lt_mul_of_pos_left hs₀ (by linarith)
    _ = 1 := by field_simp

/-- `deg(x) ≤ d_A(x) + |Aᶜ|`. -/
theorem degree_le_filter_add_compl (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (x : V) : G.degree x ≤ (A.filter (G.Adj x)).card + Aᶜ.card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  calc (univ.filter (G.Adj x)).card ≤ (A.filter (G.Adj x) ∪ Aᶜ).card := by
        apply card_le_card; intro y hy
        by_cases h : y ∈ A <;> simp_all
    _ ≤ _ := card_union_le _ _

theorem toFinset_take_succ (u : List V) {j : ℕ} (hj : j < u.length) :
    (u.take (j + 1)).toFinset = insert u[j] (u.take j).toFinset := by
  ext y
  simp only [List.mem_toFinset, Finset.mem_insert, List.take_add_one,
    List.getElem?_eq_getElem hj, List.mem_append, Option.toList_some, List.mem_singleton]
  tauto

/-- **Theorem 1.** -/
theorem theorem1 (γ : ℝ) (hγ : 0 < γ) :
    ∃ n₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], n₀ ≤ Fintype.card V →
      (∀ x, (1 / 2 + γ) * (Fintype.card V : ℝ) ≤ G.degree x) → RConnected G := by
  -- constants: "We may assume `γ ≤ 1/2`; put `α = γ/16`."
  set α : ℝ := min γ (1 / 2) / 16 with hαdef
  have hα : 0 < α := by rw [hαdef]; apply div_pos (lt_min hγ (by norm_num)) (by norm_num)
  have hα32 : α ≤ 1 / 32 := by
    rw [hαdef]; have := min_le_right γ (1 / 2); linarith
  have h16 : 16 * α ≤ γ := by rw [hαdef]; have := min_le_left γ (1 / 2); linarith
  obtain ⟨s₀, hs₀⟩ := exists_sstar (32 * α ^ 2) (by positivity)
  set sstar : ℕ := max s₀ ⌈3 / (4 * α)⌉₊ with hsstar
  obtain ⟨s2, n₁, H4⟩ := lemma4.{u} α hα hα32 sstar
  refine ⟨max n₁ (max ⌈2 * s2 / α⌉₊ ⌈1 / α⌉₊), ?_⟩
  intro V _ _ G _ hn hδ
  set n := Fintype.card V with hn_def
  have hn₁ : n₁ ≤ n := le_of_max_le_left hn
  have hn₂ : 2 * (s2 : ℝ) / α ≤ n :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_left (le_of_max_le_right hn))
  have hn₃ : 1 / α ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right (le_of_max_le_right hn))
  have hαn : 1 ≤ α * n := by
    have := mul_le_mul_of_nonneg_left hn₃ hα.le
    rwa [mul_one_div_cancel hα.ne'] at this
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hδ' : ∀ x, (1 / 2 + 16 * α) * (n : ℝ) ≤ G.degree x := fun x =>
    le_trans (mul_le_mul_of_nonneg_right (by linarith) hn0) (hδ x)
  obtain ⟨S, hs1, hs2, hR, hin, hout⟩ := H4 G hn₁ hδ'
  set s := S.card with hs_def
  have hsα : (s : ℝ) ≤ α * n / 2 := by
    have h1 : (s : ℝ) ≤ s2 := by exact_mod_cast hs2
    have h2 : 2 * (s2 : ℝ) ≤ α * n := by
      have := mul_le_mul_of_nonneg_left hn₂ hα.le
      rwa [mul_div_cancel₀ _ hα.ne'] at this
    linarith
  have hs4 : 3 ≤ 4 * α * s := by
    have h1 : ⌈3 / (4 * α)⌉₊ ≤ s := (le_max_right _ _).trans hs1
    have h2 : 3 / (4 * α) ≤ (s : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4 * α)
    rwa [mul_div_cancel₀ _ (by positivity)] at this
  -- `B` and `U`
  set B := univ.filter fun x => x ∉ S ∧ ((S.filter (G.Adj x)).card : ℝ) < (1 / 2 + 8 * α) * s
    with hBdef
  have hB : (B.card : ℝ) ≤ α * n / 2 := by
    refine le_trans ?_ hout
    exact_mod_cast card_le_card (by intro x hx; simp [hBdef] at hx ⊢; exact hx.2)
  set U := univ \ (S ∪ B) with hUdef
  have hSU : Disjoint S U := by
    rw [disjoint_left]; intro x hx hxU
    simp only [hUdef, mem_sdiff, mem_univ, true_and, mem_union, not_or] at hxU
    exact hxU.1 hx
  have hBS : Disjoint B S := by
    rw [disjoint_left]; intro x hx; simp [hBdef] at hx; exact hx.1
  have hS : ∀ x ∈ S ∪ U, (1 / 2 + 8 * α) * (s : ℝ) ≤ (S.filter (G.Adj x)).card := by
    intro x hx
    rcases mem_union.1 hx with hx | hx
    · exact hin x hx
    · simp only [hUdef, mem_sdiff, mem_union, mem_univ, true_and, not_or] at hx
      by_contra h
      exact hx.2 (by
        simp only [hBdef, mem_filter, mem_univ, true_and]; exact ⟨hx.1, lt_of_not_ge h⟩)
  have hUc : (Uᶜ.card : ℝ) ≤ α * n := by
    have : Uᶜ = S ∪ B := by ext x; simp [hUdef]; tauto
    rw [this]
    have := card_union_le S B
    have h' : ((S ∪ B).card : ℝ) ≤ s + B.card := by exact_mod_cast this
    linarith
  have hUn : (U.card : ℝ) ≤ n := by exact_mod_cast card_le_univ U
  have hU : ∀ x ∈ S ∪ U, (1 / 2 + 14 * α) * (U.card : ℝ) ≤ (U.filter (G.Adj x)).card := by
    intro x _
    have h1 : (G.degree x : ℝ) ≤ (U.filter (G.Adj x)).card + Uᶜ.card := by
      exact_mod_cast degree_le_filter_add_compl G U x
    have h2 := hδ' x
    have h3 : (1 / 2 + 14 * α) * (U.card : ℝ) ≤ (1 / 2 + 14 * α) * n :=
      mul_le_mul_of_nonneg_left hUn (by linarith)
    nlinarith
  -- the good order and "Adding U"
  obtain ⟨u, hnd, hset, h1⟩ := good_order α hα G S U hSU hs4
    (by
      intro J
      have := hs₀ s ((le_max_left _ _).trans hs1) J
      rw [← hs_def]
      refine lt_of_eq_of_lt (Finset.sum_congr rfl fun j _ => ?_) this
      ring_nf)
    hS hU
  have hulen : u.length = U.card := by rw [← hset, List.toFinset_card_of_nodup hnd]
  have hR1 : RConnected (G.induce ((S ∪ u.toFinset : Finset V) : Set V)) := by
    refine extend_chain G S u hnd (fun x hx => ?_) hR ?_
    · have : x ∈ U := by rw [← hset]; exact List.mem_toFinset.2 hx
      exact disjoint_right.1 hSU this
    · intro j hj x hx
      have hx' : x ∈ S ∪ (u.take (j + 1)).toFinset := by
        rw [toFinset_take_succ u hj]; simp only [mem_insert, mem_union] at hx ⊢; tauto
      have key := h1 j (by omega) x hx'
      have hcard : (S ∪ (u.take j).toFinset).card = s + j := by
        rw [card_union_of_disjoint, List.toFinset_card_of_nodup (hnd.sublist (List.take_sublist _ _)),
          List.length_take, Nat.min_eq_left hj.le]
        rw [disjoint_right]; intro y hy
        have : y ∈ U := by
          rw [← hset]; exact List.mem_toFinset.2 (List.mem_of_mem_take (List.mem_toFinset.1 hy))
        exact disjoint_right.1 hSU this
      rw [hcard]
      have : ((s + j : ℕ) : ℝ) + 4 ≤ 2 * ((S ∪ (u.take j).toFinset).filter (G.Adj x)).card := by
        push_cast; linarith
      exact_mod_cast this
  rw [hset] at hR1
  -- "Adding B"
  have hR2 := extend_chain G (S ∪ U) B.toList B.nodup_toList (fun x hx => by
      rw [mem_toList] at hx
      simp only [hUdef, mem_union, mem_sdiff, mem_univ, true_and, not_or, not_and, not_not]
      exact ⟨disjoint_left.1 hBS hx, fun _ => hx⟩) hR1 (by
      intro j hj x _
      set A := S ∪ U ∪ (B.toList.take j).toFinset
      have hAc : Aᶜ ⊆ B := by
        intro y hy
        simp only [A, hUdef, mem_compl, mem_union, mem_sdiff, mem_univ, true_and, not_or] at hy
        by_contra hyB
        exact hy.1.2 ⟨fun h => hy.1.1 h, hyB⟩
      have h1 : (G.degree x : ℝ) ≤ (A.filter (G.Adj x)).card + Aᶜ.card := by
        exact_mod_cast degree_le_filter_add_compl G A x
      have h2 : (Aᶜ.card : ℝ) ≤ B.card := by exact_mod_cast card_le_card hAc
      have h3 : (A.card : ℝ) ≤ n := by exact_mod_cast card_le_univ A
      have h4 := hδ' x
      have : (A.card : ℝ) + 4 ≤ 2 * (A.filter (G.Adj x)).card := by nlinarith
      exact_mod_cast this)
  have huniv : S ∪ U ∪ B.toList.toFinset = univ := by
    rw [toList_toFinset]
    ext x; simp only [hUdef, mem_union, mem_sdiff, mem_univ, true_and, iff_true]; tauto
  rw [huniv] at hR2
  exact rConnected_induce_univ G hR2

/-- **Theorem 1**, on the vertex set `Fin n`. -/
theorem theorem1_fin (γ : ℝ) (hγ : 0 < γ) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ G : SimpleGraph (Fin n), ∀ [DecidableRel G.Adj],
      (∀ x, (1 / 2 + γ) * (n : ℝ) ≤ G.degree x) → RConnected G := by
  obtain ⟨n₀, h⟩ := theorem1.{0} γ hγ
  exact ⟨n₀, fun n hn G _ hδ => h G (by simpa using hn) (by simpa using hδ)⟩

end Kazazi

namespace Kazazi

universe v

/-- Under `δ(G) ≥ n/2` and `n ≥ 3`, `R(G)` has a vertex (Dirac gives a Hamiltonian path). -/
theorem nonempty_rvert_of_dirac {V : Type v} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h3 : 3 ≤ Fintype.card V)
    (hδ : ∀ x, (Fintype.card V : ℝ) ≤ 2 * G.degree x) : Nonempty (RVert G) := by
  obtain ⟨c, hc, _⟩ := dirac G h3 (fun x => by exact_mod_cast hδ x)
  exact ⟨cls c hc⟩

/-- **Theorem 1**, with the conclusion "`R(G)` is connected" in the strict sense
(nonempty and preconnected). -/
theorem theorem1_connected (γ : ℝ) (hγ : 0 < γ) :
    ∃ n₀ : ℕ, ∀ {V : Type v} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], n₀ ≤ Fintype.card V →
      (∀ x, (1 / 2 + γ) * (Fintype.card V : ℝ) ≤ G.degree x) → (RGraph G).Connected := by
  obtain ⟨n₀, h⟩ := theorem1.{v} γ hγ
  refine ⟨max n₀ 3, ?_⟩
  intro V _ _ G _ hn hδ
  have hpre := h G (le_of_max_le_left hn) hδ
  have hne := nonempty_rvert_of_dirac G (le_of_max_le_right hn) (fun x => by
    have := hδ x
    have : (0 : ℝ) ≤ γ * Fintype.card V := by positivity
    linarith)
  exact SimpleGraph.connected_iff _ |>.2 ⟨hpre, hne⟩

/-- **Theorem 1**, connected form, on the vertex set `Fin n`. -/
theorem theorem1_fin_connected (γ : ℝ) (hγ : 0 < γ) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ G : SimpleGraph (Fin n), ∀ [DecidableRel G.Adj],
      (∀ x, (1 / 2 + γ) * (n : ℝ) ≤ G.degree x) → (RGraph G).Connected := by
  obtain ⟨n₀, h⟩ := theorem1_connected.{0} γ hγ
  exact ⟨n₀, fun n hn G _ hδ => h G (by simpa using hn) (by simpa using hδ)⟩

end Kazazi
