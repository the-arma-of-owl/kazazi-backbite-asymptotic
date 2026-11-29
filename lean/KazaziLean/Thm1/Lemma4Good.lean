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

section

/-! ### Elementary estimates -/

theorem k_exp_le (c : ℝ) (hc : 0 < c) (k : ℝ) (hk : 16 / c ^ 2 ≤ k) :
    k * Real.exp (-(c * k)) ≤ 1 / 8 := by
  have hc2 : 0 < c ^ 2 := by positivity
  have h16 : 16 ≤ c ^ 2 * k := by
    have := mul_le_mul_of_nonneg_left hk hc2.le
    rwa [mul_div_cancel₀ _ hc2.ne'] at this
  have hk0 : 0 ≤ k := le_trans (by positivity) hk
  have hq := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ c * k)
  have e : k * Real.exp (-(c * k)) = k / Real.exp (c * k) := by
    rw [Real.exp_neg]; ring
  rw [e, div_le_iff₀ (Real.exp_pos _)]
  nlinarith [mul_nonneg hk0 (sub_nonneg.2 h16), mul_nonneg hc.le hk0]

theorem exp_le_of (c ε : ℝ) (hc : 0 < c) (hε : 0 < ε) (k : ℝ) (hk : 1 / (c * ε) ≤ k) :
    Real.exp (-(c * k)) ≤ ε := by
  have hce : 0 < c * ε := by positivity
  have h1 : 1 ≤ c * ε * k := by
    have := mul_le_mul_of_nonneg_left hk hce.le
    rwa [mul_one_div_cancel hce.ne'] at this
  have hk0 : 0 ≤ k := le_trans (by positivity) hk
  have hq := Real.add_one_le_exp (c * k)
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  nlinarith [mul_nonneg hc.le hk0]

theorem descFactorial_ge (n k : ℕ) (hn : 0 < n) (h : 2 * k ^ 2 ≤ n) :
    (n : ℝ) ^ k / 2 ≤ n.descFactorial k := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hkn : k ≤ n := by nlinarith
  have hkR : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have h2 : 2 * (k : ℝ) ^ 2 ≤ n := by exact_mod_cast h
  have hB := one_add_mul_le_pow (a := -(k : ℝ) / n)
    (by rw [neg_div, neg_le_neg_iff, div_le_iff₀ hnR]; linarith) k
  have hhalf : (1 : ℝ) / 2 ≤ 1 + k * (-(k : ℝ) / n) := by
    rw [mul_div_assoc', mul_neg, neg_div, ← sub_eq_add_neg, le_sub_comm,
      div_le_iff₀ hnR]
    nlinarith
  have e : (n : ℝ) * (1 + -(k : ℝ) / n) = n - k := by field_simp; ring
  have h3 : (n : ℝ) ^ k / 2 ≤ ((n : ℝ) - k) ^ k := by
    calc (n : ℝ) ^ k / 2 = (n : ℝ) ^ k * (1 / 2) := by ring
      _ ≤ (n : ℝ) ^ k * (1 + -(k : ℝ) / n) ^ k :=
          mul_le_mul_of_nonneg_left (hhalf.trans hB) (by positivity)
      _ = ((n : ℝ) - k) ^ k := by rw [← mul_pow, e]
  have h4 : ((n : ℝ) - k) ^ k ≤ ((n + 1 - k : ℕ) : ℝ) ^ k := by
    apply pow_le_pow_left₀ (by linarith)
    rw [Nat.cast_sub (by omega)]; push_cast; linarith
  have h5 : ((n + 1 - k : ℕ) : ℝ) ^ k ≤ n.descFactorial k := by
    exact_mod_cast Nat.pow_sub_le_descFactorial n k
  linarith

theorem card_filter_succAbove {m : ℕ} (P : Fin (m + 1) → Prop) [DecidablePred P]
    (i : Fin (m + 1)) (hi : ¬ P i) :
    (univ.filter P).card = (univ.filter fun j => P (i.succAbove j)).card := by
  rw [card_filter, card_filter, Fin.sum_univ_succAbove _ i]
  simp [hi]

end
section Counts

open SimpleGraph

/-- Second condition, one vertex: few tuples see few neighbours of `x`. -/
theorem bad_vertex_card (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) (hα : 0 < α)
    (k : ℕ) (hk : 1 ≤ k) (hn : 0 < Fintype.card V) (x : V)
    (hx : (1 / 2 + 16 * α) * (Fintype.card V : ℝ) ≤ G.degree x) :
    ((univ.filter fun e : Fin k ↪ V =>
        ((univ.filter fun j => G.Adj x (e j)).card : ℝ) < (1 / 2 + 12 * α) * k).card : ℝ) ≤
      Real.exp (-(32 * α ^ 2 * k)) * Fintype.card (Fin k ↪ V) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have H := hoeffding_wor (univ.filter (G.Adj x)) k hk (4 * α * k) (by positivity)
  have hd : (univ.filter (G.Adj x)).card = G.degree x := by
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  have hexp : -2 * (4 * α * k) ^ 2 / k = -(32 * α ^ 2 * k) := by field_simp; ring
  rw [hexp] at H
  refine le_trans ?_ H
  have hnR : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  exact_mod_cast card_le_card (by
    intro e he
    simp only [mem_filter, mem_univ, true_and] at he ⊢
    have h1 : (1 / 2 + 16 * α) * k ≤
        k * ((univ.filter (G.Adj x)).card : ℝ) / Fintype.card V := by
      rw [hd, le_div_iff₀ hnR]
      nlinarith [mul_le_mul_of_nonneg_left hx hk0.le]
    push_cast
    linarith)

/-- First condition, one position `i`: few tuples whose `i`-th vertex has few neighbours in
the tuple. -/
theorem bad_pos_card (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) (hα : 0 < α)
    (hα32 : α ≤ 1 / 32) (m : ℕ) (hm : 1 ≤ α * m) (hn : 2 ≤ Fintype.card V)
    (hδ : ∀ x, (1 / 2 + 16 * α) * (Fintype.card V : ℝ) ≤ G.degree x) (i : Fin (m + 1)) :
    ((univ.filter fun e : Fin (m + 1) ↪ V =>
        ((univ.filter fun j => G.Adj (e i) (e j)).card : ℝ) <
          (1 / 2 + 12 * α) * ((m + 1 : ℕ) : ℝ)).card : ℝ) ≤
      Real.exp (-(18 * α ^ 2 * ((m + 1 : ℕ) : ℝ))) * Fintype.card (Fin (m + 1) ↪ V) := by
  set n := Fintype.card V with hn_def
  have hm1 : 1 ≤ m := by
    by_contra h
    have : m = 0 := by omega
    subst this; simp at hm; linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  set ε := Real.exp (-(18 * α ^ 2 * ((m + 1 : ℕ) : ℝ))) with hε
  -- fibre bound
  have hfib : ∀ x : V,
      (((univ.filter fun e : Fin (m + 1) ↪ V =>
        ((univ.filter fun j => G.Adj (e i) (e j)).card : ℝ) <
          (1 / 2 + 12 * α) * ((m + 1 : ℕ) : ℝ)).filter fun e => e i = x).card : ℝ) ≤
        ε * (n - 1).descFactorial m := by
    intro x
    let β := {y : V // y ≠ x}
    have hβ : Fintype.card β = n - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    let N : Finset β := (univ.filter (G.Adj x)).subtype fun y => y ≠ x
    have hN : N.card = G.degree x := by
      rw [card_subtype, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
      congr 1
      apply filter_true_of_mem
      intro y hy h
      rw [h] at hy; simp at hy
    have hmemN : ∀ y : β, y ∈ N ↔ G.Adj x y.1 := by
      intro y; rw [Finset.mem_subtype, mem_filter]; simp
    set u : ℝ := 3 * α * ((m + 1 : ℕ) : ℝ) with hu
    have H := hoeffding_wor N m hm1 u (by positivity)
    have hexp : Real.exp (-2 * u ^ 2 / m) ≤ ε := by
      rw [hε, Real.exp_le_exp, div_le_iff₀ hm0, hu]
      push_cast
      nlinarith [sq_nonneg α, mul_pos hα hα]
    have hcardE : Fintype.card (Fin m ↪ β) = (n - 1).descFactorial m := by
      rw [Fintype.card_embedding_eq, hβ, Fintype.card_fin]
    let g : (Fin m ↪ β) → (Fin (m + 1) → V) := fun b => Fin.insertNth i x (fun j => (b j).1)
    let Bset := univ.filter fun a : Fin m ↪ β =>
      ((univ.filter fun j => a j ∈ N).card : ℝ) ≤ m * N.card / Fintype.card β - u
    have hsub : ((univ.filter fun e : Fin (m + 1) ↪ V =>
        ((univ.filter fun j => G.Adj (e i) (e j)).card : ℝ) <
          (1 / 2 + 12 * α) * ((m + 1 : ℕ) : ℝ)).filter fun e => e i = x).map
          ⟨fun e : Fin (m + 1) ↪ V => (e : Fin (m + 1) → V), DFunLike.coe_injective⟩ ⊆
          Bset.image g := by
      intro a ha
      simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk] at ha
      obtain ⟨e, ⟨hbad, hex⟩, rfl⟩ := ha
      let b : Fin m ↪ β := ⟨fun j => ⟨e (i.succAbove j), fun h =>
          Fin.succAbove_ne i j (e.injective (h.trans hex.symm))⟩, by
        intro j j' h
        exact Fin.succAbove_right_injective (e.injective (congrArg Subtype.val h))⟩
      rw [mem_image]
      refine ⟨b, ?_, ?_⟩
      · simp only [Bset, mem_filter, mem_univ, true_and]
        have hc : (univ.filter fun j => b j ∈ N).card =
            (univ.filter fun j => G.Adj (e i) (e j)).card := by
          rw [card_filter_succAbove (fun j => G.Adj (e i) (e j)) i (G.irrefl)]
          congr 1; ext j
          simp only [mem_filter, mem_univ, true_and, hmemN, hex]
          exact Iff.rfl
        rw [hc, hN, hβ]
        have hn1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega)]; push_cast
          have : (2 : ℝ) ≤ n := by exact_mod_cast hn
          linarith
        have hdx := hδ x
        have h1 : (1 / 2 + 16 * α) * m ≤ m * (G.degree x : ℝ) / ((n - 1 : ℕ) : ℝ) := by
          rw [le_div_iff₀ hn1]
          have : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
          have h16 : (1 / 2 + 16 * α) * ((n - 1 : ℕ) : ℝ) ≤ G.degree x := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_left h16 hm0.le]
        rw [hu]; push_cast at hbad ⊢
        nlinarith
      · funext p
        refine Fin.succAboveCases i ?_ (fun j => ?_) p
        · simp [g, hex]
        · simp only [g, Fin.insertNth_apply_succAbove]; rfl
    have := card_le_card hsub
    rw [card_map] at this
    have h2 := this.trans card_image_le
    have h3 : (Bset.card : ℝ) ≤ ε * (n - 1).descFactorial m := by
      have := H
      rw [← hcardE]
      exact this.trans (mul_le_mul_of_nonneg_right hexp (by positivity))
    exact (by exact_mod_cast h2 : (_ : ℝ) ≤ Bset.card).trans h3
  rw [card_eq_sum_card_fiberwise (f := fun e : Fin (m + 1) ↪ V => e i) (t := univ)
    (fun _ _ => mem_coe.2 (mem_univ _))]
  rw [Nat.cast_sum]
  refine (sum_le_sum fun x _ => hfib x).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_embedding_eq, Fintype.card_fin]
  obtain ⟨n', hn'⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [← hn_def, hn', Nat.succ_descFactorial_succ, show n' + 1 - 1 = n' by omega]
  push_cast; ring_nf; exact le_rfl

end Counts

/-- "For large `n`, at least `nᵏ/4` ordered tuples are good" (for every large `k`). -/
theorem many_good_tuples (α : ℝ) (hα : 0 < α) (hα32 : α ≤ 1 / 32) :
    ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ∃ n₂ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], n₂ ≤ Fintype.card V →
      (∀ x, (1 / 2 + 16 * α) * (Fintype.card V : ℝ) ≤ G.degree x) →
      (Fintype.card V : ℝ) ^ k / 4 ≤
        ((univ.filter fun a : Fin k → V => IsGoodTuple G α a).card : ℝ) := by
  set c1 : ℝ := 18 * α ^ 2 with hc1
  set c2 : ℝ := 32 * α ^ 2 with hc2
  have hc1p : 0 < c1 := by positivity
  have hc2p : 0 < c2 := by positivity
  set T : ℝ := 1 / α + 1 + 16 / c1 ^ 2 + 1 / (c2 * (α ^ 2 / 8)) with hT
  refine ⟨⌈T⌉₊ + 2, fun k hk => ?_⟩
  have hkT : T ≤ (k : ℝ) :=
    (Nat.le_ceil T).trans (by exact_mod_cast (by omega : ⌈T⌉₊ ≤ k))
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  refine ⟨2 * (m + 1) ^ 2 + 2, ?_⟩
  intro V _ _ G _ hn hδ
  set n := Fintype.card V with hn_def
  have hn2 : 2 ≤ n := by nlinarith
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have t1 : 0 < 16 / c1 ^ 2 := by positivity
  have t2 : 0 < 1 / (c2 * (α ^ 2 / 8)) := by positivity
  have t3 : 0 < 1 / α := by positivity
  have hkR : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  have hm : 1 ≤ α * m := by
    have h1 : 1 / α ≤ m := by rw [hkR] at hkT; linarith
    have := mul_le_mul_of_nonneg_left h1 hα.le
    rwa [mul_one_div_cancel hα.ne'] at this
  have hε1 : ((m + 1 : ℕ) : ℝ) * Real.exp (-(c1 * ((m + 1 : ℕ) : ℝ))) ≤ 1 / 8 :=
    k_exp_le c1 hc1p _ (by linarith)
  have hε2 : Real.exp (-(c2 * ((m + 1 : ℕ) : ℝ))) ≤ α ^ 2 / 8 :=
    exp_le_of c2 (α ^ 2 / 8) hc2p (by positivity) _ (by linarith)
  set E := Fintype.card (Fin (m + 1) ↪ V) with hE
  have hE0 : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  -- the bad sets
  let thr : ℝ := (1 / 2 + 12 * α) * ((m + 1 : ℕ) : ℝ)
  let Bad1 : Fin (m + 1) → Finset (Fin (m + 1) ↪ V) := fun i =>
    univ.filter fun e => ((univ.filter fun j => G.Adj (e i) (e j)).card : ℝ) < thr
  let C : (Fin (m + 1) ↪ V) → ℕ := fun e =>
    (univ.filter fun x => ((univ.filter fun j => G.Adj x (e j)).card : ℝ) < thr).card
  let Bad2 := univ.filter fun e : Fin (m + 1) ↪ V => α ^ 2 * n < (C e : ℝ)
  let Good := univ.filter fun e : Fin (m + 1) ↪ V => IsGoodTuple G α (⇑e)
  have hcover : (univ : Finset (Fin (m + 1) ↪ V)) ⊆ Good ∪ (univ.biUnion Bad1 ∪ Bad2) := by
    intro e _
    by_cases h1 : e ∈ univ.biUnion Bad1
    · exact mem_union_right _ (mem_union_left _ h1)
    by_cases h2 : e ∈ Bad2
    · exact mem_union_right _ (mem_union_right _ h2)
    refine mem_union_left _ ?_
    simp only [Good, mem_filter, mem_univ, true_and]
    simp only [mem_biUnion, mem_univ, true_and, Bad1, mem_filter, not_exists, not_lt] at h1
    simp only [Bad2, mem_filter, mem_univ, true_and, not_lt] at h2
    exact ⟨e.injective, h1, h2⟩
  have hcard := card_le_card hcover
  rw [card_univ] at hcard
  have hcard' : (E : ℝ) ≤ Good.card + ((∑ i, (Bad1 i).card : ℕ) : ℝ) + Bad2.card := by
    have a := card_union_le Good (univ.biUnion Bad1 ∪ Bad2)
    have b := card_union_le (univ.biUnion Bad1) Bad2
    have c := card_biUnion_le (s := (univ : Finset (Fin (m + 1)))) (t := Bad1)
    have : E ≤ Good.card + (∑ i, (Bad1 i).card) + Bad2.card := by omega
    exact_mod_cast this
  -- condition 1
  have hB1 : ((∑ i, (Bad1 i).card : ℕ) : ℝ) ≤ E / 8 := by
    rw [Nat.cast_sum]
    calc ∑ i, ((Bad1 i).card : ℝ) ≤ ∑ _i : Fin (m + 1),
          Real.exp (-(18 * α ^ 2 * ((m + 1 : ℕ) : ℝ))) * E :=
          sum_le_sum fun i _ => bad_pos_card G α hα hα32 m hm hn2 hδ i
      _ = ((m + 1 : ℕ) : ℝ) * Real.exp (-(c1 * ((m + 1 : ℕ) : ℝ))) * E := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hc1]; ring
      _ ≤ 1 / 8 * E := mul_le_mul_of_nonneg_right hε1 hE0
      _ = E / 8 := by ring
  -- condition 2 (Markov)
  have hsumC : ((∑ e, C e : ℕ) : ℝ) ≤ n * (Real.exp (-(c2 * ((m + 1 : ℕ) : ℝ))) * E) := by
    have e1 : (∑ e, C e) = ∑ x : V, (univ.filter fun e : Fin (m + 1) ↪ V =>
        ((univ.filter fun j => G.Adj x (e j)).card : ℝ) < thr).card := by
      simp only [C, card_filter]
      exact sum_comm
    rw [e1, Nat.cast_sum]
    calc ∑ x : V, ((univ.filter fun e : Fin (m + 1) ↪ V =>
          ((univ.filter fun j => G.Adj x (e j)).card : ℝ) < thr).card : ℝ)
        ≤ ∑ _x : V, Real.exp (-(32 * α ^ 2 * ((m + 1 : ℕ) : ℝ))) * E :=
          sum_le_sum fun x _ => bad_vertex_card G α hα (m + 1) (by omega) hn0 x (hδ x)
      _ = n * (Real.exp (-(c2 * ((m + 1 : ℕ) : ℝ))) * E) := by
          rw [sum_const, card_univ, nsmul_eq_mul, hc2]
  have hB2 : (Bad2.card : ℝ) ≤ E / 8 := by
    have hM : α ^ 2 * n * Bad2.card ≤ ((∑ e, C e : ℕ) : ℝ) := by
      calc α ^ 2 * n * Bad2.card = ∑ _e ∈ Bad2, α ^ 2 * (n : ℝ) := by
            rw [sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ e ∈ Bad2, (C e : ℝ) := by
            apply sum_le_sum; intro e he
            simp only [Bad2, mem_filter, mem_univ, true_and] at he; exact he.le
        _ ≤ ∑ e, (C e : ℝ) := sum_le_sum_of_subset_of_nonneg (subset_univ _)
            (fun _ _ _ => Nat.cast_nonneg _)
        _ = ((∑ e, C e : ℕ) : ℝ) := by rw [Nat.cast_sum]
    have h3 := hM.trans hsumC
    have hα2 : 0 < α ^ 2 * n := by positivity
    have h4 : α ^ 2 * n * Bad2.card ≤ α ^ 2 * n * (E / 8) := by
      calc α ^ 2 * n * Bad2.card ≤ n * (Real.exp (-(c2 * ((m + 1 : ℕ) : ℝ))) * E) := h3
        _ ≤ n * (α ^ 2 / 8 * E) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hε2 hE0) hnR.le
        _ = α ^ 2 * n * (E / 8) := by ring
    exact le_of_mul_le_mul_left h4 hα2
  -- counting good tuples
  have hGood : (3 / 4 : ℝ) * E ≤ Good.card := by linarith
  have hEge : (n : ℝ) ^ (m + 1) / 2 ≤ E := by
    rw [hE, Fintype.card_embedding_eq, Fintype.card_fin]
    exact descFactorial_ge n (m + 1) hn0 (by omega)
  have hmap : Good.map ⟨fun e : Fin (m + 1) ↪ V => (e : Fin (m + 1) → V),
      DFunLike.coe_injective⟩ ⊆ univ.filter fun a : Fin (m + 1) → V => IsGoodTuple G α a := by
    intro a ha
    simp only [mem_map, Good, mem_filter, mem_univ, true_and,
      Function.Embedding.coeFn_mk] at ha ⊢
    obtain ⟨e, he, rfl⟩ := ha
    exact he
  have := card_le_card hmap
  rw [card_map] at this
  have h5 : (Good.card : ℝ) ≤
      ((univ.filter fun a : Fin (m + 1) → V => IsGoodTuple G α a).card : ℝ) := by
    exact_mod_cast this
  have hnk : (0 : ℝ) ≤ (n : ℝ) ^ (m + 1) := by positivity
  linarith

end Kazazi
