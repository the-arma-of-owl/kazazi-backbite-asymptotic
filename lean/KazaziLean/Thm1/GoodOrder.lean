import KazaziLean.Thm1.Hoeffding

/-!
# §5, "A good order": claim (1)

A uniformly random ordering of `U` is an embedding `σ : Fin M ↪ U` (`M = |U|`). We read the
ordering backwards (`u = σ(M-1), σ(M-2), …`), so that its prefix `U_j` is the set
`lastSet j σ` of the last `j` coordinates; then the law of `U_j` is computed by peeling off
the first coordinate (`Equiv.embeddingFinSucc`), see `avg_le`. Probabilities are counts.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false

namespace Kazazi

open Finset

section Avg

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The set of the last `q` entries of an injective sequence. -/
def lastSet {N : ℕ} (q : ℕ) (σ : Fin N ↪ ι) : Finset ι :=
  (univ.filter fun i : Fin N => N - q ≤ (i : ℕ)).image σ

theorem lastSet_cons {N q : ℕ} (hq : q ≤ N) (τ : Fin N ↪ ι) (z : ι) (σ : Fin (N + 1) ↪ ι)
    (hσ : (σ : Fin (N + 1) → ι) = Fin.cons z τ) : lastSet q σ = lastSet q τ := by
  ext w
  simp only [lastSet, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    induction i using Fin.cases with
    | zero => simp at hi; omega
    | succ i' =>
      refine ⟨i', by simp at hi; omega, ?_⟩
      have := congrFun hσ i'.succ
      simp only [Fin.cons_succ] at this
      exact this.symm
  · rintro ⟨i', hi', rfl⟩
    refine ⟨i'.succ, by simp; omega, ?_⟩
    have := congrFun hσ i'.succ
    simpa using this

theorem card_not_mem_range {N : ℕ} (τ : Fin N ↪ ι) :
    Fintype.card {i // i ∉ Set.range τ} = Fintype.card ι - N := by
  rw [Fintype.card_subtype_compl, Set.card_range_of_injective τ.injective, Fintype.card_fin]

/-- The law of the set of the last `q` coordinates of a uniform injective `N`-sequence is the law
of the image of a uniform injective `q`-sequence. -/
theorem avg_lastSet (q : ℕ) : ∀ N, q ≤ N → ∃ c : ℝ, 0 ≤ c ∧ ∀ F : Finset ι → ℝ,
    ∑ σ : Fin N ↪ ι, F (lastSet q σ) = c * ∑ a : Fin q ↪ ι, F (univ.image a) := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    refine ⟨1, zero_le_one, fun F => ?_⟩
    simp [lastSet]
  | succ N hN ih =>
    obtain ⟨c, hc, h⟩ := ih
    refine ⟨((Fintype.card ι - N : ℕ) : ℝ) * c, by positivity, fun F => ?_⟩
    rw [← Equiv.sum_comp (Equiv.embeddingFinSucc N ι).symm, Fintype.sum_sigma]
    have key : ∀ (τ : Fin N ↪ ι) (z : {i // i ∉ Set.range τ}),
        lastSet q ((Equiv.embeddingFinSucc N ι).symm ⟨τ, z⟩) = lastSet q τ :=
      fun τ z => lastSet_cons hN τ z.1 _ (Equiv.coe_embeddingFinSucc_symm _)
    simp only [key, sum_const, card_univ, card_not_mem_range, nsmul_eq_mul]
    rw [← mul_sum, h, mul_assoc]

theorem avg_le (q N : ℕ) (hq : q ≤ N) (F : Finset ι → ℝ) (e : ℝ)
    (h : ∑ a : Fin q ↪ ι, F (univ.image a) ≤ e * Fintype.card (Fin q ↪ ι)) :
    ∑ σ : Fin N ↪ ι, F (lastSet q σ) ≤ e * Fintype.card (Fin N ↪ ι) := by
  obtain ⟨c, hc, H⟩ := avg_lastSet (ι := ι) q N hq
  have h1 := H (fun _ => 1)
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at h1
  rw [H, h1]
  calc c * ∑ a : Fin q ↪ ι, F (univ.image a) ≤ c * (e * Fintype.card (Fin q ↪ ι)) :=
        mul_le_mul_of_nonneg_left h hc
    _ = e * (c * Fintype.card (Fin q ↪ ι)) := by ring

theorem card_filter_image {q : ℕ} (a : Fin q ↪ ι) (p : ι → Prop) [DecidablePred p] :
    ((univ.image a).filter p).card = (univ.filter fun i => p (a i)).card := by
  rw [filter_image, card_image_of_injective _ a.injective]

theorem image_comp_equiv {q : ℕ} (a : Fin q → ι) (e : Fin q ≃ Fin q) :
    univ.image (a ∘ e) = univ.image a := by
  rw [← image_image, image_univ_equiv]

/-- Exchangeability: every position has the same law. -/
theorem sum_pos_eq {q : ℕ} (h : ι → Finset ι → ℝ) (r : Fin (q + 1)) :
    ∑ a : Fin (q + 1) ↪ ι, h (a r) (univ.image a) =
      ∑ a : Fin (q + 1) ↪ ι, h (a 0) (univ.image a) := by
  let Φ : (Fin (q + 1) ↪ ι) ≃ (Fin (q + 1) ↪ ι) :=
    Equiv.embeddingCongr (Equiv.swap 0 r) (Equiv.refl ι)
  rw [← Φ.sum_comp (fun a => h (a 0) (univ.image a))]
  apply sum_congr rfl
  intro a _
  have e1 : ((Φ a : Fin (q + 1) ↪ ι) : Fin (q + 1) → ι) = a ∘ Equiv.swap 0 r := by
    ext i; simp [Φ, Equiv.embeddingCongr_apply, Equiv.symm_swap]
  rw [e1, image_comp_equiv]
  simp

/-- Peeling off the first coordinate. -/
theorem sum_first (q : ℕ) (h : ι → Finset ι → ℝ) :
    ∑ a : Fin (q + 1) ↪ ι, h (a 0) (univ.image a) =
      ∑ z : ι, ∑ τ : Fin q ↪ ι, if z ∈ univ.image τ then 0 else h z (insert z (univ.image τ)) := by
  rw [← Equiv.sum_comp (Equiv.embeddingFinSucc q ι).symm, Fintype.sum_sigma]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro τ _
  have e : ∀ y : {i // i ∉ Set.range τ},
      h (((Equiv.embeddingFinSucc q ι).symm ⟨τ, y⟩) 0)
        (univ.image ((Equiv.embeddingFinSucc q ι).symm ⟨τ, y⟩)) =
      h y.1 (insert y.1 (univ.image τ)) := by
    intro y
    have hc := Equiv.coe_embeddingFinSucc_symm (n := q) (ι := ι) ⟨τ, y⟩
    rw [hc]
    congr 1
    ext w
    simp [Fin.exists_fin_succ, eq_comm]
  simp only [e]
  rw [← Finset.sum_subtype (univ.filter fun z => z ∉ Set.range τ) (by simp)
    (fun z => h z (insert z (univ.image τ))), sum_filter]
  apply sum_congr rfl
  intro z _
  by_cases hz : z ∈ Set.range τ
  · have : z ∈ univ.image τ := by simpa using hz
    simp [hz, this]
  · have : z ∉ univ.image τ := by simpa using hz
    simp [hz, this]

end Avg

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem card_filter_subtype (U : Finset V) (p : V → Prop) [DecidablePred p] :
    (univ.filter fun w : U => p w.1).card = (U.filter p).card := by
  rw [← card_map (Function.Embedding.subtype _)]
  congr 1; ext y; simp [and_comm]

theorem exp_compare (α s j : ℝ) (hj : 0 < j) (hs : 0 ≤ s) :
    Real.exp (-2 * (4 * α * (s + j)) ^ 2 / j) ≤ Real.exp (-32 * α ^ 2 * (s + j)) := by
  apply Real.exp_le_exp.2
  have h1 : 32 * α ^ 2 * (s + j) * j ≤ 2 * (4 * α * (s + j)) ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg α) (by linarith : (0 : ℝ) ≤ s + j)) hs]
  have h2 : 32 * α ^ 2 * (s + j) ≤ 2 * (4 * α * (s + j)) ^ 2 / j := by
    rw [le_div_iff₀ hj]; exact h1
  have : -2 * (4 * α * (s + j)) ^ 2 / j = -(2 * (4 * α * (s + j)) ^ 2 / j) := by ring
  linarith

/-- The arithmetic of "the mean exceeds the threshold by `4α(s+j)`". -/
theorem threshold_le (α s j X dS Nc M c : ℝ) (hα : 0 < α) (hj : 0 ≤ j) (hM : 0 < M)
    (h4 : 3 ≤ 4 * α * s) (hc : c ≤ 3) (hdS : (1 / 2 + 8 * α) * s ≤ dS)
    (hN : (1 / 2 + 14 * α) * M ≤ Nc) (hX : dS + X < (s + j) / 2 + c) :
    X ≤ j * Nc / M - 4 * α * (s + j) := by
  have h1 : (1 / 2 + 14 * α) * j ≤ j * Nc / M := by
    rw [le_div_iff₀ hM]; nlinarith
  nlinarith

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- *The tail bound* for `x ∈ S` (paper: "`d_{U_j}(x)` is a sample count with mean at least
`(1/2+14α)j`"). -/
theorem bound_S (α : ℝ) (hα : 0 < α) (S U : Finset V) (h4 : 3 ≤ 4 * α * S.card) (x : V)
    (hxS : (1 / 2 + 8 * α) * (S.card : ℝ) ≤ (S.filter (G.Adj x)).card)
    (hxU : (1 / 2 + 14 * α) * (U.card : ℝ) ≤ (U.filter (G.Adj x)).card)
    (j : ℕ) (hj1 : 1 ≤ j) (hjM : j ≤ U.card) :
    ((univ.filter fun σ : Fin U.card ↪ U =>
        ((S.filter (G.Adj x)).card : ℝ) + ((lastSet j σ).filter fun w => G.Adj x w.1).card <
          ((S.card : ℝ) + j) / 2 + 2).card : ℝ) ≤
      Real.exp (-32 * α ^ 2 * (S.card + j)) * Fintype.card (Fin U.card ↪ U) := by
  rw [natCast_card_filter]
  refine avg_le (ι := U) j U.card hjM (fun A => if ((S.filter (G.Adj x)).card : ℝ) +
    (A.filter fun w => G.Adj x w.1).card < ((S.card : ℝ) + j) / 2 + 2 then 1 else 0) _ ?_
  rw [← natCast_card_filter]
  set N : Finset U := univ.filter fun w : U => G.Adj x w.1 with hN
  have hNc : N.card = (U.filter (G.Adj x)).card := card_filter_subtype U (G.Adj x)
  have hMpos : (0 : ℝ) < Fintype.card U := by
    rw [Fintype.card_coe]; exact_mod_cast (show 0 < U.card by omega)
  have hsub : (univ.filter fun a : Fin j ↪ U => ((S.filter (G.Adj x)).card : ℝ) +
      ((univ.image a).filter fun w => G.Adj x w.1).card < ((S.card : ℝ) + j) / 2 + 2) ⊆
      univ.filter fun a : Fin j ↪ U => ((univ.filter fun i => a i ∈ N).card : ℝ) ≤
        j * N.card / Fintype.card U - 4 * α * (S.card + j) := by
    intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha ⊢
    rw [card_filter_image] at ha
    have e : (univ.filter fun i => a i ∈ N) = univ.filter fun i => G.Adj x (a i).1 := by
      ext i; simp [hN]
    rw [e]
    exact threshold_le α S.card j _ _ _ _ 2 hα (Nat.cast_nonneg j) hMpos h4 (by norm_num) hxS
      (by rw [hNc, Fintype.card_coe]; exact hxU) ha
  calc ((univ.filter fun a : Fin j ↪ U => ((S.filter (G.Adj x)).card : ℝ) +
      ((univ.image a).filter fun w => G.Adj x w.1).card < ((S.card : ℝ) + j) / 2 + 2).card : ℝ)
      ≤ ((univ.filter fun a : Fin j ↪ U => ((univ.filter fun i => a i ∈ N).card : ℝ) ≤
        j * N.card / Fintype.card U - 4 * α * (S.card + j)).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ Real.exp (-2 * (4 * α * (S.card + j)) ^ 2 / j) * Fintype.card (Fin j ↪ U) :=
        hoeffding_wor N j hj1 _ (by positivity)
    _ ≤ Real.exp (-32 * α ^ 2 * (S.card + j)) * Fintype.card (Fin j ↪ U) := by
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        exact exp_compare α S.card j (by exact_mod_cast hj1) (Nat.cast_nonneg _)

/-- *The tail bound* for a vertex `z` of `U` conditioned on its position (paper: "`U_j \ {x}` is
a uniform sample … from `U \ {x}`"): sequences avoiding `z`. -/
theorem bound_z (α : ℝ) (hα : 0 < α) (S U : Finset V) (h4 : 3 ≤ 4 * α * S.card) (z : U)
    (hzS : (1 / 2 + 8 * α) * (S.card : ℝ) ≤ (S.filter (G.Adj z.1)).card)
    (hzU : (1 / 2 + 14 * α) * (U.card : ℝ) ≤ (U.filter (G.Adj z.1)).card)
    (j : ℕ) (hj1 : 1 ≤ j) (hjM : j + 1 ≤ U.card) :
    ((univ.filter fun τ : Fin j ↪ U => z ∉ univ.image τ ∧
        ((S.filter (G.Adj z.1)).card : ℝ) + ((univ.image τ).filter fun w => G.Adj z.1 w.1).card <
          ((S.card : ℝ) + j) / 2 + 3).card : ℝ) ≤
      Real.exp (-32 * α ^ 2 * (S.card + j)) * Fintype.card (Fin j ↪ {w : U // w ≠ z}) := by
  set N' : Finset {w : U // w ≠ z} := univ.filter fun w => G.Adj z.1 w.1.1 with hN'
  have hN'c : N'.card = (U.filter (G.Adj z.1)).card := by
    rw [← card_map ((Function.Embedding.subtype _).trans (Function.Embedding.subtype _))]
    congr 1; ext y
    simp only [hN', mem_map, mem_filter, mem_univ, true_and, Function.Embedding.trans_apply,
      Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨w.1.2, hw⟩
    · rintro ⟨hy, hadj⟩
      refine ⟨⟨⟨y, hy⟩, fun h => ?_⟩, hadj, rfl⟩
      have : y = z.1 := congrArg Subtype.val h
      subst this; exact G.irrefl hadj
  have hβc : Fintype.card {w : U // w ≠ z} = U.card - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_coe]
  have hβpos : (0 : ℝ) < Fintype.card {w : U // w ≠ z} := by
    rw [hβc]; exact_mod_cast (show 0 < U.card - 1 by omega)
  have hβr : ((Fintype.card {w : U // w ≠ z} : ℕ) : ℝ) = (U.card : ℝ) - 1 := by
    rw [hβc]; push_cast [show 1 ≤ U.card by omega]; ring
  set T' := univ.filter fun τ' : Fin j ↪ {w : U // w ≠ z} =>
    ((univ.filter fun i => τ' i ∈ N').card : ℝ) ≤
      j * N'.card / Fintype.card {w : U // w ≠ z} - 4 * α * (S.card + j) with hT'
  let g : (Fin j ↪ {w : U // w ≠ z}) → (Fin j ↪ U) := fun τ' =>
    τ'.trans (Function.Embedding.subtype _)
  have hsub : (univ.filter fun τ : Fin j ↪ U => z ∉ univ.image τ ∧
        ((S.filter (G.Adj z.1)).card : ℝ) + ((univ.image τ).filter fun w => G.Adj z.1 w.1).card <
          ((S.card : ℝ) + j) / 2 + 3) ⊆ T'.image g := by
    intro τ hτ
    simp only [mem_filter, mem_univ, true_and] at hτ
    obtain ⟨hz, hX⟩ := hτ
    have hne : ∀ i, τ i ≠ z := fun i h => hz (by rw [mem_image]; exact ⟨i, mem_univ _, h⟩)
    let τ' : Fin j ↪ {w : U // w ≠ z} :=
      ⟨fun i => ⟨τ i, hne i⟩, fun i i' h => τ.injective (congrArg Subtype.val h)⟩
    rw [mem_image]
    refine ⟨τ', ?_, by ext i; rfl⟩
    simp only [hT', mem_filter, mem_univ, true_and]
    rw [card_filter_image] at hX
    have e : (univ.filter fun i => τ' i ∈ N') = univ.filter fun i => G.Adj z.1 (τ i).1 := by
      ext i; simp [hN', τ']; rfl
    rw [e]
    refine threshold_le α S.card j _ _ _ _ 3 hα (Nat.cast_nonneg j) hβpos h4 le_rfl hzS ?_ hX
    rw [hN'c, hβr]; nlinarith
  calc _ ≤ ((T'.image g).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ (T'.card : ℝ) := by exact_mod_cast card_image_le
    _ ≤ Real.exp (-2 * (4 * α * (S.card + j)) ^ 2 / j) *
          Fintype.card (Fin j ↪ {w : U // w ≠ z}) := hoeffding_wor N' j hj1 _ (by positivity)
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        exact exp_compare α S.card j (by exact_mod_cast hj1) (Nat.cast_nonneg _)

/-- *Union bound over positions* (paper: "Summing over … position"): the events
"`y ∈ U_{j+1}` and `y` has few neighbours in `U_{j+1} \ {y}`", summed over `y ∈ U`, have total
relative count at most `(j+1) e^{-32α²(s+j)}`. -/
theorem bound_U (α : ℝ) (hα : 0 < α) (S U : Finset V) (h4 : 3 ≤ 4 * α * S.card)
    (hS : ∀ x ∈ U, (1 / 2 + 8 * α) * (S.card : ℝ) ≤ (S.filter (G.Adj x)).card)
    (hU : ∀ x ∈ U, (1 / 2 + 14 * α) * (U.card : ℝ) ≤ (U.filter (G.Adj x)).card)
    (j : ℕ) (hj1 : 1 ≤ j) (hjM : j + 1 ≤ U.card) :
    (∑ y : U, ((univ.filter fun σ : Fin U.card ↪ U => y ∈ lastSet (j + 1) σ ∧
        ((S.filter (G.Adj y.1)).card : ℝ) +
          (((lastSet (j + 1) σ).erase y).filter fun w => G.Adj y.1 w.1).card <
          ((S.card : ℝ) + j) / 2 + 3).card : ℝ)) ≤
      (j + 1) * Real.exp (-32 * α ^ 2 * (S.card + j)) * Fintype.card (Fin U.card ↪ U) := by
  set e := Real.exp (-32 * α ^ 2 * (S.card + j)) with he
  let C : U → Finset U → Prop := fun y A => ((S.filter (G.Adj y.1)).card : ℝ) +
    (A.filter fun w => G.Adj y.1 w.1).card < ((S.card : ℝ) + j) / 2 + 3
  let F : Finset U → ℝ := fun A => ∑ y : U, if y ∈ A ∧ C y (A.erase y) then 1 else 0
  let h : U → Finset U → ℝ := fun z A => if C z (A.erase z) then 1 else 0
  have hM : 1 ≤ U.card := by omega
  calc (∑ y : U, ((univ.filter fun σ : Fin U.card ↪ U => y ∈ lastSet (j + 1) σ ∧
        C y ((lastSet (j + 1) σ).erase y)).card : ℝ))
      = ∑ σ : Fin U.card ↪ U, F (lastSet (j + 1) σ) := by
        simp_rw [natCast_card_filter]; rw [sum_comm]
    _ ≤ ((j + 1) * e) * Fintype.card (Fin U.card ↪ U) := by
        refine avg_le (ι := U) (j + 1) U.card hjM F _ ?_
        -- positions
        have step1 : ∀ a : Fin (j + 1) ↪ U, F (univ.image a) = ∑ r, h (a r) (univ.image a) := by
          intro a
          simp only [F, h, ite_and]
          rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_image (fun x _ y _ hxy =>
            a.injective hxy)]
        simp_rw [step1]
        rw [sum_comm]
        simp_rw [sum_pos_eq h]
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_first]
        -- peel off the first coordinate
        have step2 : ∀ z : U, (∑ τ : Fin j ↪ U, if z ∈ univ.image τ then (0 : ℝ) else
            h z (insert z (univ.image τ))) =
            ((univ.filter fun τ : Fin j ↪ U => z ∉ univ.image τ ∧ C z (univ.image τ)).card : ℝ) := by
          intro z
          rw [natCast_card_filter]
          apply sum_congr rfl; intro τ _
          by_cases hz : z ∈ univ.image τ
          · simp [hz]
          · simp only [hz, ite_false, h, erase_insert hz, not_false_eq_true, true_and]
        simp_rw [step2]
        have step3 : ∀ z : U, ((univ.filter fun τ : Fin j ↪ U => z ∉ univ.image τ ∧
            C z (univ.image τ)).card : ℝ) ≤ e * Fintype.card (Fin j ↪ {w : U // w ≠ z}) :=
          fun z => bound_z G α hα S U h4 z (hS z.1 z.2) (hU z.1 z.2) j hj1 hjM
        have hcz : ∀ z : U, Fintype.card (Fin j ↪ {w : U // w ≠ z}) = (U.card - 1).descFactorial j := by
          intro z
          rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_subtype_compl,
            Fintype.card_subtype_eq, Fintype.card_coe]
        have hcard : (Fintype.card (Fin (j + 1) ↪ U) : ℝ) = U.card * (U.card - 1).descFactorial j := by
          rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe]
          obtain ⟨m, hm⟩ : ∃ m, U.card = m + 1 := ⟨U.card - 1, by omega⟩
          rw [hm, Nat.succ_descFactorial_succ]; push_cast; simp
        push_cast
        calc ((j : ℝ) + 1) * ∑ z : U, ((univ.filter fun τ : Fin j ↪ U => z ∉ univ.image τ ∧
              C z (univ.image τ)).card : ℝ)
            ≤ ((j : ℝ) + 1) * ∑ z : U, e * Fintype.card (Fin j ↪ {w : U // w ≠ z}) := by
              apply mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => step3 z) (by positivity)
          _ = (j + 1) * e * Fintype.card (Fin (j + 1) ↪ U) := by
              simp_rw [hcz]
              rw [sum_const, card_univ, Fintype.card_coe, hcard, nsmul_eq_mul]; ring
    _ = _ := by ring

/-! ### The ordering and the final count -/

theorem lastSet_succ_subset {ι : Type*} [DecidableEq ι] {N : ℕ} (σ : Fin N ↪ ι) (j : ℕ)
    (hj : j + 1 ≤ N) : lastSet (j + 1) σ ⊆ insert (σ ⟨N - (j + 1), by omega⟩) (lastSet j σ) := by
  intro w hw
  simp only [lastSet, mem_image, mem_filter, mem_univ, true_and] at hw
  obtain ⟨i, hi, rfl⟩ := hw
  rw [mem_insert]
  by_cases h : (i : ℕ) = N - (j + 1)
  · left; congr 1; exact Fin.ext h
  · right; simp only [lastSet, mem_image, mem_filter, mem_univ, true_and]; exact ⟨i, by omega, rfl⟩

theorem lastSet_zero {ι : Type*} [DecidableEq ι] {N : ℕ} (σ : Fin N ↪ ι) : lastSet 0 σ = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro w hw
  simp only [lastSet, mem_image, mem_filter, mem_univ, true_and] at hw
  obtain ⟨i, hi, _⟩ := hw
  have := i.isLt; omega

theorem mem_take_ofFn {M : ℕ} (g : Fin M → V) (j : ℕ) (y : V) :
    y ∈ (List.ofFn g).take j ↔ ∃ i : Fin M, (i : ℕ) < j ∧ g i = y := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨k, hk, rfl⟩
    simp only [List.length_take, List.length_ofFn] at hk
    exact ⟨⟨k, by omega⟩, by simp; omega, by simp⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by simp; omega, by simp⟩

theorem toFinset_take_ofFn (U : Finset V) (σ : Fin U.card ↪ U) (j : ℕ) :
    ((List.ofFn fun i => (σ (Fin.rev i)).1).take j).toFinset =
      (lastSet j σ).map (Function.Embedding.subtype _) := by
  ext y
  rw [List.mem_toFinset, mem_take_ofFn]
  simp only [lastSet, mem_map, mem_image, mem_filter, mem_univ, true_and,
    Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨σ i.rev, ⟨i.rev, by simp [Fin.val_rev]; omega, rfl⟩, rfl⟩
  · rintro ⟨w, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨i.rev, by simp [Fin.val_rev]; omega, by simp⟩

theorem card_split (S U : Finset V) (hSU : Disjoint S U) (A : Finset U) (x : V) :
    ((S ∪ A.map (Function.Embedding.subtype _)).filter (G.Adj x)).card =
      (S.filter (G.Adj x)).card + (A.filter fun w => G.Adj x w.1).card := by
  rw [filter_union, card_union_of_disjoint, filter_map, card_map]
  · rfl
  · apply disjoint_filter_filter
    apply disjoint_of_subset_right _ hSU
    intro y hy; simp only [mem_map, Function.Embedding.coe_subtype] at hy
    obtain ⟨w, _, rfl⟩ := hy; exact w.2

/-- The bad event for `x ∈ S` at step `j`. -/
noncomputable def ESet (S U : Finset V) (j : ℕ) (x : V) : Finset (Fin U.card ↪ U) :=
  univ.filter fun σ : Fin U.card ↪ U =>
    ((S.filter (G.Adj x)).card : ℝ) + ((lastSet j σ).filter fun w => G.Adj x w.1).card <
      ((S.card : ℝ) + j) / 2 + 2

/-- The bad event for `y ∈ U_{j+1}` at step `j`. -/
noncomputable def USet (S U : Finset V) (j : ℕ) (y : U) : Finset (Fin U.card ↪ U) :=
  univ.filter fun σ : Fin U.card ↪ U => y ∈ lastSet (j + 1) σ ∧
    ((S.filter (G.Adj y.1)).card : ℝ) +
      (((lastSet (j + 1) σ).erase y).filter fun w => G.Adj y.1 w.1).card <
      ((S.card : ℝ) + j) / 2 + 3

/-- §5, "A good order": claim (1). -/
theorem good_order (α : ℝ) (hα : 0 < α) (G : SimpleGraph V) [DecidableRel G.Adj]
    (S U : Finset V) (hSU : Disjoint S U) (h4 : 3 ≤ 4 * α * S.card)
    (hsum : ∀ J : ℕ, ∑ j ∈ Icc 1 J,
      ((S.card : ℝ) + j + 1) * Real.exp (-32 * α ^ 2 * (S.card + j)) < 1)
    (hS : ∀ x ∈ S ∪ U, (1 / 2 + 8 * α) * (S.card : ℝ) ≤ (S.filter (G.Adj x)).card)
    (hU : ∀ x ∈ S ∪ U, (1 / 2 + 14 * α) * (U.card : ℝ) ≤ (U.filter (G.Adj x)).card) :
    ∃ u : List V, u.Nodup ∧ u.toFinset = U ∧
      ∀ j < U.card, ∀ x ∈ S ∪ (u.take (j + 1)).toFinset,
        ((S.card : ℝ) + j) / 2 + 2 ≤ ((S ∪ (u.take j).toFinset).filter (G.Adj x)).card := by
  set K := (Fintype.card (Fin U.card ↪ U) : ℝ) with hKdef
  have hK : 0 < K := by
    rw [hKdef, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe,
      Nat.descFactorial_self]
    exact_mod_cast Nat.factorial_pos _
  let Bad : Finset (Fin U.card ↪ U) := (Icc 1 (U.card - 1)).biUnion fun j =>
    (S.biUnion fun x => ESet G S U j x) ∪ (univ.biUnion fun y => USet G S U j y)
  have hcount : (Bad.card : ℝ) < K := by
    calc (Bad.card : ℝ) ≤ ∑ j ∈ Icc 1 (U.card - 1),
          (((S.biUnion fun x => ESet G S U j x).card : ℝ) +
            ((univ.biUnion fun y => USet G S U j y).card : ℝ)) := by
          have h1 := card_biUnion_le (s := Icc 1 (U.card - 1)) (t := fun j =>
            (S.biUnion fun x => ESet G S U j x) ∪ (univ.biUnion fun y => USet G S U j y))
          have h2 := le_trans h1 (sum_le_sum fun j _ => card_union_le _ _)
          exact_mod_cast h2
      _ ≤ ∑ j ∈ Icc 1 (U.card - 1),
          ((S.card : ℝ) + j + 1) * Real.exp (-32 * α ^ 2 * (S.card + j)) * K := by
          apply sum_le_sum
          intro j hj
          simp only [mem_Icc] at hj
          have h1 : ((S.biUnion fun x => ESet G S U j x).card : ℝ) ≤
              S.card * (Real.exp (-32 * α ^ 2 * (S.card + j)) * K) := by
            calc ((S.biUnion fun x => ESet G S U j x).card : ℝ)
                ≤ ∑ x ∈ S, ((ESet G S U j x).card : ℝ) := by exact_mod_cast card_biUnion_le
              _ ≤ ∑ x ∈ S, Real.exp (-32 * α ^ 2 * (S.card + j)) * K :=
                  sum_le_sum fun x hx => bound_S G α hα S U h4 x (hS x (mem_union_left _ hx))
                    (hU x (mem_union_left _ hx)) j hj.1 (by omega)
              _ = _ := by rw [sum_const, nsmul_eq_mul]
          have h2 : ((univ.biUnion fun y => USet G S U j y).card : ℝ) ≤
              (j + 1) * Real.exp (-32 * α ^ 2 * (S.card + j)) * K := by
            calc ((univ.biUnion fun y => USet G S U j y).card : ℝ)
                ≤ ∑ y, ((USet G S U j y).card : ℝ) := by exact_mod_cast card_biUnion_le
              _ ≤ _ := bound_U G α hα S U h4 (fun x hx => hS x (mem_union_right _ hx))
                    (fun x hx => hU x (mem_union_right _ hx)) j hj.1 (by omega)
          nlinarith
      _ = (∑ j ∈ Icc 1 (U.card - 1),
          ((S.card : ℝ) + j + 1) * Real.exp (-32 * α ^ 2 * (S.card + j))) * K := by
          rw [sum_mul]
      _ < 1 * K := mul_lt_mul_of_pos_right (hsum _) hK
      _ = K := one_mul _
  obtain ⟨σ, hσ⟩ : ∃ σ, σ ∉ Bad := by
    by_contra h
    push Not at h
    have h1 := card_le_card (show (univ : Finset (Fin U.card ↪ U)) ⊆ Bad from fun σ _ => h σ)
    rw [card_univ] at h1
    have : K ≤ Bad.card := by rw [hKdef]; exact_mod_cast h1
    linarith
  have hnS : ∀ j, 1 ≤ j → j + 1 ≤ U.card → ∀ x ∈ S, σ ∉ ESet G S U j x := by
    intro j h1 h2 x hx hm
    apply hσ
    simp only [Bad, mem_biUnion, mem_Icc, mem_union, mem_univ, true_and]
    exact ⟨j, ⟨h1, by omega⟩, Or.inl ⟨x, hx, hm⟩⟩
  have hnU : ∀ j, 1 ≤ j → j + 1 ≤ U.card → ∀ y, σ ∉ USet G S U j y := by
    intro j h1 h2 y hm
    apply hσ
    simp only [Bad, mem_biUnion, mem_Icc, mem_union, mem_univ, true_and]
    exact ⟨j, ⟨h1, by omega⟩, Or.inr ⟨y, hm⟩⟩
  refine ⟨List.ofFn fun i => (σ (Fin.rev i)).1, ?_, ?_, ?_⟩
  · rw [List.nodup_ofFn]
    intro a b hab
    exact Fin.rev_injective (σ.injective (Subtype.val_injective hab))
  · ext y
    rw [List.mem_toFinset, List.mem_ofFn]
    constructor
    · rintro ⟨i, rfl⟩; exact (σ i.rev).2
    · intro hy
      have hbij : Function.Bijective σ :=
        (Fintype.bijective_iff_injective_and_card σ).2 ⟨σ.injective, by simp⟩
      obtain ⟨i, hi⟩ := hbij.2 ⟨y, hy⟩
      exact ⟨i.rev, by simp [hi]⟩
  · intro j hj x hx
    rw [toFinset_take_ofFn] at hx ⊢
    rw [card_split G S U hSU]
    push_cast
    have hsα : (0 : ℝ) ≤ α * S.card := by positivity
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · rw [lastSet_zero]
      simp only [filter_empty, card_empty, CharP.cast_eq_zero, add_zero]
      have hxSU : x ∈ S ∪ U := by
        rcases mem_union.1 hx with h | h
        · exact mem_union_left _ h
        · simp only [mem_map, Function.Embedding.coe_subtype] at h
          obtain ⟨w, _, rfl⟩ := h; exact mem_union_right _ w.2
      have := hS x hxSU
      nlinarith
    rcases mem_union.1 hx with hxS | hxL
    · have := hnS j hj1 (by omega) x hxS
      simp only [ESet, mem_filter, mem_univ, true_and, not_lt] at this
      exact this
    · simp only [mem_map, Function.Embedding.coe_subtype] at hxL
      obtain ⟨w, hw, rfl⟩ := hxL
      have := hnU j hj1 (by omega) w
      simp only [USet, mem_filter, mem_univ, true_and, not_and, not_lt] at this
      have h1 := this hw
      have hsub : ((lastSet (j + 1) σ).erase w).filter (fun v => G.Adj w.1 v.1) ⊆
          insert (σ ⟨U.card - (j + 1), by omega⟩)
            ((lastSet j σ).filter fun v => G.Adj w.1 v.1) := by
        intro v hv
        simp only [mem_filter, mem_erase] at hv
        have := lastSet_succ_subset σ j (by omega) hv.1.2
        rw [mem_insert] at this ⊢
        rcases this with h | h
        · exact Or.inl h
        · exact Or.inr (mem_filter.2 ⟨h, hv.2⟩)
      have h2 := (card_le_card hsub).trans (card_insert_le _ _)
      have h3 : ((((lastSet (j + 1) σ).erase w).filter (fun v => G.Adj w.1 v.1)).card : ℝ) ≤
          (((lastSet j σ).filter fun v => G.Adj w.1 v.1).card : ℝ) + 1 := by exact_mod_cast h2
      linarith

end Graph

end Kazazi
