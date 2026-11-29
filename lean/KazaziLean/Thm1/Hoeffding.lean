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

open MeasureTheory ProbabilityTheory in
/-- Hoeffding's lemma for a Bernoulli variable (lower-tail form), from Mathlib's
`hasSubgaussianMGF_of_mem_Icc` applied to a two-point probability measure. -/
theorem bern_hoeffding (p t : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (1 - p + p * Real.exp (-t)) * Real.exp (t * p) ≤ Real.exp (t ^ 2 / 8) := by
  let μ : Measure Bool :=
    ENNReal.ofReal (1 - p) • Measure.dirac false + ENNReal.ofReal p • Measure.dirac true
  have : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, Measure.dirac_apply_of_mem,
      Set.mem_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by linarith) hp0]; simp⟩
  let X : Bool → ℝ := fun b => if b then 1 else 0
  have hX : ∀ f : Bool → ℝ, ∫ b, f b ∂μ = (1 - p) * f false + p * f true := by
    intro f
    rw [integral_fintype Integrable.of_finite]
    simp [μ, measureReal_def, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - p),
      ENNReal.toReal_ofReal hp0]
    ring
  have h := (hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := X) (a := 0) (b := 1)
    (Measurable.of_discrete).aemeasurable
    (ae_of_all _ (fun b => by cases b <;> simp [X]))).mgf_le (-t)
  have hEX : μ[X] = p := by rw [hX]; simp [X]
  rw [mgf, hX, hEX] at h
  simp only [X, Bool.false_eq_true, ite_false, ite_true] at h
  have hc : (((‖(1:ℝ) - 0‖₊ / 2) ^ 2 : NNReal) : ℝ) = 1 / 4 := by
    simp; norm_num
  rw [hc] at h
  calc (1 - p + p * Real.exp (-t)) * Real.exp (t * p)
      = (1 - p) * Real.exp (-t * (0 - p)) + p * Real.exp (-t * (1 - p)) := by
        rw [add_mul, mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ _ := h
    _ = _ := by ring_nf

section Count

variable {β : Type*} [Fintype β] [DecidableEq β] (N : Finset β)

set_option linter.unusedSectionVars false

/-- The number of marked entries of a sequence. -/
def cnt {q : ℕ} (a : Fin q → β) : ℕ := (univ.filter fun i => a i ∈ N).card

theorem cnt_cons {q : ℕ} (x : β) (e : Fin q → β) :
    cnt N (Fin.cons x e : Fin (q + 1) → β) = (if x ∈ N then 1 else 0) + cnt N e := by
  simp only [cnt, Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

theorem cnt_zero (a : Fin 0 → β) : cnt N a = 0 := by simp [cnt]

/-- Extending an injective sequence by one new entry. -/
theorem sum_succ (q : ℕ) (F : ℕ → ℝ) :
    ∑ a : Fin (q + 1) ↪ β, F (cnt N a) =
      ∑ e : Fin q ↪ β, (((Fintype.card β : ℝ) - q - (N.card - cnt N e)) * F (cnt N e) +
        ((N.card : ℝ) - cnt N e) * F (cnt N e + 1)) := by
  rw [← (Equiv.embeddingFinSucc q β).symm.sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun e _ => ?_
  set R : Finset β := univ.map e with hRdef
  have hRm : ∀ x, x ∈ Rᶜ ↔ x ∉ Set.range e := by intro x; simp [R]
  have hc : ∀ x : {i // i ∉ Set.range e},
      cnt N ((Equiv.embeddingFinSucc q β).symm ⟨e, x⟩) =
        (if (x : β) ∈ N then 1 else 0) + cnt N e := by
    intro x
    rw [Equiv.coe_embeddingFinSucc_symm]
    exact cnt_cons N _ _
  simp only [hc]
  rw [← Finset.sum_subtype Rᶜ hRm (fun x => F ((if x ∈ N then 1 else 0) + cnt N e)),
    ← Finset.sum_filter_add_sum_filter_not Rᶜ (· ∈ N)]
  have hs1 : ∑ x ∈ Rᶜ.filter (· ∈ N), F ((if x ∈ N then 1 else 0) + cnt N e) =
      ∑ x ∈ Rᶜ.filter (· ∈ N), F (cnt N e + 1) :=
    Finset.sum_congr rfl (by
      intro x hx; simp only [Finset.mem_filter] at hx; simp [hx.2, add_comm])
  have hs2 : ∑ x ∈ Rᶜ.filter (fun x => ¬ x ∈ N), F ((if x ∈ N then 1 else 0) + cnt N e) =
      ∑ x ∈ Rᶜ.filter (fun x => ¬ x ∈ N), F (cnt N e) :=
    Finset.sum_congr rfl (by
      intro x hx; simp only [Finset.mem_filter] at hx; simp [hx.2])
  rw [hs1, hs2]
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hR : R.card = q := by simp [R]
  have h1 := Finset.card_add_card_compl R
  have h2 := Finset.card_filter_add_card_filter_not (s := Rᶜ) (fun x => x ∈ N)
  have h3 := Finset.card_filter_add_card_filter_not (s := N) (fun x => x ∈ R)
  have e1 : R.filter (· ∈ N) = (univ.filter fun i => e i ∈ N).map e := by
    rw [hRdef, Finset.filter_map]; rfl
  have e2 : N.filter (· ∈ R) = R.filter (· ∈ N) := by ext x; simp; tauto
  have e3 : N.filter (fun x => ¬ x ∈ R) = Rᶜ.filter (· ∈ N) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_compl]; tauto
  have hcnt : (R.filter (· ∈ N)).card = cnt N e := by rw [e1, Finset.card_map]; rfl
  rw [e2, e3, hcnt] at h3
  rw [hR] at h1
  have hA : ((Rᶜ.filter (· ∈ N)).card : ℝ) = N.card - cnt N e := by
    rw [eq_sub_iff_add_eq, add_comm]; exact_mod_cast h3
  have hB : ((Rᶜ.filter (fun x => ¬ x ∈ N)).card : ℝ) =
      Fintype.card β - q - (N.card - cnt N e) := by
    rw [← hA]
    have : ((Rᶜ.filter (· ∈ N)).card : ℝ) + (Rᶜ.filter (fun x => ¬ x ∈ N)).card + q =
        Fintype.card β := by exact_mod_cast (by omega : _ = _)
    linarith
  rw [hA, hB]
  ring

theorem card_emb_succ (q : ℕ) :
    (Fintype.card (Fin (q + 1) ↪ β) : ℝ) = (Fintype.card β - q) * Fintype.card (Fin q ↪ β) := by
  have := sum_succ (∅ : Finset β) q (fun _ => 1)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at this
  rw [this]
  have : ∀ e : Fin q ↪ β, ((Fintype.card β : ℝ) - q - ((∅ : Finset β).card - cnt ∅ e)) +
      (((∅ : Finset β).card : ℝ) - cnt ∅ e) = Fintype.card β - q := fun e => by ring
  simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- Symmetry: `Σ_a X(a) · |β| = q |N| |Fin q ↪ β|`. -/
theorem sum_cnt (q : ℕ) :
    (∑ a : Fin q ↪ β, (cnt N a : ℝ)) * Fintype.card β =
      q * N.card * Fintype.card (Fin q ↪ β) := by
  induction q with
  | zero => simp [cnt_zero]
  | succ q ih =>
    have := sum_succ N q (fun n => (n : ℝ))
    simp only [Nat.cast_add, Nat.cast_one] at this
    rw [this, card_emb_succ (β := β) q]
    have h : ∀ e : Fin q ↪ β, ((Fintype.card β : ℝ) - q - (N.card - cnt N e)) * cnt N e +
        ((N.card : ℝ) - cnt N e) * (cnt N e + 1) =
        ((Fintype.card β : ℝ) - q - 1) * cnt N e + N.card := fun e => by ring
    simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    push_cast
    linear_combination ((Fintype.card β : ℝ) - q - 1) * ih

/-- Exponential moment bound (Hoeffding's comparison with sampling with replacement). -/
theorem mgf_bound (t : ℝ) (ht : 0 ≤ t) (hM : 0 < Fintype.card β) (q : ℕ) :
    ∑ a : Fin q ↪ β, Real.exp (-t * cnt N a) ≤
      Fintype.card (Fin q ↪ β) *
        (1 - N.card / Fintype.card β + N.card / Fintype.card β * Real.exp (-t)) ^ q := by
  set M : ℝ := (Fintype.card β : ℝ) with hMdef
  set p : ℝ := N.card / M with hp
  have hM' : (0 : ℝ) < M := by rw [hMdef]; exact_mod_cast hM
  have hpM : p * M = N.card := by rw [hp]; field_simp
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    rw [hp, div_le_one hM']; rw [hMdef]; exact_mod_cast Finset.card_le_univ N
  have hr : 0 ≤ 1 - p + p * Real.exp (-t) := by
    have := Real.exp_pos (-t); nlinarith
  induction q with
  | zero => simp [cnt_zero]
  | succ q ih =>
    by_cases hq : q < Fintype.card β
    swap
    · have : IsEmpty (Fin (q + 1) ↪ β) := Function.Embedding.isEmpty_of_card_lt (by simp; omega)
      simp
    have hMq : (0 : ℝ) < M - q := by
      rw [hMdef]; have : (q : ℝ) < Fintype.card β := by exact_mod_cast hq
      linarith
    rw [sum_succ N q (fun n => Real.exp (-t * n)), card_emb_succ (β := β) q]
    set S := ∑ e : Fin q ↪ β, Real.exp (-t * cnt N e) with hS
    have hsplit : ∀ e : Fin q ↪ β,
        (M - q - (N.card - cnt N e)) * Real.exp (-t * (cnt N e : ℕ)) +
          ((N.card : ℝ) - cnt N e) * Real.exp (-t * ((cnt N e + 1 : ℕ) : ℝ)) =
        (M - q) * Real.exp (-t * cnt N e) +
          (Real.exp (-t) - 1) * (((N.card : ℝ) - cnt N e) * Real.exp (-t * cnt N e)) := by
      intro e
      have : Real.exp (-t * ((cnt N e + 1 : ℕ) : ℝ)) = Real.exp (-t * cnt N e) * Real.exp (-t) := by
        rw [← Real.exp_add]; push_cast; ring_nf
      rw [this]; ring
    simp only [← hMdef]
    rw [Finset.sum_congr rfl (fun e _ => hsplit e), Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
    -- the key comparison
    have hsc := sum_cnt N q
    set m : ℝ := q * p with hm
    have hkey : (M - q) * p * S ≤
        ∑ e : Fin q ↪ β, ((N.card : ℝ) - cnt N e) * Real.exp (-t * cnt N e) := by
      have hpt : ∀ e : Fin q ↪ β,
          0 ≤ (m - cnt N e) * (Real.exp (-t * cnt N e) - Real.exp (-t * m)) := by
        intro e
        rcases le_total (cnt N e : ℝ) m with h | h
        · apply mul_nonneg (by linarith)
          rw [sub_nonneg]; apply Real.exp_le_exp.2; nlinarith
        · apply mul_nonneg_of_nonpos_of_nonpos (by linarith)
          rw [sub_nonpos]; apply Real.exp_le_exp.2; nlinarith
      have hsum0 : ∑ e : Fin q ↪ β, (m - cnt N e) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have : (∑ e : Fin q ↪ β, (cnt N e : ℝ)) = m * Fintype.card (Fin q ↪ β) := by
          apply mul_right_cancel₀ hM'.ne'
          rw [hsc, hm, ← hpM]; ring
        rw [this]; ring
      have h1 := Finset.sum_nonneg (fun e (_ : e ∈ (univ : Finset (Fin q ↪ β))) => hpt e)
      have h2 : ∑ e : Fin q ↪ β, (m - cnt N e) * (Real.exp (-t * cnt N e) - Real.exp (-t * m)) =
          ∑ e : Fin q ↪ β, (m - cnt N e) * Real.exp (-t * cnt N e) := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum0, zero_mul, sub_zero]
      have h3 : ∑ e : Fin q ↪ β, ((N.card : ℝ) - cnt N e) * Real.exp (-t * cnt N e) -
          (M - q) * p * S = ∑ e : Fin q ↪ β, (m - cnt N e) * Real.exp (-t * cnt N e) := by
        rw [hS, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [hm, ← hpM]; ring
      linarith
    have het : Real.exp (-t) - 1 ≤ 0 := by
      rw [sub_nonpos]; exact Real.exp_le_one_iff.2 (by linarith)
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
    calc (M - q) * S + (Real.exp (-t) - 1) *
          ∑ e : Fin q ↪ β, ((N.card : ℝ) - cnt N e) * Real.exp (-t * cnt N e)
        ≤ (M - q) * S + (Real.exp (-t) - 1) * ((M - q) * p * S) := by
          have := mul_le_mul_of_nonpos_left hkey het; linarith
      _ = ((M - q) * (1 - p + p * Real.exp (-t))) * S := by ring
      _ ≤ ((M - q) * (1 - p + p * Real.exp (-t))) *
          (Fintype.card (Fin q ↪ β) * (1 - p + p * Real.exp (-t)) ^ q) :=
          mul_le_mul_of_nonneg_left ih (mul_nonneg hMq.le hr)
      _ = _ := by ring

end Count

/-- **Hoeffding's lower tail for sampling without replacement**, counting form. -/
theorem hoeffding_wor {β : Type*} [Fintype β] [DecidableEq β] (N : Finset β) (q : ℕ)
    (hq : 1 ≤ q) (u : ℝ) (hu : 0 ≤ u) :
    ((univ.filter fun a : Fin q ↪ β =>
        ((univ.filter fun i => a i ∈ N).card : ℝ) ≤
          q * N.card / Fintype.card β - u).card : ℝ) ≤
      Real.exp (-2 * u ^ 2 / q) * Fintype.card (Fin q ↪ β) := by
  set A := univ.filter fun a : Fin q ↪ β =>
    ((univ.filter fun i => a i ∈ N).card : ℝ) ≤ q * N.card / Fintype.card β - u
  have hD0 : (0 : ℝ) ≤ Fintype.card (Fin q ↪ β) := Nat.cast_nonneg _
  rcases Nat.eq_zero_or_pos (Fintype.card β) with hM | hM
  · have : IsEmpty (Fin q ↪ β) := Function.Embedding.isEmpty_of_card_lt (by simp; omega)
    simp [A]
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  set p : ℝ := N.card / Fintype.card β with hp
  have hM' : (0 : ℝ) < Fintype.card β := by exact_mod_cast hM
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    rw [hp, div_le_one hM']; exact_mod_cast Finset.card_le_univ N
  set t : ℝ := 4 * u / q with htdef
  have ht : 0 ≤ t := by positivity
  set T : ℝ := q * N.card / Fintype.card β - u with hT
  have hTp : T = q * p - u := by rw [hT, hp]; ring
  -- Markov
  have hmark : (A.card : ℝ) * Real.exp (-t * T) ≤
      ∑ a : Fin q ↪ β, Real.exp (-t * cnt N a) := by
    calc (A.card : ℝ) * Real.exp (-t * T) = ∑ a ∈ A, Real.exp (-t * T) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ A, Real.exp (-t * cnt N a) := by
          apply Finset.sum_le_sum
          intro a ha
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at ha
          apply Real.exp_le_exp.2
          have : (cnt N a : ℝ) ≤ T := ha
          nlinarith
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => (Real.exp_pos _).le)
  have hmgf := mgf_bound N t ht hM q
  rw [← hp] at hmgf
  have hb := bern_hoeffding p t hp0 hp1
  have hr : 0 ≤ 1 - p + p * Real.exp (-t) := by
    have := Real.exp_pos (-t); nlinarith
  have hpow : ((1 - p + p * Real.exp (-t)) * Real.exp (t * p)) ^ q ≤ Real.exp (t ^ 2 / 8) ^ q :=
    pow_le_pow_left₀ (mul_nonneg hr (Real.exp_pos _).le) hb q
  rw [mul_pow, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul] at hpow
  have hE : Real.exp (-t * T) * Real.exp (↑q * (t * p)) = Real.exp (t * u) := by
    rw [← Real.exp_add, hTp]; ring_nf
  have hfin : -2 * u ^ 2 / q = q * (t ^ 2 / 8) - t * u := by
    rw [htdef]; field_simp; ring
  rw [hfin, Real.exp_sub]
  rw [div_mul_eq_mul_div, le_div_iff₀ (Real.exp_pos _)]
  have key : (A.card : ℝ) * Real.exp (t * u) ≤ Fintype.card (Fin q ↪ β) *
      ((1 - p + p * Real.exp (-t)) ^ q * Real.exp (↑q * (t * p))) := by
    rw [← hE]
    have := mul_le_mul_of_nonneg_right (hmark.trans hmgf) (Real.exp_pos (↑q * (t * p))).le
    calc (A.card : ℝ) * (Real.exp (-t * T) * Real.exp (↑q * (t * p)))
        = A.card * Real.exp (-t * T) * Real.exp (↑q * (t * p)) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  calc (A.card : ℝ) * Real.exp (t * u) ≤ _ := key
    _ ≤ Fintype.card (Fin q ↪ β) * Real.exp (↑q * (t ^ 2 / 8)) :=
        mul_le_mul_of_nonneg_left hpow hD0
    _ = _ := by ring

end Kazazi
