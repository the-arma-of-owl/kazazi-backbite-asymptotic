import Mathlib

/-!
# Erdős's box theorem [E] (as used in §4)

Paper: "For all `k, L` and `c > 0` there is `n₁` such that, for `n ≥ n₁`, every family of at
least `c nᵏ` ordered `k`-tuples from `[n]ᵏ` contains a box `D₁ × ⋯ × D_k` with `|D_i| = L`
for all `i`."  "If all tuples in the family have pairwise distinct coordinates, the sets `D_i`
are pairwise disjoint."

`[n]` is replaced by an arbitrary finite type `α` with `n = |α|`.  Mathlib (this version) has the
Zarankiewicz *function* (`SimpleGraph.zarankiewicz`) and the Erdős–Stone–Simonovits machinery,
but no Kővári–Sós–Turán bound and no hypergraph box theorem, so it is proved here.
-/

namespace Kazazi

open Finset

universe u

section Aux

variable {α : Type u} [Fintype α] [DecidableEq α]

/-- Fibres of the last coordinate. -/
def lastFib {k : ℕ} (F : Finset (Fin (k + 1) → α)) (t : Fin k → α) : Finset α :=
  univ.filter fun x => (Fin.snoc t x : Fin (k + 1) → α) ∈ F

theorem card_le_sum_lastFib {k : ℕ} (F : Finset (Fin (k + 1) → α)) :
    F.card ≤ ∑ t : Fin k → α, (lastFib F t).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Fin.init) (t := univ) (fun _ _ => mem_univ _)]
  refine Finset.sum_le_sum fun t _ => ?_
  refine Finset.card_le_card_of_injOn (fun g => g (Fin.last k)) ?_ ?_
  · intro g hg
    simp only [coe_filter, Set.mem_ofPred_eq] at hg
    simp only [lastFib, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    rw [← hg.2, Fin.snoc_init_self]; exact hg.1
  · intro g hg g' hg' e
    simp only [coe_filter, Set.mem_ofPred_eq] at hg hg'
    rw [← Fin.snoc_init_self g, ← Fin.snoc_init_self g', hg.2, hg'.2]
    simp only at e; rw [e]

theorem descFactorial_le_card_filter (S : Finset α) (L : ℕ) :
    S.card.descFactorial L ≤ (univ.filter fun x : Fin L ↪ α => ∀ j, x j ∈ S).card := by
  have h1 : Fintype.card (Fin L ↪ S) = S.card.descFactorial L := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe]
  rw [← h1, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (fun e => e.trans (Function.Embedding.subtype _)) ?_ ?_
  · intro e _
    simp
  · intro e _ e' _ h
    ext j
    have := congrArg (fun x : Fin L ↪ α => x j) h
    simpa using this

end Aux

theorem erdos_box_aux (L : ℕ) : ∀ k : ℕ, ∀ c : ℝ, 0 < c →
    ∃ n₁ : ℕ, ∀ {α : Type u} [Fintype α] [DecidableEq α], n₁ ≤ Fintype.card α →
      ∀ F : Finset (Fin k → α), c * (Fintype.card α : ℝ) ^ k ≤ F.card →
        ∃ D : Fin k → Finset α, (∀ i, (D i).card = L) ∧
          ∀ g : Fin k → α, (∀ i, g i ∈ D i) → g ∈ F := by
  intro k
  induction k with
  | zero =>
    intro c hc
    refine ⟨0, fun {α} _ _ _ F hF => ⟨fun _ => ∅, fun i => i.elim0, fun g _ => ?_⟩⟩
    simp only [pow_zero, mul_one] at hF
    obtain ⟨g₀, hg₀⟩ : F.Nonempty := by
      rw [← Finset.card_pos]; exact_mod_cast hc.trans_le hF
    have : g = g₀ := funext fun i => i.elim0
    rw [this]; exact hg₀
  | succ k ih =>
    intro c hc
    rcases Nat.eq_zero_or_pos L with hL | hL
    · refine ⟨0, fun {α} _ _ _ F _ => ⟨fun _ => ∅, fun i => by simp [hL], fun g hg => ?_⟩⟩
      exact absurd (hg 0) (by simp)
    obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
    set c' : ℝ := (c / 2) ^ (m + 1) with hc'
    have hc'0 : 0 < c' := by positivity
    obtain ⟨n₁', hn₁'⟩ := ih c' hc'0
    refine ⟨max n₁' (⌈2 * (m + 1 : ℝ) / c⌉₊ + m + 2), fun {α} _ _ hn F hF => ?_⟩
    set n := Fintype.card α with hn_def
    have hn1 : n₁' ≤ n := le_of_max_le_left hn
    have hn2 : ⌈2 * (m + 1 : ℝ) / c⌉₊ + m + 2 ≤ n := le_of_max_le_right hn
    have hnL : m + 1 ≤ n := by omega
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hnc : 2 * (m + 1 : ℝ) / c ≤ n := by
      have := Nat.le_ceil (2 * (m + 1 : ℝ) / c)
      have h' : ((⌈2 * (m + 1 : ℝ) / c⌉₊ : ℕ) : ℝ) ≤ n := by
        exact_mod_cast (show ⌈2 * (m + 1 : ℝ) / c⌉₊ ≤ n by omega)
      linarith
    have hLc : (m + 1 : ℝ) ≤ c * n / 2 := by
      rw [div_le_iff₀ hc] at hnc; linarith
    -- degrees and the truncated degrees `e t = max (deg t - L) 0`
    let deg : (Fin k → α) → ℝ := fun t => ((lastFib F t).card : ℝ)
    let e : (Fin k → α) → ℝ := fun t => max (deg t - (m + 1)) 0
    have hN : ((univ : Finset (Fin k → α)).card : ℝ) = (n : ℝ) ^ k := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
    have hsumdeg : c * (n : ℝ) ^ (k + 1) ≤ ∑ t, deg t := by
      refine hF.trans ?_
      simp only [deg]; exact_mod_cast card_le_sum_lastFib F
    have hsume : c / 2 * (n : ℝ) ^ (k + 1) ≤ ∑ t, e t := by
      have h1 : ∑ t, (deg t - (m + 1)) ≤ ∑ t, e t :=
        Finset.sum_le_sum fun t _ => le_max_left _ _
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hN] at h1
      have h2 : (n : ℝ) ^ k * (m + 1) ≤ c / 2 * (n : ℝ) ^ (k + 1) := by
        rw [pow_succ]
        have : (0 : ℝ) ≤ (n : ℝ) ^ k := by positivity
        nlinarith
      linarith
    have he0 : ∀ t ∈ (univ : Finset (Fin k → α)), 0 ≤ e t := fun t _ => le_max_right _ _
    have hpm := pow_sum_div_card_le_sum_pow he0 m
    rw [hN] at hpm
    -- lower bound for `∑ e^L`
    have hlow : c' * (n : ℝ) ^ k * (n : ℝ) ^ (m + 1) ≤ ∑ t, e t ^ (m + 1) := by
      refine le_trans ?_ hpm
      rw [le_div_iff₀ (by positivity)]
      have h0 : 0 ≤ c / 2 * (n : ℝ) ^ (k + 1) := by positivity
      calc c' * (n : ℝ) ^ k * (n : ℝ) ^ (m + 1) * ((n : ℝ) ^ k) ^ m
          = (c / 2 * (n : ℝ) ^ (k + 1)) ^ (m + 1) := by rw [hc']; ring
        _ ≤ (∑ t, e t) ^ (m + 1) := pow_le_pow_left₀ h0 hsume _
    -- `e t ^ L ≤ desc (deg t) L ≤ #{x : Fin L ↪ α | x ⊆ N t}`
    let A : (Fin (m + 1) ↪ α) → Finset (Fin k → α) :=
      fun x => univ.filter fun t => ∀ j, x j ∈ lastFib F t
    have hpt : ∀ t, e t ^ (m + 1) ≤
        ((univ.filter fun x : Fin (m + 1) ↪ α => ∀ j, x j ∈ lastFib F t).card : ℝ) := by
      intro t
      have hd := descFactorial_le_card_filter (lastFib F t) (m + 1)
      have hd' : (((lastFib F t).card.descFactorial (m + 1) : ℕ) : ℝ) ≤
          ((univ.filter fun x : Fin (m + 1) ↪ α => ∀ j, x j ∈ lastFib F t).card : ℝ) := by
        exact_mod_cast hd
      refine le_trans ?_ hd'
      by_cases hdl : m + 1 ≤ (lastFib F t).card
      · have hp := Nat.pow_sub_le_descFactorial ((lastFib F t).card) (m + 1)
        have hp' : ((lastFib F t).card - (m + 1)) ^ (m + 1) ≤
            ((lastFib F t).card).descFactorial (m + 1) :=
          le_trans (Nat.pow_le_pow_left (by omega) _) hp
        have hdl' : ((m + 1 : ℕ) : ℝ) ≤ (lastFib F t).card := by exact_mod_cast hdl
        have : e t = (((lastFib F t).card - (m + 1) : ℕ) : ℝ) := by
          simp only [e, deg]; rw [Nat.cast_sub hdl]; push_cast at hdl' ⊢
          exact max_eq_left (by linarith)
        rw [this]; exact_mod_cast hp'
      · have : e t = 0 := by
          simp only [e, deg]
          apply max_eq_right
          have : ((lastFib F t).card : ℝ) < m + 1 := by exact_mod_cast (by omega)
          linarith
        rw [this, zero_pow (by omega)]; positivity
    have hdouble : ∑ t : Fin k → α,
        ((univ.filter fun x : Fin (m + 1) ↪ α => ∀ j, x j ∈ lastFib F t).card : ℝ) =
        ∑ x : Fin (m + 1) ↪ α, ((A x).card : ℝ) := by
      simp only [A, Finset.card_filter]; push_cast; exact Finset.sum_comm
    have hbig : c' * (n : ℝ) ^ k * (n : ℝ) ^ (m + 1) ≤ ∑ x : Fin (m + 1) ↪ α, ((A x).card : ℝ) :=
      hlow.trans ((Finset.sum_le_sum fun t _ => hpt t).trans hdouble.le)
    -- pigeonhole
    have hne : (univ : Finset (Fin (m + 1) ↪ α)).Nonempty := by
      obtain ⟨x⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (m + 1)) (β := α)
        (by rw [Fintype.card_fin]; exact hnL)
      exact ⟨x, mem_univ _⟩
    obtain ⟨x, -, hx⟩ : ∃ x ∈ (univ : Finset (Fin (m + 1) ↪ α)),
        c' * (n : ℝ) ^ k ≤ ((A x).card : ℝ) := by
      by_contra H
      push Not at H
      have hlt := Finset.sum_lt_sum_of_nonempty hne H
      rw [Finset.sum_const, nsmul_eq_mul] at hlt
      have hemb : ((univ : Finset (Fin (m + 1) ↪ α)).card : ℝ) ≤ (n : ℝ) ^ (m + 1) := by
        rw [Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin]
        exact_mod_cast Nat.descFactorial_le_pow _ _
      have : ((univ : Finset (Fin (m + 1) ↪ α)).card : ℝ) * (c' * (n : ℝ) ^ k) ≤
          c' * (n : ℝ) ^ k * (n : ℝ) ^ (m + 1) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hemb (by positivity)
      linarith
    obtain ⟨D', hD'c, hD'⟩ := hn₁' hn1 (A x) hx
    refine ⟨fun i => Fin.lastCases (univ.map x) (fun i => D' i) i, ?_, ?_⟩
    · intro i
      induction i using Fin.lastCases with
      | last => simp
      | cast i => simp [hD'c]
    · intro g hg
      have hinit : Fin.init g ∈ A x := by
        apply hD'
        intro i
        have := hg (Fin.castSucc i)
        simpa [Fin.init] using this
      have hl := hg (Fin.last k)
      simp only [Fin.lastCases_last, mem_map, mem_univ, true_and] at hl
      obtain ⟨j, hj⟩ := hl
      simp only [A, mem_filter, mem_univ, true_and] at hinit
      have := hinit j
      simp only [lastFib, mem_filter, mem_univ, true_and] at this
      rw [hj, Fin.snoc_init_self] at this
      exact this

/-- **Erdős's box theorem** (`k`-partite `k`-graphs have Turán density `0`). -/
theorem erdos_box (k L : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ n₁ : ℕ, ∀ {α : Type u} [Fintype α] [DecidableEq α], n₁ ≤ Fintype.card α →
      ∀ F : Finset (Fin k → α), c * (Fintype.card α : ℝ) ^ k ≤ F.card →
        ∃ D : Fin k → Finset α, (∀ i, (D i).card = L) ∧
          ∀ g : Fin k → α, (∀ i, g i ∈ D i) → g ∈ F :=
  erdos_box_aux L k c hc

/-- The box of a family of injective tuples has pairwise disjoint sides (provided the sides are
nonempty; with an empty side there are no transversals and nothing can be said). -/
theorem box_disjoint {k : ℕ} {α : Type u} [DecidableEq α] {F : Finset (Fin k → α)}
    (hinj : ∀ g ∈ F, Function.Injective g) {D : Fin k → Finset α}
    (hne : ∀ i, (D i).Nonempty)
    (hD : ∀ g : Fin k → α, (∀ i, g i ∈ D i) → g ∈ F) :
    Pairwise fun i j => Disjoint (D i) (D j) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro v hvi hvj
  classical
  let g : Fin k → α := fun m => if m = i ∨ m = j then v else (hne m).choose
  have hg : g ∈ F := by
    apply hD
    intro m
    simp only [g]
    split_ifs with h
    · rcases h with rfl | rfl
      · exact hvi
      · exact hvj
    · exact (hne m).choose_spec
  have := hinj g hg (show g i = g j by simp [g])
  exact hij this

end Kazazi
