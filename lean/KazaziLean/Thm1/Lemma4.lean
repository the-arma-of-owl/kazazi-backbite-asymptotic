import KazaziLean.Thm1.Lemma2
import KazaziLean.Thm1.Box
import KazaziLean.Thm1.Lemma4Good
import KazaziLean.Thm1.Dirac
import KazaziLean.Thm1.Iso

/-!
# §4: a typical core (Lemma 4)

Paper: "Fix `0 < α ≤ 1/32`. **Lemma 4.** Let `G` have `n` vertices and
`δ(G) ≥ (1/2+16α)n`, and let `s*` be any constant. For `n` sufficiently large (depending on
`α, s*`) there is `S ⊆ V(G)` with the following properties:
* `s* ≤ |S| = s ≤ s**(α,s*)`;
* `R(G[S])` is connected;
* `d_S(x) ≥ (1/2+8α)s` for every `x ∈ S`;
* `d_S(x) ≥ (1/2+8α)s` for all but at most `αn/2` vertices `x ∈ V(G)`."

`d_S(x) = |N(x) ∩ S|` is `(S.filter (G.Adj x)).card`.  The order of quantifiers makes the
dependencies explicit: `s**` depends on `α, s*` only, `n₁` on `α, s*` only.
-/

set_option linter.unusedSectionVars false

namespace Kazazi

open Finset

universe u

/-! ### `F` contains `T_k` (relabelling) -/

section Relabel

variable {k : ℕ}

/-- The graph `F − {b,c}` as a graph on the subtype. -/
def dropTwo (F : SimpleGraph (Fin k)) (b c : Fin k) :
    SimpleGraph {x : Fin k // x ≠ b ∧ x ≠ c} := F.comap Subtype.val

instance (F : SimpleGraph (Fin k)) [DecidableRel F.Adj] (b c : Fin k) :
    DecidableRel (dropTwo F b c).Adj := fun x y =>
  (inferInstance : Decidable (F.Adj x.1 y.1))

theorem degree_dropTwo (F : SimpleGraph (Fin k)) [DecidableRel F.Adj] (b c : Fin k)
    (x : {x : Fin k // x ≠ b ∧ x ≠ c}) : F.degree x.1 ≤ (dropTwo F b c).degree x + 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  calc (F.neighborFinset x.1).card
      ≤ (((dropTwo F b c).neighborFinset x).map (Function.Embedding.subtype _) ∪ {b, c}).card := by
        apply card_le_card
        intro y hy
        rw [SimpleGraph.mem_neighborFinset] at hy
        by_cases hyb : y = b
        · simp [hyb]
        by_cases hyc : y = c
        · simp [hyc]
        simp only [mem_union, mem_map, SimpleGraph.mem_neighborFinset, Function.Embedding.coe_subtype,
          mem_insert, mem_singleton]
        exact Or.inl ⟨⟨y, hyb, hyc⟩, hy, rfl⟩
    _ ≤ _ := by
        refine (card_union_le _ _).trans ?_
        rw [card_map]
        have := card_le_two (a := b) (b := c)
        omega

/-- **`F` contains `T_k`.** Paper: "Take an edge `ab` of `F`. Since `δ(F) > k/2`, `a` and `b`
have a common neighbour `c`. The graph `F−{b,c}` has minimum degree at least `δ(F)−2 ≥ (k−2)/2`.
By Dirac's theorem it has a Hamiltonian cycle; delete a cycle edge at `a` to get a Hamiltonian
path ending at `a`, then append `b,c`. This path together with the edge `ac` is a copy of `T_k`
in `F`." -/
theorem exists_tk_relabel (hk : 5 ≤ k) (F : SimpleGraph (Fin k)) [DecidableRel F.Adj]
    (hdeg : ∀ i, k + 2 ≤ 2 * F.degree i) :
    ∃ σ : Fin k → Fin k, Function.Injective σ ∧ ∀ i j, (tk k).Adj i j → F.Adj (σ i) (σ j) := by
  set a : Fin k := ⟨0, by omega⟩
  obtain ⟨b, hb⟩ : (F.neighborFinset a).Nonempty := by
    rw [← card_pos, SimpleGraph.card_neighborFinset_eq_degree]; have := hdeg a; omega
  rw [SimpleGraph.mem_neighborFinset] at hb
  obtain ⟨c, hc⟩ : (F.neighborFinset a ∩ F.neighborFinset b).Nonempty := by
    rw [← card_pos]
    have h1 := card_union_add_card_inter (F.neighborFinset a) (F.neighborFinset b)
    have h2 : (F.neighborFinset a ∪ F.neighborFinset b).card ≤ k := by
      simpa using card_le_univ (F.neighborFinset a ∪ F.neighborFinset b)
    rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at h1
    have := hdeg a; have := hdeg b
    omega
  simp only [mem_inter, SimpleGraph.mem_neighborFinset] at hc
  obtain ⟨hac, hbc⟩ := hc
  have hab' : a ≠ b := hb.ne
  have hac' : a ≠ c := hac.ne
  have hbc' : b ≠ c := hbc.ne
  set W := {x : Fin k // x ≠ b ∧ x ≠ c}
  have hW : Fintype.card W = k - 2 := by
    rw [Fintype.card_subtype]
    have : (univ.filter fun x : Fin k => x ≠ b ∧ x ≠ c) = univ \ {b, c} := by
      ext x; simp
    rw [this, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_pair hbc']
  obtain ⟨cy, hcy, hcyc⟩ := dirac (dropTwo F b c) (by rw [hW]; omega) (by
    intro x
    have := degree_dropTwo F b c x
    have := hdeg x.1
    rw [hW]; omega)
  obtain ⟨cy', hcy', _, hhead, _⟩ := rotate_to hcy hcyc (by rw [hcy.2.1, hW]; omega)
    (⟨a, hab', hac'⟩ : W)
  set P : List (Fin k) := c :: b :: cy'.map Subtype.val with hP
  have hPlen : P.length = k := by
    rw [hP, List.length_cons, List.length_cons, List.length_map, hcy'.2.1, hW]; omega
  have hPnd : P.Nodup := by
    simp only [hP, List.nodup_cons, List.mem_cons, List.mem_map, not_or, not_exists, not_and]
    refine ⟨⟨hbc'.symm, fun x _ hx => x.2.2 hx⟩, fun x _ hx => x.2.1 hx,
      hcy'.1.map Subtype.val_injective⟩
  have hPch : P.IsChain F.Adj := by
    simp only [hP]
    refine List.IsChain.cons_cons hbc.symm ?_
    have hm : (cy'.map Subtype.val).IsChain F.Adj := by
      rw [List.isChain_map]; exact hcy'.2.2
    cases cy' with
    | nil => simp at hhead
    | cons y t =>
      simp at hhead
      simp only [List.map_cons] at hm ⊢
      rw [hhead] at hm ⊢
      exact List.IsChain.cons_cons hb.symm hm
  have hP2 : P[2]'(by omega) = a := by
    cases cy' with
    | nil => simp at hhead
    | cons y t => simp at hhead; simp [hP, hhead]
  have hP0 : P[0]'(by omega) = c := by simp [hP]
  refine ⟨fun i => P[k - 1 - i]'(by omega), ?_, ?_⟩
  · intro i j hij
    have := (hPnd.getElem_inj_iff).1 hij
    ext; omega
  · intro i j hij
    simp only [tk, SimpleGraph.fromRel_adj, ne_eq, Fin.ext_iff] at hij
    have hi := i.isLt
    have hj := j.isLt
    rcases hij with ⟨_, (h | ⟨h1, h2⟩) | (h | ⟨h1, h2⟩)⟩
    · have := hPch.getElem (k - 1 - (j : ℕ)) (by omega)
      have e : k - 1 - (j : ℕ) + 1 = k - 1 - i := by omega
      simp only [e] at this
      exact this.symm
    · simp only [show k - 1 - (i : ℕ) = 2 by omega, show k - 1 - (j : ℕ) = 0 by omega, hP2, hP0]
      exact hac
    · have := hPch.getElem (k - 1 - (i : ℕ)) (by omega)
      have e : k - 1 - (i : ℕ) + 1 = k - 1 - j := by omega
      simp only [e] at this
      exact this
    · simp only [show k - 1 - (j : ℕ) = 2 by omega, show k - 1 - (i : ℕ) = 0 by omega, hP2, hP0]
      exact hac.symm

end Relabel

/-! ### Most outside vertices are typical (averaging over transversals) -/

section Typical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `E[1_{x ~ y_m}] · s_m = d_{S_m}(x) · |T|`, for the uniform transversal `T = ∏ S_m`. -/
theorem sum_transversal_adj (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (Sm : Fin k → Finset V) (x : V) (m : Fin k) :
    (∑ g ∈ Fintype.piFinset Sm, (if G.Adj x (g m) then (1 : ℝ) else 0)) * (Sm m).card =
      ((Sm m).filter (G.Adj x)).card * (Fintype.piFinset Sm).card := by
  set f : Fin k → V → ℝ := fun m' y => if m' = m then (if G.Adj x y then 1 else 0) else 1
  have hL : ∀ g : Fin k → V, ∏ m', f m' (g m') = if G.Adj x (g m) then 1 else 0 := by
    intro g; simp [f, Finset.prod_ite_eq']
  have hsum := Finset.prod_univ_sum Sm f
  simp only [hL] at hsum
  rw [← hsum, Fintype.card_piFinset]
  push_cast
  have hR : ∀ m', ∑ y ∈ Sm m', f m' y =
      if m' = m then (((Sm m).filter (G.Adj x)).card : ℝ) else (Sm m').card := by
    intro m'
    by_cases h : m' = m
    · subst h; simp [f, Finset.sum_boole]
    · simp [f, h]
  simp only [hR]
  rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ m),
    Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ m) (fun m' => ((Sm m').card : ℝ))]
  rw [Finset.prod_congr rfl (fun m' hm' => by
    rw [ite_eq_right (by simpa using hm')] : ∀ m' ∈ univ \ {m}, (if m' = m then
      (((Sm m).filter (G.Adj x)).card : ℝ) else (Sm m').card) = (Sm m').card)]
  simp only [ite_true]
  ring

/-- Paper: "**Most outside vertices are typical.** … Every transversal is good, so
`Σ_x π_x ≤ α²n`. Hence at most `αn/2` vertices have `p(x) < 1/2+10α`. For all other `x`:
`d_S(x) ≥ (1/2+8α)s`." (The two steps through `p(x)` are merged.) -/
theorem typical_count (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) (hα : 0 < α)
    (hα32 : α ≤ 1 / 32) {k : ℕ} (hk : 1 ≤ k) (t : ℕ) (htk : (k : ℝ) ≤ α * t)
    (Sm : Fin k → Finset V) (hSm : ∀ m, t + 1 ≤ (Sm m).card)
    (hdisj : Pairwise fun i j => Disjoint (Sm i) (Sm j))
    (hSle : ((univ.biUnion Sm).card : ℝ) ≤ k * (t + k))
    (hgood : ∀ g ∈ Fintype.piFinset Sm,
      ((univ.filter fun x => ((univ.filter fun j => G.Adj x (g j)).card : ℝ) <
        (1 / 2 + 12 * α) * k).card : ℝ) ≤ α ^ 2 * Fintype.card V) :
    ((univ.filter fun x => (((univ.biUnion Sm).filter (G.Adj x)).card : ℝ) <
        (1 / 2 + 8 * α) * (univ.biUnion Sm).card).card : ℝ) ≤ α * Fintype.card V / 2 := by
  set S := univ.biUnion Sm with hSdef
  set T := Fintype.piFinset Sm with hTdef
  set θ : ℝ := (1 / 2 + 12 * α) * k with hθ
  set cnt : V → (Fin k → V) → ℕ := fun x g => (univ.filter fun j => G.Adj x (g j)).card
  set b : V → ℕ := fun x => (T.filter fun g => ((cnt x g : ℕ) : ℝ) < θ).card
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hTpos : (0 : ℝ) < T.card := by
    rw [hTdef, Fintype.card_piFinset]; push_cast
    apply Finset.prod_pos; intro m _
    have := hSm m; exact_mod_cast (show 0 < (Sm m).card by omega)
  -- `d_S(x) = Σ_m d_{S_m}(x)`
  have hdS : ∀ x, ((S.filter (G.Adj x)).card : ℝ) = ∑ m, (((Sm m).filter (G.Adj x)).card : ℝ) := by
    intro x
    rw [hSdef, filter_biUnion, card_biUnion]
    · push_cast; rfl
    · intro i _ j _ hij
      exact disjoint_filter_filter (hdisj hij)
  -- upper bound: `Σ_g cnt(x,g) · (t+1) ≤ |T| d_S(x)`
  have hup : ∀ x, (∑ g ∈ T, (cnt x g : ℝ)) * (t + 1) ≤ T.card * (S.filter (G.Adj x)).card := by
    intro x
    have e : ∑ g ∈ T, (cnt x g : ℝ) =
        ∑ m, ∑ g ∈ T, (if G.Adj x (g m) then (1 : ℝ) else 0) := by
      rw [Finset.sum_comm]
      apply sum_congr rfl; intro g _
      simp only [cnt, card_filter]; push_cast; rfl
    rw [e, hdS, Finset.sum_mul, Finset.mul_sum]
    apply sum_le_sum; intro m _
    have h1 := sum_transversal_adj G Sm x m
    have h2 : ((t : ℝ) + 1) ≤ (Sm m).card := by exact_mod_cast hSm m
    have h3 : 0 ≤ ∑ g ∈ T, (if G.Adj x (g m) then (1 : ℝ) else 0) :=
      sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
    calc (∑ g ∈ T, (if G.Adj x (g m) then (1 : ℝ) else 0)) * (t + 1)
        ≤ (∑ g ∈ T, (if G.Adj x (g m) then (1 : ℝ) else 0)) * (Sm m).card :=
          mul_le_mul_of_nonneg_left h2 h3
      _ = _ := by rw [h1]; ring
  -- lower bound: `Σ_g cnt(x,g) ≥ (|T| - b(x)) θ`
  have hlow : ∀ x, ((T.card : ℝ) - b x) * θ ≤ ∑ g ∈ T, (cnt x g : ℝ) := by
    intro x
    have hc := card_filter_add_card_filter_not (s := T)
      (fun g => ((cnt x g : ℕ) : ℝ) < θ)
    have hc' : ((T.filter fun g => ¬ (((cnt x g : ℕ) : ℝ) < θ)).card : ℝ) = T.card - b x := by
      simp only [b]; rw [← hc]; push_cast; ring
    rw [← hc']
    calc ((T.filter fun g => ¬ (((cnt x g : ℕ) : ℝ) < θ)).card : ℝ) * θ
        = ∑ g ∈ T.filter fun g => ¬ (((cnt x g : ℕ) : ℝ) < θ), θ := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ g ∈ T.filter fun g => ¬ (((cnt x g : ℕ) : ℝ) < θ), (cnt x g : ℝ) := by
          apply sum_le_sum; intro g hg
          simp only [mem_filter, not_lt] at hg; exact hg.2
      _ ≤ ∑ g ∈ T, (cnt x g : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)
  -- double counting: `Σ_x b(x) ≤ |T| α² n`
  have hdouble : ∑ x, (b x : ℝ) ≤ T.card * (α ^ 2 * Fintype.card V) := by
    have e : ∑ x, (b x : ℝ) = ∑ g ∈ T,
        ((univ.filter fun x => ((cnt x g : ℕ) : ℝ) < θ).card : ℝ) := by
      simp only [b, card_filter]; push_cast
      rw [Finset.sum_comm]
    rw [e]
    calc ∑ g ∈ T, ((univ.filter fun x => ((cnt x g : ℕ) : ℝ) < θ).card : ℝ)
        ≤ ∑ g ∈ T, α ^ 2 * (Fintype.card V : ℝ) := sum_le_sum (fun g hg => hgood g hg)
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  -- the arithmetic core
  have key : (1 / 2 + 8 * α) * (t + k) ≤ (1 - 2 * α) * (1 / 2 + 12 * α) * (t + 1) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 3 - 24 * α) (by linarith : 0 ≤ α * t - k),
      mul_nonneg hα.le hα.le]
  -- every atypical `x` has `b(x) ≥ 2α|T|`
  have hbad : ∀ x, ((S.filter (G.Adj x)).card : ℝ) < (1 / 2 + 8 * α) * S.card →
      2 * α * T.card ≤ b x := by
    intro x hx
    by_contra hb
    push Not at hb
    have hdS' : ((S.filter (G.Adj x)).card : ℝ) < (1 / 2 + 8 * α) * (k * (t + k)) :=
      lt_of_lt_of_le hx (mul_le_mul_of_nonneg_left hSle (by linarith))
    have h3 : (1 - 2 * α) * T.card < T.card - b x := by linarith
    have hθt : 0 < θ * (t + 1) := by positivity
    have h4 := mul_lt_mul_of_pos_right h3 hθt
    have h5 : ((T.card : ℝ) - b x) * (θ * (t + 1)) ≤ T.card * (S.filter (G.Adj x)).card := by
      have := mul_le_mul_of_nonneg_right (hlow x) (by linarith : (0 : ℝ) ≤ t + 1)
      linarith [hup x]
    have h6 := mul_lt_mul_of_pos_left hdS' hTpos
    have h7 : (1 / 2 + 8 * α) * (k * (t + k)) ≤ (1 - 2 * α) * (θ * (t + 1)) := by
      rw [hθ]; nlinarith [mul_le_mul_of_nonneg_left key hk0.le]
    have h8 := mul_le_mul_of_nonneg_left h7 hTpos.le
    nlinarith
  -- conclusion
  set Bd := univ.filter fun x => ((S.filter (G.Adj x)).card : ℝ) < (1 / 2 + 8 * α) * S.card
  have h1 : (Bd.card : ℝ) * (2 * α * T.card) ≤ ∑ x, (b x : ℝ) := by
    calc (Bd.card : ℝ) * (2 * α * T.card) = ∑ x ∈ Bd, 2 * α * (T.card : ℝ) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ Bd, (b x : ℝ) := sum_le_sum (fun x hx => hbad x (by simpa [Bd] using hx))
      _ ≤ ∑ x, (b x : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)
  have h2 := h1.trans hdouble
  have hn0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have : (Bd.card : ℝ) * (2 * α) ≤ α ^ 2 * Fintype.card V := by
    have := h2
    rw [show (Bd.card : ℝ) * (2 * α * T.card) = ((Bd.card : ℝ) * (2 * α)) * T.card by ring,
      mul_comm (T.card : ℝ)] at this
    exact le_of_mul_le_mul_right this hTpos
  have : (Bd.card : ℝ) ≤ α * Fintype.card V / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  exact this

end Typical

/-! ### Choice of `S` -/

section Core

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Paper, "**Choice of S.**" From a box `D₁ × ⋯ × D_k` (sides of size `≥ t+k`, pairwise
disjoint, every transversal good, complete bipartite between `D_i, D_j` for `ij ∈ E(F)`), with
`δ(F) ≥ (1/2+12α)k`, choose `S_i ⊆ D_i` of sizes `s_i` and `S = ⋃ S_i`. -/
theorem core_of_box (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) (hα : 0 < α)
    (hα32 : α ≤ 1 / 32) {k : ℕ} (hk : 5 ≤ k) (h12 : 1 ≤ 12 * α * k) (t : ℕ)
    (htk : (k : ℝ) ≤ α * t) (F : SimpleGraph (Fin k)) [DecidableRel F.Adj]
    (hdegF : ∀ i, (1 / 2 + 12 * α) * (k : ℝ) ≤ F.degree i)
    (D : Fin k → Finset V) (hDc : ∀ m, t + k ≤ (D m).card)
    (hdisj : Pairwise fun i j => Disjoint (D i) (D j))
    (hcomp : ∀ i j, F.Adj i j → ∀ x ∈ D i, ∀ y ∈ D j, G.Adj x y)
    (hgood : ∀ g : Fin k → V, (∀ m, g m ∈ D m) → IsGoodTuple G α g) :
    ∃ S : Finset V, k * (t + 1) ≤ S.card ∧ S.card ≤ k * (t + k) ∧
      RConnected (G.induce (S : Set V)) ∧
      (∀ x ∈ S, (1 / 2 + 8 * α) * (S.card : ℝ) ≤ (S.filter (G.Adj x)).card) ∧
      ((univ.filter fun x => ((S.filter (G.Adj x)).card : ℝ) < (1 / 2 + 8 * α) * S.card).card
        : ℝ) ≤ α * Fintype.card V / 2 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  obtain ⟨σ, hσ, hσadj⟩ := exists_tk_relabel hk F (by
    intro i
    have h := hdegF i
    have : (k : ℝ) + 2 ≤ 2 * F.degree i := by nlinarith
    exact_mod_cast this)
  set τ : Fin k ≃ Fin k := Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσ) with hτ
  have hστ : ∀ m, σ (τ.symm m) = m := fun m => Equiv.ofBijective_apply_symm_apply _ _ m
  set sz : ℕ → ℕ := fun i => if i + 1 < k then t + i + 1 else t + k - 1 with hsz
  set w : Fin k → ℕ := fun m => sz (τ.symm m) with hw
  have hw1 : ∀ m, t + 1 ≤ w m := by intro m; simp only [w, sz]; split_ifs <;> omega
  have hw2 : ∀ m, w m ≤ t + k := by
    intro m; have := (τ.symm m).isLt; simp only [w, sz]; split_ifs <;> omega
  have hex : ∀ m, ∃ X ⊆ D m, X.card = w m :=
    fun m => exists_subset_card_eq ((hw2 m).trans (hDc m))
  choose Sm hSmD hSmc using hex
  have hSdisj : Pairwise fun i j => Disjoint (Sm i) (Sm j) :=
    fun i j hij => (hdisj hij).mono (hSmD i) (hSmD j)
  set S := univ.biUnion Sm with hSdef
  have hScard : S.card = ∑ m, w m := by
    rw [hSdef, card_biUnion (fun i _ j _ hij => hSdisj hij)]; simp [hSmc]
  have hSlo : k * (t + 1) ≤ S.card := by
    rw [hScard]
    calc k * (t + 1) = ∑ _m : Fin k, (t + 1) := by simp
      _ ≤ ∑ m, w m := sum_le_sum (fun m _ => hw1 m)
  have hShi : S.card ≤ k * (t + k) := by
    rw [hScard]
    calc ∑ m, w m ≤ ∑ _m : Fin k, (t + k) := sum_le_sum (fun m _ => hw2 m)
      _ = k * (t + k) := by simp
  -- the class map
  let cm : V → Fin k := fun x => if h : ∃ m, x ∈ Sm m then h.choose else ⟨0, by omega⟩
  have hcm : ∀ m x, x ∈ Sm m → cm x = m := by
    intro m x hx
    have h : ∃ m, x ∈ Sm m := ⟨m, hx⟩
    simp only [cm, dite_eq_left h]
    by_contra hne
    exact disjoint_left.1 (hSdisj hne) h.choose_spec hx
  have hxS : ∀ x ∈ S, x ∈ Sm (cm x) := by
    intro x hx
    obtain ⟨m, _, hm⟩ := mem_biUnion.1 hx
    rw [hcm m x hm]; exact hm
  let f : ↥(S : Set V) → Fin k := fun x => τ.symm (cm x.1)
  have hcs : ∀ i (hi : i < k), csize f i = sz i := by
    intro i hi
    have e : csize f i = (Sm (τ ⟨i, hi⟩)).card := by
      unfold csize
      refine card_bij (fun x _ => x.1) ?_ ?_ ?_
      · intro x hx
        simp only [mem_filter, mem_univ, true_and, f] at hx
        have h1 : τ.symm (cm x.1) = ⟨i, hi⟩ := Fin.ext hx
        have h2 : cm x.1 = τ ⟨i, hi⟩ := by rw [← h1, Equiv.apply_symm_apply]
        rw [← h2]; exact hxS x.1 x.2
      · intro x _ y _ h; exact Subtype.ext h
      · intro y hy
        have hyS : y ∈ S := mem_biUnion.2 ⟨_, mem_univ _, hy⟩
        refine ⟨⟨y, hyS⟩, ?_, rfl⟩
        simp only [mem_filter, mem_univ, true_and, f, hcm _ y hy, Equiv.symm_apply_apply]
    rw [e, hSmc]
    simp only [w, Equiv.symm_apply_apply]
  have h1 : 1 ≤ csize f 0 := by rw [hcs 0 (by omega)]; simp only [sz]; split_ifs <;> omega
  have hlt : ∀ i, i + 3 ≤ k → csize f i < csize f (i + 1) := by
    intro i hi
    rw [hcs i (by omega), hcs (i + 1) (by omega)]
    simp only [sz]; split_ifs <;> omega
  have heq : csize f (k - 2) = csize f (k - 1) := by
    rw [hcs (k - 2) (by omega), hcs (k - 1) (by omega)]
    simp only [sz]; split_ifs <;> omega
  have hle : blowup f ≤ G.induce (S : Set V) := by
    intro x y hxy
    have h := hσadj _ _ hxy
    simp only [f, hστ] at h
    exact hcomp _ _ h x.1 (hSmD _ (hxS x.1 x.2)) y.1 (hSmD _ (hxS y.1 y.2))
  have hR : RConnected (G.induce (S : Set V)) := lemma1 hle (lemma2 (by omega) f h1 hlt heq)
  -- degrees
  have hdS : ∀ x, (S.filter (G.Adj x)).card = ∑ m, ((Sm m).filter (G.Adj x)).card := by
    intro x
    rw [hSdef, filter_biUnion, card_biUnion]
    intro i _ j _ hij
    exact disjoint_filter_filter (hSdisj hij)
  have key2 : (1 / 2 + 8 * α) * (t + k) ≤ (1 / 2 + 12 * α) * (t + 1) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 3 - 24 * α) (by linarith : 0 ≤ α * t - k),
      mul_nonneg hα.le hα.le]
  have hSle : (S.card : ℝ) ≤ k * (t + k) := by exact_mod_cast hShi
  refine ⟨S, hSlo, hShi, hR, ?_, ?_⟩
  · intro x hx
    set m := cm x
    have hxm := hxS x hx
    have hN : F.degree m * (t + 1) ≤ (S.filter (G.Adj x)).card := by
      rw [hdS]
      calc F.degree m * (t + 1) = ∑ _m' ∈ F.neighborFinset m, (t + 1) := by
            simp [SimpleGraph.card_neighborFinset_eq_degree]
        _ ≤ ∑ m' ∈ F.neighborFinset m, ((Sm m').filter (G.Adj x)).card := by
            apply sum_le_sum; intro m' hm'
            rw [SimpleGraph.mem_neighborFinset] at hm'
            rw [filter_true_of_mem (fun y hy => hcomp m m' hm' x (hSmD m hxm) y (hSmD m' hy)),
              hSmc]
            exact hw1 m'
        _ ≤ ∑ m', ((Sm m').filter (G.Adj x)).card :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    have hN' : (F.degree m : ℝ) * (t + 1) ≤ (S.filter (G.Adj x)).card := by exact_mod_cast hN
    have hd := hdegF m
    have h3 : (1 / 2 + 12 * α) * k * (t + 1) ≤ (F.degree m : ℝ) * (t + 1) :=
      mul_le_mul_of_nonneg_right hd (by linarith)
    have h4 : (1 / 2 + 8 * α) * (S.card : ℝ) ≤ (1 / 2 + 8 * α) * (k * (t + k)) :=
      mul_le_mul_of_nonneg_left hSle (by linarith)
    have h5 := mul_le_mul_of_nonneg_left key2 hk0.le
    nlinarith
  · exact typical_count G α hα hα32 (by omega) t htk Sm
      (fun m => by rw [hSmc]; exact hw1 m) hSdisj hSle
      (fun g hg => (hgood g (fun m => hSmD m (Fintype.mem_piFinset.1 hg m))).2.2)

end Core

/-- **Lemma 4 (a typical core).** -/
theorem lemma4 (α : ℝ) (hα : 0 < α) (hα32 : α ≤ 1 / 32) (sstar : ℕ) :
    ∃ sstarstar : ℕ, ∃ n₁ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      n₁ ≤ Fintype.card V →
      (∀ x, (1 / 2 + 16 * α) * (Fintype.card V : ℝ) ≤ G.degree x) →
      ∃ S : Finset V, sstar ≤ S.card ∧ S.card ≤ sstarstar ∧
        RConnected (G.induce (S : Set V)) ∧
        (∀ x ∈ S, (1 / 2 + 8 * α) * (S.card : ℝ) ≤ (S.filter (G.Adj x)).card) ∧
        ((univ.filter fun x => ((S.filter (G.Adj x)).card : ℝ) < (1 / 2 + 8 * α) * S.card).card
          : ℝ) ≤ α * Fintype.card V / 2 := by
  obtain ⟨k₀, hk₀⟩ := many_good_tuples.{u} α hα hα32
  set k := max k₀ (max 5 ⌈1 / (12 * α)⌉₊) with hkdef
  have hk5 : 5 ≤ k := le_trans (le_max_left _ _) (le_max_right _ _)
  have h12 : 1 ≤ 12 * α * k := by
    have h1 : 1 / (12 * α) ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _))
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 12 * α)
    rwa [mul_one_div_cancel (by positivity)] at this
  obtain ⟨n₂, hn₂⟩ := hk₀ k (le_max_left _ _)
  set t := max ⌈(k : ℝ) / α⌉₊ sstar with htdef
  have htk : (k : ℝ) ≤ α * t := by
    have h1 : (k : ℝ) / α ≤ t := (Nat.le_ceil _).trans (by exact_mod_cast le_max_left _ _)
    have := mul_le_mul_of_nonneg_left h1 hα.le
    rwa [mul_div_cancel₀ _ hα.ne'] at this
  set L := t + k
  set NP := Fintype.card (Fin k → Fin k → Bool)
  have hNP : (0 : ℝ) < NP := by exact_mod_cast Fintype.card_pos
  set c : ℝ := 1 / (4 * NP)
  have hc : 0 < c := by positivity
  obtain ⟨n₃, hbox⟩ := erdos_box.{u} k L c hc
  refine ⟨k * (t + k), max n₂ n₃, ?_⟩
  intro V _ _ G _ hn hδ
  have hgood := hn₂ G (le_of_max_le_left hn) hδ
  set good := univ.filter fun a : Fin k → V => IsGoodTuple G α a
  -- pigeonhole over the labelled graphs induced position-wise
  let pat : (Fin k → V) → (Fin k → Fin k → Bool) := fun a i j => decide (G.Adj (a i) (a j))
  obtain ⟨p, -, hp⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to (s := good)
    (t := univ) (f := pat) (b := c * (Fintype.card V : ℝ) ^ k) (fun _ _ => mem_univ _)
    univ_nonempty (by
      rw [nsmul_eq_mul, card_univ]
      have : (NP : ℝ) * (c * (Fintype.card V : ℝ) ^ k) = (Fintype.card V : ℝ) ^ k / 4 := by
        simp only [c]; field_simp
      rw [this]; exact hgood)
  set Fam := good.filter fun a => pat a = p
  obtain ⟨D, hDc, hD⟩ := hbox (le_of_max_le_right hn) Fam hp
  have hFam : ∀ g : Fin k → V, (∀ m, g m ∈ D m) → IsGoodTuple G α g ∧ pat g = p := by
    intro g hg
    have := hD g hg
    simp only [Fam, good, mem_filter, mem_univ, true_and] at this
    exact this
  have hne : ∀ i, (D i).Nonempty := fun i => card_pos.1 (by rw [hDc]; omega)
  have hne' := hne
  choose g0 hg0 using hne'
  have hpat : ∀ g : Fin k → V, (∀ m, g m ∈ D m) → ∀ i j,
      G.Adj (g i) (g j) ↔ G.Adj (g0 i) (g0 j) := by
    intro g hg i j
    have e : pat g i j = pat g0 i j := by rw [(hFam g hg).2, (hFam g0 hg0).2]
    simpa [pat] using e
  let F : SimpleGraph (Fin k) := G.comap g0
  let _ : DecidableRel F.Adj := fun i j => (inferInstance : Decidable (G.Adj (g0 i) (g0 j)))
  have hcomp : ∀ i j, F.Adj i j → ∀ x ∈ D i, ∀ y ∈ D j, G.Adj x y := by
    intro i j hij x hx y hy
    have hij' : i ≠ j := by rintro rfl; exact G.irrefl hij
    set g := Function.update (Function.update g0 i x) j y
    have hg : ∀ m, g m ∈ D m := by
      intro m
      simp only [g, Function.update_apply]
      split_ifs with h1 h2
      · subst h1; exact hy
      · subst h2; exact hx
      · exact hg0 m
    have hgi : g i = x := by simp [g, hij']
    have hgj : g j = y := by simp [g]
    have := (hpat g hg i j).2 hij
    rwa [hgi, hgj] at this
  have hdegF : ∀ i, (1 / 2 + 12 * α) * (k : ℝ) ≤ F.degree i := by
    intro i
    have h := (hFam g0 hg0).1.2.1 i
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    exact h
  have hdisj := box_disjoint (F := Fam) (fun g hg => by
      simp only [Fam, good, mem_filter, mem_univ, true_and] at hg
      exact hg.1.1) hne hD
  obtain ⟨S, hlo, hhi, hR, hin, hout⟩ := core_of_box G α hα hα32 hk5 h12 t htk F hdegF D
    (fun m => by rw [hDc]) hdisj hcomp (fun g hg => (hFam g hg).1)
  refine ⟨S, ?_, hhi, hR, hin, hout⟩
  calc sstar ≤ t := le_max_right _ _
    _ ≤ k * (t + 1) := by nlinarith
    _ ≤ S.card := hlo

end Kazazi
