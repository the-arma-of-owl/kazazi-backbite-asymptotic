import KazaziLean.Thm1.Iso
import KazaziLean.Lemma3

/-!
# §5: iterated Lemma 3 ("Adding U", "Adding B")
-/

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false

namespace Kazazi

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The degree in `G[s]` is `d_s`. -/
theorem degree_induce_finset (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V)
    (a : ↥(s : Set V)) : (G.induce (s : Set V)).degree a = (s.filter (G.Adj a.1)).card := by
  rw [← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun b _ => b.1) ?_ ?_ ?_
  · intro b hb
    simp only [mem_neighborFinset, comap_adj, Function.Embedding.coe_subtype] at hb
    simp only [mem_filter]
    exact ⟨by simp, hb⟩
  · intro b _ c _ h; exact Subtype.ext h
  · intro y hy
    simp only [mem_filter] at hy
    exact ⟨⟨y, by simpa using hy.1⟩, by simpa using hy.2, rfl⟩

/-- One step: add a vertex `v` to `A` (Lemma 3 applied to `G[A ∪ {v}]`). -/
theorem extend_one (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (v : V)
    (hv : v ∉ A) (h0 : RConnected (G.induce (A : Set V)))
    (hdeg : ∀ x ∈ insert v A, A.card + 4 ≤ 2 * (A.filter (G.Adj x)).card) :
    RConnected (G.induce ((insert v A : Finset V) : Set V)) := by
  set T := ↥((insert v A : Finset V) : Set V)
  set H := G.induce ((insert v A : Finset V) : Set V)
  let v' : T := ⟨v, by simp⟩
  let φ : ↥(A : Set V) ≃ ↥({v'}ᶜ : Set T) :=
    { toFun := fun a => ⟨⟨a.1, by simp [a.2]⟩, by
        intro h
        have : a.1 = v := congrArg Subtype.val (Set.mem_singleton_iff.1 h)
        exact hv (this ▸ a.2)⟩
      invFun := fun x => ⟨x.1.1, by
        have h1 := x.1.2
        have h2 : x.1 ≠ v' := x.2
        simp only [coe_insert, Set.mem_insert_iff, mem_coe] at h1
        rcases h1 with h1 | h1
        · exact absurd (Subtype.ext h1) h2
        · simpa using h1⟩
      left_inv := fun a => rfl
      right_inv := fun x => rfl }
  let ι : G.induce (A : Set V) ≃g H.induce ({v'}ᶜ : Set T) :=
    { toEquiv := φ
      map_rel_iff' := Iff.rfl }
  have hcard : Fintype.card ↥({v'}ᶜ : Set T) = A.card := by
    rw [← Fintype.card_congr φ]; simp
  refine lemma3 H v' (rConnected_of_iso ι h0) ?_ ?_
  · intro x
    rw [hcard]
    have hd := Iso.degree_eq ι (ι.symm x)
    rw [RelIso.apply_symm_apply] at hd
    rw [hd, degree_induce_finset]
    exact hdeg _ (by simp)
  · rw [hcard]
    have : (A.filter (G.Adj v)).card =
        ((H.neighborFinset v').filter (· ∈ ({v'}ᶜ : Set T))).card := by
      refine Finset.card_bij (fun y hy => (⟨y, by simp [(mem_filter.1 hy).1]⟩ : T)) ?_ ?_ ?_
      · intro y hy
        simp only [mem_filter] at hy ⊢
        refine ⟨?_, ?_⟩
        · simpa [H, mem_neighborFinset] using hy.2
        · intro h
          have : y = v := congrArg Subtype.val (Set.mem_singleton_iff.1 h)
          exact hv (this ▸ hy.1)
      · intro a _ b _ h; exact congrArg Subtype.val h
      · intro b hb
        simp only [mem_filter] at hb
        obtain ⟨hb1, hb2⟩ := hb
        have h1 := b.2
        simp only [coe_insert, Set.mem_insert_iff, mem_coe] at h1
        rcases h1 with h1 | h1
        · exact absurd (Subtype.ext h1) hb2
        · refine ⟨b.1, ?_, rfl⟩
          simp only [mem_filter]
          exact ⟨h1, by simpa [H, mem_neighborFinset] using hb1⟩
    rw [← this]
    exact hdeg v (by simp)

/-- Iterated Lemma 3 (§5, "Adding U" and "Adding B"). Start from `A₀` with `R(G[A₀])`
connected and add the vertices of the list `u` one at a time. If at each step `j` the new
vertex `u[j]` and every vertex of the current set `A_j = A₀ ∪ {u₀,…,u_{j-1}}` have at least
`|A_j|/2 + 2` neighbours in `A_j`, then `R(G[A₀ ∪ u])` is connected. -/
theorem extend_chain (G : SimpleGraph V) [DecidableRel G.Adj] (A₀ : Finset V) (u : List V)
    (hu : u.Nodup) (hdisj : ∀ x ∈ u, x ∉ A₀) (h0 : RConnected (G.induce (A₀ : Set V)))
    (hstep : ∀ j (hj : j < u.length), ∀ x ∈ insert u[j] (A₀ ∪ (u.take j).toFinset),
      (A₀ ∪ (u.take j).toFinset).card + 4 ≤
        2 * ((A₀ ∪ (u.take j).toFinset).filter (G.Adj x)).card) :
    RConnected (G.induce ((A₀ ∪ u.toFinset : Finset V) : Set V)) := by
  induction u generalizing A₀ with
  | nil => rw [List.toFinset_nil, union_empty]; exact h0
  | cons v u ih =>
    have hv : v ∉ A₀ := hdisj v (by simp)
    have h1 : RConnected (G.induce ((insert v A₀ : Finset V) : Set V)) := by
      apply extend_one G A₀ v hv h0
      intro x hx
      have := hstep 0 (by simp) x (by simpa using hx)
      simpa using this
    have hu' := List.nodup_cons.1 hu
    have := ih (insert v A₀) hu'.2 ?_ h1 ?_
    · have e : insert v A₀ ∪ u.toFinset = A₀ ∪ (v :: u).toFinset := by
        ext y; simp only [mem_union, mem_insert, List.mem_toFinset, List.mem_cons]; tauto
      rwa [e] at this
    · intro x hx hx'
      rcases mem_insert.1 hx' with rfl | hx'
      · exact hu'.1 hx
      · exact hdisj x (by simp [hx]) hx'
    · intro j hj x hx
      have e : A₀ ∪ ((v :: u).take (j + 1)).toFinset = insert v A₀ ∪ (u.take j).toFinset := by
        ext y; simp only [mem_union, mem_insert, List.mem_toFinset, List.take_succ_cons,
          List.mem_cons]; tauto
      have := hstep (j + 1) (by simp; omega) x (by rw [e]; simpa using hx)
      rw [e] at this; exact this

/-- `R(G[V]) = R(G)`. -/
theorem rConnected_induce_univ (G : SimpleGraph V)
    (h : RConnected (G.induce ((univ : Finset V) : Set V))) : RConnected G := by
  refine rConnected_of_iso ?_ h
  exact
    { toEquiv :=
        { toFun := fun x => x.1
          invFun := fun x => ⟨x, by simp⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      map_rel_iff' := Iff.rfl }

end Kazazi
