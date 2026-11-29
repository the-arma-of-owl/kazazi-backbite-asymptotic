import KazaziLean.Lemma3Conn

/-!
# Dirac's theorem [D] (used in §4, "F contains T_k")

"A graph on `m ≥ 3` vertices with minimum degree at least `m/2` has a Hamiltonian cycle."
A Hamiltonian cycle is represented, as everywhere in this project, by a cyclic Hamiltonian path.
Mathlib (this version) has no Dirac theorem.

Proof (standard): grow a path; when no endpoint can be extended, the crossing argument closes the
path into a cycle on the same vertices (`bbFront`); a vertex outside the cycle has a neighbour on
it, which gives a longer path.
-/

set_option linter.unusedSectionVars false

namespace Kazazi

open List Finset

variable {W : Type*} [Fintype W] [DecidableEq W]

section Dirac

variable (F : SimpleGraph W) [DecidableRel F.Adj]

/-- Crossing: if all neighbours of both endpoints of a path `P` lie on `P` and
`deg a + deg b ≥ |W|`, there is `i` with `a ~ P[i+1]` and `b ~ P[i]`. -/
theorem dirac_crossing {P : List W} (hn : P.Nodup) (h0 : 0 < P.length)
    (ha : ∀ x, F.Adj (P[0]'h0) x → x ∈ P)
    (hb : ∀ x, F.Adj (P[P.length - 1]'(by omega)) x → x ∈ P)
    (hdeg : Fintype.card W ≤ F.degree (P[0]'h0) + F.degree (P[P.length - 1]'(by omega))) :
    ∃ i, ∃ hi : i + 1 < P.length, F.Adj (P[0]'h0) P[i + 1] ∧
      F.Adj (P[P.length - 1]'(by omega)) P[i] := by
  set a := P[0]'h0 with ha_def
  set b := P[P.length - 1]'(by omega) with hb_def
  let S := (Finset.range (P.length - 1)).filter fun i => ∃ h : i + 1 < P.length, F.Adj a P[i + 1]
  let T := (Finset.range (P.length - 1)).filter fun i => ∃ h : i < P.length, F.Adj b P[i]
  have hS : F.degree a ≤ S.card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn (fun x => P.idxOf x - 1) ?_ ?_
    · intro x hx
      rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hx
      have hm := ha x hx
      have hlt := idxOf_lt_length_of_mem hm
      have hne : P.idxOf x ≠ 0 := by
        intro e
        have := getElem_idxOf hlt
        simp only [e] at this
        rw [← this] at hx
        exact F.irrefl hx
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, by omega, ?_⟩
      have := getElem_idxOf hlt
      simp only [show P.idxOf x - 1 + 1 = P.idxOf x by omega, this]
      exact hx
    · intro x hx y hy e
      simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hx hy
      have hx' := idxOf_lt_length_of_mem (ha x hx)
      have hy' := idxOf_lt_length_of_mem (ha y hy)
      have h1 : P.idxOf x ≠ 0 := by
        intro e0; have := getElem_idxOf hx'; simp only [e0] at this
        rw [← this] at hx; exact F.irrefl hx
      have h2 : P.idxOf y ≠ 0 := by
        intro e0; have := getElem_idxOf hy'; simp only [e0] at this
        rw [← this] at hy; exact F.irrefl hy
      simp only at e
      have e' : P.idxOf x = P.idxOf y := by omega
      rw [← getElem_idxOf hx', ← getElem_idxOf hy']
      simp only [e']
  have hT : F.degree b ≤ T.card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn (fun x => P.idxOf x) ?_ ?_
    · intro x hx
      rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hx
      have hm := hb x hx
      have hlt := idxOf_lt_length_of_mem hm
      have hne : P.idxOf x ≠ P.length - 1 := by
        intro e
        have := getElem_idxOf hlt
        simp only [e] at this
        rw [← this] at hx
        exact F.irrefl hx
      simp only [T, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, hlt, ?_⟩
      rw [getElem_idxOf hlt]; exact hx
    · intro x hx y hy e
      simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hx hy
      have hx' := idxOf_lt_length_of_mem (hb x hx)
      have hy' := idxOf_lt_length_of_mem (hb y hy)
      simp only at e
      rw [← getElem_idxOf hx', ← getElem_idxOf hy']
      simp only [e]
  have hm : P.length ≤ Fintype.card W := hn.length_le_card
  have hU : (S ∪ T).card ≤ P.length - 1 := by
    calc (S ∪ T).card ≤ (Finset.range (P.length - 1)).card :=
          Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
            (Finset.filter_subset _ _))
      _ = P.length - 1 := Finset.card_range _
  have hI : 0 < (S ∩ T).card := by
    have := Finset.card_union_add_card_inter S T
    omega
  obtain ⟨i, hi⟩ := Finset.card_pos.1 hI
  simp only [S, T, Finset.mem_inter, Finset.mem_filter, Finset.mem_range] at hi
  obtain ⟨⟨_, h1, h2⟩, ⟨_, _, h4⟩⟩ := hi
  exact ⟨i, h1, h2, h4⟩

/-- Closing a path into a cycle on the same vertices. -/
theorem dirac_close {P : List W} (hn : P.Nodup) (hc : P.IsChain F.Adj) (h0 : 0 < P.length)
    (ha : ∀ x, F.Adj (P[0]'h0) x → x ∈ P)
    (hb : ∀ x, F.Adj (P[P.length - 1]'(by omega)) x → x ∈ P)
    (hdeg : Fintype.card W ≤ F.degree (P[0]'h0) + F.degree (P[P.length - 1]'(by omega))) :
    ∃ C : List W, C.Perm P ∧ C.IsChain F.Adj ∧ IsCyclic F C := by
  obtain ⟨i, hi, h1, h2⟩ := dirac_crossing F hn h0 ha hb hdeg
  refine ⟨bbFront P (i + 1), bbFront_perm P _, isChain_bbFront hc hi h1, ?_⟩
  have hlen : (bbFront P (i + 1)).length = P.length := (bbFront_perm P _).length_eq
  apply isCyclic_of_getElem (by omega)
  rw [bbFront_getElem_last P hi, bbFront_getElem_zero P (by omega) hi.le]
  simpa using h2

theorem dirac_aux (h3 : 3 ≤ Fintype.card W) (hδ : ∀ x, Fintype.card W ≤ 2 * F.degree x)
    (d : ℕ) : ∀ P : List W, P.Nodup → P.IsChain F.Adj → (h0 : 0 < P.length) →
      Fintype.card W - P.length ≤ d → ∃ c : List W, IsHamPath F c ∧ IsCyclic F c := by
  induction d with
  | zero =>
    intro P hn hc h0 hd
    -- a Hamiltonian path: close it
    have hm : P.length ≤ Fintype.card W := hn.length_le_card
    have hall : ∀ x, x ∈ P := mem_of_isOrdering hn (by omega)
    obtain ⟨C, hp, hcC, hcy⟩ := dirac_close F hn hc h0 (fun x _ => hall x) (fun x _ => hall x)
      (by have := hδ (P[0]'h0); have := hδ (P[P.length - 1]'(by omega)); omega)
    exact ⟨C, ⟨hp.nodup_iff.2 hn, by rw [hp.length_eq]; omega, hcC⟩, hcy⟩
  | succ d ih =>
    intro P hn hc h0 hd
    have hm : P.length ≤ Fintype.card W := hn.length_le_card
    -- extension at the front
    by_cases hA : ∃ x, F.Adj (P[0]'h0) x ∧ x ∉ P
    · obtain ⟨x, hx, hxP⟩ := hA
      refine ih (x :: P) (nodup_cons.2 ⟨hxP, hn⟩) ?_ (by simp) (by simp; omega)
      obtain ⟨p, P', rfl⟩ := exists_cons_of_ne_nil (ne_nil_of_length_pos h0)
      exact hc.cons_cons hx.symm
    push Not at hA
    by_cases hB : ∃ x, F.Adj (P[P.length - 1]'(by omega)) x ∧ x ∉ P
    · obtain ⟨x, hx, hxP⟩ := hB
      have hr : P.reverse.IsChain F.Adj := isChain_symm_reverse hc
      refine ih (x :: P.reverse) (nodup_cons.2 ⟨by simpa using hxP, nodup_reverse.2 hn⟩) ?_
        (by simp) (by simp; omega)
      obtain ⟨p, P', e⟩ := exists_cons_of_ne_nil (show P.reverse ≠ [] by
        simpa using ne_nil_of_length_pos h0)
      rw [e] at hr ⊢
      refine hr.cons_cons ?_
      have : P.reverse[0]'(by simp; omega) = p := by simp only [e, getElem_cons_zero]
      rw [getElem_reverse] at this
      simp only [Nat.sub_zero] at this
      rw [← this]; exact hx.symm
    push Not at hB
    obtain ⟨C, hp, hcC, hcy⟩ := dirac_close F hn hc h0 hA hB
      (by have := hδ (P[0]'h0); have := hδ (P[P.length - 1]'(by omega)); omega)
    have hCn : C.Nodup := hp.nodup_iff.2 hn
    have hCl : C.length = P.length := hp.length_eq
    by_cases hfull : P.length = Fintype.card W
    · exact ⟨C, ⟨hCn, by omega, hcC⟩, hcy⟩
    -- a vertex outside the cycle
    have hlt : P.length < Fintype.card W := lt_of_le_of_ne hm hfull
    obtain ⟨u, hu⟩ : ∃ u, u ∉ C := by
      by_contra H
      push Not at H
      have : C.toFinset = Finset.univ := Finset.eq_univ_of_forall (fun x => by simpa using H x)
      have := congrArg Finset.card this
      rw [toFinset_card_of_nodup hCn, Finset.card_univ] at this
      omega
    -- `P` contains `a` and all its neighbours, so `|C| ≥ deg a + 1`
    have hdegC : F.degree (P[0]'h0) + 1 ≤ C.length := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hCl, ← toFinset_card_of_nodup hn]
      have hsub : insert (P[0]'h0) (F.neighborFinset (P[0]'h0)) ⊆ P.toFinset := by
        intro x hx
        rw [Finset.mem_insert] at hx
        rw [mem_toFinset]
        rcases hx with rfl | hx
        · exact getElem_mem _
        · exact hA x ((SimpleGraph.mem_neighborFinset _ _ _).1 hx)
      have := Finset.card_le_card hsub
      rwa [Finset.card_insert_of_notMem (fun h => F.irrefl
        ((SimpleGraph.mem_neighborFinset _ _ _).1 h))] at this
    -- `u` has a neighbour on `C`
    obtain ⟨x, hxC, hux⟩ : ∃ x ∈ C, F.Adj u x := by
      by_contra H
      push Not at H
      have hdisj : Disjoint (F.neighborFinset u) C.toFinset := by
        rw [Finset.disjoint_left]
        intro y hy hyC
        exact H y (mem_toFinset.1 hyC) ((SimpleGraph.mem_neighborFinset _ _ _).1 hy)
      have hsub : F.neighborFinset u ∪ C.toFinset ⊆ Finset.univ.erase u := by
        intro y hy
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        rintro rfl
        rcases Finset.mem_union.1 hy with h | h
        · exact F.irrefl ((SimpleGraph.mem_neighborFinset _ _ _).1 h)
        · exact hu (mem_toFinset.1 h)
      have := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, SimpleGraph.card_neighborFinset_eq_degree,
        toFinset_card_of_nodup hCn] at this
      have := hδ u
      have := hδ (P[0]'h0)
      omega
    -- rotate `C` to start at `x`, then prepend `u`
    obtain ⟨s, t, rfl⟩ := append_of_mem hxC
    have hrot : (x :: t ++ s).IsChain F.Adj ∧ (x :: t ++ s).Perm (s ++ x :: t) := by
      rcases s with _ | ⟨s0, s'⟩
      · simpa using hcC
      · refine ⟨(cyclic_swap (by simp) (by simp) hcC hcy).1, ?_⟩
        exact perm_append_comm
    have hn' : (x :: t ++ s).Nodup := hrot.2.nodup_iff.2 hCn
    have hu' : u ∉ x :: t ++ s := fun h => hu (hrot.2.mem_iff.1 h)
    refine ih (u :: (x :: t ++ s)) (nodup_cons.2 ⟨hu', hn'⟩) ?_ (by simp)
      (by rw [length_cons, hrot.2.length_eq]; omega)
    exact hrot.1.cons_cons hux

end Dirac

/-- **Dirac's theorem.** -/
theorem dirac (F : SimpleGraph W) [DecidableRel F.Adj] (h3 : 3 ≤ Fintype.card W)
    (hδ : ∀ x, Fintype.card W ≤ 2 * F.degree x) :
    ∃ c : List W, IsHamPath F c ∧ IsCyclic F c := by
  have : Nonempty W := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨w⟩ := this
  exact dirac_aux F h3 hδ _ [w] (nodup_singleton w) (isChain_singleton w) (by simp) le_rfl

end Kazazi
