import KazaziLean.Forcing

/-!
# Isomorphism invariance of `RConnected` (infrastructure for §4–§5)

Needed to apply Lemma 3 (stated for `G` and `G.induce {v}ᶜ`) to the induced subgraphs
`G[A ∪ {v}]` of §5, and Lemmas 1–2 to `G[S]` in §4.
-/

set_option linter.unusedSectionVars false

namespace Kazazi

open List

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {G : SimpleGraph V} {G' : SimpleGraph W}

theorem isHamPath_map_iso (e : G ≃g G') {l : List V} (h : IsHamPath G l) :
    IsHamPath G' (l.map e) := by
  refine ⟨h.1.map e.injective, ?_, ?_⟩
  · rw [length_map, h.2.1]; exact Fintype.card_congr e.toEquiv
  · rw [isChain_map]; exact h.2.2.imp (fun a b hab => e.map_adj_iff.2 hab)

theorem bbFront_map (g : V → W) (l : List V) (j : ℕ) :
    (bbFront l j).map g = bbFront (l.map g) j := by
  simp [bbFront, map_reverse, map_take, map_drop]

theorem bbBack_map (g : V → W) (l : List V) (j : ℕ) :
    (bbBack l j).map g = bbBack (l.map g) j := by
  simp [bbBack, map_reverse, map_take, map_drop]

theorem bbStep_map_iso (e : G ≃g G') {l l' : List V} (h : BBStep G l l') :
    BBStep G' (l.map e) (l'.map e) := by
  rcases h with ⟨j, hj, h2, hadj, rfl⟩ | ⟨j, hj, hadj, rfl⟩
  · refine Or.inl ⟨j, by simpa using hj, h2, ?_, (bbFront_map _ _ _)⟩
    simpa using e.map_adj_iff.2 hadj
  · refine Or.inr ⟨j, by simpa using hj, ?_, (bbBack_map _ _ _)⟩
    simpa using e.map_adj_iff.2 hadj

theorem stepRep_map_iso (e : G ≃g G') {p q : List V} (h : StepRep G p q) :
    StepRep G' (p.map e) (q.map e) := by
  obtain ⟨p', hp', q', hq', hs⟩ := h
  refine ⟨p'.map e, ?_, q'.map e, ?_, bbStep_map_iso e hs⟩
  · simp only [mem_cons, not_mem_nil, or_false] at hp' ⊢
    rcases hp' with rfl | rfl <;> simp [map_reverse]
  · simp only [mem_cons, not_mem_nil, or_false] at hq' ⊢
    rcases hq' with rfl | rfl <;> simp [map_reverse]

theorem reachable_map_iso (e : G ≃g G') {l m : List V}
    (hl : IsHamPath G l) (hm : IsHamPath G m) (h : (RGraph G).Reachable (cls l hl) (cls m hm)) :
    (RGraph G').Reachable (cls (l.map e) (isHamPath_map_iso e hl))
      (cls (m.map e) (isHamPath_map_iso e hm)) := by
  let f : RVert G → RVert G' := Quotient.lift (s := revSetoid G)
    (fun p : HamPath G => (cls (G := G') (p.1.map e) (isHamPath_map_iso e p.2) : RVert G'))
    (by
      rintro p q (h | h)
      · exact cls_eq_of_eq _ _ (by rw [h])
      · have := cls_reverse (G := G') (isHamPath_map_iso e p.2)
        simp only [h, map_reverse]
        exact this.symm)
  have key : ∀ P Q : RVert G, (RGraph G).Adj P Q → (RGraph G').Reachable (f P) (f Q) := by
    intro P Q hPQ
    induction P using Quotient.ind
    induction Q using Quotient.ind
    rename_i p q
    simp only [RGraph, SimpleGraph.fromRel_adj] at hPQ
    obtain ⟨_, h | h⟩ := hPQ
    · exact reachable_of_stepRep _ _ (stepRep_map_iso e h)
    · exact (reachable_of_stepRep _ _ (stepRep_map_iso e h)).symm
  obtain ⟨w⟩ := h
  have : ∀ {P Q : RVert G}, (RGraph G).Walk P Q → (RGraph G').Reachable (f P) (f Q) := by
    intro P Q w
    induction w with
    | nil => rfl
    | cons ha _ ih => exact (key _ _ ha).trans ih
  exact this w

/-- `R(G)` connectivity is invariant under graph isomorphism. -/
theorem rConnected_of_iso {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    (h : RConnected G) : RConnected G' := by
  intro P Q
  induction P using Quotient.ind
  induction Q using Quotient.ind
  rename_i p q
  have hp := isHamPath_map_iso e.symm p.2
  have hq := isHamPath_map_iso e.symm q.2
  have r := reachable_map_iso e hp hq (h _ _)
  have ep : (p.1.map e.symm).map e = p.1 := by simp [map_map, Function.comp_def]
  have eq : (q.1.map e.symm).map e = q.1 := by simp [map_map, Function.comp_def]
  have e1 : (Quotient.mk _ p : RVert G') = cls _ (isHamPath_map_iso e hp) :=
    cls_eq_of_eq p.2 _ ep.symm
  have e2 : (Quotient.mk _ q : RVert G') = cls _ (isHamPath_map_iso e hq) :=
    cls_eq_of_eq q.2 _ eq.symm
  rw [e1, e2]; exact r

end Kazazi
