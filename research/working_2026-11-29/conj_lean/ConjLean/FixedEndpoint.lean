import ConjLean.Lemmas

/-!
# The fixed-endpoint (Pósa-rotation) conjecture

* `RbVert G b`: Hamiltonian paths of `G` whose **last** vertex is `b` (a Hamiltonian path
  with endpoint `b` has exactly one orientation ending at `b` once `n ≥ 2`, so no quotient
  by reversal is needed).
* `RbGraph G b`: two such paths are adjacent when a backbite at the **first** endpoint
  (the free end; `bbFront`) carries one to the other.  A front backbite never moves the last
  vertex (`getLast?_bbFront`).
* `FixedEndpointConjecture`: `δ(G) ≥ n/2` (as `n ≤ 2 δ`) implies `R_b(G)` connected for
  every `b`.

Main results:
* (i) `rConnected_of_rbConnected`: a graph with a Hamiltonian cycle all of whose `R_b(G)` are
  connected has `R(G)` connected; hence `kazazi_of_fixedEndpoint_hamiltonian`.
* (ii) `rbIsoPendant : RbGraph G b ≃g RGraph (pendant G b)`, where `pendant G b` is `G` on
  `Option V` with the new vertex `none` attached only to `some b`.
-/

set_option linter.unusedSectionVars false

namespace Kazazi

open List

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem mem_of_isOrdering' {l : List V} (hn : l.Nodup) (hlen : l.length = Fintype.card V)
    (x : V) : x ∈ l := by
  have : l.toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup hn, hlen]
  rw [← List.mem_toFinset, this]; exact Finset.mem_univ x

/-! ## Definitions -/

/-- Vertices of `R_b(G)`: Hamiltonian paths of `G` ending at `b`. -/
def RbVert (G : SimpleGraph V) (b : V) : Type _ :=
  {l : List V // IsHamPath G l ∧ l.getLast? = some b}

/-- The fixed-endpoint reconfiguration graph `R_b(G)`: backbites at the free (first) end only. -/
def RbGraph (G : SimpleGraph V) (b : V) : SimpleGraph (RbVert G b) :=
  SimpleGraph.fromRel (fun p q => BBFront G p.1 q.1)

/-- `R_b(G)` is connected (preconnected; vacuous if there is no such path). -/
def RbConnected (G : SimpleGraph V) (b : V) : Prop := (RbGraph G b).Preconnected

/-- **The fixed-endpoint conjecture**: `δ(G) ≥ n/2` implies `R_b(G)` connected for every `b`. -/
def FixedEndpointConjecture : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Fintype.card V ≤ 2 * G.minDegree → ∀ b : V, RbConnected G b

/-- **Kazazi's Conjecture 7.8**: `δ(G) ≥ n/2` implies `R(G)` connected. -/
def KazaziConjecture : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Fintype.card V ≤ 2 * G.minDegree → RConnected G

/-- `G` has a Hamiltonian cycle (as a cyclic Hamiltonian path on at least 3 vertices). -/
def HasHamCycle (G : SimpleGraph V) : Prop :=
  ∃ c : List V, IsHamPath G c ∧ IsCyclic G c ∧ 3 ≤ c.length

/-- A front backbite does not move the last vertex. -/
theorem getLast?_bbFront (l : List V) {j : ℕ} (hj : j < l.length) :
    (bbFront l j).getLast? = l.getLast? := by
  have hne : l.drop j ≠ [] := by simp; omega
  unfold bbFront
  rw [getLast?_append_of_ne_nil _ hne, getLast?_drop]
  simp; omega

theorem BBFront.getLast? {l l' : List V} (h : BBFront G l l') : l'.getLast? = l.getLast? := by
  obtain ⟨j, hj, -, -, rfl⟩ := h
  exact getLast?_bbFront l hj

/-! ## (i) Fixed-endpoint connectivity implies connectivity of `R(G)` -/

theorem reachable_of_rbReachable {b : V} {p q : RbVert G b}
    (h : (RbGraph G b).Reachable p q) : (RGraph G).Reachable (cls p.1 p.2.1) (cls q.1 q.2.1) := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => rfl
  | tail _ hadj ih =>
    refine ih.trans ?_
    rename_i r s _
    rw [RbGraph, SimpleGraph.fromRel_adj] at hadj
    rcases hadj.2 with h' | h'
    · exact reachable_of_step r.2.1 (Or.inl h')
    · exact (reachable_of_step s.2.1 (Or.inl h')).symm

/-- Every vertex is the last vertex of some rotation of a Hamiltonian cycle, and that rotation
lies in the component of the cycle in `R(G)`. -/
theorem exists_rotation_ending {c : List V} (hc : IsHamPath G c) (hcyc : IsCyclic G c)
    (h3 : 3 ≤ c.length) (v : V) :
    ∃ r : List V, ∃ hr : IsHamPath G r, r.getLast? = some v ∧
      (RGraph G).Reachable (cls c hc) (cls r hr) := by
  obtain ⟨i, hi, hiv⟩ := List.mem_iff_getElem.1 (mem_of_isOrdering' hc.1 hc.2.1 v)
  have hxy : c.take (i + 1) ++ c.drop (i + 1) = c := take_append_drop _ _
  have hl' : IsHamPath G (c.take (i + 1) ++ c.drop (i + 1)) := by rw [hxy]; exact hc
  have hcyc' : IsCyclic G (c.take (i + 1) ++ c.drop (i + 1)) := by rw [hxy]; exact hcyc
  obtain ⟨h', hreach, -⟩ := reachable_rotate hl' (by rw [hxy]; exact h3) hcyc'
  refine ⟨_, h', ?_, ?_⟩
  · have hne : c.take (i + 1) ≠ [] := by
      rw [Ne, take_eq_nil_iff]; rintro (h0 | h0)
      · omega
      · simp [h0] at hi
    rw [getLast?_append_of_ne_nil _ hne, getLast?_take]
    simp [hi, hiv]
  · rw [cls_eq_of_eq hc hl' hxy.symm]; exact hreach

/-- **Fact (i)**: if `G` has a Hamiltonian cycle and every `R_b(G)` is connected, then `R(G)` is
connected. -/
theorem rConnected_of_rbConnected (hc : HasHamCycle G) (h : ∀ b, RbConnected G b) :
    RConnected G := by
  obtain ⟨c, hc, hcyc, h3⟩ := hc
  have key : ∀ (l : List V) (hl : IsHamPath G l),
      (RGraph G).Reachable (cls c hc) (cls l hl) := by
    intro l hl
    have hne : l ≠ [] := by
      intro h0; have := hl.2.1; rw [h0, ← hc.2.1] at this; simp at this; omega
    obtain ⟨r, hr, hrl, hreach⟩ := exists_rotation_ending hc hcyc h3 (l.getLast hne)
    have hll : l.getLast? = some (l.getLast hne) := getLast?_eq_some_getLast hne
    have := h (l.getLast hne) ⟨r, hr, hrl⟩ ⟨l, hl, hll⟩
    exact hreach.trans (reachable_of_rbReachable this)
  intro P Q
  induction P using Quotient.ind
  induction Q using Quotient.ind
  rename_i p q
  exact (key p.1 p.2).symm.trans (key q.1 q.2)

/-- The fixed-endpoint conjecture implies Kazazi's conjecture for Hamiltonian graphs.
(Together with Dirac's theorem, which is not formalised here, this is the full implication
for `n ≥ 3`.) -/
theorem kazazi_of_fixedEndpoint_hamiltonian (hF : FixedEndpointConjecture) {V : Type}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hδ : Fintype.card V ≤ 2 * G.minDegree) (hc : HasHamCycle G) : RConnected G :=
  rConnected_of_rbConnected hc (hF V G hδ)

/-! ## (ii) The pendant-vertex equivalence `R(G^b) ≅ R_b(G)` -/

/-- Adjacency of `G^b`: `G` on `some _`, plus `none` attached to `some b` only. -/
def pAdj (G : SimpleGraph V) (b : V) : Option V → Option V → Prop
  | some u, some v => G.Adj u v
  | none, some v => v = b
  | some u, none => u = b
  | none, none => False

@[simp] theorem pAdj_some_some (u v : V) {b : V} : pAdj G b (some u) (some v) ↔ G.Adj u v :=
  Iff.rfl
@[simp] theorem pAdj_none_some (v : V) {b : V} : pAdj G b none (some v) ↔ v = b := Iff.rfl
@[simp] theorem pAdj_some_none (u : V) {b : V} : pAdj G b (some u) none ↔ u = b := Iff.rfl
@[simp] theorem pAdj_none_none {b : V} : pAdj G b none none ↔ False := Iff.rfl

/-- `G^b`: `G` with a pendant vertex `none` attached at `b`. -/
def pendant (G : SimpleGraph V) (b : V) : SimpleGraph (Option V) where
  Adj := pAdj G b
  symm := ⟨by
    intro x y h
    cases x <;> cases y <;> simp_all [G.adj_symm]⟩
  loopless := ⟨by
    intro x h
    cases x <;> simp_all⟩

/-- The lift of a path of `G` ending at `b`: append the pendant vertex. -/
def lift (l : List V) : List (Option V) := l.map some ++ [none]

theorem lift_inj {l m : List V} (h : lift l = lift m) : l = m := by
  have := List.append_inj_left' h rfl
  exact (List.map_injective_iff.2 (Option.some_injective V)) this

theorem lift_ne_reverse {l m : List V} (hl : l ≠ []) : lift l ≠ (lift m).reverse := by
  intro h
  obtain ⟨a, t, rfl⟩ := exists_cons_of_ne_nil hl
  have := congrArg List.head? h
  simp [lift] at this

theorem lastElem {b : V} {l : List V} (hb : l.getLast? = some b) (h : l.length - 1 < l.length) :
    l[l.length - 1] = b := by
  rw [getLast?_eq_getElem?] at hb
  rw [getElem?_eq_getElem h] at hb
  simpa using hb

theorem ne_nil_of_getLast? {b : V} {l : List V} (hb : l.getLast? = some b) : l ≠ [] := by
  rintro rfl; simp at hb

theorem isHamPath_lift {b : V} {l : List V} (hl : IsHamPath G l) (hb : l.getLast? = some b) :
    IsHamPath (pendant G b) (lift l) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold lift
    rw [nodup_append]
    refine ⟨hl.1.map (Option.some_injective V), nodup_singleton _, ?_⟩
    simp
  · simp [lift, hl.2.1, Fintype.card_option]
  · unfold lift
    refine IsChain.append ?_ (isChain_singleton _) ?_
    · rw [isChain_map]; exact hl.2.2
    · intro x hx y hy
      rw [getLast?_map, hb] at hx
      simp at hx hy; subst hx hy
      show pAdj G b (some b) none
      simp

theorem lift_getElem_lt {l : List V} {j : ℕ} (hj : j < l.length) :
    (lift l)[j]'(by simp [lift]; omega) = some l[j] := by
  simp only [lift]
  rw [getElem_append_left (by simp; omega)]
  simp

theorem lift_getElem_len {l : List V} :
    (lift l)[l.length]'(by simp [lift]) = none := by
  simp only [lift]
  rw [getElem_append_right (by simp)]
  simp

theorem bbFront_lift {l : List V} {j : ℕ} (hj : j ≤ l.length) :
    bbFront (lift l) j = lift (bbFront l j) := by
  simp only [bbFront, lift]
  rw [take_append_of_le_length (by simpa using hj), drop_append_of_le_length (by simpa using hj)]
  simp [map_reverse, map_take, map_drop]

theorem bbFront_lift_of {b : V} {l m : List V} (h : BBFront G l m) :
    BBFront (pendant G b) (lift l) (lift m) := by
  obtain ⟨j, hj, h2, hadj, rfl⟩ := h
  refine ⟨j, by simp [lift]; omega, h2, ?_, (bbFront_lift hj.le).symm⟩
  rw [lift_getElem_lt hj, lift_getElem_lt (by omega : 0 < l.length)]
  exact hadj

/-- Lemma A: a front backbite of a lift is the lift of a front backbite. -/
theorem bbFront_of_lift {b : V} {l : List V} {q : List (Option V)} (hl : IsHamPath G l)
    (hb : l.getLast? = some b) (h : BBFront (pendant G b) (lift l) q) :
    ∃ l', BBFront G l l' ∧ q = lift l' := by
  obtain ⟨j, hj, h2, hadj, rfl⟩ := h
  have hjl : j ≤ l.length := by simp [lift] at hj; omega
  have hne := ne_nil_of_getLast? hb
  have h0 : 0 < l.length := length_pos_iff.2 hne
  rcases Nat.lt_or_eq_of_le hjl with hlt | heq
  · refine ⟨bbFront l j, ⟨j, hlt, h2, ?_, rfl⟩, bbFront_lift hjl⟩
    rw [lift_getElem_lt hlt, lift_getElem_lt h0] at hadj
    exact hadj
  · exfalso
    subst heq
    rw [lift_getElem_len, lift_getElem_lt h0] at hadj
    change l[0] = b at hadj
    have hlast := lastElem hb (by omega)
    have : l[0] = l[l.length - 1] := hadj.trans hlast.symm
    rw [hl.1.getElem_inj_iff] at this
    omega

/-- Lemma B: no backbite is possible at the pendant end of a lift. -/
theorem not_bbBack_lift {b : V} {l : List V} {q : List (Option V)} (hl : IsHamPath G l)
    (hb : l.getLast? = some b) : ¬ BBBack (pendant G b) (lift l) q := by
  rintro ⟨j, hj, hadj, -⟩
  have hjl : j + 1 < l.length := by simp [lift] at hj; omega
  have e1 : (lift l)[(lift l).length - 1]'(by omega) = none := by
    have : (lift l).length - 1 = l.length := by simp [lift]
    simp only [this]; exact lift_getElem_len
  rw [e1, lift_getElem_lt (by omega : j < l.length)] at hadj
  change l[j] = b at hadj
  have hlast := lastElem hb (by omega)
  have : l[j] = l[l.length - 1] := hadj.trans hlast.symm
  rw [hl.1.getElem_inj_iff] at this
  omega

/-- The lift map `R_b(G) → R(G^b)`. -/
def liftR {b : V} (p : RbVert G b) : RVert (pendant G b) :=
  cls (lift p.1) (isHamPath_lift p.2.1 p.2.2)

theorem liftR_injective {b : V} : Function.Injective (liftR (G := G) (b := b)) := by
  intro p q h
  have h' := Quotient.exact h
  rcases h' with h' | h'
  · exact Subtype.ext (lift_inj h').symm
  · exact absurd h' (lift_ne_reverse (ne_nil_of_getLast? q.2.2))

theorem filterMap_map_some {A : List (Option V)} (h : none ∉ A) :
    (A.filterMap id).map some = A := by
  induction A with
  | nil => rfl
  | cons x t ih =>
    cases x with
    | none => simp at h
    | some u =>
      simp at h
      show some u :: (t.filterMap id).map some = some u :: t
      rw [ih h]

/-- A Hamiltonian path of `G^b` ending at the pendant vertex is a lift. -/
theorem eq_lift_of_ham_end {b : V} {A : List (Option V)}
    (hA : IsHamPath (pendant G b) (A ++ [none])) :
    ∃ l, ∃ _ : IsHamPath G l, l.getLast? = some b ∧ A ++ [none] = lift l := by
  have hnA : none ∉ A := by
    have := hA.1; rw [nodup_append] at this
    have h2 := this.2.2; simp at h2; exact fun hn => h2 _ hn rfl
  set l := A.filterMap id with hldef
  have hAl : A = l.map some := (filterMap_map_some hnA).symm
  rw [hAl] at hA ⊢
  have hlen : l.length = Fintype.card V := by
    have := hA.2.1; simp [Fintype.card_option] at this; exact this
  have hne : l ≠ [] := by
    intro h0; rw [h0] at hlen; exact (Fintype.card_pos_iff.2 ⟨b⟩).ne' hlen.symm
  have hch := hA.2.2
  rw [isChain_append] at hch
  have hl : IsHamPath G l := by
    refine ⟨?_, hlen, ?_⟩
    · have := hA.1; rw [nodup_append] at this; exact this.1.of_map _
    · have := hch.1; rw [isChain_map] at this; exact this
  refine ⟨l, hl, ?_, rfl⟩
  have := hch.2.2 (some (l.getLast hne)) (by rw [getLast?_map, getLast?_eq_some_getLast hne]; rfl)
    none (by simp)
  change pAdj G b (some _) none at this
  simp at this
  rw [getLast?_eq_some_getLast hne, this]

/-- Every Hamiltonian path of `G^b` is, up to reversal, a lift. -/
theorem eq_lift_of_ham {b : V} {L : List (Option V)} (hL : IsHamPath (pendant G b) L) :
    ∃ l, ∃ _ : IsHamPath G l, l.getLast? = some b ∧ (L = lift l ∨ L = (lift l).reverse) := by
  have hmem : none ∈ L := mem_of_isOrdering' hL.1 hL.2.1 none
  obtain ⟨A, B, rfl⟩ := append_of_mem hmem
  rcases eq_nil_or_concat A with hA | ⟨A', a, rfl⟩
  all_goals try simp only [concat_eq_append] at hL hmem ⊢
  · subst hA
    have hr := isHamPath_reverse hL
    have e : ([] ++ none :: B).reverse = B.reverse ++ [none] := by simp
    rw [e] at hr
    obtain ⟨l, hl, hb, he⟩ := eq_lift_of_ham_end hr
    refine ⟨l, hl, hb, Or.inr ?_⟩
    rw [← he]; simp
  rcases B with _ | ⟨c, B'⟩
  · obtain ⟨l, hl, hb, he⟩ := eq_lift_of_ham_end hL
    exact ⟨l, hl, hb, Or.inl he⟩
  · exfalso
    have hch := hL.2.2
    have e : A' ++ [a] ++ none :: c :: B' = A' ++ (a :: none :: c :: B') := by simp
    rw [e] at hch
    have hch2 := hch.right_of_append
    rw [isChain_cons_cons, isChain_cons_cons] at hch2
    have ha : pAdj G b a none := hch2.1
    have hc : pAdj G b none c := hch2.2.1
    have hnd := hL.1
    rw [e] at hnd
    cases a with
    | none => simp at ha
    | some a =>
      cases c with
      | none => simp at hc
      | some c =>
        simp at ha hc
        subst ha hc
        simp [nodup_append] at hnd

theorem liftR_surjective {b : V} : Function.Surjective (liftR (G := G) (b := b)) := by
  intro P
  induction P using Quotient.ind
  rename_i L
  obtain ⟨l, hl, hb, he⟩ := eq_lift_of_ham L.2
  refine ⟨⟨l, hl, hb⟩, Quotient.sound ?_⟩
  rcases he with he | he
  · exact Or.inl he
  · exact Or.inr he

/-- One backbite in `G^b` between lifts is exactly one front backbite in `G`. -/
theorem stepRep_lift_iff {b : V} (p q : RbVert G b) :
    StepRep (pendant G b) (lift p.1) (lift q.1) ↔ BBFront G p.1 q.1 := by
  obtain ⟨l, hl, hb⟩ := p
  obtain ⟨m, hm, hmb⟩ := q
  constructor
  · rintro ⟨p', hp', q', hq', hs⟩
    simp only [mem_cons, not_mem_nil, or_false] at hp' hq'
    rcases hp' with rfl | rfl
    · rcases hs with hs | hs
      · obtain ⟨l', hll', rfl⟩ := bbFront_of_lift hl hb hs
        rcases hq' with hq' | hq'
        · rw [lift_inj hq'] at hll'; exact hll'
        · exact absurd hq' (lift_ne_reverse (ne_nil_of_getLast? (hll'.getLast?.trans hb)))
      · exact absurd hs (not_bbBack_lift hl hb)
    · rcases hs with hs | hs
      · have : BBBack (pendant G b) (lift l) q'.reverse :=
          bbBack_iff_front_reverse.2 (by rw [reverse_reverse]; exact hs)
        exact absurd this (not_bbBack_lift hl hb)
      · rw [bbBack_iff_front_reverse, reverse_reverse] at hs
        obtain ⟨l', hll', hq⟩ := bbFront_of_lift hl hb hs
        have hne := ne_nil_of_getLast? (hll'.getLast?.trans hb)
        rcases hq' with rfl | rfl
        · exact absurd hq.symm (lift_ne_reverse (m := m) hne)
        · rw [reverse_reverse] at hq
          rw [← lift_inj hq] at hll'; exact hll'
  · intro h
    exact ⟨lift l, by simp, lift m, by simp, Or.inl (bbFront_lift_of h)⟩

/-- **Fact (ii)**: `R_b(G) ≅ R(G^b)` as graphs. -/
noncomputable def rbIsoPendant (G : SimpleGraph V) (b : V) : RbGraph G b ≃g RGraph (pendant G b) where
  toEquiv := Equiv.ofBijective liftR ⟨liftR_injective, liftR_surjective⟩
  map_rel_iff' := by
    intro p q
    simp only [RGraph, RbGraph, SimpleGraph.fromRel_adj]
    change liftR p ≠ liftR q ∧ (RRel _ (liftR p) (liftR q) ∨ RRel _ (liftR q) (liftR p)) ↔ _
    have hne : liftR p ≠ liftR q ↔ p ≠ q := liftR_injective.ne_iff
    rw [hne]
    exact and_congr_right fun _ => or_congr (stepRep_lift_iff p q) (stepRep_lift_iff q p)

/-- Consequently `R_b(G)` is connected iff `R(G^b)` is. -/
theorem rbConnected_iff_pendant (G : SimpleGraph V) (b : V) :
    RbConnected G b ↔ RConnected (pendant G b) :=
  (rbIsoPendant G b).preconnected_iff

end Kazazi
