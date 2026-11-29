import KazaziLean.Thm1.Blowup
import KazaziLean.FactA

/-!
# Lemma 2, property (ii) ("forcing from every ordering")

Paper, proof of Lemma 2, Property (ii): bad-edge potential `β`, *Advancing*, *Closing*,
*Descending*. We work with front backbites only and use reversal (`BBStep` commutes with
reversal) to switch the free endpoint.
-/

set_option linter.unusedSectionVars false

namespace Kazazi

open List

variable {V : Type*} [Fintype V] [DecidableEq V]

section Bad

variable (J : SimpleGraph V) [DecidableRel J.Adj]

/-- The number `β` of bad edges (consecutive pairs that are not edges of `J`). -/
def badCount : List V → ℕ
  | x :: y :: t => (if J.Adj x y then 0 else 1) + badCount (y :: t)
  | _ => 0

@[simp] theorem badCount_nil : badCount J [] = 0 := rfl
@[simp] theorem badCount_single (x : V) : badCount J [x] = 0 := rfl
@[simp] theorem badCount_cons_cons (x y : V) (t : List V) :
    badCount J (x :: y :: t) = (if J.Adj x y then 0 else 1) + badCount J (y :: t) := rfl

theorem badCount_eq_zero_iff (l : List V) : badCount J l = 0 ↔ l.IsChain J.Adj := by
  induction l with
  | nil => simp
  | cons x t ih =>
    cases t with
    | nil => simp
    | cons y t =>
      rw [badCount_cons_cons, isChain_cons_cons, ← ih]
      split_ifs with h <;> simp [h]

/-- The badness of the junction `x z`, where `x` is the last entry of `P` (if any). -/
def junc (P : List V) (z : V) : ℕ := P.getLast?.elim 0 fun x => if J.Adj x z then 0 else 1

theorem badCount_append_cons (P : List V) (z : V) (D : List V) :
    badCount J (P ++ z :: D) = badCount J P + junc J P z + badCount J (z :: D) := by
  induction P with
  | nil => simp [junc]
  | cons x t ih =>
    cases t with
    | nil => simp [junc]
    | cons y t =>
      rw [cons_append, cons_append, badCount_cons_cons, ← cons_append, ih, badCount_cons_cons]
      simp only [junc, getLast?_cons_cons]
      omega

theorem badCount_reverse (l : List V) : badCount J l.reverse = badCount J l := by
  induction l with
  | nil => simp
  | cons x t ih =>
    cases t with
    | nil => simp
    | cons y t =>
      have ih' := ih
      rw [reverse_cons, badCount_append_cons] at ih'
      rw [reverse_cons, reverse_cons, append_assoc, singleton_append, badCount_append_cons,
        badCount_cons_cons]
      have : J.Adj y x ↔ J.Adj x y := ⟨fun h => h.symm, fun h => h.symm⟩
      simp only [badCount_cons_cons, badCount_single, this] at ih' ⊢
      omega

/-- Key identity: a backbite adding an edge of `J` changes `β` by minus the badness of the
deleted edge. -/
theorem badCount_bbFront (l : List V) {j : ℕ} (h1 : 1 ≤ j) (hj : j < l.length)
    (hadj : J.Adj (l[0]'(by omega)) l[j]) :
    badCount J (bbFront l j) + (if J.Adj (l[j - 1]'(by omega)) l[j] then 0 else 1) =
      badCount J l := by
  have hD : l.drop j = l[j] :: l.drop (j + 1) := drop_eq_getElem_cons hj
  have e1 : ((l.take j).reverse).getLast? = some (l[0]'(by omega)) := by
    rw [getLast?_reverse, head?_take, ite_eq_right (by omega), head?_eq_getElem?,
      getElem?_eq_getElem (by omega)]
  have e3 : (l.take j).getLast? = some (l[j - 1]'(by omega)) := by
    rw [getLast?_eq_getElem?, getElem?_take]
    simp only [length_take, Nat.min_eq_left hj.le]
    rw [ite_eq_left (by omega), getElem?_eq_getElem (by omega)]
  conv_rhs => rw [← take_append_drop j l]
  rw [bbFront, hD, badCount_append_cons, badCount_append_cons, badCount_reverse]
  simp only [junc, e1, e3, Option.elim_some, ite_eq_left hadj]
  omega

end Bad

/-! ### Reachability up to reversal -/

section RR

variable {J : SimpleGraph V}

theorem bbStep_reverse {l l' : List V} (h : BBStep J l l') : BBStep J l.reverse l'.reverse := by
  rcases h with h | h
  · refine Or.inr ?_
    rw [bbBack_iff_front_reverse, reverse_reverse, reverse_reverse]; exact h
  · exact Or.inl (bbBack_iff_front_reverse.1 h)

theorem rtg_reverse {l l' : List V} (h : Relation.ReflTransGen (BBStep J) l l') :
    Relation.ReflTransGen (BBStep J) l.reverse l'.reverse := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (bbStep_reverse hs)

variable (J) in
/-- `l` reaches `l'` or its reversal by backbites adding edges of `J`. -/
def RR (l l' : List V) : Prop :=
  Relation.ReflTransGen (BBStep J) l l' ∨ Relation.ReflTransGen (BBStep J) l l'.reverse

theorem RR.refl (l : List V) : RR J l l := Or.inl .refl

theorem RR.rev (l : List V) : RR J l l.reverse := Or.inr (by rw [reverse_reverse])

theorem RR.of_rtg {l l' : List V} (h : Relation.ReflTransGen (BBStep J) l l') : RR J l l' :=
  Or.inl h

theorem RR.trans {l m p : List V} (h1 : RR J l m) (h2 : RR J m p) : RR J l p := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact Or.inl (h1.trans h2)
  · exact Or.inr (h1.trans h2)
  · exact Or.inr (h1.trans (rtg_reverse h2))
  · exact Or.inl (h1.trans (by simpa using rtg_reverse h2))

end RR

/-! ### Orderings -/

theorem isOrdering_reverse {l : List V} (h : IsOrdering l) : IsOrdering l.reverse :=
  ⟨nodup_reverse.2 h.1, by simp [h.2]⟩

theorem isOrdering_bbFront {l : List V} (h : IsOrdering l) (j : ℕ) : IsOrdering (bbFront l j) :=
  ⟨(bbFront_perm l j).nodup_iff.2 h.1, by rw [(bbFront_perm l j).length_eq, h.2]⟩

theorem isOrdering_of_step {J : SimpleGraph V} {l l' : List V} (h : IsOrdering l)
    (hs : BBStep J l l') : IsOrdering l' := by
  rcases hs with ⟨j, _, _, _, rfl⟩ | hs
  · exact isOrdering_bbFront h j
  · rw [bbBack_iff_front_reverse] at hs
    obtain ⟨j, _, _, _, e⟩ := hs
    have := isOrdering_reverse (isOrdering_bbFront (isOrdering_reverse h) j)
    rwa [← e, reverse_reverse] at this

theorem isOrdering_of_rtg {J : SimpleGraph V} {l l' : List V} (h : IsOrdering l)
    (hs : Relation.ReflTransGen (BBStep J) l l') : IsOrdering l' := by
  induction hs with
  | refl => exact h
  | tail _ hs ih => exact isOrdering_of_step ih hs

theorem isOrdering_of_RR {J : SimpleGraph V} {l l' : List V} (h : IsOrdering l)
    (hs : RR J l l') : IsOrdering l' := by
  rcases hs with hs | hs
  · exact isOrdering_of_rtg h hs
  · simpa using isOrdering_reverse (isOrdering_of_rtg h hs)

/-- Counting lemma ("distinct vertices have distinct predecessors"): if `l[0] ∉ T` and
`|B| < |T|`, some `l[j] ∈ T` (`j ≥ 1`) has its predecessor outside `B`. -/
theorem exists_pred_not_mem {l : List V} (hl : IsOrdering l) (T B : Finset V)
    (h0 : ∀ h : 0 < l.length, l[0] ∉ T) (hTB : B.card < T.card) :
    ∃ j, ∃ hj : j < l.length, 1 ≤ j ∧ l[j] ∈ T ∧ l[j - 1]'(by omega) ∉ B := by
  by_contra H
  push Not at H
  have hmem : ∀ y, y ∈ l := mem_of_isOrdering hl.1 hl.2
  let pred : V → V := fun y => if h : l.idxOf y - 1 < l.length then l[l.idxOf y - 1] else y
  have hidx : ∀ y ∈ T, 1 ≤ l.idxOf y := by
    intro y hy
    by_contra h0'
    have e : l.idxOf y = 0 := by omega
    have hl0 : 0 < l.length := List.length_pos_of_mem (hmem y)
    have := getElem_idxOf (idxOf_lt_length_of_mem (hmem y))
    simp only [e] at this
    exact h0 hl0 (this ▸ hy)
  have hmaps : ∀ y ∈ T, pred y ∈ B := by
    intro y hy
    have hlt := idxOf_lt_length_of_mem (hmem y)
    have := H (l.idxOf y) hlt (hidx y hy) (by rw [getElem_idxOf]; exact hy)
    simp only [pred, dite_eq_left (show l.idxOf y - 1 < l.length by omega)]
    exact this
  have hinj : Set.InjOn pred T := by
    intro y hy y' hy' e
    have hlt := idxOf_lt_length_of_mem (hmem y)
    have hlt' := idxOf_lt_length_of_mem (hmem y')
    simp only [pred, dite_eq_left (show l.idxOf y - 1 < l.length by omega),
      dite_eq_left (show l.idxOf y' - 1 < l.length by omega)] at e
    have := (hl.1.getElem_inj_iff).1 e
    have h1 := hidx y hy
    have h2 := hidx y' hy'
    have : l.idxOf y = l.idxOf y' := by omega
    rw [← getElem_idxOf hlt, ← getElem_idxOf hlt']
    simp only [this]
  have := Finset.card_le_card_of_injOn pred hmaps hinj
  omega

theorem getLast?_bbFront (l : List V) {j : ℕ} (hj : j < l.length) :
    (bbFront l j).getLast? = l.getLast? := by
  have e : (bbFront l j).length = l.length := (bbFront_perm l j).length_eq
  rw [getLast?_eq_getElem?, getLast?_eq_getElem?, e, getElem?_eq_getElem (by omega),
    getElem?_eq_getElem (by omega)]
  have := bbFront_getElem_last l hj
  simp only [e] at this
  rw [this]

theorem head?_bbFront (l : List V) {j : ℕ} (h1 : 1 ≤ j) (hj : j < l.length) :
    (bbFront l j).head? = some (l[j - 1]'(by omega)) := by
  have e : (bbFront l j).length = l.length := (bbFront_perm l j).length_eq
  rw [head?_eq_getElem?, getElem?_eq_getElem (by omega), bbFront_getElem_zero l h1 hj.le]

/-! ### The phases for `J = blowup f` -/

section Phases

variable {k : ℕ} (f : V → Fin k)

theorem blowup_adj {x y : V} : (blowup f).Adj x y ↔
    ((f x : ℕ) + 1 = f y ∨ (f y : ℕ) + 1 = f x ∨ ((f x : ℕ) + 3 = k ∧ (f y : ℕ) + 1 = k) ∨
      ((f y : ℕ) + 3 = k ∧ (f x : ℕ) + 1 = k)) := by
  simp only [blowup, tk, SimpleGraph.comap_adj, SimpleGraph.fromRel_adj, ne_eq, Fin.ext_iff]
  constructor
  · rintro ⟨_, h | h⟩ <;> omega
  · intro h; refine ⟨by omega, by omega⟩

theorem mem_csize_filter (i : ℕ) (x : V) :
    x ∈ Finset.univ.filter (fun x => (f x : ℕ) = i) ↔ (f x : ℕ) = i := by simp

/-- *Advancing.* Starting from any ordering, front backbites adding edges of `J` either decrease
`β` or bring the first endpoint into `W_{k-2} ∪ W_{k-1}` (0-based), without moving the last
endpoint. -/
theorem phaseA (hlt : ∀ i, i + 3 ≤ k → csize f i < csize f (i + 1)) (m : ℕ) :
    ∀ l : List V, IsOrdering l → ∀ hl : 0 < l.length, k - (f (l[0]'hl) : ℕ) ≤ m →
    ∃ l', IsOrdering l' ∧ Relation.ReflTransGen (BBStep (blowup f)) l l' ∧
      badCount (blowup f) l' ≤ badCount (blowup f) l ∧
      (badCount (blowup f) l' < badCount (blowup f) l ∨
        ((∀ z ∈ l'.head?, k ≤ (f z : ℕ) + 2) ∧ l'.getLast? = l.getLast?)) := by
  induction m with
  | zero =>
    intro l hl hl0 hm
    have := (f (l[0]'hl0)).isLt
    omega
  | succ m ih =>
    intro l hl hl0 hm
    by_cases hdone : k ≤ (f (l[0]'hl0) : ℕ) + 2
    · refine ⟨l, hl, .refl, le_rfl, Or.inr ⟨?_, rfl⟩⟩
      intro z hz
      rw [head?_eq_getElem?, getElem?_eq_getElem hl0, Option.mem_def, Option.some.injEq] at hz
      subst hz; exact hdone
    set i := (f (l[0]'hl0) : ℕ) with hi
    obtain ⟨j, hj, hj1, hT, hB⟩ := exists_pred_not_mem hl
      (Finset.univ.filter fun x => (f x : ℕ) = i + 1) (Finset.univ.filter fun x => (f x : ℕ) = i)
      (fun h => by simp [hi]) (hlt i (by omega))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT hB
    have hj2 : 2 ≤ j := by
      by_contra h
      have : j = 1 := by omega
      subst this
      exact hB rfl
    have hadj : (blowup f).Adj (l[0]'hl0) l[j] := by rw [blowup_adj]; omega
    have hstep : BBStep (blowup f) l (bbFront l j) := Or.inl ⟨j, hj, hj2, hadj, rfl⟩
    have hkey := badCount_bbFront (blowup f) l hj1 hj hadj
    have hord := isOrdering_bbFront hl j
    have hlen : (bbFront l j).length = l.length := (bbFront_perm l j).length_eq
    by_cases hb : (blowup f).Adj (l[j - 1]'(by omega)) l[j]
    · rw [ite_eq_left hb] at hkey
      have hcls := (blowup_adj f).1 hb
      have hnew : (bbFront l j)[0]'(by omega) = l[j - 1]'(by omega) :=
        bbFront_getElem_zero l hj1 hj.le
      have hfi := (f (l[j - 1]'(by omega))).isLt
      obtain ⟨l', hl', hr, hle, hor⟩ := ih (bbFront l j) hord (by omega)
        (by rw [hnew]; omega)
      refine ⟨l', hl', Relation.ReflTransGen.head hstep hr, by omega, ?_⟩
      rcases hor with h | ⟨h1, h2⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨h1, by rw [h2, getLast?_bbFront l hj]⟩
    · rw [ite_eq_right hb] at hkey
      exact ⟨bbFront l j, hord, Relation.ReflTransGen.single hstep, by omega, Or.inl (by omega)⟩

/-- *Closing.* Both endpoints in `W_{k-2} ∪ W_{k-1}` (0-based): either `β` drops or we reach
an ordering whose endpoints are adjacent in `J`. -/
theorem phaseC (hk : 4 ≤ k) (hlt : ∀ i, i + 3 ≤ k → csize f i < csize f (i + 1))
    (heq : csize f (k - 2) = csize f (k - 1)) (l : List V) (hl : IsOrdering l)
    (hl0 : 0 < l.length) (hx : k ≤ (f (l[0]'hl0) : ℕ) + 2)
    (hy : k ≤ (f (l[l.length - 1]'(by omega)) : ℕ) + 2) :
    ∃ l', IsOrdering l' ∧ Relation.ReflTransGen (BBStep (blowup f)) l l' ∧
      badCount (blowup f) l' ≤ badCount (blowup f) l ∧
      (badCount (blowup f) l' < badCount (blowup f) l ∨ IsCyclic (blowup f) l') := by
  have hx' := (f (l[0]'hl0)).isLt
  have hy' := (f (l[l.length - 1]'(by omega))).isLt
  by_cases hne : (f (l[0]'hl0) : ℕ) = f (l[l.length - 1]'(by omega))
  swap
  · refine ⟨l, hl, .refl, le_rfl, Or.inr (isCyclic_of_getElem hl0 ?_)⟩
    rw [blowup_adj]; omega
  set c := (f (l[0]'hl0) : ℕ) with hc
  set c' := 2 * k - 3 - c with hc'
  let T := (Finset.univ.filter fun x => (f x : ℕ) = c') ∪
    (Finset.univ.filter fun x => (f x : ℕ) = k - 3)
  let B := (Finset.univ.filter fun x => (f x : ℕ) = c) ∪
    (Finset.univ.filter fun x => (f x : ℕ) = k - 4)
  have hTc : T.card = csize f c' + csize f (k - 3) := by
    rw [Finset.card_union_of_disjoint]
    · rfl
    · rw [Finset.disjoint_filter]; intro x _ h; omega
  have hBc : B.card = csize f c + csize f (k - 4) := by
    rw [Finset.card_union_of_disjoint]
    · rfl
    · rw [Finset.disjoint_filter]; intro x _ h; omega
  have hcc : csize f c = csize f c' := by
    rcases (show c = k - 2 ∨ c = k - 1 by omega) with h | h
    · rw [h, show c' = k - 1 by omega, heq]
    · rw [h, show c' = k - 2 by omega, heq]
  have h43 := hlt (k - 4) (by omega)
  rw [show k - 4 + 1 = k - 3 by omega] at h43
  obtain ⟨j, hj, hj1, hT, hB⟩ := exists_pred_not_mem hl T B
    (fun h => by simp only [T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
    (by omega)
  simp only [T, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hT hB
  have hj2 : 2 ≤ j := by
    by_contra h
    have : j = 1 := by omega
    subst this
    exact hB (Or.inl rfl)
  have hadj : (blowup f).Adj (l[0]'hl0) l[j] := by rw [blowup_adj]; omega
  have hstep : BBStep (blowup f) l (bbFront l j) := Or.inl ⟨j, hj, hj2, hadj, rfl⟩
  have hkey := badCount_bbFront (blowup f) l hj1 hj hadj
  have hord := isOrdering_bbFront hl j
  by_cases hb : (blowup f).Adj (l[j - 1]'(by omega)) l[j]
  · rw [ite_eq_left hb] at hkey
    refine ⟨bbFront l j, hord, .single hstep, by omega, Or.inr ?_⟩
    have hcls := (blowup_adj f).1 hb
    have hzl := (f (l[j - 1]'(by omega))).isLt
    intro z hz y hy
    rw [getLast?_bbFront l hj, getLast?_eq_getElem?, getElem?_eq_getElem (by omega),
      Option.mem_def, Option.some.injEq] at hz
    rw [head?_bbFront l hj1 hj, Option.mem_def, Option.some.injEq] at hy
    subst hz hy
    rw [blowup_adj]; omega
  · rw [ite_eq_right hb] at hkey
    exact ⟨bbFront l j, hord, .single hstep, by omega, Or.inl (by omega)⟩

end Phases

/-! ### Descending: rotations of a cyclic ordering -/

section Desc

variable {J : SimpleGraph V} [DecidableRel J.Adj]

theorem rot_step {a : V} {t : List V} (ht : 2 ≤ t.length) (hcyc : IsCyclic J (a :: t)) :
    BBStep J (a :: t) (a :: t.reverse) := by
  refine Or.inr ⟨0, by simp; omega, ?_, ?_⟩
  · have := hcyc ((a :: t).getLast (by simp)) (by simp [getLast?_eq_some_getLast]) a (by simp)
    convert this using 1 <;> simp [getLast_eq_getElem]
  · simp [bbBack]

theorem badCount_le_cons (p : V) (t : List V) : badCount J t ≤ badCount J (p :: t) := by
  cases t with
  | nil => simp
  | cons q t => rw [badCount_cons_cons]; omega

theorem badCount_snoc_of_adj {t : List V} {z p : V} (hz : t.getLast? = some z) (h : J.Adj z p) :
    badCount J (t ++ [p]) = badCount J t := by
  rw [badCount_append_cons]; simp [junc, hz, h]

theorem getLast?_cons_of_ne_nil {p : V} {t : List V} (ht : t ≠ []) :
    (p :: t).getLast? = t.getLast? := by
  obtain ⟨q, t', rfl⟩ := exists_cons_of_ne_nil ht
  simp [getLast?_cons_cons]

theorem exists_first_bad : ∀ l : List V, 0 < badCount J l →
    ∃ P x y R, l = P ++ x :: y :: R ∧ (P ++ [x]).IsChain J.Adj ∧ ¬ J.Adj x y
  | [] => by simp
  | [_] => by simp
  | a :: b :: t => by
    intro h
    by_cases hab : J.Adj a b
    · rw [badCount_cons_cons, ite_eq_left hab] at h
      obtain ⟨P, x, y, R, e, hc, hxy⟩ := exists_first_bad (b :: t) (by omega)
      refine ⟨a :: P, x, y, R, by rw [e]; rfl, ?_, hxy⟩
      have hb : (P ++ [x]).head? = some b := by
        cases P with
        | nil => simp at e; simp [e.1]
        | cons q P => simp at e; simp [e.1]
      rw [cons_append, isChain_cons]
      exact ⟨fun y hy => by rw [hb] at hy; cases hy; exact hab, hc⟩
    · exact ⟨[], a, b, t, rfl, by simp, hab⟩

/-- First-bad-edge induction for *Descending*. -/
theorem desc_aux (P : List V) : ∀ (x y : V) (R : List V), (P ++ [x]).IsChain J.Adj →
    ¬ J.Adj x y → IsCyclic J (P ++ x :: y :: R) →
    ∃ l', RR J (P ++ x :: y :: R) l' ∧ badCount J l' < badCount J (P ++ x :: y :: R) := by
  induction P with
  | nil =>
    intro x y R _ hxy hcyc
    simp only [nil_append] at hcyc ⊢
    have hR : R ≠ [] := by
      rintro rfl
      exact hxy (hcyc y (by simp) x (by simp)).symm
    have hst := rot_step (t := y :: R) (by simp; exact length_pos_of_ne_nil hR) hcyc
    refine ⟨x :: (y :: R).reverse, RR.of_rtg (.single hst), ?_⟩
    have hz : (y :: R).getLast? = some ((y :: R).getLast (by simp)) := getLast?_eq_some_getLast _
    have hadj : J.Adj ((y :: R).getLast (by simp)) x := by
      apply hcyc
      · rw [getLast?_cons_of_ne_nil (by simp)]; exact hz
      · simp
    rw [show x :: (y :: R).reverse = ((y :: R) ++ [x]).reverse by simp, badCount_reverse,
      badCount_snoc_of_adj hz hadj, badCount_cons_cons, ite_eq_right hxy]
    omega
  | cons p P ih =>
    intro x y R hc hxy hcyc
    set t := P ++ x :: y :: R with ht
    have htl : 2 ≤ t.length := by simp [ht]; omega
    have hcyc' : IsCyclic J (p :: t) := by simpa [ht] using hcyc
    have hst := rot_step htl hcyc'
    have htne : t ≠ [] := by simp [ht]
    have hz : t.getLast? = some (t.getLast htne) := getLast?_eq_some_getLast _
    have hadj : J.Adj (t.getLast htne) p := by
      apply hcyc'
      · rw [getLast?_cons_of_ne_nil htne]; exact hz
      · simp
    -- the rotated ordering `t ++ [p]`
    have hrr : RR J (p :: t) (t ++ [p]) := Or.inr (by simpa using Relation.ReflTransGen.single hst)
    have hc' : (P ++ [x]).IsChain J.Adj := by
      rw [cons_append] at hc; exact hc.tail
    have hhead : ∀ q ∈ (P ++ [x]).head?, J.Adj p q := by
      rw [cons_append, isChain_cons] at hc; exact hc.1
    have hcyc2 : IsCyclic J (P ++ x :: y :: (R ++ [p])) := by
      intro z hz' q hq
      simp only [getLast?_append, getLast?_cons] at hz'
      have hz'' : z = p := by simp at hz'; exact hz'.symm
      subst hz''
      apply hhead
      cases P with
      | nil => simpa using hq
      | cons r P => simpa using hq
    obtain ⟨l', h1, h2⟩ := ih x y (R ++ [p]) hc' hxy hcyc2
    have e : P ++ x :: y :: (R ++ [p]) = t ++ [p] := by simp [ht]
    rw [e] at h1 h2
    refine ⟨l', hrr.trans h1, ?_⟩
    rw [badCount_snoc_of_adj hz hadj] at h2
    have := badCount_le_cons (J := J) p t
    rw [cons_append, ← ht]
    omega

/-- *Descending.* -/
theorem phaseD {l : List V} (hcyc : IsCyclic J l) (hb : 0 < badCount J l) :
    ∃ l', RR J l l' ∧ badCount J l' < badCount J l := by
  obtain ⟨P, x, y, R, rfl, hc, hxy⟩ := exists_first_bad l hb
  exact desc_aux P x y R hc hxy hcyc

end Desc

/-! ### Assembly of property (ii) -/

section Assembly

variable {k : ℕ} (f : V → Fin k)

theorem isCyclic_reverse {G : SimpleGraph V} {l : List V} (h : IsCyclic G l) :
    IsCyclic G l.reverse := by
  intro z hz y hy
  rw [getLast?_reverse] at hz
  rw [head?_reverse] at hy
  exact (h y hy z hz).symm

theorem head_mem_head? {l : List V} (h : 0 < l.length) : l[0] ∈ l.head? := by
  rw [head?_eq_getElem?, getElem?_eq_getElem h]; rfl

theorem last_mem_getLast? {l : List V} (h : 0 < l.length) :
    l[l.length - 1]'(by omega) ∈ l.getLast? := by
  rw [getLast?_eq_getElem?, getElem?_eq_getElem (by omega)]; rfl

/-- Advancing at both ends, then Closing. -/
theorem phaseABC (hk : 4 ≤ k) (hlt : ∀ i, i + 3 ≤ k → csize f i < csize f (i + 1))
    (heq : csize f (k - 2) = csize f (k - 1)) (l : List V) (hl : IsOrdering l)
    (hl0 : 0 < l.length) :
    ∃ l', IsOrdering l' ∧ RR (blowup f) l l' ∧ badCount (blowup f) l' ≤ badCount (blowup f) l ∧
      (badCount (blowup f) l' < badCount (blowup f) l ∨ IsCyclic (blowup f) l') := by
  obtain ⟨l₁, hl₁, r₁, le₁, or₁⟩ := phaseA f hlt _ l hl hl0 le_rfl
  rcases or₁ with lt₁ | ⟨hh₁, hlast₁⟩
  · exact ⟨l₁, hl₁, RR.of_rtg r₁, le₁, Or.inl lt₁⟩
  have hlen₁ : l₁.length = l.length := by rw [hl₁.2, hl.2]
  have hrl₁ := isOrdering_reverse hl₁
  have hr0 : 0 < l₁.reverse.length := by simp; omega
  obtain ⟨l₂, hl₂, r₂, le₂, or₂⟩ := phaseA f hlt _ l₁.reverse hrl₁ hr0 le_rfl
  rw [badCount_reverse] at le₂ or₂
  have RR₂ : RR (blowup f) l l₂ := (RR.of_rtg r₁).trans ((RR.rev l₁).trans (RR.of_rtg r₂))
  rcases or₂ with lt₂ | ⟨hh₂, hlast₂⟩
  · exact ⟨l₂, hl₂, RR₂, by omega, Or.inl (by omega)⟩
  have hlen₂ : 0 < l₂.length := by rw [hl₂.2, ← hl.2]; exact hl0
  have hx := hh₂ _ (head_mem_head? hlen₂)
  have hy : k ≤ (f (l₂[l₂.length - 1]'(by omega)) : ℕ) + 2 := by
    have hm := last_mem_getLast? hlen₂
    rw [hlast₂, getLast?_reverse] at hm
    exact hh₁ _ hm
  obtain ⟨l₃, hl₃, r₃, le₃, or₃⟩ := phaseC f hk hlt heq l₂ hl₂ hlen₂ hx hy
  refine ⟨l₃, hl₃, RR₂.trans (RR.of_rtg r₃), by omega, ?_⟩
  rcases or₃ with h | h
  · exact Or.inl (by omega)
  · exact Or.inr h

/-- One round of the procedure decreases `β`. -/
theorem progress (hk : 4 ≤ k) (hlt : ∀ i, i + 3 ≤ k → csize f i < csize f (i + 1))
    (heq : csize f (k - 2) = csize f (k - 1)) (l : List V) (hl : IsOrdering l)
    (hb : 0 < badCount (blowup f) l) :
    ∃ l', IsOrdering l' ∧ RR (blowup f) l l' ∧ badCount (blowup f) l' < badCount (blowup f) l := by
  have hl0 : 0 < l.length := by
    rcases l with _ | ⟨a, t⟩
    · simp at hb
    · simp
  obtain ⟨l₃, hl₃, r₃, le₃, or₃⟩ := phaseABC f hk hlt heq l hl hl0
  rcases or₃ with h | hcyc
  · exact ⟨l₃, hl₃, r₃, h⟩
  by_cases h : badCount (blowup f) l₃ < badCount (blowup f) l
  · exact ⟨l₃, hl₃, r₃, h⟩
  obtain ⟨l₄, r₄, lt₄⟩ := phaseD hcyc (by omega)
  exact ⟨l₄, isOrdering_of_RR hl₃ r₄, r₃.trans r₄, by omega⟩

/-- **Lemma 2, property (ii).** -/
theorem forcing_ii (hk : 4 ≤ k) (hlt : ∀ i, i + 3 ≤ k → csize f i < csize f (i + 1))
    (heq : csize f (k - 2) = csize f (k - 1)) (l : List V) (hl : IsOrdering l) :
    ∃ l', Relation.ReflTransGen (BBStep (blowup f)) l l' ∧ IsHamPath (blowup f) l' := by
  suffices H : ∀ n, ∀ l : List V, IsOrdering l → badCount (blowup f) l ≤ n →
      ∃ l', Relation.ReflTransGen (BBStep (blowup f)) l l' ∧ IsHamPath (blowup f) l' from
    H _ l hl le_rfl
  intro n
  induction n with
  | zero =>
    intro l hl h0
    exact ⟨l, .refl, hl.1, hl.2, (badCount_eq_zero_iff _ l).1 (by omega)⟩
  | succ n ih =>
    intro l hl hn
    by_cases h0 : badCount (blowup f) l = 0
    · exact ⟨l, .refl, hl.1, hl.2, (badCount_eq_zero_iff _ l).1 h0⟩
    obtain ⟨l₁, hl₁, r₁, lt₁⟩ := progress f hk hlt heq l hl (by omega)
    obtain ⟨l₂, r₂, h₂⟩ := ih l₁ hl₁ (by omega)
    rcases r₁ with r₁ | r₁
    · exact ⟨l₂, r₁.trans r₂, h₂⟩
    · exact ⟨l₂.reverse, r₁.trans (rtg_reverse r₂), isHamPath_reverse h₂⟩

/-- Last sentence of the proof of (ii): every Hamiltonian path of `J` is joined in `R(J)` to an
edge-deletion of a Hamiltonian cycle of `J` (a cyclic Hamiltonian path). -/
theorem ham_reaches_cycle (hk : 4 ≤ k) (hlt : ∀ i, i + 3 ≤ k → csize f i < csize f (i + 1))
    (heq : csize f (k - 2) = csize f (k - 1)) (l : List V) (hl : IsHamPath (blowup f) l)
    (hl0 : 0 < l.length) :
    ∃ c, ∃ hc : IsHamPath (blowup f) c, IsCyclic (blowup f) c ∧
      (RGraph (blowup f)).Reachable (cls l hl) (cls c hc) := by
  have hb : badCount (blowup f) l = 0 := (badCount_eq_zero_iff _ l).2 hl.2.2
  obtain ⟨l₃, _, r₃, _, or₃⟩ := phaseABC f hk hlt heq l ⟨hl.1, hl.2.1⟩ hl0
  have hcyc : IsCyclic (blowup f) l₃ := by
    rcases or₃ with h | h
    · omega
    · exact h
  rcases r₃ with r | r
  · obtain ⟨h', hr⟩ := reachable_of_rtg hl r
    exact ⟨l₃, h', hcyc, hr⟩
  · obtain ⟨h', hr⟩ := reachable_of_rtg hl r
    exact ⟨l₃.reverse, h', isCyclic_reverse hcyc, hr⟩

end Assembly

end Kazazi
