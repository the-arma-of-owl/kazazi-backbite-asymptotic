import ConjLean.FixedEndpoint

/-!
# Decomposition lemma for `R_c(G)`

Let `W = {v // v ≠ c}` and `G' = G - c` (`delG G c := G.comap Subtype.val`).
A Hamiltonian path of `G` ending at `c` is `w₁ … w_{n-1} c`; its prefix is a Hamiltonian path
of `G'` ending at `p = w_{n-1} ∈ N(c)` (`decompose`).  Front backbites with target position
`≤ n-1` are exactly `R_p(G')` moves on the prefix (`bbFront_liftC_of`), and the backbite with
target `c` reverses the whole prefix (`bbFront_liftC_reverse`).

**Decomposition lemma** (`rbConnected_of_decomposition`): if every `R_p(G')` (`p ∈ N(c)`) is
connected and the graph `Γ` on `{p ∈ N(c) : G' has a Hamiltonian path ending at p}`, with
`p ~ f` iff `G'` has a Hamiltonian `p`–`f` path, is preconnected, then `R_c(G)` is connected.
-/

set_option linter.unusedSectionVars false

namespace Kazazi

open List

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- `G - c` on the subtype `{v // v ≠ c}`. -/
def delG (G : SimpleGraph V) (c : V) : SimpleGraph {v : V // v ≠ c} := G.comap Subtype.val

theorem card_ne (c : V) : Fintype.card {v : V // v ≠ c} = Fintype.card V - 1 := by
  rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ]

/-- Front backbites commute with `map f` and appending one vertex. -/
theorem bbFront_map_append {α β : Type*} (f : α → β) (x : β) {l : List α} {j : ℕ}
    (hj : j ≤ l.length) : bbFront (l.map f ++ [x]) j = (bbFront l j).map f ++ [x] := by
  simp only [bbFront]
  rw [take_append_of_le_length (by simpa using hj), drop_append_of_le_length (by simpa using hj)]
  simp [map_reverse, map_take, map_drop]

/-- Lift of a path of `G - c`: append `c`. -/
def liftC (c : V) (l : List {v : V // v ≠ c}) : List V := l.map Subtype.val ++ [c]

theorem liftC_getElem_lt {c : V} {l : List {v : V // v ≠ c}} {j : ℕ} (hj : j < l.length) :
    (liftC c l)[j]'(by simp [liftC]; omega) = (l[j]).1 := by
  simp only [liftC]
  rw [getElem_append_left (by simp; omega)]
  simp

theorem isHamPath_liftC {c : V} {p : {v : V // v ≠ c}} {l : List {v : V // v ≠ c}}
    (hl : IsHamPath (delG G c) l) (hp : l.getLast? = some p) (hpc : G.Adj p.1 c) :
    IsHamPath G (liftC c l) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold liftC
    rw [nodup_append]
    refine ⟨hl.1.map Subtype.val_injective, nodup_singleton _, ?_⟩
    intro a ha b hb
    simp at ha hb
    obtain ⟨h, -⟩ := ha
    rw [hb]; exact h
  · have h1 := hl.2.1
    rw [card_ne] at h1
    have : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨c⟩
    simp [liftC, h1]; omega
  · unfold liftC
    refine IsChain.append ?_ (isChain_singleton _) ?_
    · rw [isChain_map]; exact hl.2.2
    · intro x hx y hy
      rw [getLast?_map, hp] at hx
      simp at hx hy; subst hx hy; exact hpc

theorem getLast?_liftC (c : V) (l : List {v : V // v ≠ c}) : (liftC c l).getLast? = some c := by
  simp [liftC]

/-- The element of `R_c(G)` given by a path of `R_p(G-c)` with `p ~ c`. -/
def liftCV {c : V} {p : {v : V // v ≠ c}} (hpc : G.Adj p.1 c) (l : RbVert (delG G c) p) :
    RbVert G c := ⟨liftC c l.1, isHamPath_liftC l.2.1 l.2.2 hpc, getLast?_liftC c l.1⟩

/-- Inner moves: an `R_p(G-c)` move is an `R_c(G)` move of the lifts. -/
theorem bbFront_liftC_of {c : V} {l m : List {v : V // v ≠ c}} (h : BBFront (delG G c) l m) :
    BBFront G (liftC c l) (liftC c m) := by
  obtain ⟨j, hj, h2, hadj, rfl⟩ := h
  refine ⟨j, by simp [liftC]; omega, h2, ?_, (bbFront_map_append _ _ hj.le).symm⟩
  rw [liftC_getElem_lt hj, liftC_getElem_lt (by omega : 0 < l.length)]
  exact hadj

theorem reachable_liftCV {c : V} {p : {v : V // v ≠ c}} (hpc : G.Adj p.1 c)
    {l m : RbVert (delG G c) p} (h : (RbGraph (delG G c) p).Reachable l m) :
    (RbGraph G c).Reachable (liftCV hpc l) (liftCV hpc m) := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => rfl
  | tail _ hadj ih =>
    refine ih.trans ?_
    rename_i r s _
    rw [RbGraph, SimpleGraph.fromRel_adj] at hadj
    have key : ∀ r s : RbVert (delG G c) p, BBFront (delG G c) r.1 s.1 →
        (RbGraph G c).Reachable (liftCV hpc r) (liftCV hpc s) := by
      intro r s h
      by_cases he : liftCV hpc r = liftCV hpc s
      · rw [he]
      · exact SimpleGraph.Adj.reachable (by
          rw [RbGraph, SimpleGraph.fromRel_adj]; exact ⟨he, Or.inl (bbFront_liftC_of h)⟩)
    rcases hadj.2 with h' | h'
    · exact key r s h'
    · exact (key s r h').symm

/-- Cross move: the backbite with target `c` reverses the whole prefix. -/
theorem bbFront_liftC_reverse {c : V} {m : List {v : V // v ≠ c}} (h2 : 2 ≤ m.length)
    {f : {v : V // v ≠ c}} (hf : m.head? = some f) (hfc : G.Adj f.1 c) :
    BBFront G (liftC c m) (liftC c m.reverse) := by
  refine ⟨m.length, by simp [liftC], h2, ?_, ?_⟩
  · have e1 : (liftC c m)[m.length]'(by simp [liftC]) = c := by
      simp only [liftC]; rw [getElem_append_right (by simp)]; simp
    rw [e1, liftC_getElem_lt (by omega : 0 < m.length)]
    rw [head?_eq_getElem?, getElem?_eq_getElem (by omega)] at hf
    simp at hf; rw [hf]; exact hfc
  · simp only [bbFront, liftC]
    rw [take_append_of_le_length (by simp), drop_append_of_le_length (by simp)]
    rw [take_of_length_le (by simp), drop_of_length_le (by simp)]
    simp [map_reverse]

/-- Partial inverse of `Subtype.val`. -/
def toW (c : V) (v : V) : Option {v : V // v ≠ c} := if hv : v ≠ c then some ⟨v, hv⟩ else none

theorem filterMap_ne_map {c : V} {A : List V} (h : c ∉ A) :
    (A.filterMap (toW c)).map Subtype.val = A := by
  induction A with
  | nil => rfl
  | cons x t ih =>
    simp only [mem_cons, not_or] at h
    rw [filterMap_cons_some (b := ⟨x, Ne.symm h.1⟩) (by simp [toW, Ne.symm h.1]), map_cons, ih h.2]

/-- Every path of `R_c(G)` with `n ≥ 2` is a lift from some `R_p(G - c)`, `p ~ c`. -/
theorem decompose {c : V} (P : RbVert G c) (hP : P.1 ≠ [c]) :
    ∃ p : {v : V // v ≠ c}, ∃ hpc : G.Adj p.1 c, ∃ l : RbVert (delG G c) p, P = liftCV hpc l := by
  obtain ⟨L, hL, hLc⟩ := P
  have hne : L ≠ [] := ne_nil_of_getLast? hLc
  have hlast : L.getLast hne = c := by
    rw [getLast?_eq_some_getLast hne] at hLc; simpa using hLc
  have hsplit : L = L.dropLast ++ [c] := by
    conv_lhs => rw [← dropLast_append_getLast hne]
    rw [hlast]
  set A := L.dropLast with hAdef
  have hcA : c ∉ A := by
    have := hL.1; rw [hsplit, nodup_append] at this
    intro hc; exact this.2.2 c hc c (by simp) rfl
  set l := A.filterMap (toW c) with hldef
  have hAl : A = l.map Subtype.val := (filterMap_ne_map hcA).symm
  have hAne : A ≠ [] := by intro h0; apply hP; show L = [c]; rw [hsplit, h0]; rfl
  have hlne : l ≠ [] := by intro h0; apply hAne; rw [hAl, h0]; rfl
  have hL' : IsHamPath G (l.map Subtype.val ++ [c]) := by rw [← hAl, ← hsplit]; exact hL
  have hch := hL'.2.2
  rw [isChain_append] at hch
  have hl : IsHamPath (delG G c) l := by
    refine ⟨?_, ?_, ?_⟩
    · have := hL'.1; rw [nodup_append] at this; exact this.1.of_map _
    · have := hL'.2.1; rw [card_ne]; simp at this; omega
    · have := hch.1; rw [isChain_map] at this; exact this
  have hpc : G.Adj (l.getLast hlne).1 c :=
    hch.2.2 _ (by rw [getLast?_map, getLast?_eq_some_getLast hlne]; rfl) c (by simp)
  refine ⟨l.getLast hlne, hpc, ⟨l, hl, getLast?_eq_some_getLast hlne⟩, ?_⟩
  apply Subtype.ext
  change L = liftC c l
  rw [hsplit]; unfold liftC; rw [← hAl]

/-- The graph `Γ`: vertices `p ∈ N(c)` such that `G - c` has a Hamiltonian path ending at `p`;
`p ~ f` iff `G - c` has a Hamiltonian path starting at `f` and ending at `p` (either order,
via `fromRel`). -/
def GammaVert (G : SimpleGraph V) (c : V) : Type _ :=
  {p : {v : V // v ≠ c} // G.Adj p.1 c ∧ ∃ l, IsHamPath (delG G c) l ∧ l.getLast? = some p}

def GammaGraph (G : SimpleGraph V) (c : V) : SimpleGraph (GammaVert G c) :=
  SimpleGraph.fromRel fun p f =>
    ∃ m, IsHamPath (delG G c) m ∧ m.head? = some f.1 ∧ m.getLast? = some p.1

/-- **Decomposition lemma.** -/
theorem rbConnected_of_decomposition (c : V)
    (h1 : ∀ p : {v : V // v ≠ c}, G.Adj p.1 c → RbConnected (delG G c) p)
    (h2 : (GammaGraph G c).Preconnected) : RbConnected G c := by
  intro P Q
  by_cases hP : P.1 = [c]
  · -- `n = 1`: there is only one path
    have hn : Fintype.card V = 1 := by rw [← P.2.1.2.1, hP]; rfl
    have hQ : Q.1 = [c] := by
      have hlen := Q.2.1.2.1
      rw [hn] at hlen
      obtain ⟨a, ha⟩ := length_eq_one_iff.1 hlen
      have := Q.2.2; rw [ha] at this ⊢; simpa using this
    rw [Subtype.ext (hP.trans hQ.symm)]
  -- general case
  obtain ⟨p, hpc, l, rfl⟩ := decompose P hP
  have hQ : Q.1 ≠ [c] := by
    intro hQ; apply hP
    have h1' := (liftCV hpc l).2.1.2.1; have h2' := Q.2.1.2.1; rw [hQ] at h2'
    have : (liftC c l.1).length = 1 := h1'.trans h2'.symm
    simp [liftC] at this
    simp [liftCV, liftC, this]
  obtain ⟨q, hqc, k, rfl⟩ := decompose Q hQ
  let gp : GammaVert G c := ⟨p, hpc, l.1, l.2.1, l.2.2⟩
  let gq : GammaVert G c := ⟨q, hqc, k.1, k.2.1, k.2.2⟩
  have hreach := h2 gp gq
  rw [SimpleGraph.reachable_iff_reflTransGen] at hreach
  suffices H : ∀ r : GammaVert G c, Relation.ReflTransGen (GammaGraph G c).Adj gp r →
      ∀ k : RbVert (delG G c) r.1, (RbGraph G c).Reachable (liftCV hpc l) (liftCV r.2.1 k) from
    H gq hreach k
  intro r hr
  induction hr with
  | refl => intro k; exact reachable_liftCV hpc (h1 p hpc l k)
  | tail _ hadj ih =>
    rename_i r s _
    intro k
    rw [GammaGraph, SimpleGraph.fromRel_adj] at hadj
    -- a Hamiltonian path `m` of `G - c` from `s` to `r`
    obtain ⟨m, hm, hms, hmr⟩ : ∃ m, IsHamPath (delG G c) m ∧ m.head? = some s.1 ∧
        m.getLast? = some r.1 := by
      rcases hadj.2 with ⟨m, hm, hh, hl⟩ | ⟨m, hm, hh, hl⟩
      · exact ⟨m, hm, hh, hl⟩
      · refine ⟨m.reverse, isHamPath_reverse hm, ?_, ?_⟩
        · rw [head?_reverse]; exact hl
        · rw [getLast?_reverse]; exact hh
    have hrs : r.1 ≠ s.1 := fun e => hadj.1 (Subtype.ext e)
    have hm2 : 2 ≤ m.length := by
      rcases m with _ | ⟨a, _ | ⟨b, t⟩⟩
      · simp at hms
      · simp at hms hmr; exact absurd (hmr.symm.trans hms) hrs
      · simp
    let M : RbVert (delG G c) r.1 := ⟨m, hm, hmr⟩
    let M' : RbVert (delG G c) s.1 :=
      ⟨m.reverse, isHamPath_reverse hm, by rw [getLast?_reverse]; exact hms⟩
    have hcross : (RbGraph G c).Reachable (liftCV r.2.1 M) (liftCV s.2.1 M') := by
      by_cases he : liftCV r.2.1 M = liftCV s.2.1 M'
      · rw [he]
      · exact SimpleGraph.Adj.reachable (by
          rw [RbGraph, SimpleGraph.fromRel_adj]
          exact ⟨he, Or.inl (bbFront_liftC_reverse hm2 hms s.2.1)⟩)
    exact (ih M).trans (hcross.trans (reachable_liftCV s.2.1 (h1 s.1 s.2.1 M' k)))

end Kazazi
