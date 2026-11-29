import KazaziLean.Thm1.Blowup
import KazaziLean.Thm1.Trail

/-!
# Lemma 2, property (i): all Hamiltonian cycles of `J` are equivalent (realisation part)

A Hamiltonian cycle of `J = blowup f` is a cyclic Hamiltonian path `c` of `J`. Two of them are
*equivalent* (`CEq`) if their classes in `R(J)` are joined (by `reachable_rotate`, this is the
paper's "their edge-deletions lie in the same component").
-/

set_option linter.unusedSectionVars false

namespace Kazazi

open List SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (f : V → Fin k)

/-- Equivalence of (representatives of) Hamiltonian cycles of `J`. -/
def CEq (J : SimpleGraph V) (c c' : List V) : Prop :=
  ∃ h : IsHamPath J c, ∃ h' : IsHamPath J c', (RGraph J).Reachable (cls c h) (cls c' h')

section General

variable {G : SimpleGraph V}

theorem ceq_refl {c : List V} (h : IsHamPath G c) : CEq G c c := ⟨h, h, .refl _⟩

theorem CEq.trans {c d e : List V} (h₁ : CEq G c d) (h₂ : CEq G d e) : CEq G c e := by
  obtain ⟨h1, h2, r⟩ := h₁
  obtain ⟨_, h3, r'⟩ := h₂
  exact ⟨h1, h3, r.trans r'⟩

theorem CEq.symm {c d : List V} (h : CEq G c d) : CEq G d c := by
  obtain ⟨h1, h2, r⟩ := h
  exact ⟨h2, h1, r.symm⟩

theorem isCyclic_reverse {c : List V} (h : IsCyclic G c) : IsCyclic G c.reverse := by
  intro z hz y hy
  rw [getLast?_reverse] at hz
  rw [head?_reverse] at hy
  exact G.adj_symm (h y hy z hz)

theorem adj_of_chain_mid {l₁ l₂ : List V} {a b : V} (h : (l₁ ++ a :: b :: l₂).IsChain G.Adj) :
    G.Adj a b := (isChain_append_cons_cons.1 h).2.1

/-- Rotation, including the degenerate lengths. -/
theorem ceq_rot {c d x y : List V} (hc : IsHamPath G c) (hcyc : IsCyclic G c)
    (hcx : c = x ++ y) (hd : d = y ++ x) : IsHamPath G d ∧ IsCyclic G d ∧ CEq G c d := by
  subst hcx hd
  by_cases h3 : 3 ≤ (x ++ y).length
  · obtain ⟨h', r, cy⟩ := reachable_rotate hc h3 hcyc
    exact ⟨h', cy, hc, h', r⟩
  · rcases x with _ | ⟨a, x⟩
    · simpa using ⟨hc, hcyc, ceq_refl hc⟩
    rcases y with _ | ⟨b, y⟩
    · simp only [append_nil] at hc hcyc ⊢; exact ⟨hc, hcyc, ceq_refl hc⟩
    have hx : x = [] := by
      rcases x with _ | ⟨_, _⟩
      · rfl
      · simp at h3
    have hy : y = [] := by
      rcases y with _ | ⟨_, _⟩
      · rfl
      · simp at h3; omega
    subst hx hy
    have hr := isHamPath_reverse hc
    have hab : G.Adj a b := by simpa using hc.2.2
    refine ⟨by simpa using hr, ?_, hc, by simpa using hr, ?_⟩
    · intro z hz w hw; simp at hz hw; subst hz hw; exact hab
    · have e := cls_reverse hc
      simp only [cons_append, nil_append, reverse_cons, reverse_nil] at e
      exact e ▸ .refl _

/-- Reversal of everything after the first vertex (the cycle read backwards). -/
theorem ceq_full_rev {x : V} {W : List V} (hc : IsHamPath G (x :: W))
    (hcyc : IsCyclic G (x :: W)) :
    IsHamPath G (x :: W.reverse) ∧ IsCyclic G (x :: W.reverse) ∧
      CEq G (x :: W) (x :: W.reverse) := by
  have hr := isHamPath_reverse hc
  have hrc := isCyclic_reverse hcyc
  have c1 : CEq G (x :: W) (x :: W).reverse := ⟨hc, hr, by rw [cls_reverse hc]⟩
  obtain ⟨h2, c2, e2⟩ := ceq_rot (x := W.reverse) (y := [x]) hr hrc (by simp) rfl
  exact ⟨by simpa using h2, by simpa using c2, c1.trans (by simpa using e2)⟩

/-- Interval reversal with the Fact B boundary conditions, anywhere in the cycle. -/
theorem ceq_interval {X I Y : List V} {p q : V}
    (hc : IsHamPath G (X ++ p :: (I ++ q :: Y))) (hcyc : IsCyclic G (X ++ p :: (I ++ q :: Y)))
    (hI : 2 ≤ I.length) (h1 : ∀ z ∈ I.getLast?, G.Adj p z) (h2 : ∀ z ∈ I.head?, G.Adj z q) :
    IsHamPath G (X ++ p :: (I.reverse ++ q :: Y)) ∧ IsCyclic G (X ++ p :: (I.reverse ++ q :: Y)) ∧
      CEq G (X ++ p :: (I ++ q :: Y)) (X ++ p :: (I.reverse ++ q :: Y)) := by
  obtain ⟨u1, I', rfl⟩ : ∃ u1 I', I = u1 :: I' := by
    rcases I with _ | ⟨u1, I'⟩
    · simp at hI
    · exact ⟨u1, I', rfl⟩
  obtain ⟨mid, ut, rfl⟩ : ∃ mid ut, I' = mid ++ [ut] := by
    rcases eq_nil_or_concat I' with h | ⟨mid, ut, h⟩
    · subst h; simp at hI
    · exact ⟨mid, ut, by simpa using h⟩
  obtain ⟨hA, cA, eA⟩ := ceq_rot (x := X) (y := p :: ((u1 :: (mid ++ [ut])) ++ q :: Y))
    (d := p :: ((u1 :: (mid ++ [ut])) ++ q :: (Y ++ X))) hc hcyc rfl (by simp)
  have hpu : G.Adj p ut := h1 ut (by rw [← cons_append, getLast?_append]; simp)
  have huq : G.Adj u1 q := h2 u1 (by simp)
  obtain ⟨hB, rB, cB⟩ := factB hA cA hpu huq
  obtain ⟨hC, cC, eC⟩ := ceq_rot (x := p :: ((u1 :: (mid ++ [ut])).reverse ++ q :: Y)) (y := X)
    (d := X ++ p :: ((u1 :: (mid ++ [ut])).reverse ++ q :: Y)) hB cB (by simp) rfl
  exact ⟨hC, cC, eA.trans ((show CEq G _ _ from ⟨hA, hB, rB⟩).trans eC)⟩

theorem mem_of_isHamPath {c : List V} (hc : IsHamPath G c) (x : V) : x ∈ c := by
  have h1 : c.toFinset.card = Fintype.card V := by rw [toFinset_card_of_nodup hc.1, hc.2.1]
  have := Finset.eq_univ_of_card _ h1
  have hx : x ∈ c.toFinset := this ▸ Finset.mem_univ x
  simpa using hx

end General

variable {f}

theorem twin_adj {a b x : V} (h : f a = f b) : (blowup f).Adj a x ↔ (blowup f).Adj b x := by
  simp [blowup, h]

/-- Reversal strictly between two twins. -/
theorem ceq_twin_rev' {X U Y : List V} {a b : V}
    (hc : IsHamPath (blowup f) (X ++ a :: (U ++ b :: Y)))
    (hcyc : IsCyclic (blowup f) (X ++ a :: (U ++ b :: Y))) (hab : f a = f b) :
    IsHamPath (blowup f) (X ++ a :: (U.reverse ++ b :: Y)) ∧
      IsCyclic (blowup f) (X ++ a :: (U.reverse ++ b :: Y)) ∧
      CEq (blowup f) (X ++ a :: (U ++ b :: Y)) (X ++ a :: (U.reverse ++ b :: Y)) := by
  by_cases hU : U.length ≤ 1
  · have : U.reverse = U := by
      rcases U with _ | ⟨u, _ | ⟨_, _⟩⟩
      · rfl
      · rfl
      · simp at hU
    rw [this]; exact ⟨hc, hcyc, ceq_refl hc⟩
  · refine ceq_interval hc hcyc (by omega) ?_ ?_
    · intro z hz
      obtain ⟨U', hU'⟩ : ∃ U', U = U' ++ [z] := ⟨U.dropLast, (dropLast_append_getLast? z hz).symm⟩
      have := adj_of_chain_mid (l₁ := X ++ a :: U') (a := z) (b := b) (l₂ := Y)
        (by simpa [hU'] using hc.2.2)
      exact (twin_adj hab).2 this.symm
    · intro z hz
      obtain ⟨U', rfl⟩ : ∃ U', U = z :: U' := by
        rcases U with _ | ⟨u, U'⟩
        · simp at hz
        · simp at hz; exact ⟨U', by rw [hz]⟩
      have := adj_of_chain_mid (l₁ := X) (a := a) (b := z) (l₂ := U' ++ b :: Y)
        (by simpa using hc.2.2)
      exact ((twin_adj hab).1 this).symm

/-- Swap two twins (paper: "Reverse `xUy`, then reverse the interior `U^R`"). -/
theorem ceq_swap {P U Q : List V} {a b : V} (hP : P ≠ [])
    (hc : IsHamPath (blowup f) (P ++ a :: (U ++ b :: Q)))
    (hcyc : IsCyclic (blowup f) (P ++ a :: (U ++ b :: Q))) (hab : f a = f b) :
    IsHamPath (blowup f) (P ++ b :: (U ++ a :: Q)) ∧
      IsCyclic (blowup f) (P ++ b :: (U ++ a :: Q)) ∧
      CEq (blowup f) (P ++ a :: (U ++ b :: Q)) (P ++ b :: (U ++ a :: Q)) := by
  obtain ⟨P', p, rfl⟩ : ∃ P' p, P = P' ++ [p] := by
    rcases eq_nil_or_concat P with h | ⟨P', p, h⟩
    · exact absurd h hP
    · exact ⟨P', p, by simpa using h⟩
  have hch := hc.2.2
  have hpa : (blowup f).Adj p a :=
    adj_of_chain_mid (l₁ := P') (l₂ := U ++ b :: Q) (by simpa using hch)
  have hpb : (blowup f).Adj p b := ((twin_adj hab).1 hpa.symm).symm
  have hI : 2 ≤ (a :: (U ++ [b])).length := by simp
  have h1 : ∀ z ∈ (a :: (U ++ [b])).getLast?, (blowup f).Adj p z := by
    intro z hz
    rw [← cons_append, getLast?_append] at hz
    simp at hz; subst hz; exact hpb
  -- step 1: reverse `a U b`
  have step1 : IsHamPath (blowup f) ((P' ++ [p]) ++ b :: (U.reverse ++ a :: Q)) ∧
      IsCyclic (blowup f) ((P' ++ [p]) ++ b :: (U.reverse ++ a :: Q)) ∧
      CEq (blowup f) ((P' ++ [p]) ++ a :: (U ++ b :: Q))
        ((P' ++ [p]) ++ b :: (U.reverse ++ a :: Q)) := by
    rcases Q with _ | ⟨q, Q'⟩
    · rcases P' with _ | ⟨q, P''⟩
      · have := ceq_full_rev (x := p) (W := a :: (U ++ [b])) (by simpa using hc)
          (by simpa using hcyc)
        simpa using this
      · -- wrap around: the right boundary is the first vertex `q`
        have hbq : (blowup f).Adj b q := by
          apply hcyc
          · rw [show q :: P'' ++ [p] ++ a :: (U ++ [b]) = (q :: P'' ++ p :: a :: U) ++ [b] by simp,
              getLast?_append]
            simp
          · simp
        have h2 : ∀ z ∈ (a :: (U ++ [b])).head?, (blowup f).Adj z q := by
          intro z hz; simp at hz; subst hz; exact (twin_adj hab).2 hbq
        obtain ⟨hA, cA, eA⟩ := ceq_rot (x := [q]) (y := P'' ++ p :: (a :: (U ++ [b])))
          (d := P'' ++ p :: (a :: (U ++ [b]) ++ q :: [])) (by simpa using hc)
          (by simpa using hcyc) (by simp) (by simp)
        obtain ⟨hB, cB, eB⟩ := ceq_interval hA cA hI h1 h2
        obtain ⟨hC, cC, eC⟩ := ceq_rot (x := P'' ++ p :: (a :: (U ++ [b])).reverse) (y := [q])
          (d := q :: (P'' ++ p :: (a :: (U ++ [b])).reverse)) hB cB (by simp) (by simp)
        refine ⟨by simpa using hC, by simpa using cC, ?_⟩
        have := eA.trans (eB.trans eC)
        simpa using this
    · have hbq : (blowup f).Adj b q :=
        adj_of_chain_mid (l₁ := P' ++ p :: a :: U) (l₂ := Q') (by simpa using hch)
      have h2 : ∀ z ∈ (a :: (U ++ [b])).head?, (blowup f).Adj z q := by
        intro z hz; simp at hz; subst hz; exact (twin_adj hab).2 hbq
      have := ceq_interval (X := P') (Y := Q') (by simpa using hc) (by simpa using hcyc) hI h1 h2
      simpa using this
  obtain ⟨h2, c2, e2⟩ := step1
  obtain ⟨h3, c3, e3⟩ := ceq_twin_rev' h2 c2 hab.symm
  rw [reverse_reverse] at h3 c3 e3
  exact ⟨h3, c3, e2.trans e3⟩

theorem ceq_aux (n : ℕ) : ∀ P R R' : List V, R.length = n → R.length = R'.length → P ≠ [] →
    IsHamPath (blowup f) (P ++ R) → IsCyclic (blowup f) (P ++ R) →
    IsHamPath (blowup f) (P ++ R') → R.map f = R'.map f →
    CEq (blowup f) (P ++ R) (P ++ R') := by
  induction n with
  | zero =>
    intro P R R' hn hl _ hc _ _ _
    have h1 : R = [] := length_eq_zero_iff.1 hn
    have h2 : R' = [] := length_eq_zero_iff.1 (by omega)
    subst h1 h2
    exact ceq_refl (by simpa using hc)
  | succ n ih =>
    intro P R R' hn hl hP hc hcyc hc' hmap
    rcases R with _ | ⟨a, R1⟩
    · simp at hn
    rcases R' with _ | ⟨b, R1'⟩
    · simp at hl
    simp only [map_cons, cons.injEq] at hmap
    simp only [length_cons] at hn hl
    by_cases hab : a = b
    · subst hab
      have := ih (P ++ [a]) R1 R1' (by omega) (by omega) (by simp) (by simpa using hc)
        (by simpa using hcyc) (by simpa using hc') hmap.2
      simpa using this
    · have hbmem := mem_of_isHamPath hc b
      have hbP : b ∉ P := by
        intro h
        have := hc'.1
        rw [nodup_append] at this
        exact this.2.2 b h b (by simp) rfl
      have hb1 : b ∈ R1 := by
        simp only [mem_append, mem_cons] at hbmem
        rcases hbmem with h | h | h
        · exact absurd h hbP
        · exact absurd h.symm hab
        · exact h
      obtain ⟨U, Q, rfl⟩ := append_of_mem hb1
      obtain ⟨h2, c2, e2⟩ := ceq_swap hP hc hcyc hmap.1
      have := ih (P ++ [b]) (U ++ a :: Q) R1' (by simp at hn ⊢; omega) (by simp at hl ⊢; omega)
        (by simp) (by simpa using h2) (by simpa using c2) (by simpa using hc')
        (by rw [← hmap.2]; simp [hmap.1])
      exact e2.trans (by simpa using this)

theorem ceq_of_map_eq' {c c' : List V} (hc : IsHamPath (blowup f) c)
    (hcyc : IsCyclic (blowup f) c) (hc' : IsHamPath (blowup f) c')
    (hcyc' : IsCyclic (blowup f) c') (h0 : c.head? = c'.head?) (hmap : c.map f = c'.map f) :
    CEq (blowup f) c c' := by
  rcases c with _ | ⟨x, R⟩
  · rcases c' with _ | ⟨y, R'⟩
    · exact ceq_refl hc
    · simp at hmap
  rcases c' with _ | ⟨y, R'⟩
  · simp at hmap
  simp only [head?_cons, Option.some.injEq] at h0
  subst h0
  simp only [map_cons, cons.injEq] at hmap
  have hl : R.length = R'.length := by
    have := congrArg length hmap.2; simpa using this
  have := ceq_aux R.length [x] R R' rfl hl (by simp) (by simpa using hc) (by simpa using hcyc)
    (by simpa using hc') hmap.2
  simpa using this

/-- `RevStep`s of the closed vertex sequence `c ++ [x₀]` are realised by equivalences. -/
theorem ceq_of_revRTG' {x₀ : V} {c L : List V} (hc : IsHamPath (blowup f) c)
    (hcyc : IsCyclic (blowup f) c) (h0 : c.head? = some x₀)
    (hL : Relation.ReflTransGen (Trail.RevStep f) (c ++ [x₀]) L) :
    ∃ c₁, L = c₁ ++ [x₀] ∧ IsHamPath (blowup f) c₁ ∧ IsCyclic (blowup f) c₁ ∧
      c₁.head? = some x₀ ∧ CEq (blowup f) c c₁ := by
  induction hL with
  | refl => exact ⟨c, rfl, hc, hcyc, h0, ceq_refl hc⟩
  | tail _ hs ih =>
    obtain ⟨c₁, rfl, h1, cy1, hd1, e1⟩ := ih
    obtain ⟨A, u, U, v, B, hLeq, huv, rfl⟩ := hs
    rcases eq_nil_or_concat B with rfl | ⟨B', b, hB⟩
    · -- the right end of the reversed interval is the final `x₀`
      have hsplit := append_inj' (s₁ := c₁) (s₂ := A ++ u :: U) (t₁ := [x₀]) (t₂ := [v])
        (by simpa using hLeq) rfl
      obtain ⟨rfl, hv⟩ := hsplit
      simp only [cons.injEq, and_true] at hv
      subst hv
      rcases A with _ | ⟨a, A'⟩
      · simp only [nil_append, head?_cons, Option.some.injEq] at hd1
        subst hd1
        obtain ⟨h2, c2, e2⟩ := ceq_full_rev h1 cy1
        exact ⟨u :: U.reverse, by simp, h2, c2, by simp, e1.trans (by simpa using e2)⟩
      · simp only [cons_append, head?_cons, Option.some.injEq] at hd1
        subst hd1
        obtain ⟨hA, cA, eA⟩ := ceq_rot (x := [a]) (y := A' ++ u :: U)
          (d := A' ++ u :: (U ++ a :: [])) h1 cy1 (by simp) (by simp)
        obtain ⟨hB, cB, eB⟩ := ceq_twin_rev' hA cA huv
        obtain ⟨hC, cC, eC⟩ := ceq_rot (x := A' ++ u :: U.reverse) (y := [a])
          (d := a :: (A' ++ u :: U.reverse)) hB cB (by simp) (by simp)
        exact ⟨a :: (A' ++ u :: U.reverse), by simp, hC, cC, by simp,
          e1.trans (eA.trans (eB.trans eC))⟩
    · subst hB
      have hsplit := append_inj' (s₁ := c₁) (s₂ := A ++ u :: (U ++ v :: B'))
        (t₁ := [x₀]) (t₂ := [b]) (by simpa using hLeq) rfl
      obtain ⟨rfl, hv⟩ := hsplit
      simp only [cons.injEq, and_true] at hv
      subst hv
      obtain ⟨h2, c2, e2⟩ := ceq_twin_rev' h1 cy1 huv
      refine ⟨A ++ u :: (U.reverse ++ v :: B'), by simp, h2, c2, ?_, e1.trans e2⟩
      rcases A with _ | ⟨a, A'⟩ <;> simpa using hd1

/-! ### Multiplicities -/

section Mult

theorem edges_map {α γ : Type*} (g : α → γ) :
    ∀ l : List α, Trail.edges (l.map g) = (Trail.edges l).map (Sym2.map g)
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by
    show s(g a, g b) ::ₘ Trail.edges ((b :: t).map g) = _
    rw [edges_map g (b :: t)]
    simp only [Trail.edges, Multiset.map_cons]
    rfl

theorem mem_edges_of_chain {α : Type*} {R : α → α → Prop} :
    ∀ l : List α, l.IsChain R → ∀ e ∈ Trail.edges l, ∃ a b, R a b ∧ e = s(a, b)
  | [] => by simp [Trail.edges]
  | [_] => by simp [Trail.edges]
  | a :: b :: t => by
    intro h e he
    simp only [Trail.edges, Multiset.mem_cons] at he
    rw [isChain_cons_cons] at h
    rcases he with rfl | he
    · exact ⟨a, b, h.1, rfl⟩
    · exact mem_edges_of_chain (b :: t) h.2 e he

/-- Adjacency of `T_k` on the underlying natural numbers. -/
def TR (k a b : ℕ) : Prop :=
  a + 1 = b ∨ b + 1 = a ∨ (a + 3 = k ∧ b + 1 = k) ∨ (b + 3 = k ∧ a + 1 = k)

theorem tr_of_tk {i j : Fin k} (h : (tk k).Adj i j) : TR k i j := by
  simp only [tk, fromRel_adj] at h
  unfold TR; omega

/-- The incidence function of `T_k` written edge by edge. -/
def gInc (k i : ℕ) (e : Sym2 ℕ) : ℕ :=
  (if s(i, i + 1) = e then 1 else 0) + (if 0 < i then (if s(i - 1, i) = e then 1 else 0) else 0) +
    (if i = k - 3 then (if s(k - 3, k - 1) = e then 1 else 0) else 0) +
    (if i = k - 1 then (if s(k - 3, k - 1) = e then 1 else 0) else 0)

theorem mult_eq_gInc (hk : 4 ≤ k) (i : ℕ) {a b : ℕ} (hab : TR k a b) (ha : a < k) (hb : b < k) :
    Trail.mult i s(a, b) = gInc k i s(a, b) := by
  simp only [Trail.mult_mk, gInc, Sym2.eq_iff]
  unfold TR at hab
  split_ifs <;> omega

theorem sum_gInc (k i : ℕ) (F : Multiset (Sym2 ℕ)) :
    (F.map (gInc k i)).sum = F.count s(i, i + 1) + (if 0 < i then F.count s(i - 1, i) else 0) +
      (if i = k - 3 then F.count s(k - 3, k - 1) else 0) +
      (if i = k - 1 then F.count s(k - 3, k - 1) else 0) := by
  induction F using Multiset.induction_on with
  | empty => simp
  | cons e F ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.count_cons, ih, gInc]
    split_ifs <;> omega

theorem nat_edges_eq (hk : 4 ≤ k) (F F' : Multiset (Sym2 ℕ))
    (hF : ∀ e ∈ F, ∃ a b, a < k ∧ b < k ∧ TR k a b ∧ e = s(a, b))
    (hF' : ∀ e ∈ F', ∃ a b, a < k ∧ b < k ∧ TR k a b ∧ e = s(a, b))
    (hD : ∀ i, (F.map (Trail.mult i)).sum = (F'.map (Trail.mult i)).sum) : F = F' := by
  have hG : ∀ (F : Multiset (Sym2 ℕ)), (∀ e ∈ F, ∃ a b, a < k ∧ b < k ∧ TR k a b ∧ e = s(a, b)) →
      ∀ i, (F.map (Trail.mult i)).sum = (F.map (gInc k i)).sum := by
    intro F hF i
    congr 1
    apply Multiset.map_congr rfl
    intro e he
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hF e he
    exact mult_eq_gInc hk i hab ha hb
  have hE : ∀ i, F.count s(i, i + 1) + (if 0 < i then F.count s(i - 1, i) else 0) +
      (if i = k - 3 then F.count s(k - 3, k - 1) else 0) +
      (if i = k - 1 then F.count s(k - 3, k - 1) else 0) =
      F'.count s(i, i + 1) + (if 0 < i then F'.count s(i - 1, i) else 0) +
      (if i = k - 3 then F'.count s(k - 3, k - 1) else 0) +
      (if i = k - 1 then F'.count s(k - 3, k - 1) else 0) := by
    intro i
    rw [← sum_gInc, ← sum_gInc, ← hG F hF, ← hG F' hF', hD]
  -- edges `s(j, j+1)` with `j + 1 ≥ k` do not occur
  have hz : ∀ (F : Multiset (Sym2 ℕ)), (∀ e ∈ F, ∃ a b, a < k ∧ b < k ∧ TR k a b ∧ e = s(a, b)) →
      F.count s(k - 1, k - 1 + 1) = 0 := by
    intro F hF
    rw [Multiset.count_eq_zero]
    intro h
    obtain ⟨a, b, ha, hb, _, he⟩ := hF _ h
    rw [Sym2.eq_iff] at he
    omega
  have hlow : ∀ j, j + 4 ≤ k → F.count s(j, j + 1) = F'.count s(j, j + 1) := by
    intro j
    induction j with
    | zero =>
      intro hj
      have := hE 0
      simp only [lt_irrefl, ite_false, show (0 : ℕ) ≠ k - 3 by omega,
        show (0 : ℕ) ≠ k - 1 by omega] at this
      omega
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have := hE (j + 1)
      simp only [show 0 < j + 1 by omega, ite_true, show j + 1 ≠ k - 3 by omega,
        show j + 1 ≠ k - 1 by omega, ite_false, Nat.add_sub_cancel] at this
      omega
  -- the triangle
  have e3 := hE (k - 3)
  have e2 := hE (k - 2)
  have e1 := hE (k - 1)
  have z1 := hz F hF
  have z2 := hz F' hF'
  have h4 := hlow (k - 4) (by omega)
  simp only [show 0 < k - 3 by omega, show 0 < k - 2 by omega, show 0 < k - 1 by omega,
    ite_true, show k - 2 ≠ k - 3 by omega, show k - 1 ≠ k - 3 by omega,
    show k - 2 ≠ k - 1 by omega, show k - 3 ≠ k - 1 by omega, ite_false,
    show k - 3 - 1 = k - 4 by omega, show k - 2 - 1 = k - 3 by omega,
    show k - 1 - 1 = k - 2 by omega, show k - 3 + 1 = k - 2 by omega,
    show k - 2 + 1 = k - 1 by omega, show k - 4 + 1 = k - 3 by omega] at e3 e2 e1 h4
  have hT : F.count s(k - 3, k - 1) = F'.count s(k - 3, k - 1) := by omega
  have hC3 : F.count s(k - 3, k - 2) = F'.count s(k - 3, k - 2) := by omega
  have hC2 : F.count s(k - 2, k - 1) = F'.count s(k - 2, k - 1) := by omega
  have hC : ∀ j, j + 1 < k → F.count s(j, j + 1) = F'.count s(j, j + 1) := by
    intro j hj
    by_cases h : j + 4 ≤ k
    · exact hlow j h
    · by_cases h' : j = k - 2
      · subst h'; rw [show k - 2 + 1 = k - 1 by omega]; exact hC2
      · rw [show j = k - 3 by omega, show k - 3 + 1 = k - 2 by omega]; exact hC3
  ext e
  by_cases he : e ∈ F ∨ e ∈ F'
  · obtain ⟨a, b, ha, hb, hab, rfl⟩ : ∃ a b, a < k ∧ b < k ∧ TR k a b ∧ e = s(a, b) := by
      rcases he with he | he
      · exact hF e he
      · exact hF' e he
    unfold TR at hab
    rcases hab with h | h | h | h
    · subst h; exact hC a hb
    · subst h; rw [Sym2.eq_swap]; exact hC b ha
    · rw [show a = k - 3 by omega, show b = k - 1 by omega]; exact hT
    · rw [Sym2.eq_swap, show a = k - 1 by omega, show b = k - 3 by omega]; exact hT
  · push Not at he
    rw [Multiset.count_eq_zero.2 he.1, Multiset.count_eq_zero.2 he.2]

theorem edges_eq' (hk : 4 ≤ k) {x₀ : V} {c c' : List V} (hc : IsHamPath (blowup f) c)
    (hcyc : IsCyclic (blowup f) c) (hc' : IsHamPath (blowup f) c')
    (hcyc' : IsCyclic (blowup f) c') (h0 : c.head? = some x₀) (h0' : c'.head? = some x₀) :
    Trail.edges ((c ++ [x₀]).map f) = Trail.edges ((c' ++ [x₀]).map f) := by
  apply Multiset.map_injective (Sym2.map.injective (Fin.val_injective (n := k)))
  rw [← edges_map, ← edges_map, List.map_map, List.map_map]
  have key : ∀ d : List V, IsHamPath (blowup f) d → IsCyclic (blowup f) d →
      d.head? = some x₀ →
      (∀ e ∈ Trail.edges ((d ++ [x₀]).map (Fin.val ∘ f)),
        ∃ a b, a < k ∧ b < k ∧ TR k a b ∧ e = s(a, b)) ∧
      ∀ i, ((Trail.edges ((d ++ [x₀]).map (Fin.val ∘ f))).map (Trail.mult i)).sum =
        2 * (d.map (Fin.val ∘ f)).count i := by
    intro d hd hdc hd0
    have hch : (d ++ [x₀]).IsChain (blowup f).Adj := by
      refine hd.2.2.append (isChain_singleton _) ?_
      intro x hx y hy
      simp only [head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hy
      exact hdc x hx _ hd0
    refine ⟨?_, ?_⟩
    · intro e he
      rw [edges_map] at he
      obtain ⟨e0, he0, rfl⟩ := Multiset.mem_map.1 he
      obtain ⟨a, b, hab, rfl⟩ := mem_edges_of_chain _ hch e0 he0
      exact ⟨(f a : ℕ), f b, (f a).isLt, (f b).isLt, tr_of_tk hab, rfl⟩
    · intro i
      rw [Trail.sum_edges_count]
      obtain ⟨t, rfl⟩ : ∃ t, d = x₀ :: t := by
        rcases d with _ | ⟨y, t⟩
        · simp at hd0
        · simp only [head?_cons, Option.some.injEq] at hd0; exact ⟨t, by rw [hd0]⟩
      rw [List.map_append, List.map_singleton, List.dropLast_concat]
      simp [count_append, count_cons]
      omega
  obtain ⟨A1, D1⟩ := key c hc hcyc h0
  obtain ⟨A2, D2⟩ := key c' hc' hcyc' h0'
  apply nat_edges_eq hk _ _ A1 A2
  intro i
  rw [D1, D2]
  have hp : c ~ c' := (perm_ext_iff_of_nodup hc.1 hc'.1).2
    (fun x => by simp [mem_of_isHamPath hc, mem_of_isHamPath hc'])
  rw [(hp.map _).count_eq]

end Mult


/-! ### The statements used by Lemma 2 -/

variable (f)

/-- Reversal strictly between two twins (paper: "Reversing the cycle interval strictly between
them changes exactly the two boundary adjacencies, and the new adjacencies exist because `x`
and `y` are twins. Fact B applies"). -/
theorem ceq_twin_rev {X U Y : List V} {a b : V}
    (hc : IsHamPath (blowup f) (X ++ a :: (U ++ b :: Y)))
    (hcyc : IsCyclic (blowup f) (X ++ a :: (U ++ b :: Y))) (hab : f a = f b) :
    IsHamPath (blowup f) (X ++ a :: (U.reverse ++ b :: Y)) ∧
      IsCyclic (blowup f) (X ++ a :: (U.reverse ++ b :: Y)) ∧
      CEq (blowup f) (X ++ a :: (U ++ b :: Y)) (X ++ a :: (U.reverse ++ b :: Y)) :=
  ceq_twin_rev' hc hcyc hab

/-- `RevStep`s of the closed vertex sequence `c ++ [x₀]` are realised by equivalences. -/
theorem ceq_of_revRTG {x₀ : V} {c L : List V} (hc : IsHamPath (blowup f) c)
    (hcyc : IsCyclic (blowup f) c) (h0 : c.head? = some x₀)
    (hL : Relation.ReflTransGen (Trail.RevStep f) (c ++ [x₀]) L) :
    ∃ c₁, L = c₁ ++ [x₀] ∧ IsHamPath (blowup f) c₁ ∧ IsCyclic (blowup f) c₁ ∧
      c₁.head? = some x₀ ∧ CEq (blowup f) c c₁ :=
  ceq_of_revRTG' hc hcyc h0 hL

/-- Two Hamiltonian cycles with the same start and the same class sequence are equivalent
(paper: "two vertices `x,y` of the same class can be swapped while keeping the class
sequence"). -/
theorem ceq_of_map_eq {c c' : List V} (hc : IsHamPath (blowup f) c)
    (hcyc : IsCyclic (blowup f) c) (hc' : IsHamPath (blowup f) c')
    (hcyc' : IsCyclic (blowup f) c') (h0 : c.head? = c'.head?) (hmap : c.map f = c'.map f) :
    CEq (blowup f) c c' :=
  ceq_of_map_eq' hc hcyc hc' hcyc' h0 hmap

/-- The multiplicities `m_ij` do not depend on the Hamiltonian cycle (paper: "Along the path
`1,…,k−2` these equations determine `m₁₂, …` successively. The three remaining equations
prescribe the three pairwise sums of the triangle multiplicities, hence determine them."). -/
theorem edges_eq (hk : 4 ≤ k) {x₀ : V} {c c' : List V} (hc : IsHamPath (blowup f) c)
    (hcyc : IsCyclic (blowup f) c) (hc' : IsHamPath (blowup f) c')
    (hcyc' : IsCyclic (blowup f) c') (h0 : c.head? = some x₀) (h0' : c'.head? = some x₀) :
    Trail.edges ((c ++ [x₀]).map f) = Trail.edges ((c' ++ [x₀]).map f) :=
  edges_eq' hk hc hcyc hc' hcyc' h0 h0'

end Kazazi
