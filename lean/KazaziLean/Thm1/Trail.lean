import Mathlib

/-!
# The trail claim of Lemma 2, property (i)

Paper: "*Claim.* Any two Euler trails of a multigraph with the same start, the same end and the
same labelled edges are related by reversals of closed subtrails."

Formalized on lists `L : List β` with a class map `g : β → α` (for Lemma 2: `β = V`, `g = f`,
`L = c ++ [x₀]` the closed vertex sequence of a Hamiltonian cycle). The class word `L.map g` is
the trail in the multigraph `M` on the classes; a closed subtrail is a segment between two
positions with the same class, and reversing it is `RevStep`. "Same labelled edges" is replaced
by the (weaker, sufficient) "same multiset of unordered consecutive pairs" (`edges`).
-/

namespace Kazazi.Trail

variable {β α : Type*}

/-- The multiset of unordered consecutive pairs of a word (the edges of the trail). -/
def edges : List α → Multiset (Sym2 α)
  | a :: b :: t => s(a, b) ::ₘ edges (b :: t)
  | _ => 0

/-- The number of endpoints of `e` equal to `i` (`2` for the loop `s(i,i)`). -/
def mult [DecidableEq α] (i : α) : Sym2 α → ℕ :=
  Sym2.lift ⟨fun a b => (if a = i then 1 else 0) + (if b = i then 1 else 0),
    fun _ _ => Nat.add_comm _ _⟩

@[simp] theorem mult_mk [DecidableEq α] (i a b : α) :
    mult i s(a, b) = (if a = i then 1 else 0) + (if b = i then 1 else 0) := rfl

/-- Reverse the part strictly between two positions whose entries have the same class. -/
def RevStep (g : β → α) (L L' : List β) : Prop :=
  ∃ (A : List β) (u : β) (U : List β) (v : β) (B : List β),
    L = A ++ u :: (U ++ v :: B) ∧ g u = g v ∧ L' = A ++ u :: (U.reverse ++ v :: B)

/-! ### Edge multisets of words -/

@[simp] theorem edges_nil : edges ([] : List α) = 0 := rfl
@[simp] theorem edges_single (a : α) : edges [a] = 0 := rfl
@[simp] theorem edges_cons_cons (a b : α) (t : List α) :
    edges (a :: b :: t) = s(a, b) ::ₘ edges (b :: t) := rfl

theorem edges_split (l m : List α) (x : α) :
    edges (l ++ x :: m) = edges (l ++ [x]) + edges (x :: m) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      simp only [List.cons_append, edges_cons_cons] at ih ⊢
      rw [ih, Multiset.cons_add]

theorem edges_append_pair (l : List α) (a b : α) :
    edges (l ++ [a, b]) = edges (l ++ [a]) + {s(a, b)} := by
  rw [show l ++ [a, b] = l ++ a :: [b] from rfl, edges_split]; simp

theorem edges_reverse : ∀ l : List α, edges l.reverse = edges l
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by
    have ih := edges_reverse (b :: t)
    have e1 : (a :: b :: t).reverse = t.reverse ++ [b, a] := by simp
    have e2 : (b :: t).reverse = t.reverse ++ [b] := by simp
    rw [e1, edges_append_pair, ← e2, ih, add_comm, Multiset.singleton_add, edges_cons_cons]
    congr 1
    exact Sym2.eq_swap

theorem edges_mid (P X Q : List α) (x y : α) :
    edges (P ++ x :: (X ++ y :: Q)) =
      edges (P ++ [x]) + edges (x :: (X ++ [y])) + edges (y :: Q) := by
  rw [edges_split P (X ++ y :: Q) x]
  have : x :: (X ++ y :: Q) = (x :: X) ++ y :: Q := rfl
  rw [this, edges_split (x :: X) Q y, add_assoc]
  rfl

theorem mem_of_mem_edges : ∀ {w : List α} {a b : α}, s(a, b) ∈ edges w → a ∈ w ∧ b ∈ w
  | [], _, _, h => by simp at h
  | [_], _, _, h => by simp at h
  | x :: y :: t, a, b, h => by
    rw [edges_cons_cons, Multiset.mem_cons] at h
    rcases h with h | h
    · rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · have := mem_of_mem_edges h
      exact ⟨List.mem_cons_of_mem _ this.1, List.mem_cons_of_mem _ this.2⟩

theorem mem_edges_cons_of_ne_nil (x : α) (l : List α) (hl : l ≠ []) :
    ∃ y, s(x, y) ∈ edges (x :: l) := by
  cases l with
  | nil => exact absurd rfl hl
  | cons y t => exact ⟨y, by simp⟩

/-- The cut argument: if a word starts in `S` and no edge of it crosses `S`, all its edge
endpoints lie in `S`. -/
theorem cut {S : α → Prop} : ∀ {W : List α}, (∀ h ∈ W.head?, S h) →
    (∀ a b, s(a, b) ∈ edges W → (S a ↔ S b)) → ∀ a b, s(a, b) ∈ edges W → S a ∧ S b
  | [], _, _, _, _, h => by simp at h
  | [_], _, _, _, _, h => by simp at h
  | x :: y :: t, hh, hiff, a, b, h => by
    have hx : S x := hh x (by simp)
    have hy : S y := (hiff x y (by simp)).1 hx
    rw [edges_cons_cons, Multiset.mem_cons] at h
    rcases h with h | h
    · rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hx, hy⟩
      · exact ⟨hy, hx⟩
    · refine cut (W := y :: t) ?_ ?_ a b h
      · intro z hz; simp at hz; subst hz; exact hy
      · intro a' b' h'
        exact hiff a' b' (by rw [edges_cons_cons]; exact Multiset.mem_cons_of_mem h')

theorem exists_of_mem_edges_map (g : β → α) : ∀ {L : List β} {e : Sym2 α},
    e ∈ edges (L.map g) → ∃ P a b Q, L = P ++ a :: b :: Q ∧ e = s(g a, g b)
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | a :: b :: t, e, h => by
    rw [List.map_cons, List.map_cons, edges_cons_cons, Multiset.mem_cons] at h
    rcases h with h | h
    · exact ⟨[], a, b, t, rfl, h⟩
    · rw [← List.map_cons] at h
      obtain ⟨P, a', b', Q, hL, he⟩ := exists_of_mem_edges_map g h
      exact ⟨a :: P, a', b', Q, by rw [hL]; rfl, he⟩

/-! ### `RevStep` -/

section RevStep

variable {g : β → α} {L L' : List β}

theorem RevStep.cons (h : RevStep g L L') (a : β) : RevStep g (a :: L) (a :: L') := by
  obtain ⟨A, u, U, v, B, rfl, huv, rfl⟩ := h
  exact ⟨a :: A, u, U, v, B, rfl, huv, rfl⟩

theorem rtg_cons (h : Relation.ReflTransGen (RevStep g) L L') (a : β) :
    Relation.ReflTransGen (RevStep g) (a :: L) (a :: L') := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (hs.cons a)

theorem RevStep.head (h : RevStep g L L') : L'.head? = L.head? := by
  obtain ⟨A, u, U, v, B, rfl, huv, rfl⟩ := h
  cases A <;> simp

theorem RevStep.length (h : RevStep g L L') : L'.length = L.length := by
  obtain ⟨A, u, U, v, B, rfl, huv, rfl⟩ := h
  simp

theorem RevStep.getLast (h : RevStep g L L') : L'.getLast? = L.getLast? := by
  obtain ⟨A, u, U, v, B, rfl, huv, rfl⟩ := h
  have e1 : A ++ u :: (U ++ v :: B) = (A ++ u :: U) ++ v :: B := by simp
  have e2 : A ++ u :: (U.reverse ++ v :: B) = (A ++ u :: U.reverse) ++ v :: B := by simp
  rw [e1, e2, List.getLast?_append, List.getLast?_append]
  simp [List.getLast?_cons]

theorem RevStep.edges_map (h : RevStep g L L') : edges (L'.map g) = edges (L.map g) := by
  obtain ⟨A, u, U, v, B, rfl, huv, rfl⟩ := h
  simp only [List.map_append, List.map_cons, List.map_reverse]
  rw [edges_mid, edges_mid]
  have hm : edges (g u :: ((U.map g).reverse ++ [g v])) = edges (g u :: (U.map g ++ [g v])) := by
    rw [huv]
    have : g v :: ((U.map g).reverse ++ [g v]) = (g v :: (U.map g ++ [g v])).reverse := by simp
    rw [this, edges_reverse]
  rw [hm]

theorem rtg_head (h : Relation.ReflTransGen (RevStep g) L L') : L'.head? = L.head? := by
  induction h with
  | refl => rfl
  | tail _ hs ih => rw [hs.head, ih]

theorem rtg_length (h : Relation.ReflTransGen (RevStep g) L L') : L'.length = L.length := by
  induction h with
  | refl => rfl
  | tail _ hs ih => rw [hs.length, ih]

theorem rtg_getLast (h : Relation.ReflTransGen (RevStep g) L L') : L'.getLast? = L.getLast? := by
  induction h with
  | refl => rfl
  | tail _ hs ih => rw [hs.getLast, ih]

theorem rtg_edges (h : Relation.ReflTransGen (RevStep g) L L') :
    edges (L'.map g) = edges (L.map g) := by
  induction h with
  | refl => rfl
  | tail _ hs ih => rw [hs.edges_map, ih]

end RevStep

/-! ### The main step -/

/-- Case 1 of the paper: an occurrence of the edge traversed towards the start class. -/
theorem case1 (g : β → α) {u : β} {c : α} {L P Q : List β} {a b : β}
    (hL : L = P ++ a :: b :: Q) (hu : L.head? = some u) (ha : g a = c) (hb : g b = g u) :
    ∃ r₁ R₁, Relation.ReflTransGen (RevStep g) L (u :: r₁ :: R₁) ∧ g r₁ = c := by
  subst hL
  cases P with
  | nil =>
    simp at hu; subst hu
    exact ⟨b, Q, .refl, hb.trans ha⟩
  | cons p P' =>
    simp at hu; subst hu
    refine ⟨a, P'.reverse ++ b :: Q, .single ⟨[], p, P' ++ [a], b, Q, by simp, hb.symm, by simp⟩,
      ha⟩

/-- Make the second entry have class `c`, given that `s(g u, c)` is the first edge of a target
whose remaining edges are the remaining edges of `u :: R`. -/
theorem step (g : β → α) (u : β) (R : List β) (c : α) (W : List α) (hW : W.head? = some c)
    (hE : edges ((u :: R).map g) = s(g u, c) ::ₘ edges W) :
    ∃ r₁ R₁, Relation.ReflTransGen (RevStep g) (u :: R) (u :: r₁ :: R₁) ∧ g r₁ = c := by
  have hmem : s(g u, c) ∈ edges ((u :: R).map g) := by rw [hE]; exact Multiset.mem_cons_self _ _
  obtain ⟨P, a, b, Q, hL, he⟩ := exists_of_mem_edges_map g hmem
  rcases Sym2.eq_iff.1 he with ⟨hxa, hcb⟩ | ⟨hxb, hca⟩
  swap
  · exact case1 g hL rfl hca.symm hxb.symm
  -- forward orientation: `g a = g u`, `g b = c`
  cases P with
  | nil =>
    simp at hL
    obtain ⟨rfl, rfl⟩ := hL
    exact ⟨b, Q, .refl, hcb.symm⟩
  | cons p P' =>
    have hp : p = u := by simp at hL; exact hL.1.symm
    subst hp
    -- the two parts of the word
    have hw : (p :: R).map g = ((p :: P').map g ++ [g a]) ++ (g b :: Q.map g) := by
      rw [hL]; simp
    have hdec : edges ((p :: R).map g) =
        edges ((p :: P').map g ++ [g a]) + (s(g a, g b) ::ₘ edges (g b :: Q.map g)) := by
      rw [hw, List.append_assoc, List.singleton_append, edges_split, edges_cons_cons]
    have hEW : edges W = edges ((p :: P').map g ++ [g a]) + edges (g b :: Q.map g) := by
      rw [hdec, Multiset.add_cons, he] at hE
      exact (Multiset.cons_inj_right _).1 hE.symm
    -- a common class of the two parts
    have hcommon : ∃ z, z ∈ (p :: P').map g ++ [g a] ∧ z ∈ g b :: Q.map g := by
      by_contra hno
      push Not at hno
      have hcut := cut (S := fun z => z ∈ g b :: Q.map g) (W := W)
        (by intro z hz; rw [hW] at hz; simp at hz; subst hz; rw [hcb]; simp)
        (by
          intro a1 b1 h1
          rw [hEW, Multiset.mem_add] at h1
          rcases h1 with h1 | h1
          · have := mem_of_mem_edges h1
            exact iff_of_false (hno _ this.1) (hno _ this.2)
          · have := mem_of_mem_edges h1
            exact iff_of_true this.1 this.2)
      obtain ⟨y, hy⟩ := mem_edges_cons_of_ne_nil (g p) (P'.map g ++ [g a]) (by simp)
      have hyW : s(g p, y) ∈ edges W := by
        rw [hEW]; exact Multiset.mem_add.2 (Or.inl hy)
      exact hno (g p) (by simp) (hcut _ _ hyW).1
    obtain ⟨z, hzA, hzB⟩ := hcommon
    rw [show (p :: P').map g ++ [g a] = ((p :: P') ++ [a]).map g by simp] at hzA
    change z ∈ (b :: Q).map g at hzB
    obtain ⟨a', ha'mem, ha'⟩ := List.mem_map.1 hzA
    obtain ⟨b', hb'mem, hb'⟩ := List.mem_map.1 hzB
    obtain ⟨P1, P2, hPa⟩ := List.append_of_mem ha'mem
    obtain ⟨Q1, Q2, hbQ⟩ := List.append_of_mem hb'mem
    have hLfull : p :: R = P1 ++ a' :: (P2 ++ Q1 ++ b' :: Q2) := by
      rw [hL]
      have : p :: P' ++ a :: b :: Q = ((p :: P') ++ [a]) ++ (b :: Q) := by simp
      rw [this, hPa, hbQ]; simp
    have hstep : RevStep g (p :: R) (P1 ++ a' :: ((P2 ++ Q1).reverse ++ b' :: Q2)) :=
      ⟨P1, a', P2 ++ Q1, b', Q2, hLfull, by rw [ha', hb'], rfl⟩
    -- an occurrence of the edge traversed towards the start class
    have hocc : ∃ L₂, Relation.ReflTransGen (RevStep g) (p :: R) L₂ ∧
        ∃ P a b Q, L₂ = P ++ a :: b :: Q ∧ g a = c ∧ g b = g p := by
      rcases List.eq_nil_or_concat P2 with rfl | ⟨P2', d, rfl⟩
      · have ha'a : a = a' := by
          have := (List.append_inj' hPa rfl).2; simpa using this
        subst ha'a
        rcases Q1 with _ | ⟨b1, Q1'⟩
        · have hbb : b = b' := by simp at hbQ; exact hbQ.1
          refine ⟨p :: R, .refl, p :: P', a, b, Q, hL, ?_, ?_⟩
          · rw [hcb, hbb, hb', ha']
          · rw [hbb, hb', ← ha', hxa]
        · simp at hbQ
          obtain ⟨rfl, rfl⟩ := hbQ
          refine ⟨_, .single hstep, P1 ++ a :: Q1'.reverse, b, b', Q2, by simp, hcb.symm, ?_⟩
          rw [hb', ← ha', hxa]
      · have h' : (p :: P') ++ [a] = (P1 ++ a' :: P2') ++ [d] := by rw [hPa]; simp
        have had : a = d := by
          have := (List.append_inj' h' rfl).2; simpa using this
        subst had
        rcases Q1 with _ | ⟨b1, Q1'⟩
        · have hbb : b = b' := by simp at hbQ; exact hbQ.1
          refine ⟨_, .single hstep, P1, a', a, P2'.reverse ++ b' :: Q2, by simp, ?_, hxa.symm⟩
          rw [ha', ← hb', ← hbb, hcb]
        · simp at hbQ
          obtain ⟨rfl, rfl⟩ := hbQ
          refine ⟨_, .single hstep, P1 ++ a' :: Q1'.reverse, b, a, P2'.reverse ++ b' :: Q2,
            by simp, hcb.symm, hxa.symm⟩
    obtain ⟨L₂, h2, P₂, a₂, b₂, Q₂, hL₂, ha₂, hb₂⟩ := hocc
    obtain ⟨r₁, R₁, h3, hr₁⟩ := case1 g hL₂ (by rw [rtg_head h2]; rfl) ha₂ hb₂
    exact ⟨r₁, R₁, h2.trans h3, hr₁⟩

theorem trail_aux (g : β → α) (n : ℕ) : ∀ L L' : List β, L.length = n →
    (L.map g).head? = (L'.map g).head? → (L.map g).getLast? = (L'.map g).getLast? →
    edges (L.map g) = edges (L'.map g) →
    ∃ L'', Relation.ReflTransGen (RevStep g) L L'' ∧ L''.map g = L'.map g := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro L L' hn hhead hlast hE
  rcases L with _ | ⟨u, _ | ⟨r, R⟩⟩
  · cases L' with
    | nil => exact ⟨[], .refl, rfl⟩
    | cons => simp at hhead
  · rcases L' with _ | ⟨u', _ | ⟨r', R'⟩⟩
    · simp at hhead
    · simp at hhead
      exact ⟨[u], .refl, by simp [hhead]⟩
    · simp only [List.map_cons, edges_cons_cons] at hE
      exact absurd hE.symm (Multiset.cons_ne_zero)
  · rcases L' with _ | ⟨u', _ | ⟨r', R'⟩⟩
    · simp at hhead
    · simp only [List.map_cons, List.map_nil, edges_single, edges_cons_cons] at hE
      exact absurd hE (Multiset.cons_ne_zero)
    · have hgu : g u = g u' := by simpa using hhead
      have hE' : edges ((u :: r :: R).map g) = s(g u, g r') ::ₘ edges ((r' :: R').map g) := by
        rw [hE, hgu]; rfl
      obtain ⟨r₁, R₁, hrtg, hr₁⟩ := step g u (r :: R) (g r') ((r' :: R').map g) rfl hE'
      have hE1 : edges ((r₁ :: R₁).map g) = edges ((r' :: R').map g) := by
        have := rtg_edges hrtg
        rw [hE'] at this
        simp only [List.map_cons, edges_cons_cons] at this ⊢
        rw [hr₁] at this ⊢
        exact (Multiset.cons_inj_right _).1 this
      have hlen := rtg_length hrtg
      have hlast1 : ((r₁ :: R₁).map g).getLast? = ((r' :: R').map g).getLast? := by
        have h1 := rtg_getLast hrtg
        have h2 : ((u :: r₁ :: R₁).map g).getLast? = ((u :: r :: R).map g).getLast? := by
          rw [List.getLast?_map, List.getLast?_map, h1]
        rw [hlast] at h2
        simpa only [List.map_cons, List.getLast?_cons_cons] using h2
      obtain ⟨L₂, h2, hm⟩ := ih (r₁ :: R₁).length
        (by simp at hlen hn ⊢; omega) (r₁ :: R₁) (r' :: R') rfl
        (by simp [hr₁]) hlast1 hE1
      exact ⟨u :: L₂, hrtg.trans (rtg_cons h2 u), by simp [hm, hgu]⟩

theorem sum_edges_count_aux [DecidableEq α] (i : α) : ∀ w : List α,
    ((edges w).map (mult i)).sum = w.dropLast.count i + w.tail.count i
  | [] => by simp
  | [_] => by simp
  | a :: b :: t => by
    have ih := sum_edges_count_aux i (b :: t)
    rw [edges_cons_cons, Multiset.map_cons, Multiset.sum_cons, ih, mult_mk]
    simp only [List.dropLast_cons_cons, List.tail_cons, List.count_cons, beq_iff_eq]
    split_ifs <;> omega

/-- **The trail claim.** Two words with the same first and last letter and the same edge
multiset are related by reversals of closed subwords; at the level of `L` this means: some
`L''` reachable from `L` by `RevStep`s has the class word of `L'`. -/
theorem trail_claim (g : β → α) (L L' : List β)
    (hhead : (L.map g).head? = (L'.map g).head?)
    (hlast : (L.map g).getLast? = (L'.map g).getLast?)
    (hE : edges (L.map g) = edges (L'.map g)) :
    ∃ L'', Relation.ReflTransGen (RevStep g) L L'' ∧ L''.map g = L'.map g := by
  exact trail_aux g L.length L L' rfl hhead hlast hE

/-- Degree identity: summing, over the edges of a word, the number of endpoints equal to `i`
gives the number of occurrences of `i` in the word without its last letter plus the number in
the word without its first letter. -/
theorem sum_edges_count [DecidableEq α] (w : List α) (i : α) :
    ((edges w).map (mult i)).sum = w.dropLast.count i + w.tail.count i := by
  exact sum_edges_count_aux i w

end Kazazi.Trail
