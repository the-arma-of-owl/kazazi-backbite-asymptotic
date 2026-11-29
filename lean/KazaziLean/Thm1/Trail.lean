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

/-- **The trail claim.** Two words with the same first and last letter and the same edge
multiset are related by reversals of closed subwords; at the level of `L` this means: some
`L''` reachable from `L` by `RevStep`s has the class word of `L'`. -/
theorem trail_claim (g : β → α) (L L' : List β)
    (hhead : (L.map g).head? = (L'.map g).head?)
    (hlast : (L.map g).getLast? = (L'.map g).getLast?)
    (hE : edges (L.map g) = edges (L'.map g)) :
    ∃ L'', Relation.ReflTransGen (RevStep g) L L'' ∧ L''.map g = L'.map g := by
  sorry

/-- Degree identity: summing, over the edges of a word, the number of endpoints equal to `i`
gives the number of occurrences of `i` in the word without its last letter plus the number in
the word without its first letter. -/
theorem sum_edges_count [DecidableEq α] (w : List α) (i : α) :
    ((edges w).map (mult i)).sum = w.dropLast.count i + w.tail.count i := by
  sorry

end Kazazi.Trail
