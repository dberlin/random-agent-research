module
public import SignalSlot

@[expose] public section
namespace PartialComposition.Secret.Linear.Signal
open LocalRead Finset
open scoped Classical
variable {N : ℕ}

/-- `S` reads one bit per site. If expanding again, the complete addresses
    at `C` suffice to learn every slot needed at `S`. -/
structure Cover (v : Valid N) (l : List ℕ) (S C : Finset (Place N l)) : Prop where
  read : ∀ a b : Choices N l, (∀ p ∈ S, bit v l a p = bit v l b p) → colorAt N l a = colorAt N l b
  share : ∀ a b : Choices N l, (∀ p ∈ C, keyAt v l a p = keyAt v l b p) →
    ∀ p ∈ S, slot N l a p = slot N l b p
  sub : C ⊆ S
  cheap : C.card * groups N ≤ S.card * 4

theorem cover (large : 16 ≤ depth N) (v : Valid N) (l : List ℕ) (fit : Fits N l)
    (chain : l.IsChain (fun t u => 2*u+1 ≤ 3*t)) :
    ∃ S C, Cover v l S C ∧ S.card ≤ cost v 4 l := by
  induction l with
  | nil =>
    refine ⟨{()}, ∅, ⟨?_,fun _ _ _ _ _ => rfl,empty_subset _,?_⟩,(card_singleton ()).le⟩
    · intro a b eq
      have h := eq () (mem_singleton_self _)
      change Bool at a b
      change a.toNat.testBit 0 = b.toNat.testBit 0 at h
      cases a <;> cases b <;> first | rfl | exact False.elim (Bool.false_ne_true h) |
        exact False.elim (Bool.false_ne_true h.symm)
    · rw [card_empty, zero_mul]; exact Nat.zero_le _
  | cons t l ih =>
    obtain ⟨S,C,H,bound⟩ := ih fit.tail.1 chain.tail
    have room := label_room large fit.tail.1 chain.tail
    obtain ⟨J, size, stop⟩ := optimum v l room
    have q := quarter large v l (origin N l) J (stop _)
    have k := (group_bound large).2.1
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < J.card by omega)
    let U := (S ×ˢ J) ∪ (C ×ˢ (univ : Finset (Group N)))
    let R := S ×ˢ ({i} : Finset (Group N))
    have base : S ×ˢ J ⊆ U := subset_union_left
    have extra : C ×ˢ (univ : Finset (Group N)) ⊆ U := subset_union_right
    have old (p : Place N l) (hp : p ∈ S) : (p,i) ∈ R := mem_product.mpr ⟨hp,mem_singleton_self _⟩
    have parent (p : Place N l) (j : Group N) (hp : (p,j) ∈ U) : p ∈ S := by
      rcases mem_union.mp hp with h | h
      · exact (mem_product.mp h).1
      · exact H.sub (mem_product.mp h).1
    refine ⟨U,R,⟨?_,?_,?_,?_⟩,?_⟩
    · intro a b eq
      have shared := H.share a.1 b.1 (fun p hp => all_children v room a b p (fun j =>
        eq (p,j) (extra (mem_product.mpr ⟨hp,mem_univ _⟩))))
      exact H.read a.1 b.1 fun p hp => selected v a b p J (stop p) (shared p hp)
        (fun j hj => eq (p,j) (base (mem_product.mpr ⟨hp,hj⟩)))
    · rintro a b eq ⟨p,j⟩ hp
      exact slot_eq v a b p i j (eq (p,i) (old p (parent p j hp)))
    · rintro ⟨p,j⟩ hp
      obtain ⟨hp,hj⟩ := mem_product.mp hp
      exact base (mem_product.mpr ⟨hp,(mem_singleton.mp hj).symm ▸ hi⟩)
    · have r : R.card = S.card := by unfold R; rw [card_product, card_singleton, mul_one]
      change R.card * groups N ≤ U.card * 4
      rw [r]
      calc
        _ ≤ S.card * (4 * J.card) := Nat.mul_le_mul_left _ q
        _ = (S ×ˢ J).card * 4 := by rw [card_product]; ring
        _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card base)
    · change U.card ≤ cost v 4 l * (price v l + 4)
      refine (card_union_le _ _).trans ?_
      rw [card_product, card_product, card_univ, Fintype.card_fin, size]
      exact (Nat.add_le_add_left H.cheap _).trans
        (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_right _ bound)

#check cover
#print axioms cover
end PartialComposition.Secret.Linear.Signal
