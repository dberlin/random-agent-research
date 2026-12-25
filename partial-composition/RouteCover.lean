module
public import SignalSlot
public import FixedSlots

@[expose] public section
namespace PartialComposition.Secret.Linear.Signal
open Finset LocalRead

private theorem fixed_slot {N : ℕ} (l : List ℕ) (a b : Choices N l)
    (ha : Fixed N l a) (hb : Fixed N l b) (p : Place N l) :
    slot N l a p = slot N l b p := by
  cases l with
  | nil => rfl
  | cons t l =>
    rw [Fixed] at ha hb
    exact congrArg Fin.val ((ha.2 p.1).trans (hb.2 p.1).symm)

/-- Fixed routing makes each optimal set of child bits sufficient without a slot read. -/
theorem routed_reads {N : ℕ} (large : 16 ≤ depth N) (l : List ℕ) (fit : Fits N l)
    (chain : l.IsChain (fun x y => 2*y+1 ≤ 3*x)) :
    ∃ S : Finset (Place N l), S.card = cost (valid large) 0 l ∧
      ∀ a b : Choices N l, Fixed N l a → Fixed N l b →
        (∀ p ∈ S, bit (valid large) l a p = bit (valid large) l b p) →
        colorAt N l a = colorAt N l b := by
  induction l with
  | nil =>
    refine ⟨{()}, card_singleton _, ?_⟩
    intro a b _ _ agree
    have eq := agree () (mem_singleton_self _)
    change Bool at a b
    change a.toNat.testBit 0 = b.toNat.testBit 0 at eq
    change a = b
    revert eq
    cases a <;> cases b <;> decide
  | cons t l ih =>
    obtain ⟨S, size, read⟩ := ih fit.tail.1 chain.tail
    obtain ⟨J, count, stop⟩ := optimum (valid large) l (label_room large fit.tail.1 chain.tail)
    refine ⟨S ×ˢ J, ?_, ?_⟩
    · exact (card_product S J).trans (congrArg₂ Nat.mul size count)
    intro a b ha hb agree
    rw [Fixed] at ha hb
    apply read a.1 b.1 ha.1 hb.1
    intro p hp
    exact selected (valid large) a b p J (stop p) (fixed_slot l a.1 b.1 ha.1 hb.1 p)
      (fun j hj => agree (p,j) (mem_product.mpr ⟨hp,hj⟩))

theorem routed_cost_pos {N : ℕ} (large : 16 ≤ depth N) (l : List ℕ) (fit : Fits N l)
    (chain : l.IsChain (fun x y => 2*y+1 ≤ 3*x)) : 0 < cost (valid large) 0 l := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons t l ih =>
    obtain ⟨J, count, stop⟩ := optimum (valid large) l (label_room large fit.tail.1 chain.tail)
    have bound := quarter large (valid large) l (origin N l) J (stop _)
    have lower := (group_bound large).2.1
    rw [cost]
    exact Nat.mul_pos (ih fit.tail.1 chain.tail) (by omega)

#check routed_reads
#print axioms routed_reads
#check routed_cost_pos
#print axioms routed_cost_pos
end PartialComposition.Secret.Linear.Signal
