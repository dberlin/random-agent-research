module
public import PadLayer
public import AffineThreshold

@[expose] public section
namespace PartialComposition.Secret.Linear.RecoveryBound
open Finset LocalRead
open scoped Classical
variable {N : ℕ}

def target : List ℕ → ℕ
  | [] => 0
  | t :: _ => 2*t+23

private theorem syndrome (v : Valid N) (x r : ℕ) (h : x < 2^labels N) :
    (reader N (fun j => halfBit v j x r)).val = x := by
  let s := Fin.ofNat (2^labels N) x
  have e := (selectPattern (reader N) s (v.count s) v.le (Fin.ofNat _ r)).property
  exact (congrArg Fin.val e).trans (Nat.mod_eq_of_lt h)

/-- Only one bit is read per selected address. All sites are fixed in advance. -/
theorem tree (large : 16 ≤ depth N) (l : List ℕ) (fit : Fits N l)
    (chain : l.IsChain (fun t u => 2*u+1 ≤ 3*t)) :
    ∃ S : Finset (Place N l), S.card ≤ fan N ^ l.length ∧ ∀ a b : Choices N l,
      (∀ j ∈ S, (keyAt (valid large) l a j).testBit (target l) =
        (keyAt (valid large) l b j).testBit (target l)) → colorAt N l a = colorAt N l b := by
  induction l with
  | nil =>
    refine ⟨{()}, (card_singleton ()).le.trans (pow_zero _).symm.le, ?_⟩
    intro a b agree
    have h := agree () (mem_singleton_self _)
    change Bool at a b
    change a.toNat.testBit 0 = b.toNat.testBit 0 at h
    cases a <;> cases b <;> first | rfl | exact False.elim (Bool.false_ne_true h) |
      exact False.elim (Bool.false_ne_true h.symm)
  | cons t l ih =>
    obtain ⟨S, size, prev⟩ := ih fit.tail.1 chain.tail
    obtain ⟨J, bound, read⟩ := layer large (target l)
    refine ⟨S ×ˢ J, ?_, ?_⟩
    · exact (card_product S J).le.trans ((Nat.mul_le_mul size bound).trans (pow_succ _ _).symm.le)
    intro a b agree
    apply prev a.1 b.1
    intro p hp
    let v := valid large
    let pattern (c : Choices N (t :: l)) := fun j => halfBit v j (keyAt v l c.1 p) (c.2 p).2.1.val
    have eq (c : Choices N (t :: l)) : (reader N (pattern c)).val = keyAt v l c.1 p :=
      syndrome v _ _ ((key_lt v l c.1 p).trans (label_room large fit.tail.1 chain.tail))
    have small (c : Choices N (t :: l)) : (reader N (pattern c)).val < N^6 := by
      rw [eq]; exact (key_lt v l c.1 p).trans_le (input_bound large fit.tail.1 chain.tail)
    rw [← eq a, ← eq b]
    refine read _ _ (small a) (small b) ?_
    intro j hj
    exact (child v a p j).symm.trans ((agree (p,j) (mem_product.mpr ⟨hp,hj⟩)).trans (child v b p j))

theorem upper (large : 16 ≤ depth N) : Recovers large (fan N ^ (plan N).length) := by
  obtain ⟨_,_,_,_,chain,total,_⟩ := plan_spec large
  obtain ⟨S,bound,sound⟩ := tree large (plan N) total.le chain
  let e := position N (plan N)
  refine ⟨S.map e.symm.toEmbedding, (card_map _).le.trans bound, ?_⟩
  apply affine_zero_leaf_predictor _ _ _ (record_affine large)
  intro x agree
  let z : Input N := fun _ => false
  refine (record_color large x).symm.trans (Eq.trans ?_ (record_color large z))
  apply sound (unpack N (plan N) (bitIndex N (plan N) x))
    (unpack N (plan N) (bitIndex N (plan N) z))
  intro p hp
  have val (y : Input N) : record large y (e.symm p) = keyAt (valid large) (plan N)
      (unpack N (plan N) (bitIndex N (plan N) y)) p := by
    have h := (materialize_spec (valid large) (plan N)
      (unpack N (plan N) (bitIndex N (plan N) y))).2 (e.symm p)
    rw [show position N (plan N) (e.symm p) = p from e.apply_symm_apply p] at h
    exact h
  rw [← val x, ← val z]
  exact congrArg (fun n : ℕ => n.testBit (target (plan N)))
    (agree (e.symm p) (mem_map.mpr ⟨p,hp,rfl⟩))

theorem fraction (large : 16 ≤ depth N) :
    11^(plan N).length * fan N ^ (plan N).length ≤
      7^(plan N).length * groups N ^ (plan N).length := by
  have big := (group_bound large).2.1
  rw [← mul_pow, ← mul_pow]
  exact Nat.pow_le_pow_left (by unfold fan; omega) _

#check tree
#print axioms tree
#check upper
#print axioms upper
#check fraction
#print axioms fraction
end PartialComposition.Secret.Linear.RecoveryBound
