module

public import BasisSyndrome

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.RowBasis.Rows
open LocalRead Signal ParityPrice RecoveryBound Finset
open scoped Classical
variable {N : ℕ} {v : Valid N} (R : Rows v)

/-- Exactly the old mixed-radix digits and address layout. Only the
    syndrome supplied to the directory at each occurrence changes. -/
def key : (l : List ℕ) → Choices N l → Place N l → ℕ
  | [], c, _ => Bool.toNat c
  | t::l, c, p =>
    let a := c.2 p.1
    assemble v t l p.2 (R.restore (key l c.1 p.1)) a.1.val a.2.1.val (a.2.2 p.2).val

lemma key_lt (l : List ℕ) (c : Choices N l) (p : Place N l) : R.key l c p < inputs N l := by
  cases l with
  | nil => exact Bool.toNat_lt _
  | cons t l => exact node_lt (t::l) p _ _ _

lemma key_bit (t : ℕ) (l : List ℕ) (c : Choices N (t::l)) (p : Place N l) (j : Group N) :
    (R.key (t::l) c (p,j)).testBit (target (t::l)) =
      halfBit v j (R.restore (R.key l c.1 p)) (c.2 p).2.1.val := by
  exact node_bit (t::l) (p,j) _ (c.2 p).1.val ((c.2 p).2.2 j).val

/-- A linear decoder using just the signal bit at each selected place. -/
theorem tree (large : 16 ≤ depth N) (l : List ℕ) (fit : Fits N l)
    (chain : l.IsChain (fun t u => 2*u+1 ≤ 3*t)) :
    ∃ (S : Finset (Place N l)) (f : (Place N l → Bool) → Bool), S.card = cost v 0 l ∧
      (∀ x y, (∀ p ∈ S, x p = y p) → f x = f y) ∧
      (∀ x y, f (fun p => x p ^^ y p) = (f x ^^ f y)) ∧
      ∀ c, f (fun p => (R.key l c p).testBit (target l)) = colorAt N l c := by
  induction l with
  | nil =>
    refine ⟨{()},fun x => x (),card_singleton _,fun _ _ h => h _ (mem_singleton_self _),
      fun _ _ => rfl,?_⟩
    intro c
    change Bool at c
    change c.toNat.testBit 0 = c
    cases c <;> decide
  | cons t l ih =>
    obtain ⟨S,f,size,uses,add,reads⟩ := ih fit.tail.1 chain.tail
    have room := label_room large fit.tail.1 chain.tail
    let i : Fin (labels N) := ⟨target l,index_lt room⟩
    let J := active N (R.row i)
    let back := fun (x : Place N (t::l) → Bool) (p : Place N l) =>
      (R.syndrome (fun j => x (p,j))).val.testBit (target l)
    refine ⟨S ×ˢ J,fun x => f (back x),?_,?_,?_,?_⟩
    · refine (Finset.card_product S J).trans ?_
      rw [size,cost,Nat.add_zero,show J.card = price v l from R.minimum l room]
    · intro x y h
      apply uses
      exact fun p hp => R.signal i (fun j => x (p,j)) (fun j => y (p,j))
        fun j hj => h (p,j) (mem_product.mpr ⟨hp,hj⟩)
    · intro x y
      refine Eq.trans (congrArg f ?_) (add (back x) (back y))
      funext p
      exact (congrArg (fun n : ℕ => n.testBit (target l))
        (R.hom (fun j => x (p,j)) (fun j => y (p,j)))).trans (Nat.testBit_xor _ _ _)
    · intro c
      refine Eq.trans (congrArg f ?_) (reads c.1)
      funext p
      simp only [back,R.key_bit,R.read_pattern ((R.key_lt l c.1 p).trans room)]

end PartialComposition.Secret.Linear.RowBasis.Rows
