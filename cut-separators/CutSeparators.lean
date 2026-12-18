module
public import Separator
public import HullBound

@[expose] public section
namespace CutSeparators

/-- The number of strict winners of a binary affine model in the plane is
    singly exponential in the maximum number of pins along a separator branch. -/
theorem winner_bound {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]
    {adj : V → V → Prop} {d : ℕ} (hd : Separator adj Finset.univ d)
    (M : Model V) (hs : M.Supported adj) (x : I → V → Bool) (q : I → Point)
    (hx : Function.Injective x) (hw : ∀ i, M.Wins (x i) (q i)) :
    Fintype.card I ≤ (Fintype.card V * 4^d + 1)^32 := by
  obtain ⟨e, he, hc, hi⟩ := separator_winners hd M hs x q hx hw
  apply (Expr.pick_bound e q hi).trans
  apply Nat.pow_le_pow_left
  apply Nat.add_le_add_right
  rw [show (4:ℕ) = 2*2 by decide, mul_pow, ← Nat.mul_assoc]
  exact Nat.mul_le_mul hc (Nat.pow_le_pow_right (by decide) he)

#print axioms winner_bound
end CutSeparators
