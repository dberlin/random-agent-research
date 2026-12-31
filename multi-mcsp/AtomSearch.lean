module

public import AtomPrime

@[expose] public section
noncomputable section
namespace Multi.UnorderedGap.Atoms
open Exec Classical
variable {X : Type} {Γ : X → Env} {v m b a : X → ℕ}

/-- Count initial failures through the last unsuccessful index. A test
    at every candidate is inside the compiled expression. -/
lemma first_code (hb : N Γ b) (p : X → ℕ → Prop)
    (test : P (ext Γ b) (fun y => p y.1 y.2.val))
    (le : ∀ x, a x ≤ b x) (hit : ∀ x, p x (a x))
    (first : ∀ x i, p x i → a x ≤ i) : N Γ a := by
  let bad := fun x (j : Fin (b x)) => ∀ i : Fin (b x), i.val ≤ j.val → ¬p x i.val
  let c := fun y : Σ x, Fin (b x) => b y.1
  let flip := fun y : Σ y : Σ x, Fin (b x), Fin (c y) => (⟨y.1.1,y.2⟩ : Σ x, Fin (b x))
  have lifted : P (ext (ext Γ b) c) (fun y => p y.1.1 y.2.val) := by
    obtain ⟨e,he⟩ := test
    refine ⟨.swap (.drop e),fun y => ?_⟩
    change e.eval (fun j => ext (ext Γ b) c y (Equiv.swap 0 1 (j+1))) = _
    have eq : (fun j => ext (ext Γ b) c y (Equiv.swap 0 1 (j+1))) = ext Γ b (flip y) := by
      funext j
      cases j with
      | zero => simp [ext,flip,push]
      | succ j => rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]; rfl
    rw [eq]; exact he (flip y)
  have allBad := (hb.up b).all (fun y i => i.val ≤ y.2.val → ¬ p y.1 i.val)
    (((N.idx (ext Γ b) c).le ((N.idx Γ b).up c)).imp lifted.not)
  refine (hb.count bad allBad).congr fun x => ?_
  trans (Finset.univ.filter fun j : Fin (b x) => j.val < a x).card
  · apply congrArg Finset.card
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,bad]
    constructor
    · intro h
      by_contra! no
      exact h ⟨a x,no.trans_lt j.isLt⟩ no (hit x)
    · intro lt i lo yes
      exact (first x i.val yes).not_gt (lo.trans_lt lt)
  rw [Fin.card_filter_val_lt]
  have := le x
  omega

lemma modulus_code (hv : N Γ v) (hm : N Γ m) : N Γ (fun x => modulus (v x) (m x)) := by
  let u := fun x => floorPrime (v x) (m x)
  let b := fun x => 2*u x
  have floor : N Γ u := floor_code hv hm
  have i := N.idx Γ b
  exact first_code ((N.const 2).mul floor) (fun x j => u x < j ∧ j.Prime)
    (((floor.up b).lt i).and (prime_code i)) (fun _ => (modulus_spec _ _).2.2.1)
    (fun _ => ⟨(modulus_spec _ _).1,(modulus_spec _ _).2.1⟩)
    (fun _ j h => (modulus_spec _ _).2.2.2 j h.1 h.2)

end Multi.UnorderedGap.Atoms
