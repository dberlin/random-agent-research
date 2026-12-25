module
public import RouteDigit

@[expose] public section
namespace PartialComposition.Secret.Linear.Signal
open Finset LocalRead
open scoped Classical
noncomputable section
variable {N : ℕ}

/-- Only the difference of two zero-slot histories is used. It acts on
    every choice, without changing any of that choice's shared slots. -/
theorem translate_live (v : Valid N) (l : List ℕ) {b c : Bool} {g h : Place N l → Bool}
    (hg : Live v l b g) (hh : Live v l c h) (a z : Place N l → ℕ) :
    ∃ e : Equiv.Perm (Choices N l), ∀ x,
      colorAt N l (e x) = (colorAt N l x ^^ b ^^ c) ∧ (Fixed N l (e x) ↔ Fixed N l x) ∧
      ∀ p, keyAt v l (e x) p = keyAt v l x p ^^^ node N l p (g p) 0 (a p) ^^^
        node N l p (h p) 0 (z p) := by
  induction l with
  | nil =>
    let f (x : Bool) := x ^^ b ^^ c
    have inv : Function.Involutive f := by intro x; unfold f; cases x <;> cases b <;> cases c <;> rfl
    refine ⟨(⟨f,f,inv,inv⟩ : Equiv.Perm Bool), fun x => ⟨rfl,Iff.rfl,fun p => ?_⟩⟩
    rw [hg p,hh p]
    change (x ^^ b ^^ c).toNat = x.toNat ^^^ b.toNat ^^^ c.toNat
    cases x <;> cases b <;> cases c <;> rfl
  | cons t l ih =>
    obtain ⟨g',lg,ng⟩ := hg
    obtain ⟨h',lh,nh⟩ := hh
    simp only [Next] at ng nh
    choose y r gy using ng
    choose w s hw using nh
    obtain ⟨e,he⟩ := ih lg lh y w
    choose f hf using fun p : Place N l => translate_digit (t:=t) v (r p) (s p)
      (fun j => a (p,j)) (fun j => z (p,j))
    let step := Equiv.piCongrRight fun p : Place N l =>
      Equiv.prodCongr (Equiv.refl (Fin (weight (bits N) l))) (f p)
    refine ⟨Equiv.prodCongr e step, ?_⟩
    rintro ⟨x,d⟩
    refine ⟨(he x).1, and_congr (he x).2.1 Iff.rfl, ?_⟩
    rintro ⟨p,j⟩
    refine (assemble_eq v j (keyAt v l (e x) p) ((d p).1, f p (d p).2)).symm.trans ?_
    refine Eq.trans ?_ (congrArg (fun n => n ^^^ node N (t::l) (p,j) (g (p,j)) 0 (a (p,j)) ^^^
      node N (t::l) (p,j) (h (p,j)) 0 (z (p,j))) (assemble_eq v j (keyAt v l x p) (d p)))
    rw [(he x).2.2 p,gy p j,hw p j]
    exact hf p l j _ _ _ _ _

/-- A collision on the zero-slot model flips the color while fixing the
    requested full addresses on all routed terms. -/
theorem routed_swap (large : 16 ≤ depth N) (S : Finset (Place N (plan N)))
    (small : S.card < cost (valid large) 0 (plan N)) :
    ∃ e : Equiv.Perm (Choices N (plan N)), ∀ x,
      colorAt N (plan N) (e x) = Bool.not (colorAt N (plan N) x) ∧
      (∀ p ∈ S, keyAt (valid large) (plan N) (e x) p = keyAt (valid large) (plan N) x p) ∧
      (Fixed N (plan N) (e x) ↔ Fixed N (plan N) x) := by
  obtain ⟨_,_,_,_,chain,total,_⟩ := plan_spec large
  have bad : ¬ Reads (valid large) (plan N) S := fun read =>
    small.not_ge ((fixed large (plan N) total.le chain).2 S read)
  unfold Reads at bad
  push Not at bad
  obtain ⟨b,c,g,h,hg,hh,agree,ne⟩ := bad
  obtain ⟨e,he⟩ := translate_live (valid large) (plan N) hg hh (fun _ => 0) (fun _ => 0)
  refine ⟨e,fun x => ⟨(he x).1.trans ?_,fun p hp => ?_,(he x).2.1⟩⟩
  · revert ne; generalize colorAt N (plan N) x = u
    cases u <;> cases b <;> cases c <;> decide
  · rw [(he x).2.2 p,agree p hp,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]

#check translate_live
#print axioms translate_live
#check routed_swap
#print axioms routed_swap
end
end PartialComposition.Secret.Linear.Signal
