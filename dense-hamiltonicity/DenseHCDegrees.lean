module

public import DenseHCSearch
public import DenseHCUniform

@[expose] public section

namespace DenseHC
open Sum
variable {A V S T B D : Type}

theorem stable_parts {r : (A → Bool) → S ⊕ T → Prop}
    (hl : Stable (fun x s => r x (inl s))) (hr : Stable (fun x t => r x (inr t))) :
    Stable r := by
  have eq : r = fun x => Sum.elim (fun s => r x (inl s)) (fun t => r x (inr t)) := by
    funext x v
    cases v <;> rfl
  exact eq.symm ▸ hl.sum hr

structure Balanced (g : (A → Bool) → S → B → Prop) : Prop where
  literal : ∀ s b, LocalBit (fun x => g x s b)
  row : ∀ s, Stable (fun x b => g x s b)
  col : ∀ b, Stable (fun x s => g x s b)

namespace Balanced

variable {g : (A → Bool) → S → B → Prop} {h : (A → Bool) → T → D → Prop}

theorem const (r : S → B → Prop) : Balanced (A := A) (fun _ => r) :=
  ⟨fun _ _ => local_const _, fun _ => stable_const _, fun _ => stable_const _⟩

theorem parallel (hg : Balanced g) (hh : Balanced h) :
    Balanced (fun x => beside (g x) (h x)) := by
  constructor
  · rintro (s|t) (b|d)
    · exact hg.literal s b
    · exact local_const False
    · exact local_const False
    · exact hh.literal t d
  · rintro (s|t)
    · exact stable_parts (hg.row s) (stable_const (fun _ => False))
    · exact stable_parts (stable_const (fun _ => False)) (hh.row t)
  · rintro (b|d)
    · exact stable_parts (hg.col b) (stable_const (fun _ => False))
    · exact stable_parts (stable_const (fun _ => False)) (hh.col d)

theorem uniform (hg : Balanced g) {next : S → S} (hn : ∀ s, next s ≠ s)
    (back : S → B → Prop) : Uniform (fun x => slots next (g x) back) := by
  constructor
  · rintro x (s|b)
    · exact fun he => hn s (Eq.symm he)
    · exact id
  · rintro (s|b) (t|d)
    · exact local_const _
    · exact hg.literal s d
    · exact local_const _
    · exact local_const False
  · rintro (s|b)
    · exact stable_parts (stable_const (fun t => t = next s)) (hg.row s)
    · exact stable_parts (stable_const (fun t => ∃ s, back s b ∧ t = next s))
        (stable_const (fun _ => False))
  · rintro (t|d)
    · exact stable_parts (stable_const (fun s => t = next s))
        (stable_const (fun b => ∃ s, back s b ∧ t = next s))
    · exact stable_parts (hg.col d) (stable_const (fun _ => False))

end Balanced

namespace Packing
variable {I U : Type} (p : Packing I B U)

noncomputable def flip (t : U → Prop) : U × Bool ≃ U × Bool := by
  classical
  let f : U × Bool → U × Bool := fun v => (v.1, if t v.1 then !v.2 else v.2)
  have inv : Function.Involutive f := by
    rintro ⟨v,e⟩
    by_cases h : t v <;> simp [f,h]
  exact ⟨f,f,inv,inv⟩

theorem flip_eq (t : U → Prop) (v : U) (e : Bool) [Decidable (t v)] :
    flip t (v,e) = (v,if t v then !e else e) := by
  by_cases h : t v <;> simp [flip,h]

theorem not_fixed (u v : U × Bool) : ¬∀ y, p.data y u v := by
  intro h
  obtain ⟨i,k,hl,hr,he⟩ := h (fun _ => !(u.2 ^^ v.2))
  simp at he

theorem balanced [Nonempty (I × B)] : Balanced p.data := by
  classical
  constructor
  · exact fun u v => Or.inr (p.data_literal u v)
  · rintro ⟨u,d⟩ x
    let t := fun v => p.data x (u,false) (v,true)
    refine ⟨flip t, ?_, fun v h => False.elim (p.not_fixed _ v h)⟩
    rintro ⟨v,e⟩
    rw [flip_eq]
    by_cases hs : p.support u v
    · obtain ⟨i,h,rfl,rfl⟩ := hs
      cases d <;> cases e <;> cases hx : x (i,h) <;> simp [t,p.at_pair,hx]
    · exact iff_of_false (fun h => hs (p.data_support h)) (fun h => hs (p.data_support h))
  · rintro ⟨v,e⟩ x
    let t := fun u => p.data x (u,false) (v,true)
    refine ⟨flip t, ?_, fun u h => False.elim (p.not_fixed u _ h)⟩
    rintro ⟨u,d⟩
    rw [flip_eq]
    by_cases hs : p.support u v
    · obtain ⟨i,h,rfl,rfl⟩ := hs
      cases d <;> cases e <;> cases hx : x (i,h) <;> simp [t,p.at_pair,hx]
    · exact iff_of_false (fun h => hs (p.data_support h)) (fun h => hs (p.data_support h))

theorem enter_balanced [Nonempty (I × B)] : Balanced p.enter := by
  constructor
  · rintro (u|u) v
    · exact p.balanced.literal u v
    · exact local_const _
  · rintro (u|u)
    · exact p.balanced.row u
    · exact stable_const (fun v => u = v)
  · intro v
    exact stable_parts (p.balanced.col v) (stable_const (fun u => u = v))

theorem search_uniform [Nonempty (I × B)] {next : Side U ⊕ Side U → Side U ⊕ Side U}
    (hn : ∀ s, next s ≠ s) : Uniform (p.searchGraph next) :=
  (p.enter_balanced.parallel p.enter_balanced).uniform hn _

end Packing
end DenseHC
