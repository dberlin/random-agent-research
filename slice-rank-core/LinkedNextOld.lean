module
public import LinkedNextAxes
public import LinkedFirstBase
@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList.Linked.Next
open Classical Finset PrimaryBuild
variable {k : ℕ}
attribute [local instance] axisEq

abbrev three : Finset I := {c,b,a}
abbrev four : Finset I := {d,c,b,a}

def baseIn : ∀ i, Base k i → Old k i
  | (false,none) => Sum.inl
  | (false,some false) => Sum.inl
  | (false,some true) => Sum.inl
  | (true,none) => fun _ => (0 : W k)
  | (true,some false) => id
  | (true,some true) => id

def smallIn : ∀ i, Small k i → Old k i
  | (false,none) => Sum.inr
  | (false,some false) => Sum.inr
  | (false,some true) => Sum.inr
  | (true,none) => fun _ => (0 : W k)
  | (true,some false) => id
  | (true,some true) => id

def oldPoint (x y : U k) (z : V k) (u : W k) : ∀ i, Old k i :=
  tuple (.inl x) (.inl y) (.inl z) u () ()

def oldGood (x : ∀ i, Old k i) :=
  (∃ v : U k, x a = .inl v) ∧ (∃ v : U k, x b = .inl v)

/-- The first link, with neither stars nor markers. Every coordinate point of
its full primary box is spanned, and the separator is normalized on its row. -/
theorem unmarked (F : Type) [Field F] (hk : 2 ≤ k) :
    ∃ (cuts : Fin (7*t k+1) → Cut I) (R : P₁ k → (∀ i, Old k i) → F),
      (∀ j, (cuts j).fixed ⊆ four) ∧ PrimaryOn four F cuts R ∧
      (∀ x y z u, point four F (oldPoint x y z u) ∈ Submodule.span F (Set.range R)) ∧
      ∀ r x, ¬ oldGood x → R r x = 0 := by
  have pos : 0 < t k := Nat.mul_pos (by omega) (by omega)
  let : NeZero (t k+k) := ⟨by omega⟩
  let : NeZero (t k) := ⟨by omega⟩
  obtain ⟨c₀,R,ec,sys,span⟩ := base (Y := Base k) (a := a) (b := b) (c := c)
    F (by intro eq; cases eq) (by intro eq; cases eq) (by intro eq; cases eq) hk (Fintype.card_fin _) (Fintype.card_fin _) (Fintype.card_fin _)
  obtain ⟨c₁,eb,aux⟩ := Linked.pencil (Z := Small k) (a := a) (b := b) (c := c)
    F (by intro eq; cases eq) (by intro eq; cases eq) (by intro eq; cases eq) pos (Fintype.card_fin _) (Fintype.card_fin _) (Fintype.card_fin _)
  have ie : ∀ i ∈ three, Function.Injective (baseIn (k := k) i) := by
    intro i hi; simp only [three,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> exact Sum.inl_injective
  have ia : ∀ i ∈ three, Function.Injective (smallIn (k := k) i) := by
    intro i hi; simp only [three,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> exact Sum.inr_injective
  have sep : ∀ i ∈ three, ∀ y z, baseIn (k := k) i y ≠ smallIn i z := by
    intro i hi; simp only [three,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> intro _ _ eq <;> cases eq
  have same : ∀ i ∉ three, ∀ y z, baseIn (k := k) i y = smallIn i z := by
    rintro ⟨(_|_),(_|(_|_))⟩ hi <;> first | exact fun _ _ => rfl | exact (hi (by simp [three,c,b,a])).elim
  have ne : three.Nonempty := insert_nonempty _ _
  have hd : d ∉ three := by simp [three,d,c,b,a]
  have sub : ({c} : Finset I) ⊆ three := by simp [three]
  have ext : ∃ i, i ∉ insert d three := ⟨o,by simp [three,o,d,c,b,a]⟩
  let letter : W k ↪ Old k d := Function.Embedding.refl _
  have linked := (Linked.step (t := t k) sys aux ec eb ne hd sub ext pos baseIn smallIn
    ie ia sep same letter).1
  have len : 7*t k+1 = (4*(k*k)-1)+(2*t k+1)+1+t k := by unfold t at pos ⊢; omega
  rw [len]
  refine ⟨_,_,Primary.stepCuts_early ec eb (t k) ne hd sub ext,linked,?_,?_⟩
  · intro x y z u
    let p : ∀ i, Base k i := tuple x y z () () ()
    refine span_step ie letter (span p) (z := u) ?_ rfl
    intro i hi; simp only [three,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> rfl
  · intro r x hx
    have bad : ¬ ∀ i ∈ three, x i ∈ Set.range (baseIn i) := by
      intro hit
      obtain ⟨v,hv⟩ := hit a (by simp [three])
      obtain ⟨w,hw⟩ := hit b (by simp [three])
      exact hx ⟨⟨v,hv.symm⟩,⟨w,hw.symm⟩⟩
    exact mul_eq_zero_of_left (ite_eq_right bad) _

#check unmarked
#print axioms unmarked
end SliceCore.Block.Joint.TwoList.Linked.Next
