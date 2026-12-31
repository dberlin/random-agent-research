module

public import DenseHCFactor

@[expose] public section

namespace DenseHC.Factor
open Finset
open scoped Classical

variable {V U : Type}

noncomputable def ind (p : Prop) : ℝ := if p then 1 else 0

theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split <;> simp

theorem ind_le_one (p : Prop) : ind p ≤ 1 := by unfold ind; split <;> simp

theorem ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases hp : p
  · simp [ind, hp, h hp]
  · simpa [ind, hp] using ind_nonneg q

theorem size_nat (X : V → Prop) : size X = (Nat.card {i // X i} : ℝ) := rfl

theorem size_eq {X Y : V → Prop} (h : ∀ i, X i ↔ Y i) : size X = size Y := by
  rw [show X = Y from funext fun i => propext (h i)]

theorem size_le_inj [Finite V] {X : U → Prop} {Y : V → Prop} (f : U → V)
    (h : ∀ i, X i → Y (f i)) (inj : Set.InjOn f {i | X i}) : size X ≤ size Y := by
  let g : Subtype X → Subtype Y := fun x => ⟨f x, h x x.2⟩
  have hg : Function.Injective g := fun a b he => Subtype.ext (inj a.2 b.2 (congrArg Subtype.val he))
  exact Nat.cast_le.mpr (Nat.card_le_card_of_injective g hg)

theorem size_mono [Finite V] {X Y : V → Prop} (h : ∀ i, X i → Y i) : size X ≤ size Y :=
  size_le_inj id h (Function.injective_id.injOn)

theorem size_all (V : Type) : size (fun _ : V => True) = Nat.card V := by
  let e : {x : V // True} ≃ V := ⟨Subtype.val, fun i => ⟨i,trivial⟩, fun _ => rfl, fun _ => rfl⟩
  rw [size_nat, Nat.card_congr e]

theorem size_le [Finite V] (X : V → Prop) : size X ≤ Nat.card V :=
  (size_mono (X := X) (Y := fun _ => True) fun _ _ => trivial).trans_eq (size_all V)

theorem size_nonneg (X : V → Prop) : 0 ≤ size X := Nat.cast_nonneg _

theorem size_sum [Fintype V] (X : V → Prop) : size X = ∑ i, ind (X i) := by
  simp [size, Nat.card_eq_fintype_card, Fintype.card_subtype, ind]

theorem size_union_le [Fintype V] {X Y Z : V → Prop}
    (h : ∀ i, X i → Y i ∨ Z i) : size X ≤ size Y + size Z := by
  rw [size_sum, size_sum, size_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases hi : X i
  · rcases h i hi with hy|hz
    · exact (ind_mono fun _ => hy).trans (le_add_of_nonneg_right (ind_nonneg _))
    · exact (ind_mono fun _ => hz).trans (le_add_of_nonneg_left (ind_nonneg _))
  · rw [ind, ite_eq_right hi]
    exact add_nonneg (ind_nonneg _) (ind_nonneg _)

theorem size_partition [Fintype V] (X Y : V → Prop) :
    size (fun i => X i ∧ Y i) + size (fun i => X i ∧ ¬ Y i) = size X := by
  rw [size_sum, size_sum, size_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : Y i <;> simp [ind, hi]

theorem size_single [Fintype V] (a : V) : size (fun i => i = a) = 1 := by
  rw [size_sum]; simp [ind]

theorem size_delete [Fintype V] (X : V → Prop) (a : V) :
    size X - 1 ≤ size (fun i => i ≠ a ∧ X i) := by
  rw [sub_le_iff_le_add, ← size_single a]
  exact size_union_le fun i hi => or_iff_not_imp_right.mpr fun h => ⟨h,hi⟩

/-- Transport a count across an injective map, using the image predicate. -/
theorem size_image {f : U → V} (inj : Function.Injective f) (S : U → Prop) :
    size (fun v => ∃ u, S u ∧ f u = v) = size S := by
  let g : Subtype S → {v // ∃ u, S u ∧ f u = v} := fun u => ⟨f u, u, u.2, rfl⟩
  have hg : Function.Bijective g := by
    constructor
    · exact fun _ _ he => Subtype.ext (inj (congrArg Subtype.val he))
    · rintro ⟨_,u,hu,rfl⟩
      exact ⟨⟨u,hu⟩,rfl⟩
  rw [size_nat, size_nat, Nat.card_congr (Equiv.ofBijective g hg)]

theorem size_pull {f : U → V} (inj : Function.Injective f) (S : U → Prop) (P : V → Prop) :
    size (fun v => (∃ u, S u ∧ f u = v) ∧ P v) = size (fun i => S i ∧ P (f i)) := by
  rw [← size_image inj (fun i => S i ∧ P (f i))]
  apply size_eq
  intro v
  constructor
  · rintro ⟨⟨u,hu,rfl⟩,hp⟩; exact ⟨u, ⟨hu,hp⟩, rfl⟩
  · rintro ⟨u,⟨hu,hp⟩,rfl⟩; exact ⟨⟨u,hu,rfl⟩,hp⟩

end DenseHC.Factor
