module

public import PivotSchedule

/-! The graph restrictions in Theorem 32. Use the original alphabet for
restoration, but choose pivots on the smaller alphabets of the colour boxes. -/

@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.PivotSchedule
open Classical Finset

variable {I L : Type*} {X : I → Type*} [Fintype I]
  {R : I → I → Prop} {label : ∀ i, X i → L}
  {C P Y : ∀ i, Finset (X i)}

def Admissible (R : I → I → Prop) (label : ∀ i, X i → L) (C : ∀ i, Finset (X i)) : Prop :=
  ∀ i, ∀ x ∈ C i, Available R label univ C i x

theorem Admissible.join (symm : ∀ {i j}, R i j → R j i)
    (hc : Admissible R label C) (hp : Admissible R label P)
    (cross : ∀ i, ∀ x ∈ P i, Available R label univ C i x) :
    Admissible R label (fun i => C i ∪ P i) := by
  intro i x hx j _ h z hz
  rcases mem_union.mp hx with a | a <;> rcases mem_union.mp hz with b | b
  · exact hc i x a j (mem_univ _) h z b
  · exact Ne.symm (cross j z b i (mem_univ _) (symm h) x a)
  · exact cross i x a j (mem_univ _) h z b
  · exact hp i x a j (mem_univ _) h z b

variable [∀ i, Fintype (X i)]

def side (R : I → I → Prop) (label : ∀ i, X i → L) (C : ∀ i, Finset (X i)) (i : I) :=
  univ.filter (Available R label univ C i)

theorem colour_box (symm : ∀ {i j}, R i j → R j i) (hc : Admissible R label C)
    (U : Finset I) (indep : ∀ i ∈ U, ∀ j ∈ U, ¬ R i j) :
    Admissible R label (fun i => if i ∈ U then side R label C i else C i) := by
  intro i x hx j _ h z hz
  by_cases hi : i ∈ U
  · have hj : j ∉ U := fun hj => indep i hi j hj h
    simp only [hi, ↓reduceIte] at hx
    simp only [hj, ↓reduceIte] at hz
    exact (mem_filter.mp hx).2 j (mem_univ _) h z hz
  · simp only [hi, ↓reduceIte] at hx
    by_cases hj : j ∈ U
    · simp only [hj, ↓reduceIte] at hz
      exact Ne.symm ((mem_filter.mp hz).2 i (mem_univ _) (symm h) x hx)
    · simp only [hj, ↓reduceIte] at hz
      exact hc i x hx j (mem_univ _) h z hz

/-- Forget the proof of membership in the first restricted alphabet. -/
def liftPivots (P : ∀ i, Finset (side R label C i)) (i : I) : Finset (X i) :=
  (P i).image Subtype.val

theorem lift_card (P : ∀ i, Finset (side R label C i)) (i : I) :
    (liftPivots P i).card = (P i).card := card_image_of_injective _ Subtype.val_injective

/-- The final available alphabet is exactly the one used by interpolation. -/
theorem side_iff (P : ∀ i, Finset (side R label C i)) (i : I) (x : side R label C i) :
    x.val ∈ side R label (fun j => C j ∪ liftPivots P j) i ↔
      Available R (fun j (z : side R label C j) => label j z.val) univ P i x := by
  constructor
  · intro hx j hj h z hz
    exact (mem_filter.mp hx).2 j hj h z.val (mem_union_right _ (mem_image_of_mem _ hz))
  · intro hx
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro j hj h z hz
    rcases mem_union.mp hz with a | a
    · exact (mem_filter.mp x.property).2 j hj h z a
    · obtain ⟨w, hw, rfl⟩ := mem_image.mp a
      exact hx j hj h w hw

theorem glued_box (symm : ∀ {i j}, R i j → R j i) (hc : Admissible R label C)
    (P : ∀ i, Finset (side R label C i))
    (hp : Admissible R (fun i (z : side R label C i) => label i z.val) P)
    (hy : Admissible R label Y)
    (inside : ∀ i, Y i ⊆ side R label (fun j => C j ∪ liftPivots P j) i) :
    Admissible R label (fun i => C i ∪ liftPivots P i ∪ Y i) := by
  apply Admissible.join symm _ hy (fun i _ hx => (mem_filter.mp (inside i hx)).2)
  apply Admissible.join symm hc
  · intro i x hx j hj h z hz
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hz
    exact hp i u hu j hj h v hv
  · intro i x hx
    obtain ⟨u, _, rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp u.property).2

/-- Each excluded label has a witness on some adjacent axis. Repeated
witnesses can only make the charge smaller. -/
private theorem excluded (inj : ∀ i, Function.Injective (label i)) (i : I) :
    (univ \ side R label C i).card ≤ ∑ j : I, if R i j then (C j).card else 0 := by
  let D := univ.filter (R i)
  let B := fun j => (C j).image (label j)
  have sub : (univ \ side R label C i).image (label i) ⊆ D.biUnion B := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    by_contra no
    apply (mem_sdiff.mp hy).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro j hj h z hz e
    exact no (mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨hj, h⟩, mem_image.mpr ⟨z, hz, e.symm⟩⟩)
  rw [← card_image_of_injective _ (inj i), ← sum_filter]
  exact (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))

/-- The sum of the incoming degrees is twice the edge count. Charge the
pivot correction itself once, in addition to its neighbouring exclusions. -/
theorem restoration_charge (inj : ∀ i, Function.Injective (label i))
    (R : I → I → Prop) (C P : ∀ i, Finset (X i)) {m Δ b : ℕ}
    (edges : (∑ j, #{i | R i j}) = 2 * m) (deg : ∀ j, #{i | R i j} ≤ Δ)
    (small : ∀ j, (C j).card ≤ b) :
    (∑ i, (P i).card) + (∑ i, (univ \ side R label (fun j => C j ∪ P j) i).card) ≤
      2 * m * b + (Δ + 1) * (∑ i, (P i).card) := by
  have bound : (∑ i, (univ \ side R label (fun j => C j ∪ P j) i).card) ≤
      2 * m * b + Δ * (∑ j, (P j).card) := by
    refine (sum_le_sum (fun i _ => excluded (R := R) (C := fun j => C j ∪ P j) inj i)).trans ?_
    rw [sum_comm, ← edges, sum_mul, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro j _
    rw [← sum_filter, sum_const, smul_eq_mul]
    have h := Nat.mul_le_mul_left (#{i | R i j})
      ((card_union_le (C j) (P j)).trans (Nat.add_le_add (small j) le_rfl))
    rw [mul_add] at h
    exact h.trans (Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ (deg j)))
  rw [add_mul, one_mul]
  omega

#print axioms colour_box
#print axioms lift_card
#print axioms side_iff
#check glued_box
#print axioms glued_box
#check restoration_charge
#print axioms restoration_charge
end SliceCore.TensorTransport.PivotSchedule
