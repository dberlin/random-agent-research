module

public import PowerCoreAxes
public import PivotStep

/-! Maxima on admissible tests, and the passage from nested subtype
alphabets to the original coordinates. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power
open Classical Finset PivotSchedule

variable {I L F : Type*} [Fintype I] [Field F] {X : I → Type*}
  {s : ℝ} {R : I → I → Prop} {label : ∀ i, X i → L}
  {S C : ∀ i, Finset (X i)}

def box (T : (∀ i, X i) → F) (S : ∀ i, Finset (X i)) :=
  fun _ : Unit => fun x : ∀ i, S i => T (fun i => (x i).val)

def boxEnergy (s : ℝ) (T : (∀ i, X i) → F) (S : ∀ i, Finset (X i)) :=
  energy s (fun _ => 1) (box T S)

def pick (sub : ∀ i, C i ⊆ S i) (i : I) (x : C i) : S i := ⟨x.val,sub i x.property⟩

theorem admissible_subset (adm : Admissible R label S) (sub : ∀ i, C i ⊆ S i) :
    Admissible R label C := fun i x hx j hj h y hy => adm i x (sub i hx) j hj h y (sub j hy)

variable [Nonempty I]

theorem box_mono (hs : 1 < s) (T : (∀ i, X i) → F) (sub : ∀ i, C i ⊆ S i) :
    boxEnergy s T C ≤ boxEnergy s T S :=
  energy_restrict_le hs (fun _ => zero_lt_one) (pick sub) id (box T S)

def flatten (D : ∀ i, Finset (S i)) (i : I) : Finset (X i) := (D i).image Subtype.val

omit [Nonempty I] [Fintype I] in
theorem flatten_sub (D : ∀ i, Finset (S i)) (i : I) : flatten D i ⊆ S i := by
  intro x hx
  obtain ⟨z,_,rfl⟩ := mem_image.mp hx
  exact z.property

omit [Nonempty I] [Fintype I] in
theorem flatten_size (D : ∀ i, Finset (S i)) (i : I) : (flatten D i).card = (D i).card :=
  card_image_of_injective _ Subtype.val_injective

omit [Nonempty I] in
theorem flatten_admissible (D : ∀ i, Finset (S i))
    (adm : Admissible R (fun i (x : S i) => label i x.val) D) : Admissible R label (flatten D) := by
  intro i x hx j hj h y hy
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  exact adm i u hu j hj h v hv

theorem box_flatten (hs : 1 < s) (T : (∀ i, X i) → F) (D : ∀ i, Finset (S i)) :
    boxEnergy s T (flatten D) = boxEnergy s (box T S ()) D := by
  let f := fun i (x : D i) => (⟨x.val.val,mem_image.mpr ⟨x.val,x.property,rfl⟩⟩ : flatten D i)
  have bij (i : I) : Function.Bijective (f i) := by
    refine ⟨fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun z : flatten D i => z.val) e)),fun y => ?_⟩
    obtain ⟨x,hx,eq⟩ := mem_image.mp y.property
    exact ⟨⟨x,hx⟩,Subtype.ext eq⟩
  exact (energy_relabel hs (fun _ => zero_lt_one) (fun i => Equiv.ofBijective (f i) (bij i))
    (Equiv.refl Unit) (box T (flatten D))).symm

variable [∀ i, Fintype (X i)]

omit [Nonempty I] in
theorem maximizing_test (s : ℝ) (R : I → I → Prop) (label : ∀ i, X i → L) (T : (∀ i, X i) → F) :
    ∃ S : ∀ i, Finset (X i), Admissible R label S ∧
      ∀ C, Admissible R label C → boxEnergy s T C ≤ boxEnergy s T S := by
  let tests := univ.filter (Admissible R label)
  have ne : tests.Nonempty := ⟨fun _ => ∅,mem_filter.mpr ⟨mem_univ _,fun _ _ h => (notMem_empty _ h).elim⟩⟩
  obtain ⟨S,hs,max⟩ := tests.exists_max_image (boxEnergy s T) ne
  exact ⟨S,(mem_filter.mp hs).2,fun C h => max C (mem_filter.mpr ⟨mem_univ _,h⟩)⟩

def testMaximum (s : ℝ) (R : I → I → Prop) (label : ∀ i, X i → L) (T : (∀ i, X i) → F) :=
  boxEnergy s T (maximizing_test s R label T).choose

omit [Nonempty I] in
theorem box_le_maximum (s : ℝ) (T : (∀ i, X i) → F) (adm : Admissible R label S) :
    boxEnergy s T S ≤ testMaximum s R label T := (maximizing_test s R label T).choose_spec.2 _ adm

theorem maximum_nonneg (hs : 1 < s) (R : I → I → Prop) (label : ∀ i, X i → L) (T : (∀ i, X i) → F) :
    0 ≤ testMaximum s R label T := energy_nonneg hs (fun _ => zero_lt_one) _

theorem maximum_floor (hs : 1 < s) (T : (∀ i, X i) → F) (hp : 0 < testMaximum s R label T) :
    1 ≤ (Fintype.card I : ℝ)^(s-1)*testMaximum s R label T := by
  let U := box T (maximizing_test s R label T).choose
  have ne : U ≠ 0 := mt (energy_zero_iff hs (fun _ => le_rfl) U).mpr hp.ne'
  exact energy_floor (ρ:=fun _ => 1) hs (fun _ => le_rfl) U ne

theorem maximum_zero_agree (hs : 1 < s) (T : (∀ i, X i) → F) (hz : testMaximum s R label T = 0)
    (x : ∀ i, X i) (valid : ∀ i j, R i j → label i (x i) ≠ label j (x j)) : T x = 0 := by
  let S := fun i => ({x i} : Finset (X i))
  have adm : Admissible R label S := by
    intro i u hu j _ h v hv
    rw [mem_singleton.mp hu,mem_singleton.mp hv]
    exact valid i j h
  have zero : boxEnergy s T S = 0 := le_antisymm ((box_le_maximum s T adm).trans_eq hz)
    (energy_nonneg hs (fun _ => zero_lt_one) _)
  have eq := (energy_zero_iff (ρ:=fun _ => 1) hs (fun _ => le_rfl) (box T S)).mp zero
  exact congrFun (congrFun eq ()) (fun i => ⟨x i,mem_singleton_self _⟩)

#check admissible_subset
#print axioms admissible_subset
#check box_mono
#print axioms box_mono
#check flatten_sub
#print axioms flatten_sub
#check flatten_size
#print axioms flatten_size
#check flatten_admissible
#print axioms flatten_admissible
#check box_flatten
#print axioms box_flatten
#check maximizing_test
#print axioms maximizing_test
#check box_le_maximum
#print axioms box_le_maximum
#check maximum_nonneg
#print axioms maximum_nonneg
#check maximum_floor
#print axioms maximum_floor
#check maximum_zero_agree
#print axioms maximum_zero_agree
end SliceCore.TensorTransport.Power
