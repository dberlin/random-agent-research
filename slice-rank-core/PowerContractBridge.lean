module

public import PowerContractBox

/-! A maximizing residual test lives on the final alphabets. Flatten it,
apply the plan comparison on the original labels, and return the resulting
energy estimate for the same residual, not a test-dependent replacement. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power
open Classical Finset PivotSchedule

variable {I L F : Type*} [Fintype I] [Nonempty I] [Field F] {X : I → Type*}
  {R : I → I → Prop} {label : ∀ i, X i → L} {s B : ℝ}

theorem maximum_of_subsets (hs : 1 < s) (S : ∀ i, Finset (X i)) (U : (∀ i, S i) → F)
    (bound : ∀ C : ∀ i, Finset (X i), Admissible R label C → ∀ inc : ∀ i, C i ⊆ S i,
      energy s (fun _ => 1) (fun _ : Unit => fun x : ∀ i, C i => U (fun i => pick inc i (x i))) ≤ B) :
    testMaximum s R (fun i (x : S i) => label i x.val) U ≤ B := by
  let D := (maximizing_test s R (fun i (x : S i) => label i x.val) U).choose
  have adm : Admissible R (fun i (x : S i) => label i x.val) D :=
    (maximizing_test s R _ U).choose_spec.1
  let f := fun i (x : D i) => (⟨x.val.val,mem_image.mpr ⟨x.val,x.property,rfl⟩⟩ : flatten D i)
  exact (energy_restrict_le hs (fun _ => zero_lt_one) f id (fun _ : Unit => fun x : ∀ i, flatten D i =>
    U (fun i => pick (flatten_sub D) i (x i)))).trans
      (bound (flatten D) (flatten_admissible D adm) (flatten_sub D))

section Plan
variable {I L F : Type} [Fintype I] [Nonempty I] [Field F] {X : I → Type} [∀ i, Fintype (X i)]
  {R : I → I → Prop} {label : ∀ i, X i → L} {C : ∀ i, Finset (X i)}
  {V : ∀ i, Submodule F (↥(side R label C i) → F)}

/-- Reduce the residual maximum to action bounds on admissible enlarged
boxes containing the original core. The output maps are exactly those
of the fixed global interpolation plan restricted to a residual test. -/
theorem residual_maximum (hs : 1 < s) (symm : ∀ {i j}, R i j → R j i)
    (hc : Admissible R label C) (p : Plan R label C V) (T : (∀ i, X i) → F)
    (bound : ∀ (Y Z : ∀ i, Finset (X i)), Admissible R label Z → (∀ i, C i ⊆ Z i) →
      ∀ q : ∀ i, Z i → side R label C i, (∀ i z, (q i z).val = z.val) →
      ∀ M : ∀ i, (↥(Z i) → F) →ₗ[F] (↥(Y i) → F),
      (∀ i, (V i).map (LinearMap.funLeft F F (q i)) ≤ LinearMap.ker (M i)) →
      energy s (fun _ => 1) (fun _ : Unit => act M (box T Z ())) ≤ B) :
    testMaximum s R (fun i (x : p.finalSide i) => label i x.val) (p.residual T) ≤ B := by
  apply maximum_of_subsets hs p.finalSide
  intro Y hy inc
  obtain ⟨hz,sub,q,hq,M,kill,eq⟩ := p.compare symm hc Y hy inc
  have bridge := congrArg (fun U : (∀ i, Y i) → F => energy s (fun _ => 1) (fun _ : Unit => U)) (eq T)
  exact bridge.symm.trans_le (bound Y _ hz sub q hq M kill)

end Plan
#check maximum_of_subsets
#print axioms maximum_of_subsets
#check residual_maximum
#print axioms residual_maximum
end SliceCore.TensorTransport.Power
