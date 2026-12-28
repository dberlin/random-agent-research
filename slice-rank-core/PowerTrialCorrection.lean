module

public import PowerTrialPivots

/-! The correction is fixed on the entire surviving product before a test
is supplied. On a later subproduct it factors through the enlarged test. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power.Passive.Interpolation
open Classical Finset Module PivotSchedule ListPack TwoFlags

variable {I J L F : Type} [Fintype I] [Field F] {X : I → Type} {Y : J → Type}
  {H : SimpleGraph I} {C : I → J → Prop}
  {a : ∀ i, X i → L} {b : ∀ j, Y j → L}
  {D S B U N : ∀ i, Finset (X i)} {Q : Finset (∀ j, Y j)}
  {V : ∀ i, Submodule F (↥(B i) → F)} (p : Interpolation H a B V)

/-- A single trial's output on the common surviving sides. -/
def corrected (inc : ∀ i, N i ⊆ B i) (T : (∀ i, X i) → F) :=
  act (fun i => correct (pick inc i) (p.piv i) (p.coeff i ∘ pick inc i))
    (fun x => T (fun i => (x i).val))

theorem compare {Z : ∀ i, Finset (X i)} (inc : ∀ i, N i ⊆ B i)
    (alive : ∀ i, ∀ x ∈ N i, a i x ∉ activeLabels a (flatten p.piv))
    (later : ∀ i, U i ⊆ N i) (inside : ∀ i, Z i ⊆ B i)
    (points : ∀ i, U i ⊆ Z i) (pivots : ∀ i, flatten p.piv i ⊆ Z i) :
    ∃ M : ∀ i, (↥(Z i) → F) →ₗ[F] (↥(U i) → F),
      (∀ i, (V i).map (LinearMap.funLeft F F (pick inside i)) ≤ LinearMap.ker (M i)) ∧
      ∀ T : (∀ i, X i) → F, act M (fun z => T (fun i => (z i).val)) =
        fun u => p.corrected inc T (fun i => pick later i (u i)) := by
  let q := pick inside
  let r := pick points
  let w (i : I) (z : p.piv i) : Z i := ⟨z.val.val,pivots i (mem_image_of_mem _ z.property)⟩
  let c (i : I) := p.coeff i ∘ q i ∘ r i
  refine ⟨fun i => localCorrect (r i) (p.piv i) (w i) (c i),?_,?_⟩
  · intro i
    rintro _ ⟨f,hf,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext y
    apply sub_eq_zero.mpr
    refine p.interpolate i (q i (r i y)) ?_ f hf
    intro j _ _ v hv e
    exact alive i y.val (later i y.property) (mem_biUnion.mpr
      ⟨j,mem_univ _,mem_image.mpr ⟨v,hv,e.symm⟩⟩)
  · intro T
    let W := fun x : ∀ i, ↥(B i) => T (fun i => (x i).val)
    refine (correction_local q r p.piv w (fun _ _ => rfl) c W).trans ?_
    let L := fun i => correct (pick inc i) (p.piv i) (p.coeff i ∘ pick inc i)
    let M := fun i => LinearMap.funLeft F F (pick later i)
    refine Eq.trans ?_ (act_funLeft (pick later) (act L W))
    change _ = ((act M).comp (act L)) W
    rw [act_comp]
    rfl

variable [Fintype J]

/-- Removal of a trial's full footprint makes every surviving row
available in its reference alphabet, regardless of later list choices. -/
theorem survivor_in (sub : ∀ i, N i ⊆ D i) {P : ∀ i, Finset (X i)}
    (removed : ∀ i, ∀ x ∈ N i, a i x ∉ (footprint a b S P Q).all) (i : I) :
    N i ⊆ reference H C a b D S Q i := by
  intro x hx
  refine mem_filter.mpr ⟨sub i hx,?_,?_⟩
  · intro j _ _ y hy e
    exact removed i x hx (mem_union_left _ (mem_union_left _ (mem_biUnion.mpr
      ⟨j,mem_univ _,mem_image.mpr ⟨y,hy,e.symm⟩⟩)))
  · intro t ht j _ e
    exact removed i x hx (mem_union_right _ (mem_biUnion.mpr
      ⟨t,ht,mem_image.mpr ⟨j,mem_univ _,e.symm⟩⟩))

#print axioms compare
#print axioms survivor_in
end SliceCore.TensorTransport.Power.Passive.Interpolation
