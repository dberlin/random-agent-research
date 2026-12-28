module

public import PowerContractBridge

/-! A colour comparison uses the enlarged side on that colour and the
core side elsewhere. The two routes to the intersection give the same
actual coefficient table. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power
open Classical Finset Module TwoFlags PivotSchedule

variable {I K F : Type*} [Fintype I] [Field F] {X : I → Type*}
  {C Z D : ∀ i, Finset (X i)}

def patch (c : I → K) (C S : ∀ i, Finset (X i)) (k : K) (i : I) :=
  if c i = k then S i else C i

omit [Fintype I] in
theorem core_patch (c : I → K) (inc : ∀ i, C i ⊆ Z i) (k : K) (i : I) : C i ⊆ patch c C Z k i := by
  unfold patch; split
  · exact inc i
  · exact Subset.rfl

omit [Fintype I] in
theorem patch_sub (c : I → K) (inc : ∀ i, C i ⊆ Z i) (k : K) (i : I) : patch c C Z k i ⊆ Z i := by
  unfold patch; split
  · exact Subset.rfl
  · exact inc i

omit [Fintype I] in
theorem patch_mono (c : I → K) (C : ∀ i, Finset (X i)) (inc : ∀ i, Z i ⊆ D i) (k : K) (i : I) :
    patch c C Z k i ⊆ patch c C D k i := by
  unfold patch; split
  · exact inc i
  · exact Subset.rfl

def own (c : I → K) (C S : ∀ i, Finset (X i)) (i : I) (x : S i) : patch c C S (c i) i :=
  ⟨x.val,by rw [patch,ite_eq_left rfl]; exact x.property⟩

omit [Fintype I] in
theorem fixed_projection (F : Type*) [Field F] (c : I → K) (inc : ∀ i, C i ⊆ Z i) (i : I) :
    Function.Bijective (LinearMap.funLeft F F (pick (patch_sub c inc (c i)) i)) := by
  let inverse := LinearMap.funLeft F F (own c C Z i)
  constructor
  · intro f g h
    exact congrArg inverse h
  · intro f
    exact ⟨inverse f,rfl⟩

theorem patch_action (T : (∀ i, X i) → F) (inc : ∀ i, C i ⊆ Z i) :
    act (fun i => LinearMap.funLeft F F (pick inc i)) (box T Z ()) = box T C () := by
  rw [act_funLeft]; rfl

/-- Map each reference high space to the literal side used by the pivot
plan. On its own colour this map merely changes the subtype proof. -/
def ownSpace (c : I → K) (C S : ∀ i, Finset (X i))
    (V : ∀ k i, Submodule F (↥(patch c C S k i) → F)) (i : I) : Submodule F (↥(S i) → F) :=
  (V (c i) i).map (LinearMap.funLeft F F (own c C S i))

omit [Fintype I] in
theorem patch_kernel (c : I → K) (inc : ∀ i, C i ⊆ Z i) (sub : ∀ i, Z i ⊆ D i)
    (V : ∀ k i, Submodule F (↥(patch c C D k i) → F))
    (q : ∀ i, Z i → D i) (hq : ∀ i x, (q i x).val = x.val) (i : I)
    {W : Type*} (M : (↥(Z i) → F) →ₗ[F] (W → F))
    (kill : (ownSpace c C D V i).map (LinearMap.funLeft F F (q i)) ≤ LinearMap.ker M) :
    ((V (c i) i).map (LinearMap.funLeft F F (pick (patch_mono c C sub (c i)) i))).comap
      (LinearMap.funLeft F F (pick (patch_sub c inc (c i)) i)) ≤ LinearMap.ker M := by
  intro f hf
  obtain ⟨v,hv,eq⟩ := (Submodule.mem_comap.mp hf)
  apply kill
  refine ⟨LinearMap.funLeft F F (own c C D i) v,⟨v,hv,rfl⟩,?_⟩
  funext x
  change v (own c C D i (q i x)) = f x
  refine Eq.trans (congrArg v ?_) (congrFun eq (own c C Z i x))
  exact Subtype.ext (hq i x)

#check core_patch
#print axioms core_patch
#check patch_sub
#print axioms patch_sub
#check patch_mono
#print axioms patch_mono
#check fixed_projection
#print axioms fixed_projection
#check patch_action
#print axioms patch_action
#check patch_kernel
#print axioms patch_kernel
end SliceCore.TensorTransport.Power
