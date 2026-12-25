module

public import FullPair
public import Mathlib.Data.Fintype.Pi

@[expose] public section
noncomputable section
namespace SliceCore.Block.OrbitRows
open Classical Module Finset

variable {I F : Type} [Field F] {X : I → Type}
abbrev Point (X : I → Type) := ∀ i, X i
abbrev AxisGL (X : I → Type) (F : Type) [Field F] := ∀ i, (X i → F) ≃ₗ[F] (X i → F)

/-- Apply a linear map separately to each fibre parallel to one axis. -/
def along (i : I) (L : End F (X i → F)) : End F (Point X → F) where
  toFun f x := L (fun a => f (Function.update x i a)) (x i)
  map_add' f g := by
    funext x
    exact congrFun (map_add L (fun a => f (Function.update x i a))
      (fun a => g (Function.update x i a))) (x i)
  map_smul' c f := by
    funext x
    exact congrFun (map_smul L c (fun a => f (Function.update x i a))) (x i)

theorem along_comp (i : I) (L M : End F (X i → F)) :
    along i (L.comp M) = (along i L).comp (along i M) := by
  ext f x
  simp [along]

theorem along_id (i : I) : along (X := X) (F := F) i LinearMap.id = LinearMap.id := by
  ext f x
  simp [along]

variable [Fintype I]

def tensor (u : ∀ i, X i → F) (x : Point X) := ∏ i, u i (x i)

private theorem along_tensor (i : I) (L : End F (X i → F)) (u : ∀ i, X i → F) :
    along i L (tensor u) = tensor (Function.update u i (L (u i))) := by
  funext x
  let c := ∏ j ∈ univ.erase i, u j (x j)
  have eq : (fun v => tensor u (Function.update x i v)) = c • u i := by
    funext v
    unfold tensor
    rw [← prod_erase_mul _ _ (mem_univ i),Function.update_self,Pi.smul_apply,smul_eq_mul]
    exact congrArg (· * u i v) (prod_congr rfl fun j hj => by rw [Function.update_of_ne
      (mem_erase.mp hj).1])
  change L (fun v => tensor u (Function.update x i v)) (x i) =
    ∏ j, Function.update u i (L (u i)) j (x j)
  rw [eq,map_smul,Pi.smul_apply,smul_eq_mul,← prod_erase_mul _ _ (mem_univ i),Function.update_self]
  exact congrArg (· * L (u i) (x i)) (prod_congr rfl fun j hj => by rw [Function.update_of_ne
    (mem_erase.mp hj).1])

/-- Build the simultaneous tensor action, carrying any invariant preserved by
one more axis map. In particular, we never need a choice of axis ordering. -/
theorem assemble (M : ∀ i, End F (X i → F)) (P : End F (Point X → F) → Prop)
    (base : P LinearMap.id) (step : ∀ i A, P A → P ((along i (M i)).comp A)) :
    ∃ A, P A ∧ ∀ u, A (tensor u) = tensor (fun i => M i (u i)) := by
  suffices ∀ S : Finset I, ∃ A, P A ∧ ∀ u, A (tensor u) =
      tensor (fun i => if i ∈ S then M i (u i) else u i) by
    simpa using this univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨_,base,fun u => by simp⟩
  | @insert i S hi ih =>
    obtain ⟨A,hA,act⟩ := ih
    refine ⟨_,step i A hA,fun u => ?_⟩
    rw [LinearMap.comp_apply,act,along_tensor]
    apply congrArg tensor
    funext j
    by_cases h : j = i
    · subst j; simp [hi]
    · simp [h]

/-- The contragredient orbit, parametrized by precomposition. The action is
specified on pure tensors, which determine a linear functional uniquely. -/
def orbit (φ : Dual F (Point X → F)) : Set (Dual F (Point X → F)) :=
  {ψ | ∃ e : AxisGL X F, ∀ u, ψ (tensor u) = φ (tensor (fun i => e i (u i)))}

private theorem stable (φ : Dual F (Point X → F)) (i : I) (L : (X i → F) ≃ₗ[F] (X i → F))
    {ψ : Dual F (Point X → F)} (h : ψ ∈ Submodule.span F (orbit φ)) :
    ψ.comp (along i L.toLinearMap) ∈ Submodule.span F (orbit φ) := by
  let W := Submodule.span F (orbit φ)
  change (along i L.toLinearMap).dualMap ψ ∈ W
  induction h using Submodule.span_induction with
  | mem ψ h =>
    obtain ⟨e,he⟩ := h
    refine Submodule.subset_span ⟨Function.update e i (L.trans (e i)),fun u => ?_⟩
    change ψ (along i L.toLinearMap (tensor u)) = _
    rw [along_tensor,he]
    apply congrArg φ
    apply congrArg tensor
    funext j
    by_cases h : j = i
    · subst j; simp
    · simp [h]
  | zero => rw [map_zero]; exact W.zero_mem
  | add _ _ _ _ ha hb => rw [map_add]; exact W.add_mem ha hb
  | smul a _ _ ha => rw [map_smul]; exact W.smul_mem a ha

private def unitMap {Y : Type} (a b : Y) : End F (Y → F) :=
  (LinearMap.proj b : Dual F (Y → F)).smulRight (Pi.single a 1)

variable [∀ i, Fintype (X i)]

private theorem off_diag (φ : Dual F (Point X → F)) (i : I) (a b : X i) (ne : a ≠ b)
    {ψ : Dual F (Point X → F)} (h : ψ ∈ Submodule.span F (orbit φ)) :
    ψ.comp (along i (unitMap a b)) ∈ Submodule.span F (orbit φ) := by
  let E : End F (X i → F) := unitMap a b
  let T : End F (X i → F) := LinearMap.id + E
  have inj : Function.Injective T := by
    intro u v eq
    have at_b : u b = v b := by
      simpa [T,E,unitMap,Pi.single_eq_of_ne ne.symm] using congrFun eq b
    change u + u b • Pi.single a 1 = v + v b • Pi.single a 1 at eq
    rw [at_b] at eq
    exact add_right_cancel eq
  let e := LinearEquiv.ofBijective T ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩
  have eq : along i e.toLinearMap = LinearMap.id + along i E := by
    change along i (LinearMap.id + E) = _
    ext f x
    simp [along]
  have hs := stable φ i e h
  rw [eq,LinearMap.comp_add,LinearMap.comp_id] at hs
  simpa only [add_sub_cancel_left] using (Submodule.span F (orbit φ)).sub_mem hs h

private theorem unit_stable (φ : Dual F (Point X → F)) (i : I) (a b : X i)
    {ψ : Dual F (Point X → F)} (h : ψ ∈ Submodule.span F (orbit φ)) :
    ψ.comp (along i (unitMap a b)) ∈ Submodule.span F (orbit φ) := by
  by_cases e : a = b
  · subst b
    by_cases ex : ∃ c, a ≠ c
    · obtain ⟨c,ne⟩ := ex
      have eq : unitMap (F := F) a a = (unitMap a c).comp (unitMap c a) := by
        ext v x
        simp [unitMap]
      rw [eq,along_comp,← LinearMap.comp_assoc]
      exact off_diag φ i c a ne.symm (off_diag φ i a c ne h)
    · have eq : unitMap (F := F) a a = LinearMap.id := by
        ext v x
        rw [← show a = x from not_ne_iff.mp (fun ne => ex ⟨x,ne⟩)]
        simp [unitMap]
      rwa [eq,along_id,LinearMap.comp_id]
  · exact off_diag φ i a b e h

theorem tensor_single (z : Point X) :
    Pi.basisFun F (Point X) z = tensor (X := X) (F := F) (fun i => Pi.single (z i) 1) := by
  rw [Pi.basisFun_apply]
  funext y
  by_cases h : y = z
  · subst y; simp [tensor]
  rw [Pi.single_eq_of_ne h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  symm
  exact prod_eq_zero (mem_univ i) (Pi.single_eq_of_ne hi _)

/-- Independent invertible maps suffice over every field, including 𝔽₂.
No axis is required to have two letters. -/
theorem span_orbit {φ : Dual F (Point X → F)} (hne : φ ≠ 0) :
    Submodule.span F (orbit φ) = ⊤ := by
  let b := Pi.basisFun F (Point X)
  obtain ⟨z,hz⟩ : ∃ z, φ (b z) ≠ 0 := by
    by_contra! h
    exact hne (b.ext h)
  let W := Submodule.span F (orbit φ)
  have hφ : φ ∈ W := Submodule.subset_span ⟨fun _ => LinearEquiv.refl _ _,fun _ => rfl⟩
  apply top_unique
  rw [← b.dualBasis.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨y,rfl⟩
  change b.dualBasis y ∈ W
  obtain ⟨A,hA,act⟩ := assemble (fun i => unitMap (F := F) (z i) (y i))
    (fun A => ∀ ψ ∈ W, ψ.comp A ∈ W) (fun _ h => h)
    (fun i _ old ψ h => old _ (unit_stable φ i (z i) (y i) h))
  have eq : φ.comp A = φ (b z) • b.dualBasis y := by
    apply b.ext
    intro x
    rw [LinearMap.comp_apply,LinearMap.smul_apply,Basis.dualBasis_apply_self]
    rw [show b x = _ from tensor_single (F := F) x,act]
    by_cases h : x = y
    · subst x
      simp [unitMap,show b z = _ from tensor_single (F := F) z]
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      rw [ite_eq_right h,smul_zero,← map_zero φ]
      apply congrArg φ
      funext w
      exact prod_eq_zero (mem_univ i) (by simp [unitMap,Pi.single_eq_of_ne hi.symm])
  have mem := hA φ hφ
  rw [eq] at mem
  simpa only [inv_smul_smul₀ hz] using W.smul_mem (φ (b z))⁻¹ mem

/-- With the original product as the row index, each row is detected by one
orbit functional, and that functional vanishes on every other row. -/
theorem dual_rows {φ : Dual F (Point X → F)} (hne : φ ≠ 0) :
    ∃ (b : Basis (Point X) F (Dual F (Point X → F))) (R : Basis (Point X) F (Point X → F)),
      (∀ i, b i ∈ orbit φ) ∧ ∀ i j, b i (R j) = if i = j then 1 else 0 := by
  obtain ⟨s,sub,sp,li⟩ := exists_linearIndependent F (orbit φ)
  let B := Basis.mk li (by rw [Subtype.range_coe,sp,span_orbit hne])
  let b := B.reindex (B.indexEquiv (Pi.basisFun F (Point X)).dualBasis)
  let e := LinearEquiv.ofBijective (Dual.eval F (Point X → F))
    ⟨Basis.eval_injective (Pi.basisFun F (Point X)),
      LinearMap.range_eq_top.mp (Basis.eval_range (Pi.basisFun F (Point X)))⟩
  refine ⟨b,b.dualBasis.map e.symm,fun i => ?_,fun i j => ?_⟩
  · unfold b B
    rw [Basis.reindex_apply,Basis.mk_apply]
    exact sub (Subtype.property _)
  · rw [Basis.map_apply]
    change e (e.symm (b.dualBasis j)) (b i) = _
    rw [e.apply_symm_apply,Basis.dualBasis_apply_self]

#check span_orbit
#print axioms span_orbit
#check dual_rows
#print axioms dual_rows
end SliceCore.Block.OrbitRows
