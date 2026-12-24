module

public import ProbeBasis

@[expose] public section
noncomputable section
namespace SliceCore.Block
open Classical Module

variable {I V F : Type} [Fintype I] [LinearOrder I] [Field F] [AddCommGroup V] [Module F V]

/-- Positions that occur as first nonzero coordinates in `U`. -/
def probePivots (e : I → Dual F V) (U : Submodule F V) : Finset I :=
  Finset.univ.filter fun i => ∃ u : U, e i u ≠ 0 ∧ ∀ j < i, e j u = 0

@[simp] theorem mem_probePivots {e : I → Dual F V} {U : Submodule F V} {i : I} :
    i ∈ probePivots e U ↔ ∃ u : U, e i u ≠ 0 ∧ ∀ j < i, e j u = 0 := by
  simp only [probePivots, Finset.mem_filter, Finset.mem_univ, true_and]

def pivotRestriction (e : I → Dual F V) (U : Submodule F V) :
    U →ₗ[F] (↥(probePivots e U) → F) :=
  LinearMap.pi fun i => (e i.val).comp U.subtype

/-- A new largest prescribed coordinate can be corrected without disturbing earlier ones. -/
theorem pivotRestriction_surjective (e : I → Dual F V) (U : Submodule F V) :
    Function.Surjective (pivotRestriction e U) := by
  intro f
  have solve (s : Finset ↥(probePivots e U)) : ∃ u : U, ∀ i ∈ s, e i.val u = f i := by
    induction s using Finset.induction_on_max with
    | empty => exact ⟨0, by simp⟩
    | insert i s lt ih =>
      obtain ⟨u, hu⟩ := ih
      obtain ⟨v, hv, hz⟩ := mem_probePivots.mp i.property
      refine ⟨u + ((f i - e i.val u) / e i.val v) • v, ?_⟩
      intro j hj
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, map_add, map_smul, smul_eq_mul]
      rcases Finset.mem_insert.mp hj with rfl | h
      · rw [div_mul_cancel₀ _ hv, add_sub_cancel]
      · rw [hz j.val (lt j h), mul_zero, add_zero, hu j h]
  obtain ⟨u, hu⟩ := solve Finset.univ
  exact ⟨u, funext fun i => hu i (Finset.mem_univ _)⟩

/-- The first difference between two distinct vectors must itself occur at a pivot. -/
theorem pivotRestriction_bijective (e : I → Dual F V)
    (he : Function.Injective (fun v => fun i => e i v)) (U : Submodule F V) :
    Function.Bijective (pivotRestriction e U) := by
  refine ⟨?_, pivotRestriction_surjective e U⟩
  intro u v h
  apply Subtype.ext
  apply he
  funext k
  by_contra hk
  let s := Finset.univ.filter fun i => e i u ≠ e i v
  have hs : s.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  let i := s.min' hs
  have hi := (Finset.mem_filter.mp (s.min'_mem hs)).2
  have pivot : i ∈ probePivots e U := by
    refine mem_probePivots.mpr ⟨u - v, ?_, ?_⟩
    · rw [Submodule.coe_sub, map_sub]
      exact sub_ne_zero.mpr hi
    · intro j hj
      rw [Submodule.coe_sub, map_sub, sub_eq_zero]
      by_contra ne
      exact hj.not_ge (s.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne⟩))
  exact hi (congrFun h ⟨i, pivot⟩)

private theorem quotientProbe (S : Submodule F V) (t : V) (ht : t ∉ S) :
    ∃ l : Dual F V, (∀ v ∈ S, l v = 0) ∧ l t = 1 := by
  have ne : S.mkQ t ≠ 0 := fun h => ht ((Submodule.Quotient.mk_eq_zero S).mp h)
  obtain ⟨g, hg⟩ : ∃ g : Dual F (V ⧸ S), g (S.mkQ t) ≠ 0 := by
    by_contra! h
    apply ne
    apply Basis.eval_injective (Module.Free.chooseBasis F (V ⧸ S))
    exact LinearMap.ext fun g => (h g).trans (map_zero g).symm
  refine ⟨(g (S.mkQ t))⁻¹ • g.comp S.mkQ, ?_, inv_mul_cancel₀ hg⟩
  intro v hv
  have z : S.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero S).mpr hv
  simp [z]

/-- A normalized separating equation supported on the augmented pivots. -/
theorem normalProbe (e : I → Dual F V) (he : Function.Injective (fun v => fun i => e i v))
    (S : Submodule F V) (t : V) (ht : t ∉ S) :
    ∃ c : I → F, (∀ i ∉ probePivots e (S ⊔ Submodule.span F {t}), c i = 0) ∧
      (∀ v ∈ S, ∑ i, c i * e i v = 0) ∧ ∑ i, c i * e i t = 1 := by
  let U := S ⊔ Submodule.span F {t}
  let P := probePivots e U
  let E := LinearEquiv.ofBijective _ (pivotRestriction_bijective e he U)
  obtain ⟨l, hl, ht'⟩ := quotientProbe S t ht
  let r : (I → F) →ₗ[F] (↥P → F) := LinearMap.pi fun i => LinearMap.proj i.val
  let L := (l.comp U.subtype).comp (E.symm.toLinearMap.comp r)
  let b := Pi.basisFun F I
  have repr (v : V) (hv : v ∈ U) : ∑ i, L (b i) * e i v = l v := by
    have h := congrArg L (b.sum_repr (fun i => e i v))
    rw [map_sum] at h
    simp only [map_smul, smul_eq_mul, b, Pi.basisFun_repr] at h
    have eq : L (fun i => e i v) = l v := by
      change l (E.symm (E ⟨v, hv⟩)).val = l v
      rw [E.symm_apply_apply]
    exact (Finset.sum_congr rfl fun i _ => mul_comm _ _).trans (h.trans eq)
  have sub : S ≤ U := le_sup_left
  have span : Submodule.span F {t} ≤ U := le_sup_right
  refine ⟨fun i => L (b i), ?_, fun v hv => (repr v (sub hv)).trans (hl v hv),
    (repr t (span (Submodule.subset_span (Set.mem_singleton t)))).trans ht'⟩
  intro i hi
  have z : r (b i) = 0 := by
    funext j
    change b i j.val = 0
    have ne : j.val ≠ i := fun h => hi (h ▸ j.property)
    simp [b, ne]
  simp [L, z]

#check pivotRestriction_surjective
#print axioms pivotRestriction_surjective
#check pivotRestriction_bijective
#check normalProbe
#print axioms pivotRestriction_bijective
#print axioms normalProbe
end SliceCore.Block
