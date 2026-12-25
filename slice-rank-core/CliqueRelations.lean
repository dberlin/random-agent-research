module

public import CliqueStep
public import JointPrice
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel.Clique
open Module Submodule MvPolynomial
variable {k E σ J I T : Type} [Field k] [Field E] [Fintype J]

/-- Polynomial vectors with entries in `D` killed by the variable matrix `y`. -/
def relations (y : T → J → σ) (D : Submodule k (MvPolynomial σ k)) :
    Submodule k (J → MvPolynomial σ k) where
  carrier := {f | (∀ j, f j ∈ D) ∧ ∀ i, ∑ j, X (y i j) * f j = 0}
  zero_mem' := ⟨fun _ => D.zero_mem, fun _ => by simp⟩
  add_mem' := fun {x z} hx hz => ⟨fun j => D.add_mem (hx.1 j) (hz.1 j), fun i => by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx.2 i, hz.2 i, zero_add]⟩
  smul_mem' := fun c x hx => ⟨fun j => D.smul_mem c (hx.1 j), fun i => by
    simp only [Pi.smul_apply, mul_smul_comm, ← Finset.smul_sum, hx.2 i, smul_zero]⟩

instance finite_relations (y : T → J → σ) (D : Submodule k (MvPolynomial σ k))
    [FiniteDimensional k D] : FiniteDimensional k (relations y D) := by
  apply Submodule.finiteDimensional_of_le (S₂ := LinearMap.range (D.subtype.compLeft J))
  exact fun f hf => ⟨fun j => ⟨f j,hf.1 j⟩,rfl⟩

variable (E) [Algebra k E]

omit [Fintype J] in
private theorem extend_li [Fintype I] {v : I → J → MvPolynomial σ k}
    (li : LinearIndependent k v) : LinearIndependent E
    (fun i j => MvPolynomial.map (algebraMap k E) (v i j)) := by
  rw [Fintype.linearIndependent_iff] at li ⊢
  intro c hc i
  by_contra nz
  obtain ⟨φ,hφ⟩ := Projective.exists_dual_ne_zero k nz
  apply hφ
  apply li (fun a => φ (c a)) _ i
  funext j
  apply MvPolynomial.ext
  intro d
  have h := congrArg (fun p : MvPolynomial σ E => p.coeff d) (congrFun hc j)
  simp only [Finset.sum_apply, Pi.smul_apply, coeff_sum, coeff_smul, coeff_map, Pi.zero_apply,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, smul_eq_mul] at h ⊢
  have eq (a : I) : φ (c a * algebraMap k E ((v a j).coeff d)) =
      φ (c a) * (v a j).coeff d := by
    rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  simpa only [map_sum, eq, map_zero] using congrArg φ h

/-- Extending the coefficient field does not increase the cost of `D` or
lose independent relations. -/
theorem extend_space (y : T → J → σ) (D : Submodule k (MvPolynomial σ k))
    [FiniteDimensional k D] : ∃ U : Submodule E (MvPolynomial σ E),
      FiniteDimensional E U ∧ finrank E U ≤ finrank k D ∧
      (∀ p ∈ D, MvPolynomial.map (algebraMap k E) p ∈ U) ∧
      finrank k (relations y D) ≤ finrank E (relations y U) := by
  let b := finBasis k D
  let m := MvPolynomial.map (σ := σ) (algebraMap k E)
  let U := span E (Set.range fun i => m (b i).val)
  have inc (p) (hp : p ∈ D) : m p ∈ U := by
    have eq := congrArg D.subtype (b.sum_repr ⟨p,hp⟩)
    simp only [map_sum, map_smul, coe_subtype] at eq
    change (∑ i, b.repr ⟨p,hp⟩ i • (b i).val) = p at eq
    rw [← eq, map_sum]
    apply U.sum_mem
    intro i _
    simp only [m, smul_eq_C_mul, map_mul, map_C]
    rw [← smul_eq_C_mul]
    exact U.smul_mem _ (subset_span ⟨i,rfl⟩)
  have fin : FiniteDimensional E U := Module.Finite.span_of_finite E (Set.finite_range _)
  refine ⟨U, fin, ?_, inc, ?_⟩
  · exact (finrank_range_le_card (R := E) (fun i => m (b i).val)).trans (by simp)
  let R := relations y D
  let v := finBasis k R
  have li := extend_li E (v.linearIndependent.map' R.subtype
    (LinearMap.ker_eq_bot.mpr R.subtype_injective))
  have sub : span E (Set.range (fun i j => m ((v i).val j))) ≤ relations y U := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine ⟨fun j => inc _ ((v i).property.1 j), fun a => ?_⟩
    simpa only [m, map_sum, map_mul, map_X, map_zero] using congrArg m ((v i).property.2 a)
  have size : finrank E (span E (Set.range (fun i j => m ((v i).val j)))) = finrank k R :=
    (finrank_span_eq_card li).trans (Fintype.card_fin _)
  exact size.ge.trans (finrank_mono sub)

variable {E}

/-- Rank-nullity on an arbitrary finite subspace, without assuming finite ambient rank. -/
theorem rank_split {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (U : Submodule k V) [FiniteDimensional k U] (L : V →ₗ[k] W) :
    finrank k (U.map L) + finrank k (U ⊓ L.ker : Submodule k V) = finrank k U := by
  have r := (L.comp U.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, range_subtype, LinearMap.ker_comp] at r
  have d := (LinearEquiv.ofInjective (U.subtype.comp (L.ker.comap U.subtype).subtype)
    (U.subtype_injective.comp (L.ker.comap U.subtype).subtype_injective)).finrank_eq
  rw [LinearMap.range_comp, range_subtype, map_comap_eq, range_subtype] at d
  rwa [d] at r

/-- The map whose kernel consists of relations with entries in D. -/
private def equations (y : T → J → σ) (D : Submodule k (MvPolynomial σ k)) :
    (J → D) →ₗ[k] (T → MvPolynomial σ k) where
  toFun f i := ∑ j, X (y i j) * (f j).val
  map_add' f g := by funext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by funext i; simp [Finset.smul_sum]

private theorem equation_count (y : T → J → σ) (D : Submodule k (MvPolynomial σ k))
    [FiniteDimensional k D] :
    finrank k (LinearMap.range (equations y D)) + finrank k (relations y D) =
      Fintype.card J * finrank k D := by
  let A := LinearMap.ker (equations y D)
  let f := D.subtype.compLeft J
  have inj : Function.Injective f := fun _ _ h => funext fun j => Subtype.ext (congrFun h j)
  have eq : A.map f = relations y D := by
    ext g
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨fun j => (v j).property,fun i => congrFun (LinearMap.mem_ker.mp hv) i⟩
    intro hg
    exact ⟨fun j => ⟨g j,hg.1 j⟩, LinearMap.mem_ker.mpr (funext hg.2),rfl⟩
  have r := (equations y D).finrank_range_add_finrank_ker
  rw [← eq, ← (equivMapOfInjective f inj A).finrank_eq]
  simpa only [finrank_pi_fintype,Finset.sum_const,Finset.card_univ,smul_eq_mul] using r

/-- Independent *images* survive too. Rank-nullity therefore gives equality
both for the extended polynomial space and for its relation space. -/
theorem extend_space_exact (L : Type) [Field L] [Algebra k L] (y : T → J → σ)
    (D : Submodule k (MvPolynomial σ k)) [FiniteDimensional k D] :
    ∃ U : Submodule L (MvPolynomial σ L), FiniteDimensional L U ∧ finrank L U = finrank k D ∧
      (∀ p ∈ D, MvPolynomial.map (algebraMap k L) p ∈ U) ∧
      finrank L (relations y U) = finrank k (relations y D) := by
  obtain ⟨U,fin,small,inc,low⟩ := extend_space L y D
  let m := MvPolynomial.map (σ := σ) (algebraMap k L)
  let R := LinearMap.range (equations y D)
  let b := finBasis k R
  have li := extend_li L (b.linearIndependent.map' R.subtype
    (LinearMap.ker_eq_bot.mpr R.subtype_injective))
  have sub : span L (Set.range (fun i a => m ((b i).val a))) ≤ LinearMap.range (equations y U) := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨v,hv⟩ := (b i).property
    refine ⟨fun j => ⟨m (v j),inc _ (v j).property⟩,?_⟩
    funext a
    change (∑ j, X (y a j) * m (v j)) = m ((b i).val a)
    rw [← hv]
    change _ = m (∑ j, X (y a j) * (v j).val)
    simp only [m, map_sum, map_mul, map_X]
  have high : finrank k R ≤ finrank L (LinearMap.range (equations y U)) :=
    ((finrank_span_eq_card li).trans (Fintype.card_fin _)).ge.trans (finrank_mono sub)
  have a := equation_count y D
  have b' := equation_count y U
  have sz := Nat.mul_le_mul_left (Fintype.card J) small
  unfold R at high
  refine ⟨U,fin,?_,inc,by omega⟩
  let v := finBasis k D
  have ind : LinearIndependent k (fun i (_ : Unit) => (v i).val) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    apply Fintype.linearIndependent_iff.mp (v.linearIndependent.map' D.subtype
      (LinearMap.ker_eq_bot.mpr D.subtype_injective)) c
    simpa only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,Function.comp_apply,coe_subtype]
      using congrFun hc ()
  have pos : LinearIndependent L (fun i => m (v i).val) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    apply Fintype.linearIndependent_iff.mp (extend_li L ind) c
    funext u
    simpa only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply] using hc
  have contained : span L (Set.range fun i => m (v i).val) ≤ U :=
    span_le.mpr (by rintro _ ⟨i,rfl⟩; exact inc _ (v i).property)
  exact le_antisymm small (((finrank_span_eq_card pos).trans (Fintype.card_fin _)).ge.trans
    (finrank_mono contained))

#check extend_space_exact
#print axioms extend_space_exact
#check extend_space
#print axioms extend_space
#check rank_split
#print axioms rank_split
end SliceCore.Block.JointKernel.Clique
