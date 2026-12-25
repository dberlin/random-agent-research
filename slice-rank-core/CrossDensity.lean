module

public import CornerProductsRank
public import MatrixDensity

@[expose] public section
noncomputable section
namespace SliceCore.Corner.Cross
open Classical Module Submodule MvPolynomial Block

abbrev Param (X Y : Type) (k : ℕ) := (Fin k × X) ⊕ (Fin k × Y)

/-- The two factors of each summand have independent coordinates. -/
def test (K X Y : Type) [Field K] [Fintype X] [Fintype Y] (k : ℕ) :
    (X → Y → K) →ₗ[K] MvPolynomial (Param X Y k) K where
  toFun M := ∑ i : Fin k, ∑ x, ∑ y,
    MvPolynomial.X (.inl (i,x)) * MvPolynomial.X (.inr (i,y)) * C (M x y)
  map_add' _ _ := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' t M := by simp [smul_eq_C_mul, Finset.mul_sum, mul_left_comm (C t)]

variable {K X Y J : Type} [Field K] [Fintype X] [Fintype Y] {k : ℕ}

theorem eval_test (z : Param X Y k → K) (M : X → Y → K) :
    eval z (test K X Y k M) = ∑ i : Fin k, ∑ x, ∑ y,
      z (.inl (i,x)) * z (.inr (i,y)) * M x y := by
  simp [test]

variable [Infinite K] {S : J → X → Y → K} {w : X → Y → K}

/-- A surjective differential at one factor pair suffices, by testing quadratic
curves through that pair. -/
private theorem dense_of_onto (hS : LinearIndependent K S) (hw : w ∉ span K (Set.range S))
    (A : Fin k → X → K) (B : Fin k → Y → K)
    (onto : ∀ g : Dual K (span K (insert w (Set.range S))),
      ∃ (u : Fin k → Y → K) (v : Fin k → X → K), ∀ M,
        g M = rankForm _ A u M + rankForm _ v B M) : DenseExtra (test K X Y k) S w := by
  let s (i : Option J) := i.elim w S
  let V := span K (Set.range s)
  have hs : LinearIndependent K s := linearIndependent_option.mpr ⟨hS,hw⟩
  have eq : Set.range s = insert w (Set.range S) := by
    ext M
    constructor
    · rintro ⟨_|j,rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨j,rfl⟩
    · rintro (rfl|⟨j,rfl⟩)
      · exact ⟨none,rfl⟩
      · exact ⟨some j,rfl⟩
  intro p hp
  obtain ⟨c,hc⟩ : ∃ c : Option J → K, eval c p ≠ 0 := by
    by_contra! h
    exact hp (MvPolynomial.funext fun c => (h c).trans (map_zero _).symm)
  rw [← eq] at onto
  let d := Basis.span hs
  let f := d.constr K c
  have hf : ∀ i, f (d i) = c i := by simp [f]
  by_contra! bad
  apply hc
  rw [← funext hf]
  refine tangent_test (plane_polynomial d p) (rankForm V A B) (fun g => ?_) f
  obtain ⟨u,v,h⟩ := onto g
  refine ⟨rankForm V v u, fun t => ?_⟩
  have curve : rankForm V A B + t • (g + t • rankForm V v u) =
      rankForm V (A + t • v) (B + t • u) := by
    ext M
    simp only [LinearMap.add_apply, LinearMap.smul_apply, h M, smul_eq_mul, rankForm,
      LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, mul_add, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  rw [curve]
  have hz := bad (Sum.elim (Function.uncurry (A + t • v)) (Function.uncurry (B + t • u)))
  simp only [eval_test] at hz
  simp only [rankForm, LinearMap.coe_mk, AddHom.coe_mk, d, Basis.span_apply]
  exact hz

omit [Infinite K] in
private theorem expand {I L : Type} [Fintype I] [Fintype L] (f : Dual K (I → L → K)) :
    ∃ u : I → L → K, ∀ M, f M = ∑ i, ∑ j, u i j * M i j := by
  let l i := f.comp (LinearMap.single K (fun _ : I => L → K) i)
  refine ⟨fun i j => l i (fun z => if j = z then 1 else 0), fun M => ?_⟩
  conv_lhs => rw [← Finset.univ_sum_single M, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change l i (M i) = _
  rw [LinearMap.pi_apply_eq_sum_univ]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- A coordinate cross detecting the enlarged span gives density, with no
restriction on the dimension or on the overlap of the rows and columns. -/
theorem dense_extra (hS : LinearIndependent K S) (hw : w ∉ span K (Set.range S))
    (a : Fin k → X) (b : Fin k → Y)
    (h : ∀ M ∈ span K (insert w (Set.range S)), (∀ i y, M (a i) y = 0) →
      (∀ i x, M x (b i) = 0) → M = 0) : DenseExtra (test K X Y k) S w := by
  let V := span K (insert w (Set.range S))
  let R : V →ₗ[K] (Fin k → Y → K) := LinearMap.pi fun i => (LinearMap.proj (a i)).comp V.subtype
  let D : V →ₗ[K] (Fin k → X → K) := LinearMap.pi fun i => LinearMap.pi fun x =>
    (LinearMap.proj (b i)).comp ((LinearMap.proj x).comp V.subtype)
  have inj : LinearMap.ker (R.prod D) = ⊥ := by
    refine eq_bot_iff.mpr fun M hM => Subtype.ext ?_
    change (R M, D M) = (0, 0) at hM
    exact h M M.property (fun i y => congrFun (congrFun (congrArg Prod.fst hM) i) y)
      (fun i x => congrFun (congrFun (congrArg Prod.snd hM) i) x)
  obtain ⟨g,hg⟩ := (R.prod D).exists_leftInverse_of_injective inj
  refine dense_of_onto hS hw (fun i x => if a i = x then 1 else 0)
    (fun i y => if b i = y then 1 else 0) (fun f => ?_)
  let L := f.comp g
  obtain ⟨u,hu⟩ := expand (L.comp (LinearMap.inl K _ _))
  obtain ⟨v,hv⟩ := expand (L.comp (LinearMap.inr K _ _))
  refine ⟨u,v,fun M => ?_⟩
  have split : f M = L (R M, 0) + L (0, D M) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    exact congrArg f (show g (R M, D M) = M from DFunLike.congr_fun hg M).symm
  rw [split]
  change (L.comp (LinearMap.inl K _ _)) (R M) + (L.comp (LinearMap.inr K _ _)) (D M) = _
  rw [hu,hv]
  simp [rankForm, R, D, ite_mul, mul_ite]

/-- The generic rectangle argument supplies a detecting pair of linear tests
when the enlarged space has dimension strictly below the next square. -/
theorem dense_extra_dim (hS : LinearIndependent K S) (hw : w ∉ span K (Set.range S))
    (h : finrank K (span K (insert w (Set.range S))) < (k+1)^2) :
    DenseExtra (test K X Y k) S w := by
  rw [sq] at h
  obtain ⟨A,B,onto⟩ := rectangle_dual _ k k h
  exact dense_of_onto hS hw A B onto

#check eval_test
#print axioms eval_test
#check dense_extra
#print axioms dense_extra
#check dense_extra_dim
#print axioms dense_extra_dim
end SliceCore.Corner.Cross
