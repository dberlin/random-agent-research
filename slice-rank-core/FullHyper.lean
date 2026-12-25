module

public import FullHyperPair

@[expose] public section
noncomputable section
namespace SliceCore.Block.FullPair
open Classical Module

variable {X Y Z F : Type} [Field F] {t k : ℕ}

/-- The subspace obtained by varying just the four free multipliers. -/
def FourList.generated (H : FourList X Y Z F t k) : Submodule F (X × Y × Z → F) where
  carrier := {T | H.Generates T}
  zero_mem' := H.zero
  add_mem' := by
    rintro T U ⟨u,v,w,l,h⟩ ⟨u',v',w',l',h'⟩
    refine ⟨u+u', v+v', w+w', l+l', fun x y z => ?_⟩
    simp only [Pi.add_apply, h, h', mul_add, Finset.sum_add_distrib]
    ac_rfl
  smul_mem' := by
    rintro a T ⟨u,v,w,l,h⟩
    refine ⟨a • u, a • v, a • w, a • l, fun x y z => ?_⟩
    simp only [Pi.smul_apply, h, smul_add, mul_smul_comm, Finset.smul_sum]

theorem FourList.mem_generated (H : FourList X Y Z F t k) (T : X × Y × Z → F) :
    T ∈ H.generated ↔ H.Generates T := Iff.rfl

variable [Fintype X] [Fintype Y]

/-- Matrix units are differences of matrices of exact rank k. -/
theorem rank_unit_difference [DecidableEq X] [DecidableEq Y] (hk : 0 < k)
    (hx : k ≤ Fintype.card X) (hy : k+1 ≤ Fintype.card Y) (x : X) (y : Y) :
    ∃ A B : Matrix X Y F, A.rank = k ∧ B.rank = k ∧ A - B = Matrix.single x y 1 := by
  obtain ⟨A,B,h⟩ := unit_difference (F := F) hk hx hy x y
  exact ⟨A.matrix, B.matrix, A.rank, B.rank, h⟩

theorem rank_matrix_span (hk : 0 < k) (hx : k ≤ Fintype.card X) (hy : k+1 ≤ Fintype.card Y) :
    Submodule.span F {M : Matrix X Y F | M.rank = k} = ⊤ := by
  apply top_unique
  rw [← (Matrix.stdBasis F X Y).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨x,y⟩,rfl⟩
  obtain ⟨A,B,ha,hb,eq⟩ := rank_unit_difference (F := F) hk hx hy x y
  rw [Matrix.stdBasis_eq_single, ← eq]
  exact Submodule.sub_mem _ (Submodule.subset_span ha) (Submodule.subset_span hb)

/-- The coefficient matrix acts on an unrestricted matrix of inputs. -/
def matrixDual : Matrix X Y F →ₗ[F] Dual F (X → Y → F) where
  toFun M :=
    { toFun := fun T => ∑ x, ∑ y, M x y * T x y
      map_add' := by intros; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.mul_sum, mul_left_comm] }
  map_add' := by intros; apply LinearMap.ext; intro; simp [add_mul, Finset.sum_add_distrib]
  map_smul' := by intros; apply LinearMap.ext; intro; simp [Finset.mul_sum, mul_assoc]

theorem matrixDual_apply (M : Matrix X Y F) (T : X → Y → F) :
    matrixDual M T = ∑ x, ∑ y, M x y * T x y := rfl

/-- Read the rank of an arbitrary matrix functional on the matrix units. -/
def matrixCoefficients (φ : Dual F (X → Y → F)) : Matrix X Y F :=
  Matrix.of fun x y => φ (fun i j => Matrix.single x y (1 : F) i j)

theorem matrixDual_coefficients (φ : Dual F (X → Y → F)) :
    matrixDual (matrixCoefficients φ) = φ := by
  let b := (Matrix.stdBasis F X Y).map (Matrix.ofLinearEquiv F).symm
  apply b.ext
  rintro ⟨x,y⟩
  unfold b
  rw [Basis.map_apply, Matrix.stdBasis_eq_single, matrixDual_apply]
  change (∑ i, ∑ j, matrixCoefficients φ i j * Matrix.single x y (1 : F) i j) =
    matrixCoefficients φ x y
  simp [Matrix.single_apply, ite_and, mul_ite]

/-- Spanning in the actual dual, not only in the space of coefficient matrices. -/
theorem rank_dual_span (hk : 0 < k) (hx : k ≤ Fintype.card X) (hy : k+1 ≤ Fintype.card Y) :
    Submodule.span F (matrixDual '' {M : Matrix X Y F | M.rank = k}) = ⊤ := by
  rw [Submodule.span_image, rank_matrix_span hk hx hy, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr fun φ => ⟨_, matrixDual_coefficients φ⟩

variable [Fintype Z]

/-- A single fixed list generates exactly the kernel of any rank-k matrix
functional times any nonzero third functional. The parameter t is free;
taking t = k² gives the sizes and the list in Theorem 13. -/
theorem full_hyperplane (M : Matrix X Y F) (hr : M.rank = k) (α : Dual F (Z → F))
    (ha : α ≠ 0) (hk : 0 < k) (hx : Fintype.card X = t+k) (hy : Fintype.card Y = t+k)
    (hz : Fintype.card Z = t*k+1) :
    product M α ≠ 0 ∧ ∃ H : FourList X Y Z F t k, H.generated = LinearMap.ker (product M α) := by
  obtain ⟨f,g,A,ker⟩ := rank_kernel_generators M hr hk hx hy
  obtain ⟨G,pack⟩ := rank_tail_batches M hr α ha hz
  let H : FourList X Y Z F t k := ⟨f,g,A,G⟩
  have incl : LinearMap.ker (product M α) ≤ H.generated := by
    intro T hT
    obtain ⟨l,hl⟩ := pack (fun z => ∑ x, ∑ y, M x y * T (x,y,z)) hT
    let R (z : Z) (x : X) (y : Y) := T (x,y,z) - ∑ i, G i x z * l i y
    have zero (z : Z) : (∑ x, ∑ y, M x y * R z x y) = 0 := by
      simp only [R, mul_sub, Finset.sum_sub_distrib, hl, sub_self]
    choose u v w eq using fun z => ker (R z) (zero z)
    exact ⟨fun i y z => u z i y, fun i x z => v z i x, fun i z => w z i, l,
      fun x y z => sub_eq_iff_eq_add.mp (eq z x y)⟩
  -- Every list is proper. Thus the inclusion from the construction is exact.
  obtain ⟨φ,ne,ann⟩ := H.annihilator hk hx.ge hy.ge (by omega)
  have bound : H.generated ≤ LinearMap.ker φ := fun T h => ann T h
  have nz : product M α ≠ 0 := by
    intro h
    rw [LinearMap.ker_eq_top.mpr h] at incl
    exact ne (LinearMap.ker_eq_top.mp (top_unique (incl.trans bound)))
  refine ⟨nz, H, (Submodule.eq_of_le_of_finrank_le incl ?_).symm⟩
  apply (Submodule.finrank_mono bound).trans
  have h₁ := Dual.finrank_ker_add_one_of_ne_zero ne
  have h₂ := Dual.finrank_ker_add_one_of_ne_zero nz
  omega

/-- Equivalent statement with a functional as input rather than a matrix,
and the free multipliers exposed by `FourList.Generates`. -/
theorem functional_hyperplane (φ : Dual F (X → Y → F)) (hr : (matrixCoefficients φ).rank = k)
    (α : Dual F (Z → F)) (ha : α ≠ 0) (hk : 0 < k)
    (hx : Fintype.card X = t+k) (hy : Fintype.card Y = t+k) (hz : Fintype.card Z = t*k+1) :
    ∃ H : FourList X Y Z F t k, ∀ T, H.Generates T ↔ α (fun z => φ (fun x y => T (x,y,z))) = 0 := by
  obtain ⟨H,eq⟩ := (full_hyperplane _ hr α ha hk hx hy hz).2
  refine ⟨H, fun T => ?_⟩
  rw [← FourList.mem_generated, eq, LinearMap.mem_ker]
  change α (fun z => matrixDual (matrixCoefficients φ) (fun x y => T (x,y,z))) = 0 ↔ _
  rw [matrixDual_coefficients]

theorem rank_product_span (hk : 0 < k) (hx : k ≤ Fintype.card X) (hy : k+1 ≤ Fintype.card Y) :
    Submodule.span F {ψ : Dual F (X × Y × Z → F) |
      ∃ (M : Matrix X Y F) (α : Dual F (Z → F)), M.rank = k ∧ α ≠ 0 ∧ ψ = product M α} = ⊤ := by
  apply top_unique
  rw [← span_products (F := F) (Z := Z) hk hx hy]
  apply Submodule.span_mono
  rintro _ ⟨⟨P,z⟩,rfl⟩
  refine ⟨P.matrix, LinearMap.proj z, P.rank, ?_, rfl⟩
  exact fun h => one_ne_zero (congrArg (fun l : Dual F (Z → F) => l (fun _ => 1)) h)

/-- The dual basis consists entirely of the stated products. For each omitted
row its own list realizes exactly the corresponding coordinate hyperplane. -/
theorem full_hyperplane_basis (hk : 0 < k) (ht : 0 < t)
    (hx : Fintype.card X = t+k) (hy : Fintype.card Y = t+k) (hz : Fintype.card Z = t*k+1) :
    ∃ (R : Basis (X × Y × Z) F (X × Y × Z → F))
      (M : X × Y × Z → Matrix X Y F) (α : X × Y × Z → Dual F (Z → F))
      (H : X × Y × Z → FourList X Y Z F t k),
      (∀ L : FourList X Y Z F t k, ¬ ∀ i, L.Generates (R i)) ∧
      ∀ i, (M i).rank = k ∧ α i ≠ 0 ∧ R.dualBasis i = product (M i) (α i) ∧
        (H i).generated = LinearMap.ker (R.dualBasis i) ∧
        ∀ j, (H i).Generates (R j) ↔ i ≠ j := by
  obtain ⟨R,P,z,pair⟩ := isolated_rows (F := F) (X := X) (Y := Y) (Z := Z) hk
    (by omega) (by omega)
  let α (i : X × Y × Z) : Dual F (Z → F) := LinearMap.proj (z i)
  have nz (i) : α i ≠ 0 := fun h => one_ne_zero
    (congrArg (fun l : Dual F (Z → F) => l (fun _ => 1)) h)
  choose H eq using fun i => (full_hyperplane _ (P i).rank (α i) (nz i) hk hx hy hz).2
  refine ⟨R, fun i => (P i).matrix, α, H,
    fun L => L.misses_basis hk hx.ge hy.ge (by omega) R, fun i => ?_⟩
  have dual : R.dualBasis i = product (P i).matrix (α i) := by
    apply R.ext
    intro j
    rw [Basis.dualBasis_apply_self, product_apply, LinearMap.proj_apply, pair]
    simp [eq_comm]
  refine ⟨(P i).rank, nz i, dual, by rw [dual,eq], fun j => ?_⟩
  rw [← FourList.mem_generated, eq, ← dual, LinearMap.mem_ker, Basis.dualBasis_apply_self]
  by_cases e : i = j <;> simp [e,Ne.symm]

#check rank_unit_difference
#print axioms rank_unit_difference
#check rank_matrix_span
#print axioms rank_matrix_span
#check matrixDual_apply
#print axioms matrixDual_apply
#check matrixDual_coefficients
#print axioms matrixDual_coefficients
#check rank_dual_span
#print axioms rank_dual_span
#check FourList.mem_generated
#print axioms FourList.mem_generated
#check full_hyperplane
#print axioms full_hyperplane
#check functional_hyperplane
#print axioms functional_hyperplane
#check rank_product_span
#print axioms rank_product_span
#check full_hyperplane_basis
#print axioms full_hyperplane_basis
end SliceCore.Block.FullPair
