module

public import JointPrice
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.RingTheory.Derivation.Basic

@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel
open Classical Module Submodule

variable {F X Y : Type*} [Field F]

/-- Sum of the cylinder of matrices with columns in `U` and that of matrices
with rows in `V`. -/
def cylinders (U : Submodule F (X → F)) (V : Submodule F (Y → F)) :
    Submodule F (X → Y → F) :=
  (⨅ j : Y, U.comap (LinearMap.pi fun i : X => (LinearMap.proj j).comp (LinearMap.proj i))) ⊔
    (⨅ i : X, V.comap (LinearMap.proj i))

/-- Both supports are taken over the entire space, not a single matrix. -/
def columns (K : Submodule F (X → Y → F)) : Submodule F (X → F) :=
  span F (Set.range fun p : K × Y => fun i => p.1.val i p.2)

def rows (K : Submodule F (X → Y → F)) : Submodule F (Y → F) :=
  span F (Set.range fun p : K × X => p.1.val p.2)

private theorem column_mem {K : Submodule F (X → Y → F)} (A : K) (j : Y) :
    (fun i => A.val i j) ∈ columns K := subset_span ⟨(A,j), rfl⟩

private theorem row_mem {K : Submodule F (X → Y → F)} (A : K) (i : X) :
    A.val i ∈ rows K := subset_span ⟨(A,i), rfl⟩

def derivative (D : Derivation ℤ F F) (A : X → Y → F) : X → Y → F :=
  fun i j => D (A i j)

/-- Differentiate `P A = A` for a projection onto the joint column support.
`P (D A)` has columns there, and `(D P) A` has rows in the joint row support.
This avoids choosing a rank factorization for each kernel member. -/
theorem derivative_mem [Fintype X] (K : Submodule F (X → Y → F)) (A : K)
    (D : Derivation ℤ F F) : derivative D A ∈ cylinders (columns K) (rows K) := by
  obtain ⟨L, hL⟩ := (columns K).exists_isCompl
  let P := (columns K).projection L hL
  let B (i : X) := ∑ k, D (P (fun z => if k = z then 1 else 0) i) • A.val k
  refine mem_sup.mpr ⟨fun i j => P (fun k => D (A.val k j)) i,
    (mem_iInf _).mpr (fun j => projection_apply_mem hL (fun k => D (A.val k j))), B,
    (mem_iInf _).mpr (fun i => by
      change B i ∈ rows K
      exact (rows K).sum_mem (fun k _ => (rows K).smul_mem _ (row_mem A k))), ?_⟩
  funext i j
  have eq : P (fun k => A.val k j) = fun k => A.val k j :=
    projection_apply_of_mem_left hL (column_mem A j)
  rw [LinearMap.pi_apply_eq_sum_univ] at eq
  have h := congrArg D (congrFun eq i)
  change P (fun k => D (A.val k j)) i + B i j = D (A.val i j)
  rw [LinearMap.pi_apply_eq_sum_univ]
  simp only [B, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, D.leibniz,
    Finset.sum_add_distrib, mul_comm, add_comm] at h ⊢
  exact h

variable [Fintype X] [Fintype Y]

/-- The two contractions `A y` and `xᵀ A` on the same input. -/
def evaluation (x : X → F) (y : Y → F) : (X → Y → F) →ₗ[F] (X → F) × (Y → F) where
  toFun A := (fun i => ∑ j, y j * A i j, fun j => ∑ i, x i * A i j)
  map_add' _ _ := by simp [mul_add, Finset.sum_add_distrib, Pi.add_def]
  map_smul' c _ := by simp [Pi.smul_def, Finset.mul_sum, mul_left_comm c]

def kernel (W : Submodule F (X → Y → F)) (x : X → F) (y : Y → F) :=
  W ⊓ LinearMap.ker (evaluation x y)

/-- Independent coordinate derivatives need only stay in `W` on members of `K`.
The variables on the other axis are held constant. -/
def Partials {I J : Type*} (W K : Submodule F (X → Y → F)) (u : I → F) (v : J → F) : Prop :=
  ∀ i, ∃ D : Derivation ℤ F F, (∀ k, D (u k) = if i = k then 1 else 0) ∧
    (∀ j, D (v j) = 0) ∧ ∀ A : K, derivative D A ∈ W

private theorem diff_zero {I : Type*} [Fintype I] (D : Derivation ℤ F F)
    (u v : I → F) (h : ∑ i, u i * v i = 0) :
    -(∑ i, u i * D (v i)) = ∑ i, D (u i) * v i := by
  have d := congrArg D h
  simp only [map_sum, D.leibniz, smul_eq_mul, Finset.sum_add_distrib, map_zero] at d
  rw [neg_eq_iff_add_eq_zero]
  simpa only [mul_comm, add_comm] using d

/-- Differentiating both zero equations gives a simultaneous image witness;
the derivative belongs to the priced intersection, not just to `W`. -/
private theorem image_witness (W : Submodule F (X → Y → F)) (x : X → F) (y : Y → F)
    (A : kernel W x y) (D : Derivation ℤ F F) (hD : derivative D A ∈ W) :
    evaluation (D ∘ x) (D ∘ y) A ∈
      (W ⊓ cylinders (columns (kernel W x y)) (rows (kernel W x y))).map (evaluation x y) := by
  have zero : evaluation x y A = 0 := A.property.2
  refine ⟨-derivative D A, Submodule.neg_mem _ ⟨hD, derivative_mem _ A D⟩, ?_⟩
  rw [map_neg]
  exact Prod.ext (funext fun i => diff_zero D y (A.val i) (congrFun (congrArg Prod.fst zero) i))
    (funext fun j => diff_zero D x (fun i => A.val i j) (congrFun (congrArg Prod.snd zero) j))

/-- Theorem 24, both axes allowed: every pair of joint support vectors is
realized by one matrix in the priced intersection. -/
theorem joint_image (W : Submodule F (X → Y → F)) (x : X → F) (y : Y → F)
    (dx : Partials W (kernel W x y) x y) (dy : Partials W (kernel W x y) y x) :
    let K := kernel W x y
    (columns K).prod (rows K) ≤ (W ⊓ cylinders (columns K) (rows K)).map (evaluation x y) := by
  let K := kernel W x y
  let S := (W ⊓ cylinders (columns K) (rows K)).map (evaluation x y)
  have left : columns K ≤ S.comap (LinearMap.inl F _ _) := by
    apply span_le.mpr
    rintro _ ⟨⟨A,j⟩,rfl⟩
    obtain ⟨D,dj,d0,stable⟩ := dy j
    change (fun i => A.val i j, 0) ∈ S
    have eq : evaluation (D ∘ x) (D ∘ y) A = (fun i => A.val i j, 0) := by
      ext <;> simp [evaluation, dj, d0, ite_mul]
    rw [← eq]
    exact image_witness W x y A D (stable A)
  have right : rows K ≤ S.comap (LinearMap.inr F _ _) := by
    apply span_le.mpr
    rintro _ ⟨⟨A,i⟩,rfl⟩
    obtain ⟨D,di,d0,stable⟩ := dx i
    change (0, A.val i) ∈ S
    have eq : evaluation (D ∘ x) (D ∘ y) A = (0, A.val i) := by
      ext <;> simp [evaluation, di, d0, ite_mul]
    rw [← eq]
    exact image_witness W x y A D (stable A)
  change (columns K).prod (rows K) ≤ S
  rintro ⟨u,v⟩ huv
  have h : (u, (0 : Y → F)) + ((0 : X → F), v) ∈ S := S.add_mem (left huv.1) (right huv.2)
  simpa only [Prod.mk_add_mk, add_zero, zero_add] using h

/-- Theorem 24, both axes allowed. The local replacement price and independent
derivatives bound the actual joint kernel in `W` by the slack. -/
theorem finrank_kernel_le (W : Submodule F (X → Y → F)) (x : X → F) (y : Y → F)
    (dx : Partials W (kernel W x y) x y) (dy : Partials W (kernel W x y) y x)
    (e : ℕ) (price : ∀ (U : Submodule F (X → F)) (V : Submodule F (Y → F)),
      finrank F (W ⊓ cylinders U V : Submodule F (X → Y → F)) ≤ finrank F U + finrank F V + e) :
    finrank F (kernel W x y) ≤ e := by
  let K := kernel W x y
  let U := columns K
  let V := rows K
  let J := W ⊓ cylinders U V
  let E := evaluation x y
  have inside : K ≤ J ⊓ LinearMap.ker E := by
    intro A hA
    exact ⟨⟨hA.1, Submodule.mem_sup_left ((mem_iInf _).mpr (fun j => column_mem (K := K) ⟨A,hA⟩ j))⟩,
      hA.2⟩
  have dim := (E.domRestrict J).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← finrank_map_subtype_eq J (Submodule.comap J.subtype (LinearMap.ker E)),
    map_comap_subtype] at dim
  have image : finrank F (U.prod V) ≤ finrank F (J.map E) :=
    Submodule.finrank_mono (joint_image W x y dx dy)
  rw [(U.prodEquiv V).finrank_eq, Module.finrank_prod] at image
  exact Nat.le_of_add_le_add_left ((Nat.add_le_add image (Submodule.finrank_mono inside)).trans
    (dim.le.trans (price U V)))

omit [Fintype X] [Fintype Y] in
/-- A coordinate derivative preserves the entire span if it kills the
entries of the original generators, even for moving coefficients. -/
theorem derivative_span {I : Type*} (g : I → X → Y → F) (D : Derivation ℤ F F)
    (constant : ∀ i x y, D (g i x y) = 0) {A : X → Y → F}
    (hA : A ∈ span F (Set.range g)) : derivative D A ∈ span F (Set.range g) := by
  induction hA using Submodule.span_induction with
  | mem A h =>
    obtain ⟨i, rfl⟩ := h
    have h0 : derivative D (g i) = 0 := funext fun x => funext fun y => constant i x y
    rw [h0]
    exact zero_mem _
  | zero =>
    have h0 : derivative D (0 : X → Y → F) = 0 := by ext; simp [derivative]
    rw [h0]
    exact zero_mem _
  | add A B _ _ ha hb =>
    have hadd : derivative D (A + B) = derivative D A + derivative D B := by
      ext; simp [derivative]
    rw [hadd]
    exact add_mem ha hb
  | smul c A ha ih =>
    have hmul : derivative D (c • A) = c • derivative D A + D c • A := by
      ext; simp [derivative, D.leibniz, mul_comm]
    rw [hmul]
    exact add_mem (Submodule.smul_mem _ _ ih) (Submodule.smul_mem _ _ ha)

section Replacement
variable {k P Q I Z : Type} [Field k] [Fintype P] [Fintype Q] [Fintype I]

/-- The two-axis detection estimate directly from competing presentations
of the given fibres. Only the entries of the generators must be constant. -/
theorem kernel_of_replacements (g : I → P → Q → k) (L : Submodule k (P → Q → k))
    (row : Z → P → Q → k) (x : P → k) (y : Q → k) (e : ℕ)
    (given : ∀ z, row z ∈ L ⊔ span k (Set.range g))
    (near : ∀ (U : Submodule k (P → k)) (V : Submodule k (Q → k))
      (J : Type) [Fintype J] (u : J → I), Function.Injective u →
      (∀ z, row z ∈ L ⊔ (span k (Set.range (g ∘ u)) ⊔ cylinders U V)) →
      Fintype.card I ≤ Fintype.card J + (finrank k U + finrank k V) + e)
    (diff : ∀ a : P ⊕ Q, ∃ D : Derivation ℤ k k,
      (∀ b, D (Sum.elim x y b) = if a = b then 1 else 0) ∧
      ∀ i p q, D (g i p q) = 0) :
    finrank k (kernel (span k (Set.range g)) x y) ≤ e := by
  apply finrank_kernel_le _ _ _ _ _ e
  · intro U V
    exact Joint.local_price g (cylinders U V) L row _ e given (near U V)
  · intro p
    obtain ⟨D,hD,hg⟩ := diff (.inl p)
    exact ⟨D, fun i => by simpa using hD (.inl i), fun j => by simpa using hD (.inr j),
      fun A => derivative_span g D hg A.property.1⟩
  · intro q
    obtain ⟨D,hD,hg⟩ := diff (.inr q)
    exact ⟨D, fun j => by simpa using hD (.inr j), fun i => by simpa using hD (.inl i),
      fun A => derivative_span g D hg A.property.1⟩

end Replacement

#check derivative_span
#print axioms derivative_span
#check kernel_of_replacements
#print axioms kernel_of_replacements
#check derivative_mem
#print axioms derivative_mem
#check joint_image
#print axioms joint_image
#check finrank_kernel_le
#print axioms finrank_kernel_le

end SliceCore.Block.JointKernel
