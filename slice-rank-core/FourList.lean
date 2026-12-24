module

public import PairKernel

@[expose] public section
noncomputable section
namespace SliceCore.Block.FullPair
open Classical Module

variable {X Y Z F : Type} [Field F] {t k : ℕ}

/-- Fixed blocks away from the output in the list of Theorem 13. -/
structure FourList (X Y Z F : Type) (t k : ℕ) where
  left : Fin t → X → F
  right : Fin t → Y → F
  pair : Fin (k*k-1) → X → Y → F
  mixed : Fin t → X → Z → F

/-- The free blocks may depend on the output row. -/
def FourList.Generates (H : FourList X Y Z F t k) (T : X × Y × Z → F) : Prop :=
  ∃ (u : Fin t → Y → Z → F) (v : Fin t → X → Z → F)
    (w : Fin (k*k-1) → Z → F) (l : Fin t → Y → F), ∀ x y z,
    T (x,y,z) = (∑ i, H.left i x * u i y z) + (∑ i, H.right i y * v i x z) +
      (∑ i, H.pair i x y * w i z) + ∑ i, H.mixed i x z * l i y

theorem FourList.zero (H : FourList X Y Z F t k) : H.Generates 0 := by
  exact ⟨0, 0, 0, 0, by simp⟩

variable [Fintype X] [Fintype Y] [Fintype Z]

private theorem tail_test (V : Fin t → Fin k → Z → F) (hz : t*k < Fintype.card Z) :
    ∃ α : Dual F (Z → F), α ≠ 0 ∧ ∀ i j, α (V i j) = 0 := by
  let L : Dual F (Z → F) →ₗ[F] (Fin t × Fin k → F) :=
    LinearMap.pi fun p => Dual.eval F (Z → F) (V p.1 p.2)
  have small : finrank F (Fin t × Fin k → F) < finrank F (Dual F (Z → F)) := by
    simpa [finrank_pi] using hz
  obtain ⟨α, hα, nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := L) small)
  exact ⟨α, nz, fun i j => congrFun (show L α = 0 from hα) (i,j)⟩

omit [Fintype Z] in
private theorem separate (M : Matrix X Y F) (α : Dual F (Z → F))
    (hm : (fun x y => M x y) ≠ 0) (ha : α ≠ 0) : product M α ≠ 0 := by
  intro h
  apply hm
  funext x y
  by_contra nz
  apply ha
  apply LinearMap.ext
  intro v
  let T : X × Y × Z → F := fun p => if p.1 = x ∧ p.2.1 = y then v p.2.2 else 0
  have eq : (fun z => ∑ a, ∑ b, M a b * T (a,b,z)) = M x y • v := by
    funext z
    simp [T, ite_and, mul_ite]
  have hh := DFunLike.congr_fun h T
  rw [product_apply, eq, map_smul, smul_eq_mul, LinearMap.zero_apply] at hh
  exact (mul_eq_zero.mp hh).resolve_left nz

private theorem exchange_sum {I : Type} [Fintype I] (M : Matrix X Y F) (G : I → X → Y → F) :
    (∑ x, ∑ y, M x y * ∑ i, G i x y) = ∑ i, ∑ x, ∑ y, M x y * G i x y := by
  simp only [Finset.mul_sum]
  conv_lhs =>
    arg 2; ext x; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-- Every realization, not just a fixed choice of the pair matrix, lies in a
proper hyperplane. In particular no system can contain a basis of rows. -/
theorem FourList.annihilator (H : FourList X Y Z F t k) (hk : 0 < k)
    (hx : t+k ≤ Fintype.card X) (hy : t+k ≤ Fintype.card Y) (hz : t*k < Fintype.card Z) :
    ∃ φ : Dual F (X × Y × Z → F), φ ≠ 0 ∧ ∀ T, H.Generates T → φ T = 0 := by
  obtain ⟨a,b,ne,left,right,pair⟩ := pair_kernel H.left H.right H.pair hx hy
    (Nat.sub_lt (Nat.mul_pos hk hk) Nat.one_pos)
  let M : Matrix X Y F := Matrix.of fun x y => ∑ j, a j x * b j y
  let V (i : Fin t) (j : Fin k) (z : Z) := ∑ x, a j x * H.mixed i x z
  obtain ⟨α,ha,hV⟩ := tail_test V hz
  refine ⟨product M α, separate M α ne ha, ?_⟩
  rintro T ⟨u,v,w,l,eq⟩
  let c (i : Fin t) (j : Fin k) := ∑ y, b j y * l i y
  have trace : (fun z => ∑ x, ∑ y, M x y * T (x,y,z)) = ∑ i, ∑ j, c i j • V i j := by
    funext z
    have L (i : Fin t) : (∑ x, ∑ y, M x y * (H.left i x * u i y z)) = 0 := by
      simpa only [M, Matrix.of_apply, left, zero_mul, Finset.sum_const_zero] using
        unpack a b (fun x (_ : Unit) => H.left i x) (u i) () z
    have R (i : Fin t) : (∑ x, ∑ y, M x y * (H.right i y * v i x z)) = 0 := by
      simp_rw [mul_comm (H.right i _) (v i _ z)]
      simpa only [M, Matrix.of_apply, right, mul_zero, Finset.sum_const_zero] using
        unpack a b (v i) (fun y (_ : Unit) => H.right i y) z ()
    have P (i : Fin (k*k-1)) : (∑ x, ∑ y, M x y * (H.pair i x y * w i z)) = 0 := by
      simp only [← mul_assoc, ← Finset.sum_mul]
      exact (congrArg (· * w i z) (pair i)).trans (zero_mul _)
    have Q (i : Fin t) : (∑ x, ∑ y, M x y * (H.mixed i x z * l i y)) =
        ∑ j, c i j * V i j z := by
      simpa only [M, Matrix.of_apply, c, V, mul_comm] using
        unpack a b (H.mixed i) (fun y (_ : Unit) => l i y) z ()
    simp only [eq, mul_add, Finset.sum_add_distrib, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [exchange_sum M (fun i x y => H.left i x * u i y z),
      exchange_sum M (fun i x y => H.right i y * v i x z),
      exchange_sum M (fun i x y => H.pair i x y * w i z),
      exchange_sum M (fun i x y => H.mixed i x z * l i y)]
    simp only [L,R,P,Q,Finset.sum_const_zero,zero_add]
  rw [product_apply, trace]
  simp only [map_sum, map_smul, hV, smul_zero, Finset.sum_const_zero]

theorem FourList.misses_basis {I : Type} (H : FourList X Y Z F t k)
    (hk : 0 < k) (hx : t+k ≤ Fintype.card X) (hy : t+k ≤ Fintype.card Y)
    (hz : t*k < Fintype.card Z) (R : Basis I F (X × Y × Z → F)) :
    ¬ ∀ i, H.Generates (R i) := by
  obtain ⟨φ,ne,h⟩ := H.annihilator hk hx hy hz
  intro all
  exact ne (R.ext fun i => h _ (all i))

#check FourList.annihilator
#print axioms FourList.annihilator
#check FourList.misses_basis
#print axioms FourList.misses_basis
end SliceCore.Block.FullPair
