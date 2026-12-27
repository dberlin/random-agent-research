module

public import MultiAnchorSeparate
public import MultiAnchorBorder
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
noncomputable section
namespace Anchor.Multi
open Classical Finset Matrix MvPolynomial

variable {I J W F : Type*} {n : I → ℕ} [Fintype I] [Field F]

def rowWeight (z : I → Bool) (x : Row n) (p : Tuple n) : F :=
  ∏ i, if z i then -pick (x i) (tag true (p i)) else pick (x i) (tag false (p i))

def colWeight (z : I → Bool) (x : Row n) (p : Tuple n) : F :=
  ∏ i, if z i then pick (x i) (tag false (p i)) else pick (x i) (tag true (p i))

theorem weight_sum (x y : Row n) (p : Cell n) :
    weight (R := F) x y p = ∑ z : I → Bool, rowWeight z x ((swap z).symm p).1 *
      colWeight z y ((swap z).symm p).2 := by
  let f (i : I) (b : Bool) : F := if b then -pick (x i) (tag true (p.2 i)) * pick (y i) (tag false (p.1 i))
    else pick (x i) (tag false (p.1 i)) * pick (y i) (tag true (p.2 i))
  have k (i) : kernel (R := F) (x i) (y i) (p.1 i) (p.2 i) = ∑ b, f i b := by
    simp [kernel,f,sub_eq_add_neg,add_comm,mul_comm]
  simp only [weight,k,Fintype.prod_sum,rowWeight,colWeight,← prod_mul_distrib]
  apply sum_congr rfl; intro z _; apply prod_congr rfl; intro i _
  cases h : z i <;> simp [swap,f,h]

variable [Fintype W] [DecidableEq W]

def rowMap (pos : J → Row n × W) (z : I → Bool) : Matrix J (Tuple n × W) F :=
  of fun i p => if p.2 = (pos i).2 then rowWeight z (pos i).1 p.1 else 0

def colMap (pos : J → Row n × W) (z : I → Bool) : Matrix (Tuple n × W) J F :=
  of fun p i => if p.2 = (pos i).2 then colWeight z (pos i).1 p.1 else 0

omit [Fintype W] [DecidableEq W] in
theorem decompose (pos : J → Row n × W) (U : Tensor n W F) (i j : J) :
    minor pos U i j = ∑ z, ∑ p : Cell n,
      rowWeight z (pos i).1 p.1 * colWeight z (pos j).1 p.2 * U (swap z p) (pos i).2 (pos j).2 := by
  rw [minor_entry]
  simp only [weight_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl; intro z _
  conv => lhs; rw [← Equiv.sum_comp (swap z)]
  simp only [Equiv.symm_apply_apply]

theorem flatten_sum (pos : J → Row n × W) (U : Tensor n W F) :
    minor pos U = ∑ z, rowMap pos z * flat U z * colMap pos z := by
  ext i j; rw [decompose,Matrix.sum_apply]
  apply sum_congr rfl; intro z _
  simp [rowMap,colMap,Matrix.mul_apply,Fintype.sum_prod_type,flat,ite_mul,mul_ite,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _; ac_rfl

omit [Fintype I] [DecidableEq W] in
theorem rank_add (A B : Matrix W W F) : (A+B).rank ≤ A.rank+B.rank := by
  rw [Matrix.rank,Matrix.rank,Matrix.rank,Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le A.mulVecLin B.mulVecLin)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

variable [Fintype J]

theorem common_bound (pos : J → Row n × W) (U : Tensor n W F) (t : ℕ)
    (h : ∀ z, (flat U z).rank ≤ t) : (minor pos U).rank ≤ 2 ^ Fintype.card I * t := by
  let M (z) := rowMap pos z * flat U z * colMap pos z
  have le (s : Finset (I → Bool)) : (∑ z ∈ s, M z).rank ≤ s.card * t := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert z s hz ih =>
      rw [sum_insert hz,card_insert_of_notMem hz,add_mul,one_mul,add_comm (s.card * t)]
      exact (rank_add _ _).trans (add_le_add ((rank_mul_le_left _ _).trans
        ((rank_mul_le_right _ _).trans (h z))) ih)
  rw [flatten_sum]
  simpa only [card_univ,Fintype.card_fun,Fintype.card_bool] using le univ

def Simultaneous (T : Tensor n W F) (t : ℕ) : Prop :=
  ∀ q : MvPolynomial (Coord n W) (AlgebraicClosure F),
    (∀ U : Tensor n W (AlgebraicClosure F), (∀ z, (flat U z).rank ≤ t) →
      eval (project (RingHom.id _) U) q = 0) →
    eval (project (algebraMap F (AlgebraicClosure F)) T) q = 0

variable [DecidableEq J]

theorem simultaneous_lower {T : Tensor n W F} {t : ℕ} (h : Simultaneous T t)
    (pos : J → Row n × W) (inv : ∃ D, minor pos T * D = 1) : Fintype.card J ≤ 2 ^ Fintype.card I * t := by
  obtain ⟨D,e⟩ := inv
  have v := congrArg Matrix.det e
  rw [det_mul,det_one] at v
  have ne := left_ne_zero_of_mul (v.trans_ne one_ne_zero)
  let φ := algebraMap F (AlgebraicClosure F)
  let M := flatten pos (fun x => (X x : MvPolynomial (Coord n W) (AlgebraicClosure F)))
  have ev (z : Coord n W → AlgebraicClosure F) : eval z M.det = (flatten pos z).det := by
    unfold M; rw [map_flatten_det]; simp [Function.comp_def]
  by_contra! bad
  apply (show φ (minor pos T).det ≠ 0 by simpa only [map_zero] using φ.injective.ne ne)
  unfold minor; rw [map_flatten_det]
  change (flatten pos (project φ T)).det = 0
  rw [← ev]; apply h
  intro U hu; rw [ev]; by_contra nz
  have bound := common_bound pos U t hu
  rw [minor,rank_of_det_ne_zero nz] at bound
  exact not_lt_of_ge bound bad

end Anchor.Multi
end
