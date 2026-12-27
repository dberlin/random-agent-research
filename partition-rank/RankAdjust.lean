module

public import RankInterpolate

@[expose] public section
noncomputable section
namespace PartitionRank.Chart
open Classical Finset Matrix

variable {J X R : Type*} [CommRing R] [Fintype X] {n : ℕ}

structure Block (J X : Type*) where
  n : ℕ
  u : Fin n → J
  v : Fin n → X

namespace Block
variable (B : Block J X)

def mat (M : J → X → R) : Matrix (Fin B.n) (Fin B.n) R :=
  Matrix.of fun i j => M (B.u i) (B.v j)

def err (M : J → X → R) (w : X → R) (i : Fin B.n) :=
  ∑ x, M (B.u i) x * w x

def correct (M : J → X → R) (d : R) (w : X → R) : Fin B.n → R :=
  d • ((B.mat M).adjugate *ᵥ B.err M w)

def adjust (M : J → X → R) (d : R) (w : X → R) (x : X) :=
  (d * (B.mat M).det) * w x - ∑ i, if B.v i = x then B.correct M d w i else 0

theorem solves (M : J → X → R) (d : R) (w : X → R) (i : Fin B.n) :
    ∑ x, M (B.u i) x * B.adjust M d w x = 0 := by
  have e : B.mat M *ᵥ B.correct M d w = (d * (B.mat M).det) • B.err M w := by
    rw [correct,Matrix.mulVec_smul,Matrix.mulVec_mulVec,Matrix.mul_adjugate,
      Matrix.smul_mulVec,Matrix.one_mulVec,smul_smul]
  simp only [adjust,mul_sub,sum_sub_distrib,sub_eq_zero]
  calc
    _ = ((d * (B.mat M).det) • B.err M w) i := by
      simp [err,mul_sum,mul_left_comm]
    _ = (B.mat M *ᵥ B.correct M d w) i := congrFun e.symm i
    _ = _ := by
      simp only [mul_sum]
      rw [sum_comm (s := univ) (t := univ)]
      simp [Matrix.mulVec,dotProduct,mat,mul_ite]

theorem fixed (M : J → X → R) (d : R) (w : X → R)
    (unit : d * (B.mat M).det = 1) (sol : ∀ j, ∑ x, M j x * w x = 0) :
    B.adjust M d w = w := by
  have z : B.err M w = 0 := funext fun i => sol (B.u i)
  funext x; simp [adjust,unit,correct,z]

theorem support (M : J → X → R) (d : R) (w : X → R) {S : Set X} (hv : ∀ i, B.v i ∈ S)
    (hw : ∀ x, x ∉ S → w x = 0) (x : X) (h : x ∉ S) : B.adjust M d w x = 0 := by
  have ne (i : Fin B.n) : B.v i ≠ x := fun e => h (e ▸ hv i)
  simp [adjust,ne,hw _ h]

omit [Fintype X] in
theorem natural_mat {S : Type*} [CommRing S] (ψ : R →+* S) (M : J → X → R) :
    ψ (B.mat M).det = (B.mat (fun j x => ψ (M j x))).det := by
  rw [RingHom.map_det]; rfl

theorem natural {S : Type*} [CommRing S] (ψ : R →+* S) (M : J → X → R)
    (d : R) (w : X → R) (x : X) :
    ψ (B.adjust M d w x) = B.adjust (fun j x => ψ (M j x)) (ψ d) (ψ ∘ w) x := by
  have h (i j : Fin B.n) : ψ ((B.mat M).adjugate i j) =
      (B.mat (fun j x => ψ (M j x))).adjugate i j := by
    have e := congrArg (fun A => A i j) (RingHom.map_adjugate ψ (B.mat M))
    exact e
  simp only [adjust,correct,Pi.smul_apply,smul_eq_mul,mulVec,dotProduct,err,
    apply_ite ψ,map_zero,map_sub,map_mul,map_sum,B.natural_mat,h,Function.comp_apply]

end Block
end PartitionRank.Chart
end
