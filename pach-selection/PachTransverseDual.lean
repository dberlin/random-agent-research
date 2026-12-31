module

public import PachTransverse

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex.Parameters.Center
open Finset Matrix Orthant
variable {n : ℕ} {T : FacetSimplex n} {P : T.Parameters}
local notation "ι" => Fin (n+2)
variable {I : Finset (Fin (n+2))} (C : P.Center I)

/-- The rescaled inward normals are dual to the transverse generators. -/
def dual (T : FacetSimplex n) (i : ι) := -(T.height i)⁻¹ • T.u i

lemma dual_ray {i : ι} (hi : i ∈ I) (j : ι) :
    dual T i ⬝ᵥ C.ray j = if i = j then 1 else 0 := by
  rw [dual,smul_dotProduct,C.normal_ray hi,smul_eq_mul]
  split
  · rw [neg_mul_neg,inv_mul_cancel₀ (T.height_pos _).ne']
  · simp

lemma ray_difference (i j : ι) : C.ray i-C.ray j = T.v i-T.v j := by unfold ray v; abel

/-- Testing against all projected rays suffices because their differences
span the ambient space. -/
lemma ray_expansion {i : ι} (hi : i ∈ I) :
    C.ray i = ∑ k ∈ I, (C.ray i ⬝ᵥ C.ray k) • dual T k := by
  let z := ∑ k ∈ I, (C.ray i ⬝ᵥ C.ray k) • dual T k
  have he (j : ι) : z ⬝ᵥ C.ray j = C.ray i ⬝ᵥ C.ray j := by
    have h (k : ι) (hk : k ∈ I) : ((C.ray i ⬝ᵥ C.ray k) • dual T k) ⬝ᵥ C.ray j =
        if k = j then C.ray i ⬝ᵥ C.ray k else 0 := by
      rw [smul_dotProduct,smul_eq_mul,C.dual_ray hk,mul_ite,mul_one,mul_zero]
    unfold z
    rw [sum_dotProduct,sum_congr rfl h,sum_ite_eq']
    by_cases hj : j ∈ I
    · rw [ite_eq_left hj]
    · rw [ite_eq_right hj,C.ray_perp hi hj]
  change C.ray i = z
  apply sub_eq_zero.mp
  apply T.edges_separate i
  intro j
  rw [← C.ray_difference i j,dotProduct_comm,sub_dotProduct,dotProduct_sub,dotProduct_sub,he,he,sub_self]

lemma inverse_entry {i j : ι} (hi : i ∈ I) (hj : j ∈ I) :
    ∑ k ∈ I, (C.ray i ⬝ᵥ C.ray k)*(dual T k ⬝ᵥ dual T j) = if i = j then 1 else 0 := by
  have h := congrArg (fun v => v ⬝ᵥ dual T j) (C.ray_expansion hi)
  simp only [sum_dotProduct,smul_dotProduct,smul_eq_mul] at h
  rw [← h,dotProduct_comm,C.dual_ray hj]
  simp only [eq_comm (a := j) (b := i)]

/-- Arbitrary positive ray scalings are allowed; the reciprocal normal
scalings leave the underlying Gaussian orthant unchanged. -/
def rayMatrix (d : ι → ℝ) : Matrix (↥I) (↥I) ℝ :=
  Matrix.of fun i j => d i.val*d j.val*((if i = j then P.a i.val else 0)+C.lam)

def rescaled (T : FacetSimplex n) (d : ι → ℝ) (i : ι) := (T.height i)⁻¹ / d i

lemma inverse_block (d : ι → ℝ) (hd : ∀ i ∈ I, 0 < d i) :
    C.rayMatrix d * block I (fun i j => rescaled T d i * rescaled T d j * T.weights.covariance i j) = 1 := by
  ext i j
  have h := C.inverse_entry i.property j.property
  have he (k : ↥I) : C.rayMatrix d i k *
      block I (fun p q => rescaled T d p * rescaled T d q * T.weights.covariance p q) k j =
      d i.val / d j.val * ((C.ray i.val ⬝ᵥ C.ray k.val)*(dual T k.val ⬝ᵥ dual T j.val)) := by
    have hg := C.ray_gram i.property k.property
    simp only [Subtype.val_inj] at hg
    rw [hg,dual,dual,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    simp only [rayMatrix,block,Matrix.of_apply,rescaled,T.gram]
    have hk := hd k.val k.property
    have hj := hd j.val j.property
    field_simp
  rw [Matrix.mul_apply]
  simp only [he,← mul_sum]
  rw [show (∑ k : ↥I, (C.ray i.val ⬝ᵥ C.ray k.val)*(dual T k.val ⬝ᵥ dual T j.val)) =
      if i.val = j.val then 1 else 0 from
      (sum_attach I (fun k => (C.ray i.val ⬝ᵥ C.ray k)*(dual T k ⬝ᵥ dual T j.val))).trans h,
    Matrix.one_apply]
  by_cases hij : i = j
  · subst j; simp [(hd i.val i.property).ne']
  · have hne : i.val ≠ j.val := fun e => hij (Subtype.ext e)
    rw [ite_eq_right hne,ite_eq_right hij,mul_zero]

end PachSelection.FacetSimplex.Parameters.Center
