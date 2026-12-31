module

public import PachOrthocentric

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex.Parameters
open Finset
variable {n : ℕ} {T : FacetSimplex n} (P : T.Parameters)
local notation "ι" => Fin (n+2)

/-- An affine center of the face complementary to `I`. Nonnegativity is
not required: the center can lie outside an obtuse face. -/
structure Center (I : Finset ι) where
  w : ι → ℝ
  lam : ℝ
  mass : ∑ i, w i = 1
  zero : ∀ i ∈ I, w i = 0
  level : ∀ i ∉ I, w i * P.a i = lam

def recip (F : Finset ι) := ∑ i ∈ F, (P.a i)⁻¹

lemma recip_pos {F : Finset ι} (hne : F.Nonempty) (hp : ∀ i ∈ F, 0 < P.a i) :
    0 < P.recip F := sum_pos (fun i hi => inv_pos.mpr (hp i hi)) hne

def positiveCenter (I : Finset ι) (hne : Iᶜ.Nonempty) (hp : ∀ i ∉ I, 0 < P.a i) : P.Center I where
  w i := if i ∈ I then 0 else (P.recip Iᶜ)⁻¹ / P.a i
  lam := (P.recip Iᶜ)⁻¹
  mass := by
    have h : 0 < P.recip Iᶜ := P.recip_pos hne (fun i hi => hp i (mem_compl.mp hi))
    rw [← sum_add_sum_compl I]
    rw [sum_eq_zero (fun i hi => ite_eq_left hi),zero_add]
    rw [sum_congr rfl (fun i hi => ite_eq_right (mem_compl.mp hi))]
    simp only [div_eq_mul_inv,← mul_sum]
    exact inv_mul_cancel₀ h.ne'
  zero i hi := ite_eq_left hi
  level i hi := by rw [ite_eq_right hi,div_mul_cancel₀ _ (hp i hi).ne']

namespace Center
variable {P : T.Parameters} {I : Finset (Fin (n+2))} (C : P.Center I)

def point := ∑ j, C.w j • P.v j

def ray (i : ι) := P.v i-C.point

lemma pair_vertex (i : ι) : C.point ⬝ᵥ P.v i = P.c + C.w i*P.a i := by
  rw [point,sum_dotProduct]
  simp only [smul_dotProduct,smul_eq_mul,P.v_gram,mul_add,sum_add_distrib,← sum_mul,C.mass,
    one_mul,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]

lemma point_sq : C.point ⬝ᵥ C.point = P.c+C.lam := by
  have he (i : ι) : C.w i*(C.point ⬝ᵥ P.v i) = C.w i*(P.c+C.lam) := by
    by_cases h : i ∈ I
    · rw [C.zero i h,zero_mul,zero_mul]
    · rw [C.pair_vertex,C.level i h]
  calc
    _ = C.point ⬝ᵥ (∑ i, C.w i • P.v i) := rfl
    _ = _ := by simp only [dotProduct_sum,dotProduct_smul,smul_eq_mul,he,← sum_mul,C.mass,one_mul]

lemma ray_gram {i j : ι} (hi : i ∈ I) (hj : j ∈ I) :
    C.ray i ⬝ᵥ C.ray j = (if i = j then P.a i else 0)+C.lam := by
  rw [ray,ray,sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm (P.v i) C.point,
    P.v_gram,C.pair_vertex,C.pair_vertex,C.point_sq,C.zero i hi,C.zero j hj]
  ring

lemma ray_perp {i j : ι} (hi : i ∈ I) (hj : j ∉ I) : C.ray i ⬝ᵥ C.ray j = 0 := by
  have hij : i ≠ j := fun e => hj (e ▸ hi)
  rw [ray,ray,sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm (P.v i) C.point,
    P.v_gram,ite_eq_right hij,C.pair_vertex,C.pair_vertex,C.point_sq,C.zero i hi,C.level j hj]
  ring

lemma normal_ray {i : ι} (hi : i ∈ I) (j : ι) :
    T.u i ⬝ᵥ C.ray j = -(if i = j then T.height i else 0) := by
  have he (k : ι) : C.w k*(T.u i ⬝ᵥ P.v k) = C.w k*(T.b i-T.u i ⬝ᵥ P.o) := by
    by_cases h : i = k
    · subst k; rw [C.zero i hi,zero_mul,zero_mul]
    · rw [v,dotProduct_sub,T.on_facet i k h]
  have hp : T.u i ⬝ᵥ C.point = T.b i-T.u i ⬝ᵥ P.o := by
    simp only [point,dotProduct_sum,dotProduct_smul,smul_eq_mul,he,← sum_mul,C.mass,one_mul]
  rw [ray,dotProduct_sub,hp,v,dotProduct_sub,T.pairing]
  ring

lemma ray_pos {i : ι} (hi : i ∈ I) : 0 < P.a i+C.lam := by
  have h : C.ray i ≠ 0 := by
    intro he
    have h₁ := C.normal_ray hi i
    rw [he,dotProduct_zero,ite_eq_left rfl] at h₁
    linarith only [h₁,T.height_pos i]
  have h₂ := C.ray_gram hi hi
  rw [ite_eq_left rfl] at h₂
  rw [← h₂]
  exact lt_of_le_of_ne (sum_nonneg fun _ _ => mul_self_nonneg _) (Ne.symm fun he =>
    h (dotProduct_self_eq_zero.mp he))

end Center
end PachSelection.FacetSimplex.Parameters
