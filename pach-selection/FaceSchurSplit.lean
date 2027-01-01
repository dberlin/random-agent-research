module

public import FaceSchurProjection

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open Orthant Spherical Matrix Real Finset
variable {n : ℕ} (T : FacetSimplex n)
local notation "ι" => Fin (n+2)
local notation "κ" => Fin (n+1)
local notation "E" => Fin (n+1) → ℝ

def joined (I : Finset ι) (i : ι) : κ ⊕ κ → ℝ := Sum.elim (T.fitted I (T.u i)) (T.projected I (T.u i))

lemma sum_dot (x y x' y' : E) :
    Sum.elim x y ⬝ᵥ Sum.elim x' y' = x ⬝ᵥ x'+y ⬝ᵥ y' := by rw [dotProduct,Fintype.sum_sum_type]; rfl

lemma fitted_projected {I : Finset ι} (hc : I.card < n+2) (i j : ι) :
    T.fitted I (T.u i) ⬝ᵥ T.projected I (T.u j) = 0 := by
  rw [T.fitted_dot,T.projected_orth hc,zero_dotProduct]

lemma joined_gram {I : Finset ι} (hc : I.card < n+2) : Spherical.gram (T.joined I) = T.weights.covariance := by
  funext i j
  rw [Spherical.gram,joined,joined,sum_dot,T.gram]
  have he (k) : T.fitted I (T.u k)+T.projected I (T.u k) = T.u k := by unfold projected; abel
  calc
    _ = (T.fitted I (T.u i)+T.projected I (T.u i)) ⬝ᵥ (T.fitted I (T.u j)+T.projected I (T.u j)) := by
      rw [add_dotProduct,dotProduct_add,dotProduct_add,T.fitted_projected hc,
        dotProduct_comm (T.projected I (T.u i)) (T.fitted I (T.u j)),T.fitted_projected hc,add_zero,zero_add]
    _ = _ := by rw [he,he]

lemma joined_left {I : Finset ι} (hc : I.card < n+2) (x y : E) (i : ι) (hi : i ∈ I) :
    T.joined I i ⬝ᵥ Sum.elim x y = T.u i ⬝ᵥ x := by
  rw [joined,sum_dot,projected,T.fitted_self hc i hi,sub_self,zero_dotProduct,add_zero]

lemma joined_right {I : Finset ι} (hc : I.card < n+2)
    (hn : ∀ i j, i ≠ j → T.u i ⬝ᵥ T.u j ≤ 0) (x y : E) (hx : ∀ i ∈ I, 0 < T.u i ⬝ᵥ x)
    (j : ι) (hj : j ∉ I) : T.joined I j ⬝ᵥ Sum.elim x y ≤ T.projected I (T.u j) ⬝ᵥ y := by
  rw [joined,sum_dot,T.fitted_dot]
  exact add_le_of_nonpos_left (sum_nonpos fun k _ => mul_nonpos_of_nonneg_of_nonpos
    (hx k k.property).le (T.regression_nonpos hc hn hj k))

lemma joined_mask {I J : Finset ι} (hc : I.card < n+2) (hd : Disjoint I J)
    (hn : ∀ i j, i ≠ j → T.u i ⬝ᵥ T.u j ≤ 0) (x y : E) :
    Spherical.mask (I ∪ J) (T.joined I) (Sum.elim x y) ≤
      Spherical.mask I T.u x*Spherical.mask J (fun j => T.projected I (T.u j)) y := by
  by_cases h : ∀ i ∈ I ∪ J, 0 < T.joined I i ⬝ᵥ Sum.elim x y
  · have hx (i) (hi : i ∈ I) : 0 < T.u i ⬝ᵥ x :=
      (h i (mem_union_left _ hi)).trans_eq (T.joined_left hc x y i hi)
    have hy (j) (hj : j ∈ J) : 0 < T.projected I (T.u j) ⬝ᵥ y :=
      (h j (mem_union_right _ hj)).trans_le (T.joined_right hc hn x y hx j (disjoint_right.mp hd hj))
    unfold Spherical.mask
    rw [prod_eq_one (fun i hi => ite_eq_left (h i hi)),prod_eq_one (fun i hi => ite_eq_left (hx i hi)),
      prod_eq_one (fun j hj => ite_eq_left (hy j hj)),one_mul]
  push Not at h
  obtain ⟨i,hi,he⟩ := h
  unfold Spherical.mask
  rw [prod_eq_zero hi (ite_eq_right (not_lt.mpr he))]
  exact mul_nonneg (prod_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl)
    (prod_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl)

end PachSelection.FacetSimplex
