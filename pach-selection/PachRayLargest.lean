module

public import PachRayRegular

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex.Parameters
open Finset Matrix Orthant Real FacetWeights
variable {n : ℕ} {T : FacetSimplex n} {P : T.Parameters}
local notation "ι" => Fin (n+2)
variable {I : Finset (Fin (n+2))}

lemma complement_nonempty (hc : I.card < n+2) : Iᶜ.Nonempty := by
  rw [← card_pos,card_compl,Fintype.card_fin]
  omega

lemma reciprocal_bound (hl : P.largest I) (hp : ∀ j ∉ I, 0 < P.a j) (i : ι) (hi : i ∈ I) :
    P.a i * P.recip Iᶜ ≤ Iᶜ.card := by
  unfold recip
  rw [mul_sum]
  calc
    _ ≤ ∑ _j ∈ Iᶜ, (1:ℝ) := by
      apply sum_le_sum
      intro j hj
      rw [← div_eq_mul_inv,div_le_one (hp j (mem_compl.mp hj))]
      exact hl i hi j (mem_compl.mp hj)
    _ = _ := by simp

lemma strict_reciprocal_bound (hl : P.largest I) (hp : ∀ j ∉ I, 0 < P.a j)
    {i j : ι} (hi : i ∈ I) (hj : j ∉ I) (h : P.a i < P.a j) : P.a i * P.recip Iᶜ < Iᶜ.card := by
  unfold recip
  rw [mul_sum]
  calc
    _ < ∑ _k ∈ Iᶜ, (1:ℝ) := by
      apply sum_lt_sum
      · intro k hk
        rw [← div_eq_mul_inv,div_le_one (hp k (mem_compl.mp hk))]
        exact hl i hi k (mem_compl.mp hk)
      · exact ⟨j,mem_compl.mpr hj,by rw [← div_eq_mul_inv,div_lt_one (hp j hj)]; exact h⟩
    _ = _ := by simp

lemma strict_cross (hl : P.largest I) (hi : I.Nonempty) (hj : Iᶜ.Nonempty) (hr : ¬T.Regular) :
    ∃ i ∈ I, ∃ j ∉ I, P.a i < P.a j := by
  by_contra! h
  obtain ⟨i,hi⟩ := hi
  obtain ⟨j,hj⟩ := hj
  have he (k : ι) (hk : k ∈ I) (l : ι) (hl' : l ∉ I) : P.a k = P.a l :=
    le_antisymm (hl k hk l hl') (h k hk l hl')
  refine hr (P.regular_of_constant (r := P.a j) fun k => ?_)
  by_cases hk : k ∈ I
  · exact he k hk j (mem_compl.mp hj)
  · exact (he i hi k hk).symm.trans (he i hi j (mem_compl.mp hj))

namespace Center
variable (C : P.Center I)

def normScale (i : ι) := (√(P.a i+C.lam))⁻¹

lemma scale_pos (i : ι) (hi : i ∈ I) : 0 < C.normScale i :=
  inv_pos.mpr (sqrt_pos_of_pos (C.ray_pos hi))

lemma scaled_diag (i : ↥I) : C.rayMatrix C.normScale i i = 1 := by
  simp only [rayMatrix,normScale,of_apply,ite_true,← mul_inv,← sq,sq_sqrt (C.ray_pos i.property).le]
  exact inv_mul_cancel₀ (C.ray_pos i.property).ne'

lemma scaled_psd (hc : I.card < n+2) : (C.rayMatrix C.normScale).PosSemidef := by
  have hr (i : ι) (hi : i ∈ I) : 0 < rescaled T C.normScale i :=
    div_pos (inv_pos.mpr (T.height_pos i)) (C.scale_pos i hi)
  rw [← Matrix.inv_eq_left_inv (C.inverse_block C.normScale C.scale_pos)]
  exact (block_posDef (scaled_positive (T.gram_positive I hc) hr)).inv.posSemidef

lemma scaled_offdiag {i j : ↥I} (hij : i ≠ j) : C.rayMatrix C.normScale i j =
    C.lam / (√(P.a i.val+C.lam)*√(P.a j.val+C.lam)) := by
  simp only [rayMatrix,normScale,of_apply,ite_eq_right hij,zero_add,div_eq_mul_inv,mul_inv]
  ring

lemma scaled_bound (hl : 0 < C.lam) (h : ∀ i ∈ I, P.a i ≤ Iᶜ.card*C.lam)
    (i j : ↥I) (hij : i ≠ j) : 1/((Iᶜ.card:ℝ)+1) ≤ C.rayMatrix C.normScale i j := by
  have hi := C.ray_pos i.property
  have hj := C.ray_pos j.property
  have hu (k : ↥I) : √(P.a k.val+C.lam) ≤ √(((Iᶜ.card:ℝ)+1)*C.lam) :=
    sqrt_le_sqrt (by linarith only [h k.val k.property])
  rw [C.scaled_offdiag hij,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm C.lam]
  exact (mul_le_mul (hu i) (hu j) (sqrt_nonneg _) (sqrt_nonneg _)).trans_eq
    (by rw [← sq,sq_sqrt (by positivity)])

lemma scaled_strict (hl : 0 < C.lam) (h : ∀ i ∈ I, P.a i ≤ Iᶜ.card*C.lam)
    {i j : ↥I} (hij : i ≠ j) (hi : P.a i.val < Iᶜ.card*C.lam) :
    1/((Iᶜ.card:ℝ)+1) < C.rayMatrix C.normScale i j := by
  have hi' := C.ray_pos i.property
  have hj' := C.ray_pos j.property
  have hu : √(P.a i.val+C.lam) < √(((Iᶜ.card:ℝ)+1)*C.lam) :=
    sqrt_lt_sqrt hi'.le (by linarith only [hi])
  have hv : √(P.a j.val+C.lam) ≤ √(((Iᶜ.card:ℝ)+1)*C.lam) :=
    sqrt_le_sqrt (by linarith only [h j.val j.property])
  rw [C.scaled_offdiag hij,div_lt_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm C.lam]
  exact ((mul_lt_mul_of_pos_right hu (sqrt_pos_of_pos hj')).trans_le
    (mul_le_mul_of_nonneg_left hv (sqrt_nonneg _))).trans_eq (by rw [← sq,sq_sqrt (by positivity)])

end Center

/-- Theorem 12: the indicated face alone beats the regular angle strictly,
including in the obtuse case. -/
theorem largest_strict (hl : P.largest I) (hc : I.card < n+2) (hq : 2 ≤ I.card) (hr : ¬T.Regular) :
    T.internalAngle I < regularAngle I := by
  have hi : I.Nonempty := card_pos.mp (by omega)
  have hj := complement_nonempty hc
  have hp (j : ι) (h : j ∉ I) : 0 < P.a j := P.largest_positive hi hl h
  have hW : 0 < P.recip Iᶜ := P.recip_pos hj (fun j h => hp j (mem_compl.mp h))
  let C := P.positiveCenter I hj hp
  have hlam : 0 < C.lam := inv_pos.mpr hW
  have h (i : ι) (hi : i ∈ I) : P.a i ≤ Iᶜ.card*C.lam := by
    change P.a i ≤ (Iᶜ.card:ℝ)*(P.recip Iᶜ)⁻¹
    rw [← div_eq_mul_inv,le_div_iff₀ hW]
    exact reciprocal_bound hl hp i hi
  rw [C.angle_eq hc _ C.scale_pos]
  apply strict_ray_benchmark hc (C.scaled_psd hc) (C.value_pos hc _ C.scale_pos) C.scaled_diag
    (C.scaled_bound hlam h)
  obtain ⟨i,hi,j,hj,hij⟩ := strict_cross hl hi hj hr
  have h' : P.a i < Iᶜ.card*C.lam := by
    change P.a i < (Iᶜ.card:ℝ)*(P.recip Iᶜ)⁻¹
    rw [← div_eq_mul_inv,lt_div_iff₀ hW]
    exact strict_reciprocal_bound hl hp hi hj hij
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (I.erase i).card by rw [card_erase_of_mem hi]; omega)
  have he : (⟨i,hi⟩ : ↥I) ≠ ⟨k,(mem_erase.mp hk).2⟩ := fun e => ne_of_mem_erase hk
    (congrArg Subtype.val e.symm)
  exact ⟨_,_,he,C.scaled_strict hlam h he h'⟩

end PachSelection.FacetSimplex.Parameters
