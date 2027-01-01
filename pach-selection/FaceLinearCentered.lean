module

public import FaceLinearSigns

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights
open Finset Orthant Real
variable {n q : ℕ} {m : ℝ} (F : FacetWeights n)
local notation "ι" => Fin (n+2)

lemma subcollection_cov (hw : ∀ i, F.w i ≤ m) (hq : 4 ≤ q) (he : (q:ℝ)*m ≤ 0.001)
    {R I : Finset ι} (hi : I.card = q) (hr : R ⊆ I)
    (hl : ∀ i ∈ R, (∑ j ∈ R, |F.signedEntry i j|) ≤ 0.00001) :
    Positive R (F.signCov (1+5*(q*m))) := by
  constructor
  · intro i _ j _
    simp only [signCov,centeredEdge,eq_comm (a := i) (b := j),F.H_symm i j,add_comm (F.y i) (F.y j)]
  intro v hv
  obtain ⟨k,hk,hvk⟩ := hv
  let w := fun i => if i ∈ R then v i else 0
  have hv' : 0 < ∑ i ∈ R, v i^2 := sum_pos' (fun _ _ => sq_nonneg _) ⟨k,hk,sq_pos_of_ne_zero hvk⟩
  have hm : (∑ i ∈ I, w i^2) = ∑ i ∈ R, v i^2 := by
    rw [← sum_subset hr (fun i _ h => by simp [w,h])]
    exact sum_congr rfl fun i h => by simp [w,h]
  have hs (A : ι → ι → ℝ) : (∑ i ∈ I, ∑ j ∈ I, w i*A i j*w j) = ∑ i ∈ R, ∑ j ∈ R, v i*A i j*v j := by
    rw [← sum_subset hr (fun i _ h => by simp [w,h])]
    refine sum_congr rfl fun i hi' => ?_
    rw [← sum_subset hr (fun j _ h => by simp [w,h])]
    exact sum_congr rfl fun j hj => by simp [w,hi',hj]
  have ha := F.centered_rayleigh hw hq he hi w
  rw [hs,hs,hm] at ha
  have hd (b : ℝ) : (∑ i ∈ R, ∑ j ∈ R, v i*F.signCov b i j*v j) =
      (∑ i ∈ R, v i^2) + 200*(∑ i ∈ R, ∑ j ∈ R, v i*F.centeredEdge b i j*v j) := by
    rw [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i h => ?_
    have h' : (∑ j ∈ R, if i = j then v i^2 else 0) = v i^2 := by simp [h]
    rw [mul_sum,← h',← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    unfold signCov; split
    · subst j; ring
    ring
  rw [hd]
  linarith only [ha,hv',(abs_le.mp (F.row_to_rayleigh hl v)).1]

theorem subcollection_squares {Z : ℝ} (hw : ∀ i, F.w i ≤ m) (hq : 4 ≤ q) (he : (q:ℝ)*m ≤ 0.001)
    {R I : Finset ι} (hi : I.card = q) (hr : R ⊆ I) (hz : 0 < Z)
    (hy : (∑ i ∈ I, |F.y i|) ≤ 3*Z)
    (hs : ∀ v : ι → ℝ, (∀ i ∈ I, v i = 1 ∨ v i = -1) → F.signValue (1+5*(q*m)) I v ≤ 4*Z)
    (hl : ∀ i ∈ R, (∑ j ∈ R, |F.signedEntry i j|) ≤ 0.00001) :
    (∑ i ∈ R, ∑ j ∈ R, F.H i j ^ 2) < 0.14*Z := by
  obtain ⟨hm,_,ha⟩ := F.small_area_bounds hw hq he
  let b := 1+5*(q*m)
  have hb : 0 ≤ b := by unfold b; positivity
  have hb' : b ≤ 1.005 := by unfold b; linarith only [he]
  have h (i j : ι) : F.H i j ^ 2 ≤ 1.5*F.centeredEdge b i j ^ 2 +
      6.061*(1.2*m)*(|F.y i|+|F.y j|) := by
    by_cases hij : i = j
    · simp only [hij,show F.H j j = 0 by simp [H],zero_pow (by decide : 2 ≠ 0)]; positivity
    rw [centeredEdge,ite_eq_right hij]
    exact savings_scalar (ha i) (ha j) hb hb'
  have ht := sum_le_sum (s := R) fun i _ => sum_le_sum (s := R) fun j _ => h i j
  have hh := F.centered_square_budget R hz (F.subcollection_cov hw hq he hi hr hl) (F.subcollection_sign hr hs)
  have hy' := (sum_le_sum_of_subset_of_nonneg hr (fun i _ _ => abs_nonneg (F.y i))).trans hy
  have he' : (R.card:ℝ)*m ≤ 0.001 := (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((card_le_card hr).trans_eq hi)) hm.le).trans he
  refine ht.trans_lt ?_
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  unfold b
  linarith only [hh,hz,mul_le_mul_of_nonneg_left hy' (by positivity : 0 ≤ (R.card:ℝ)*m),
    mul_le_mul_of_nonneg_right he' hz.le]

end PachSelection.FacetWeights
