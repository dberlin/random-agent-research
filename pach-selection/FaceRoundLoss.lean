module

public import FaceRoundProjection

@[expose] public section
noncomputable section
namespace PachSelection.GramLift.Rounding
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ι → ℝ} {m : ℕ} {E : Expect ι}
variable {X : ι → ι → ℝ}

lemma charge_eq (hs : ∀ i j, X i j = X j i) (hd : ∀ i, X i i = 0) (w : ι → ℝ) (i : ι) :
    charge X w i = 2*bilinear X (oneAt i) w-bilinear X w w := by
  rw [charge,bilinear_sub,bilinear_symm hs (oneAt i),bilinear_symm hs w,bilinear_sub,bilinear_sub,
    one_pair,hd,bilinear_symm hs w (oneAt i)]
  ring

lemma charge_sum (hs : ∀ i j, X i j = X j i) (hd : ∀ i, X i i = 0) (hp : Feasible m p) (hm : 0 < m) :
    let w := ((m:ℝ)⁻¹) • p
    (∑ i, p i*charge X w i) = bilinear X p p/m := by
  let w := ((m:ℝ)⁻¹) • p
  have ho (i : ι) : bilinear X (oneAt i) w = ∑ j, X i j*w j := by simp [bilinear,oneAt,ite_mul]
  have he : (∑ i, p i*bilinear X (oneAt i) w) = bilinear X p w := by
    simp only [ho]
    simp only [bilinear,mul_sum,mul_assoc]
  have hh : bilinear X p w = (m:ℝ)⁻¹*bilinear X p p := by
    rw [bilinear_symm hs p w]; exact bilinear_scale X _ _ _
  have hf : bilinear X w w = (m:ℝ)⁻¹*bilinear X p w := bilinear_scale X _ _ _
  change (∑ i, p i*charge X w i) = _
  simp only [charge_eq hs hd,mul_sub,mul_left_comm (p _) (2:ℝ),sum_sub_distrib]
  rw [← mul_sum,← sum_mul,he,hp.2,hf,hh]
  have hpos : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  field_simp; ring

def loss (X : ι → ι → ℝ) (p : ι → ℝ) (E : Expect ι) := ∑ i, ∑ j, defect p E i j*X i j

lemma Law.loss_le (he : Law m p E) (hp : Feasible m p) (hm : 0 < m)
    (hn : NegativeOn X univ) (hs : ∀ i j, X i j = X j i) (hd : ∀ i, X i i = 0) :
    loss X p E ≤ 2*bilinear X p p/m := by
  let w := ((m:ℝ)⁻¹) • p
  let a := charge X w
  let d (i j : ι) := if i = j then 0 else defect p E i j
  have hw : (∑ i, w i) = 1 := by
    simp only [w,Pi.smul_apply,smul_eq_mul,← mul_sum,hp.2,inv_mul_cancel₀ (by positivity : (m:ℝ) ≠ 0)]
  have h₀ (i : ι) : 0 ≤ a i := neg_nonneg.mpr (hn _ (fun j hj => (hj (mem_univ j)).elim) (proj_sum hw))
  have h₁ (i j : ι) : defect p E i j*X i j ≤ d i j*(a i+a j) := by
    by_cases h : i = j
    · subst j; simp [hd,d]
    rw [show d i j = defect p E i j from ite_eq_right h]
    exact mul_le_mul_of_nonneg_left (projected_pair hn hs hd (fun k hk => (hk (mem_univ k)).elim) hw
      (mem_univ i) (mem_univ j)) (sub_nonneg.mpr (he.pair i j h))
  have h₂ (i : ι) : (∑ j, d i j*a i) ≤ p i*a i := by
    rw [← sum_mul]
    apply mul_le_mul_of_nonneg_right _ (h₀ i)
    rw [← sum_erase_add _ _ (mem_univ i),show d i i = 0 by simp [d],add_zero]
    exact (sum_congr rfl fun j hj => show d i j = defect p E i j from
      ite_eq_right (ne_of_mem_erase hj).symm).trans_le (he.defect_degree hp i)
  have h₃ : (∑ i, ∑ j, d i j*a j) = ∑ i, ∑ j, d i j*a i := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      rw [show d j i = d i j by simp only [d,eq_comm (a := j) (b := i),defect_symm p E j i]]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => h₁ i j).trans ?_
  simp only [mul_add,sum_add_distrib,h₃]
  have h₄ : (∑ i, ∑ j, d i j*a i) ≤ bilinear X p p/m :=
    (sum_le_sum fun i _ => h₂ i).trans_eq (charge_sum hs hd hp hm)
  rw [mul_div_assoc,two_mul]
  exact add_le_add h₄ h₄

end PachSelection.GramLift.Rounding
