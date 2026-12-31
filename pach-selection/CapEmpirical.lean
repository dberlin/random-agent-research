module

public import CapMoment
public import CapCoupling
public import CapQuadrature

@[expose] public section
noncomputable section
namespace PachSelection.LiftBound.Cap
open MeasureTheory Metric Finset
open scoped RealInnerProductSpace
variable {k n : ℕ} {α : Type} [Fintype α]
local notation "E" => PachPoint k
local notation "F" => PachPoint (k+1)

def coord (u : F) (y : E) := ⟪u,(direction y).val⟫

lemma coord_bound {u : F} (hu : ‖u‖ = 1) (y : E) : |coord u y| ≤ 1 := by
  simpa only [hu,direction_norm,one_mul,coord] using abs_real_inner_le_norm u (direction y).val

lemma oscillation {u : F} (hu : ‖u‖ = 1) (x y : E) {δ : ℝ}
    (hd : dist (direction x).val (direction y).val ≤ δ) :
    1-coord u x^2 - 2*δ ≤ 1-coord u y^2 := by
  have h : |coord u y - coord u x| ≤ δ := by
    unfold coord
    rw [← inner_sub_right]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rwa [hu,one_mul,← dist_eq_norm,dist_comm]
  have hb : |coord u y + coord u x| ≤ 2 := (abs_add_le _ _).trans
    ((add_le_add (coord_bound hu y) (coord_bound hu x)).trans_eq (by norm_num))
  have h₁ := mul_le_mul h hb (abs_nonneg _) ((abs_nonneg _).trans h)
  rw [← abs_mul,show (coord u y - coord u x)*(coord u y + coord u x) =
    coord u y^2 - coord u x^2 by ring] at h₁
  linarith only [(abs_le.mp h₁).2]

private lemma empirical_arithmetic {N D S m : ℝ} (hd : 64 ≤ D) (hn : 0 < N) (hm : 0 ≤ m)
    (hn' : 64*D*m ≤ N)
    (h : N-S ≤ (N+m)*(1-1/(5/2*D))+N*(2*(1/D^2))) : 1/(3*D) ≤ N⁻¹*S := by
  have hp : 0 < D := by linarith
  rw [le_inv_mul_iff₀ hn,mul_one_div,div_le_iff₀ (by positivity)]
  field_simp at h
  apply le_of_mul_le_mul_left _ hp
  linarith only [h,hn.le,mul_le_mul_of_nonneg_left hn' hp.le,
    mul_le_mul_of_nonneg_left hd hn.le,mul_nonneg hp.le hm]

/-- Every unit direction is handled by the same deterministic allocation;
    no finite net or matrix concentration premise is needed. -/
theorem empirical_moment (hk : 63 ≤ k) (P : Partition k α) (A : Allocation (P.weight (color hk).μ) n)
    {K : Set E} (hK : (color hk).μ Kᶜ = 0)
    (near : ∀ y ∈ K, ∀ z ∈ K, P.tag y = P.tag z →
      dist (direction y).val (direction z).val ≤ 1/((k:ℝ)+1)^2)
    (x : Fin n → E) (hx : ∀ i, x i ∈ K ∧ P.tag (x i) = A.cell i)
    (hn : 0 < n) (hn' : 64*((k:ℝ)+1)*Fintype.card α ≤ n) :
    SecondMoment (empiricalWeight n) (rows x) (1/(3*((k:ℝ)+1))) := by
  intro u hu
  let μ := (color hk).μ
  let f (y : E) := coord u y ^ 2
  have fm : Measurable f := by
    have h : Continuous (coord u) :=
      continuous_const.inner (continuous_subtype_val.comp continuous_direction)
    exact (h.pow 2).measurable
  have fl (y) : 0 ≤ f y := sq_nonneg _
  have fh (y) : f y ≤ 1 := by
    unfold f
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (coord_bound hu y)
  have fi : Integrable f μ := Integrable.of_bound fm.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs,abs_of_nonneg (fl y)]; exact fh y)
  have h := quadrature μ P A hK x (fun y => 1-f y) ((integrable_const 1).sub fi)
    (fun y => sub_nonneg.mpr (fh _)) (2*(1/((k:ℝ)+1)^2))
    (fun i y hy htag => oscillation hu _ _ (near _ (hx i).1 y hy ((hx i).2.trans htag.symm)))
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
    integral_sub (integrable_const 1) fi,integral_const,probReal_univ,one_smul] at h
  change _ ≤ ∑ i, (n:ℝ)⁻¹ * f (x i)
  rw [← mul_sum]
  have hd : 64 ≤ (k:ℝ)+1 := by exact_mod_cast (show 64 ≤ k+1 by omega)
  exact empirical_arithmetic hd (by positivity) (by positivity) hn' (h.trans
    (add_le_add_left (mul_le_mul_of_nonneg_left (sub_le_sub_left (moment hk u hu) _) (by positivity)) _))

end PachSelection.LiftBound.Cap
