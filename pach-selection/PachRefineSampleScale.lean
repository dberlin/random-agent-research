module

public import PachRefineSampleHull
public import PachCapRadius

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Finset Matrix MeasureTheory Metric WithLp Module Real
open scoped Pointwise
variable {d : ℕ} {Ω : Fin d → Type} [∀ i, Fintype (Ω i)]
  {X : ∀ i, Ω i → Vec d} {p : ∀ i, Ω i → ℝ} {r : ℝ}
  (P : ∀ i, Pack (X i) (p i) r)

lemma packed_scale_upper (hd : 0 < d) (unit : ∀ i j, ‖toLp 2 (X i j)‖ = 1)
    (rp : 0 < r) (small : 4*r ≤ 1) {f : ℝ} (hf : 0 ≤ f) (i : Fin d) :
    floorRadius (fun i => (P i).y) (4*r) f i ≤ 2 := by
  have h := (cap_radius hd (packBody_compact P i) (packBody_zero P i)
    (fun _ h => mem_closedBall_zero_iff.mp (packBody_bound P unit i h)) (-log (4*r))).2.1
  rw [enlargedRadius,neg_neg,exp_log (by positivity)] at h
  apply max_le
  · exact h.trans (by linarith only [small])
  exact (Real.rpow_le_one (by positivity) small hf).trans (by norm_num)

lemma floor_scale_pos {κ : Fin d → Type*} (y : ∀ i, κ i → Vec d) {δ : ℝ} (hδ : 0 < δ)
    (f : ℝ) (i : Fin d) : 0 < floorRadius y δ f i :=
  lt_of_lt_of_le (rpow_pos_of_pos hδ _) (le_max_right _ _)

lemma inverse_floor {d s f : ℝ} (hd : 1 ≤ d) (hf : 0 ≤ f)
    (hs : (4*d^(-2/5:ℝ))^f ≤ s) : s⁻¹ ≤ d^(2*f/5) := by
  have dp := zero_lt_one.trans_le hd
  have h : (d^(-2/5:ℝ))^f ≤ s := (rpow_le_rpow (by positivity)
    (show d^(-2/5:ℝ) ≤ 4*d^(-2/5:ℝ) by linarith only [rpow_pos_of_pos dp (-2/5:ℝ)]) hf).trans hs
  rw [← rpow_mul dp.le,show (-2/5:ℝ)*f = -(2*f/5) by ring,rpow_neg dp.le] at h
  have up := one_div_le_one_div_of_le (by positivity) h
  simpa only [one_div,inv_inv] using up

def sky (x f : ℝ) := x^(4*f/5)

def energyBill (d m f l : ℝ) := d*sky d l + m*sky d f

lemma energy_floor {κ : Fin d → Type*} (y : ∀ i, κ i → Vec d) (hd : 1 ≤ (d:ℝ))
    {f l : ℝ} (hf : 0 ≤ f) (hl : 0 ≤ l) :
    let δ := 4*(d:ℝ)^(-2/5:ℝ)
    ∑ i, ((floorRadius y δ f i)⁻¹)^2 ≤ energyBill d (narrow y δ l).card f l := by
  intro δ
  classical
  have dp := zero_lt_one.trans_le hd
  have pos : 0 < δ := by unfold δ; positivity
  have sq (i : Fin d) {g : ℝ} (hg : 0 ≤ g) (low : δ^g ≤ floorRadius y δ f i) :
      ((floorRadius y δ f i)⁻¹)^2 ≤ sky d g := by
    refine (pow_le_pow_left₀ (inv_pos.mpr (floor_scale_pos y pos f i)).le (inverse_floor hd hg low) 2).trans_eq ?_
    rw [← rpow_mul_natCast dp.le,sky]
    congr 1
    push_cast
    ring
  calc
    _ ≤ ∑ i : Fin d, (sky d l + if radius y δ i < δ^l then sky d f else 0) := by
      refine sum_le_sum fun i _ => ?_
      split
      · exact le_add_of_nonneg_of_le (by unfold sky; positivity) (sq i hf (le_max_right _ _))
      next h =>
        rw [add_zero]
        exact sq i hl ((le_of_not_gt h).trans (le_max_left _ _))
    _ = _ := by
      rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul]
      rfl

end PachSelection.Refine
