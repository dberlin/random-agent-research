module

public import ExteriorConeBackward
import all ExteriorConeChebLift

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Backward
open Finset Hermite Set

local notation "I" => Icc (-2.25:ℝ) 3.25
variable {n : ℕ} {a x : ℝ} {b e : ℕ → ℝ}

/-- Subtracting the signed defect from the input makes the recurrence exact. -/
def defect (a : ℝ) (c b : ℕ → ℝ) (k : ℕ) :=
  c k + 2*((a-0.5)/2.75)*b (k+1) - b (k+2) - b k

private lemma corrected (a : ℝ) (c : ℕ → ℝ) (hb₁ : b (n+1) = 0) (hb₂ : b (n+2) = 0) :
    Rec n a (fun k => c k - defect a c b k) b := by
  refine ⟨fun k _ _ => ?_, hb₁, hb₂⟩
  unfold defect
  ring

private lemma rolle {f g : ℝ → ℝ} (hd : ∀ y, HasDerivAt f (g y) y)
    (ha : a ∈ I) (hx : x ∈ I) (hne : x ≠ a) (h : f x = f a) :
    ∃ y ∈ I, y ≠ a ∧ g y = 0 := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun y => (hd y).continuousAt
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_zero hlt hc.continuousOn h (fun y _ => hd y)
    exact ⟨y,Icc_subset_Icc hx.1 ha.2 (Ioo_subset_Icc_self hy),hy.2.ne,he⟩
  obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_zero hlt hc.continuousOn h.symm (fun y _ => hd y)
  exact ⟨y,Icc_subset_Icc ha.1 hx.2 (Ioo_subset_Icc_self hy),hy.1.ne',he⟩

private lemma inside {y : ℝ} (hy : y ∈ I) : (y+2.25)/5.5 ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg (by linarith [hy.1]) (by norm_num),
    (div_le_iff₀ (by norm_num : (0:ℝ) < 5.5)).mpr (by linarith [hy.2])⟩

private lemma first_mode (ha : a ∈ I) (hx : x ∈ I) (hne : x ≠ a) (k : ℕ) :
    |diffAt a (mode k) x| ≤ (k:ℝ)^2 / 2.75 := by
  let d := diffAt a (mode k) x
  obtain ⟨y,hy,_,he⟩ := rolle (fun y => (mode_first k y).sub
    (((hasDerivAt_id' y).sub_const a).mul_const d)) ha hx hne (by
      dsimp [d]; rw [diffAt_mul]; ring)
  dsimp only [d] at he
  rw [show diffAt a (mode k) x = deriv (cheb01 k) ((y+2.25)/5.5) * (1/5.5) by linarith,
    abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/5.5)]
  exact (mul_le_mul_of_nonneg_right (cheb01_deriv_bound k (inside hy))
    (by norm_num : (0:ℝ) ≤ 1/5.5)).trans_eq (by ring)

/-- Two applications of Rolle's theorem retain the factor 1/2 in the
second divided difference, including the linear mode's zero cost. -/
private lemma second_mode (ha : a ∈ I) (hx : x ∈ I) (hne : x ≠ a) (k : ℕ) :
    |diffAt a (diffAt a (mode k)) x| ≤ (k:ℝ)^2 * ((k:ℝ)^2-1) / (6*2.75^2) := by
  let d := diffAt a (diffAt a (mode k)) x
  let v := deriv (mode k) a
  have h : (x-a)*d = diffAt a (mode k) x - v := by
    unfold d v
    rw [diffAt_mul, show diffAt a (mode k) a = deriv (mode k) a by simp [diffAt]]
  have hd (y : ℝ) : HasDerivAt (fun z => mode k z - (z-a)*(v+(z-a)*d))
      (deriv (mode k) y - (v+2*(y-a)*d)) y := by
    have ht := (hasDerivAt_id' y).sub_const a
    exact ((mode_differentiable k y).hasDerivAt.sub
      (ht.mul ((ht.mul_const d).const_add v))).congr_deriv (by ring)
  obtain ⟨y,hy,hne',he⟩ := rolle hd ha hx hne (by
    rw [h, add_sub_cancel, diffAt_mul]; ring)
  have hd' (z : ℝ) : HasDerivAt (fun t => deriv (mode k) t - (v+2*(t-a)*d))
      (deriv (deriv (mode k)) z - 2*d) z := by
    exact ((mode_second_deriv k z).differentiableAt.hasDerivAt.sub
      ((((hasDerivAt_id' z).sub_const a).const_mul 2).mul_const d |>.const_add v)).congr_deriv (by ring)
  obtain ⟨z,hz,_,hz'⟩ := rolle hd' ha hy hne' (by rw [he]; simp [v])
  change |d| ≤ _
  rw [show d = deriv (deriv (mode k)) z / 2 by linarith, (mode_second_deriv k z).deriv,
    abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/5.5),
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hp : (0:ℝ) ≤ 1/5.5 := by norm_num
  have hs := mul_le_mul_of_nonneg_right (cheb01_second_bound k (inside hz)) hp
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs hp)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

private lemma first_series (n : ℕ) (c : ℕ → ℝ) (a x : ℝ) :
    diffAt a (series n c) x = ∑ k ∈ range n, c (k+1) * diffAt a (mode (k+1)) x := by
  by_cases h : x = a
  · subst x
    have hd : HasDerivAt (series n c) (∑ k ∈ range n, c (k+1)*deriv (mode (k+1)) a) a :=
      (HasDerivAt.fun_sum (u := range n) fun k _ =>
        (mode_differentiable (k+1) a).hasDerivAt.const_mul (c (k+1))).const_add _
    simp [diffAt, hd.deriv]
  apply mul_left_cancel₀ (sub_ne_zero.mpr h)
  rw [diffAt_mul, series, series, add_sub_add_left_eq_sub, ← sum_sub_distrib, mul_sum]
  exact sum_congr rfl fun k _ => by rw [mul_left_comm, diffAt_mul, mul_sub]

private lemma second_series (n : ℕ) (c : ℕ → ℝ) (hne : x ≠ a) :
    diffAt a (diffAt a (series n c)) x =
      ∑ k ∈ range n, c (k+1) * diffAt a (diffAt a (mode (k+1))) x := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  rw [diffAt_mul, first_series, first_series, ← sum_sub_distrib, mul_sum]
  exact sum_congr rfl fun k _ => by rw [mul_left_comm, diffAt_mul, mul_sub]

private lemma perturb (n : ℕ) (c r v M : ℕ → ℝ) (hv : ∀ k, |v k| ≤ M k) :
    |(∑ k ∈ range n, c (k+1) * v (k+1)) -
      ∑ k ∈ range n, (c (k+1) - r (k+1)) * v (k+1)| ≤
      ∑ k ∈ range n, |r (k+1)| * M (k+1) := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [← sub_mul, sub_sub_cancel, abs_mul]
  exact mul_le_mul_of_nonneg_left (hv _) (abs_nonneg _)

theorem first_error (c : ℕ → ℝ) (hb₁ : b (n+1) = 0) (hb₂ : b (n+2) = 0)
    (ha : a ∈ I) (hx : x ∈ I) (hne : x ≠ a) :
    |diffAt a (series n c) x - reduced n b x / 2.75| ≤
      ∑ k ∈ range n, |defect a c b (k+1)| * (((k+1:ℕ):ℝ)^2 / 2.75) := by
  rw [← (corrected a c hb₁ hb₂).first x, first_series, first_series]
  exact perturb n c (defect a c b) _ _ (first_mode ha hx hne)

theorem second_error (c : ℕ → ℝ) (hb₁ : b (n+1) = 0) (hb₂ : b (n+2) = 0)
    (he₁ : e (n+1) = 0) (he₂ : e (n+2) = 0) (ha : a ∈ I) (hx : x ∈ I) (hne : x ≠ a) :
    |diffAt a (diffAt a (series n c)) x - reduced n e x / 2.75^2| ≤
      (∑ k ∈ range n, |defect a c b (k+1)| *
        (((k+1:ℕ):ℝ)^2 * (((k+1:ℕ):ℝ)^2-1) / (6*2.75^2))) +
      ∑ k ∈ range n, |defect a (fun j => 2*b (j+1)) e (k+1)| * (((k+1:ℕ):ℝ)^2 / 2.75^2) := by
  let t := fun k => c k - defect a c b k
  have ht : Rec n a t b := corrected a c hb₁ hb₂
  refine (abs_sub_le _ (diffAt a (diffAt a (series n t)) x) _).trans (add_le_add ?_ ?_)
  · rw [second_series n c hne, second_series n t hne]
    exact perturb n c (defect a c b) _ _ (second_mode ha hx hne)
  let p := fun j => 2*b (j+1)
  have he : diffAt a (diffAt a (series n t)) x = diffAt a (series n p) x / 2.75 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    rw [diffAt_mul, ht.first, ht.first, ← mul_div_assoc, diffAt_mul, ← sub_div]
    simp only [series, reduced, p, mul_assoc, ← mul_sum]
    ring
  rw [he, sq (2.75:ℝ), ← div_div, ← sub_div, abs_div,
    abs_of_pos (by norm_num : (0:ℝ) < 2.75)]
  refine (div_le_div_of_nonneg_right (first_error p he₁ he₂ ha hx hne) (by norm_num : (0:ℝ) ≤ 2.75)).trans_eq ?_
  rw [sum_div]
  exact sum_congr rfl fun k _ => by unfold p; ring

end SphericalCovering.AngularLoss.Exterior.C16.Cone.Backward
