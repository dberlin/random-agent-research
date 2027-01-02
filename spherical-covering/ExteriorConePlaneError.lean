module

public import ExteriorConeSeriesError
public import ExteriorConeProjectionBound
import all ExteriorConeBackwardError

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Laurent.Z
open Cone Cone.Backward Finset Ops Set

local notation "I" => Icc (-2.25:ℝ) 3.25
variable {s w : ℕ} {b : Laurent s w} {u : ℂ} {f : ℝ → ℝ} {a x : ℝ} {p : Plane}

/-- The absolute mass in each row is weighted at that row's frequency. -/
def rowCost (b : Laurent s w) (p : Plane) (M : ℕ → ℝ) :=
  ∑ j ∈ range b.data.rows,
    (∑ i ∈ range b.data.cols, |(((p.coeff j).coeff i : ℤ):ℝ)|) / b.den * M (frequency b j)

lemma rowCost_le (hp : Models b.data p) {M : ℕ → ℝ} (hM : Monotone M) (h₀ : 0 ≤ M 0) :
    rowCost b p M ≤ (b.charge:ℝ) * M (order b) := by
  unfold rowCost
  refine (sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
    (hM (frequency_le b (mem_range.mp hj))) (by positivity)).trans ?_
  rw [← sum_mul, ← sum_div, charge]
  push_cast
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hp.abs_sum (by positivity))
    (h₀.trans (hM (Nat.zero_le _)))

private lemma row_bound (hu : ‖u‖ = 1) (b : Laurent s w) (p : Plane) (v M : ℕ → ℝ)
    (hv : ∀ k, |v k| ≤ M k) :
    |∑ j ∈ range b.data.rows, ∑ i ∈ range b.data.cols,
      coeff b p u j i * v (frequency b j)| ≤ rowCost b p M := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [sum_div, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (abs_coeff hu b p j i) (hv _) (abs_nonneg _) (by positivity)

private lemma expansion_first (b : Laurent s w) (p : Plane) (u : ℂ) (a x : ℝ) :
    diffAt a (expansion b p u) x = ∑ j ∈ range b.data.rows, ∑ i ∈ range b.data.cols,
      coeff b p u j i * diffAt a (Hermite.mode (frequency b j)) x := by
  by_cases h : x = a
  · subst x
    have hd : HasDerivAt (expansion b p u)
        (∑ j ∈ range b.data.rows, ∑ i ∈ range b.data.cols,
          coeff b p u j i * deriv (Hermite.mode (frequency b j)) a) a := by
      unfold expansion
      exact HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum fun i _ =>
        (Hermite.mode_differentiable (frequency b j) a).hasDerivAt.const_mul _
    simp [diffAt, hd.deriv]
  apply mul_left_cancel₀ (sub_ne_zero.mpr h)
  rw [diffAt_mul, expansion, expansion, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_sub_distrib, mul_sum]
  exact sum_congr rfl fun i _ => by rw [mul_left_comm, diffAt_mul, mul_sub]

private lemma expansion_second (b : Laurent s w) (p : Plane) (u : ℂ) (hne : x ≠ a) :
    diffAt a (diffAt a (expansion b p u)) x = ∑ j ∈ range b.data.rows, ∑ i ∈ range b.data.cols,
      coeff b p u j i * diffAt a (diffAt a (Hermite.mode (frequency b j))) x := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  rw [diffAt_mul, expansion_first, expansion_first, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_sub_distrib, mul_sum]
  exact sum_congr rfl fun i _ => by rw [mul_left_comm, diffAt_mul, mul_sub]

theorem Rep.row_bounds (h : Rep u b f) (hu : ‖u‖ = 1) (ha : a ∈ I) (hx : x ∈ I)
    (hne : x ≠ a) :
    ∃ p, Models b.data p ∧ f = Z.expansion b p u ∧
      |diffAt a f x| ≤ rowCost b p (fun k => (k:ℝ)^2 / 2.75) ∧
      |diffAt a (diffAt a f) x| ≤ rowCost b p (fun k => (k:ℝ)^2 * ((k:ℝ)^2-1) / (6*2.75^2)) := by
  obtain ⟨p,hp,rfl⟩ := h.expansion
  refine ⟨p,hp,rfl,?_,?_⟩
  · rw [expansion_first]
    exact row_bound hu b p (fun k => diffAt a (Hermite.mode k) x)
      (fun k => (k:ℝ)^2 / 2.75) (first_mode ha hx hne)
  rw [expansion_second b p u hne]
  exact row_bound hu b p (fun k => diffAt a (diffAt a (Hermite.mode k)) x)
    (fun k => (k:ℝ)^2 * ((k:ℝ)^2-1) / (6*2.75^2)) (second_mode ha hx hne)

theorem Rep.first_bound (h : Rep u b f) (hu : ‖u‖ = 1) (ha : a ∈ I) (hx : x ∈ I)
    (hne : x ≠ a) :
    |diffAt a f x| ≤ (b.charge:ℝ) * ((order b:ℝ)^2 / 2.75) := by
  obtain ⟨_,hp,_,hf,_⟩ := h.row_bounds hu ha hx hne
  exact hf.trans (rowCost_le hp (by intro i j hij; dsimp; gcongr) (by norm_num))

theorem Rep.second_bound (h : Rep u b f) (hu : ‖u‖ = 1) (ha : a ∈ I) (hx : x ∈ I)
    (hne : x ≠ a) :
    |diffAt a (diffAt a f) x| ≤
      (b.charge:ℝ) * ((order b:ℝ)^2 * ((order b:ℝ)^2-1) / (6*2.75^2)) := by
  obtain ⟨_,hp,_,_,hs⟩ := h.row_bounds hu ha hx hne
  refine hs.trans (rowCost_le hp ?_ (by norm_num))
  intro i j hij
  dsimp
  by_cases hj : j = 0
  · rw [Nat.eq_zero_of_le_zero (hij.trans_eq hj), hj]
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
  have hn : 0 ≤ (j:ℝ)^2 - 1 := by nlinarith
  have hij' : (i:ℝ)^2 ≤ (j:ℝ)^2 := by gcongr
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hij' 1) (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_right hij' hn)

end SphericalCovering.AngularLoss.Exterior.C16.Laurent.Z
