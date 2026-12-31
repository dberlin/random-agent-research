module

public import ShiftComparison

@[expose] public section
noncomputable section
namespace PartialComposition.ProductLaw.Identical
open Filter Topology Real Finset
open scoped Classical

abbrev coords (n : ℕ) := Fin (n+1)
abbrev weight (n : ℕ) : coords n → ℝ := fun _ => 1
abbrev mean (b : ℝ) (n : ℕ) : coords n → ℝ := fun _ => b

lemma size {b : ℝ} (hb : 0 < b) (n : ℕ) : totalT (weight n) (mean b n) = √((n:ℝ)+1)*b := by
  simp only [totalT,weight,mean,one_pow,one_mul,sum_const,card_univ,coords,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_add,Nat.cast_one,sqrt_mul (by positivity : (0:ℝ) ≤ n+1),
    sqrt_sq hb.le]

lemma increasing {b : ℝ} (hb : 0 < b) : Tendsto (fun n => totalT (weight n) (mean b n)) atTop atTop := by
  simp_rw [size hb]
  have l : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  exact (Real.tendsto_sqrt_atTop.comp l).atTop_mul_const hb

lemma criterion {b : ℝ} (hb : 0 < b) (ha : b < 1) : LawL weight (mean b) := by
  intro δ hd
  have pos : 0 < 1-b^2 := by nlinarith
  have lim : Tendsto (fun n => 1/totalT (weight n) (mean b n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (increasing hb)
  apply tendsto_const_nhds.congr'
  filter_upwards [lim.eventually (gt_mem_nhds (show 0 < δ*√(1-b^2) by positivity))] with n h
  symm
  apply sum_eq_zero
  intro i hi
  exact (not_lt_of_ge (le_of_lt h) (mem_filter.mp hi).2).elim

/-- The actual fixed-bias, unit-cost specialization of the limiting
    error curve. Row n has n+1 coordinates, so its variance is positive. -/
theorem curve {b : ℝ} (hb : 0 < b) (ha : b < 1) (c : Convention) (z : ℝ) :
    Tendsto (fun n => approxError c (weight n) (mean b n)
      (totalS (weight n) (mean b n) + z*totalT (weight n) (mean b n))) atTop
      (𝓝 (limitFactor c * stdGaussianCDF (-z))) := by
  exact (criterion hb ha).forward (fun _ _ => zero_lt_one)
    (fun _ _ => (abs_of_pos hb).le.trans ha.le) (fun n => by rw [size hb]; positivity) c z

end PartialComposition.ProductLaw.Identical
