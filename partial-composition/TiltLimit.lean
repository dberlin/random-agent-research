module

public import TiltInterior

@[expose] public section
noncomputable section
namespace PartialComposition.ProductLaw.Tilt.Homogeneous
open Filter Real Topology
variable {b ρ s : ℝ}

lemma eventual_lower (hb : 0 < b) (hb1 : b < 1) (hs : s = √(1-b^2))
    (eq : s^2 = 1-b^2) (hρ : 0 < ρ) (hρs : ρ < s) (hs1 : s < 1)
    {a : ℝ} (ha : a < level s ρ + ρ*time s ρ) :
    ∀ᶠ n : ℕ in atTop, exp (a*n) < moment b ρ n := by
  obtain ⟨r,hr,hrρ,h⟩ := interior hρ hρs hs1 ha
  filter_upwards [eventually_gt_atTop 0,dominate h,half (r/s-r^2) (sub_pos.mpr hrρ)] with n hn lo big
  exact lo.trans_le ((mul_le_mul_of_nonneg_left big (exp_pos _).le).trans
    (unit_lower hb hb1 hs eq hr (hrρ.trans hρs) hs1 hrρ hn))

/-- The unit-cost example following (lawtilt). The same limit follows
    by fixing an interior tilt first and letting it approach the target. -/
theorem entropy_limit (hb : 0 < b) (hb1 : b < 1) (hρ : 0 < ρ) (hρs : ρ < √(1-b^2)) :
    Tendsto (fun n : ℕ => log (moment b ρ n)/(n:ℝ)) atTop
      (𝓝 (-divergence ((1+ρ)/2) ((1+√(1-b^2))/2))) := by
  let s := √(1-b^2)
  have eq : s^2 = 1-b^2 := sq_sqrt (by nlinarith)
  have hs1 : s < 1 := by nlinarith [sq_pos_of_pos hb]
  rw [← rate]
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [eventual_lower hb hb1 rfl eq hρ hρs hs1 ha,eventually_gt_atTop 0] with n h hn
    apply (lt_div_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)).mpr
    exact (lt_log_iff_exp_lt ((exp_pos _).trans h)).mpr h
  · intro a ha
    have p := eventual_lower hb hb1 rfl eq hρ hρs hs1 (sub_one_lt (level s ρ+ρ*time s ρ))
    filter_upwards [p,eventually_gt_atTop 0] with n h hn
    refine lt_of_le_of_lt ((div_le_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)).mpr ?_) ha
    exact (log_le_iff_le_exp ((exp_pos _).trans h)).mpr (unit_upper hb hb1 rfl eq hρ hρs hs1 n)

end PartialComposition.ProductLaw.Tilt.Homogeneous
