module
public import CriticalMemory
public import Waves

@[expose] public section
namespace CriticalMemory
noncomputable section
open Filter Real Buffer
open scoped Topology

lemma root_growth : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

variable {b : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hb : Tendsto (fun n : ℕ => b n / √(n:ℝ)) atTop (𝓝 c))
include hc hb

lemma capacity_growth : Tendsto b atTop atTop := by
  have ht := hb.pos_mul_atTop hc root_growth
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact div_mul_cancel₀ _ (show √(n:ℝ) ≠ 0 by positivity)

lemma scaled_time : Tendsto (fun n : ℕ => (n:ℝ)/(b n)^2) atTop (𝓝 (1/c^2)) := by
  have ht := (tendsto_const_nhds (x := (1:ℝ))).div (hb.pow 2) (by positivity)
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  change 1 / (b n / √(n:ℝ)) ^ 2 = _
  rw [div_pow,Real.sq_sqrt (by positivity),div_div_eq_mul_div,one_mul]

variable (p : Source) (hp : critical p)
include hp

/-- Both boundaries have finite overshoots, and the sum of their squares
is negligible on the diffusive time scale. -/
lemma negligible_loss : Tendsto (fun n => expect p n (squares p (b n) 0) / (b n)^2)
    atTop (𝓝 0) := by
  let K := ∑ x : Letter, |z p x|
  have hk : 0 ≤ K := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hK (x : Letter) : |z p x| ≤ K := Finset.single_le_sum
    (fun i _ => abs_nonneg (z p i)) (Finset.mem_univ x)
  have hg := capacity_growth hc hb
  have hu := ((((scaled_time hc hb).mul_const (variance p)).add_const 1).const_mul K).mul
    hg.inv_tendsto_atTop
  rw [mul_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards with n
    have h0 := expect_mono p n (squares_nonneg p (b n) 0)
    rw [expect_const] at h0
    exact div_nonneg h0 (sq_nonneg _)
  · filter_upwards [hg.eventually_gt_atTop 0] with n hpos
    have hc0 := (centered_iff p).mpr hp
    have hstart : (0:ℝ) ∈ Set.Icc 0 (b n) := ⟨le_rfl,hpos.le⟩
    have h1 := expect_mono p n (squares_le p hK hstart)
    rw [expect_mul,expect_add] at h1
    have h2 := level_balance p hc0 n hpos.le 0
    have h3 := expect_mono p n (f := fun _ => 0) (g := level p (b n) 0)
      (fun xs => (level_mem p hstart xs).1)
    rw [expect_const] at h3
    have h4 : expect p n (gain p (b n) 0) + expect p n (overflow p (b n) 0) ≤
        (n:ℝ)*variance p/b n + b n := by
      have hu' := expect_gain_le p hc0 n hpos
      rw [show (n:ℝ)*variance p/(2*b n) = (n:ℝ)*variance p/b n/2 by ring] at hu'
      linarith only [h2,h3,hu']
    apply (div_le_div_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left h4 hk))
      (sq_nonneg _)).trans_eq
    simp only [Pi.inv_apply]
    field_simp

lemma error_vanishes (A : ℝ) :
    Tendsto (fun n : ℕ => n * (A/(b n)^3) + A/(b n)^2 * expect p n (squares p (b n) 0))
      atTop (𝓝 0) := by
  have ht := (((scaled_time hc hb).mul_const A).mul (capacity_growth hc hb).inv_tendsto_atTop).add
    ((negligible_loss hc hb p hp).const_mul A)
  rw [mul_zero,mul_zero,add_zero] at ht
  apply ht.congr'; filter_upwards with n; simp only [Pi.inv_apply]; ring

/-- The quadratic identity converts the normalized terminal potential into
the leading constant of the expected gain. -/
lemma gain_from_potential {v : ℝ}
    (hs : Tendsto (fun n => expect p n (fun xs => potential (b n) (level p (b n) 0 xs)) /
      (b n)^2) atTop (𝓝 v)) :
    Tendsto (fun n => expect p n (gain p (b n) 0) / √(n:ℝ)) atTop
      (𝓝 (variance p/(2*c) + c/2*v)) := by
  have ht := ((((scaled_time hc hb).mul_const (variance p)).add hs).sub
    (negligible_loss hc hb p hp)).mul (hb.div_const 2)
  have hid : (1/c^2*variance p + v - 0)*(c/2) = variance p/(2*c) + c/2*v := by
    field_simp; ring
  rw [hid] at ht
  apply ht.congr'
  filter_upwards [(capacity_growth hc hb).eventually_gt_atTop 0,
    eventually_gt_atTop 0] with n hpos hn
  have he := gain_balance p ((centered_iff p).mpr hp) n hpos.le 0
  rw [show potential (b n) 0 = 0 by simp [potential]] at he
  field_simp; linarith only [he]

end
end CriticalMemory
