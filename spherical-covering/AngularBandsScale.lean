module

public import AngularBandsTail
public import ExteriorC16Guide
import all ExteriorC16Guide

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.AngularBands.Scale
open Exterior Exterior.C14 Exterior.C16 Exterior.Slope Exterior.Diagonal Real Set Filter Topology

/-! Truncation of the scalar kernel G on the six angular rectangles. In
u = x² the kth Taylor coefficient times u^k is at most (62)ₖ / (4^k k!),
using both u ≤ 30 and 4u ≤ n. Keeping the increasing factors separately
avoids replacing every one by the worst coefficient of the last shift. -/

variable {n j k : ℕ} {u x K : ℝ} {R : Band}

private lemma positive (hn : 46 ≤ (n:ℝ)) (hu : 4*u ≤ n) : 0 < 1-u/(n:ℝ) :=
  sub_pos.mpr ((div_lt_one (by linarith : 0 < (n:ℝ))).mpr (by linarith))

private lemma bpos (hn : 46 ≤ (n:ℝ)) (i : ℕ) : 0 ≤ b n i := by
  unfold b
  exact div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) i]) (by linarith)

private lemma initial (hn : 46 ≤ (n:ℝ)) (hj : j ≤ 561) (hu : u ≤ 30) (hx : 4*u ≤ n) :
    |F n j u| ≤ 3^208 := by
  have hp : 0 < (n:ℝ) := by linarith
  have hv := positive hn hx
  have ht : 0 < (n:ℝ)-u := by linarith
  have hq : 0 ≤ ((n:ℝ)-1)/2+j := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have h := log_le_sub_one_of_pos (inv_pos.mpr hv)
  rw [log_inv] at h
  have h₁ : ((1-u/(n:ℝ))⁻¹-1)*(((n:ℝ)-1)/2+j) ≤ 208 := by
    rw [show (1-u/(n:ℝ))⁻¹-1 = u/(n-u) by field_simp;ring,
      div_mul_eq_mul_div,div_le_iff₀ ht]
    have hj' : (j:ℝ) ≤ 561 := by exact_mod_cast hj
    linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ ((n:ℝ)-1)/2 by linarith),
      mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α := ℝ) j),
      mul_le_mul_of_nonneg_right hj' hp.le,hx,hn]
  rw [F,Real.rpow_def_of_pos hv,abs_of_pos (exp_pos _)]
  refine le_trans (b := exp 208) (Real.exp_le_exp.mpr ?_) ?_
  · linarith only [mul_le_mul_of_nonneg_right h hq,h₁]
  rw [show exp 208 = exp 1 ^ 208 by rw [← Real.exp_nat_mul];norm_num]
  exact pow_le_pow_left₀ (exp_pos 1).le (by linarith only [Real.exp_one_lt_d9]) _

private def major (n j k : ℕ) (u : ℝ) := (3:ℝ)^208 * a n j k * u^k

private lemma major_deriv (n j k : ℕ) (u : ℝ) :
    HasDerivAt (major n j (k+1)) (b n j * major n (j+1) k u) u := by
  refine (((hasDerivAt_id' u).pow (k+1)).const_mul _).congr_deriv ?_
  rw [major,a,Nat.add_sub_cancel]
  push_cast
  field_simp

private lemma residual (hn : 46 ≤ (n:ℝ)) (hjk : j+k ≤ 561) (hu₀ : 0 ≤ u)
    (hu : u ≤ 30) (hx : 4*u ≤ n) : |F n j u - P n j k u| ≤ major n j k u := by
  induction k generalizing j u with
  | zero => simpa [P,major,a] using initial hn (by omega : j ≤ 561) hu hx
  | succ k ih =>
    let D (v : ℝ) := F n j v - P n j (k+1) v
    let d (v : ℝ) := b n j * F n (j+1) v - b n j * P n (j+1) k v
    have hd (v : ℝ) (hv : v ∈ Icc 0 u) : HasDerivAt D (d v) v :=
      (F_deriv j (positive hn (by linarith [hv.2]))).sub (P_deriv n j k v)
    have hb (v : ℝ) (hv : v ∈ Icc 0 u) : |d v| ≤ b n j * major n (j+1) k v := by
      unfold d
      rw [← mul_sub,abs_mul,abs_of_nonneg (bpos hn j)]
      exact mul_le_mul_of_nonneg_left (ih (by omega) hv.1 (hv.2.trans hu)
        (by linarith [hv.2])) (bpos hn j)
    have mono {f f' : ℝ → ℝ} (hf : ∀ v ∈ Icc 0 u, HasDerivAt f (f' v) v)
        (h : ∀ v ∈ Icc 0 u, 0 ≤ f' v) : f 0 ≤ f u := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
        (fun v hv => (hf v hv).continuousAt.continuousWithinAt)
        (fun v hv => (hf v (interior_subset hv)).differentiableAt.differentiableWithinAt)
        (fun v hv => by rw [(hf v (interior_subset hv)).deriv];exact h v (interior_subset hv))
        (left_mem_Icc.mpr hu₀) (right_mem_Icc.mpr hu₀) hu₀
    have hlo := mono (f := fun v => major n j (k+1) v + D v) (f' := fun v => b n j * major n (j+1) k v+d v)
      (fun v hv => (major_deriv n j k v).add (hd v hv))
      (fun v hv => by linarith only [(abs_le.mp (hb v hv)).1])
    have hhi := mono (f := fun v => major n j (k+1) v - D v) (f' := fun v => b n j * major n (j+1) k v-d v)
      (fun v hv => (major_deriv n j k v).sub (hd v hv))
      (fun v hv => sub_nonneg.mpr (abs_le.mp (hb v hv)).2)
    have hz : D 0 = 0 := by simp [D,F,P,Finset.sum_range_succ',a]
    have hz' : major n j (k+1) 0 = 0 := by simp [major]
    change |D u| ≤ _
    rw [abs_le]
    constructor <;> linarith only [hlo,hhi,hz,hz']

private def top : ℕ → ℕ
  | 0 => 3^208
  | k+1 => top k * (62+k)

private def bot : ℕ → ℕ
  | 0 => 1
  | k+1 => bot k * (4*(k+1))

private lemma bot_pos (k : ℕ) : 0 < bot k := by
  induction k with
  | zero => decide
  | succ k ih => rw [bot]; positivity

private lemma major_bound (hn : 46 ≤ (n:ℝ)) (hj : j ≤ 2) (hu₀ : 0 ≤ u)
    (hu : u ≤ 30) (hx : 4*u ≤ n) (k : ℕ) : major n j k u ≤ (top k:ℝ)/bot k := by
  have hp : 0 < (n:ℝ) := by linarith
  induction k with
  | zero => norm_num [major,a,top,bot]
  | succ k ih =>
    have hpos := bpos hn (j+k)
    have h₁ : b n (j+k)*u ≤ (62+k)/4 := by
      have h' : (j:ℝ) ≤ 2 := by exact_mod_cast hj
      rw [b,div_mul_eq_mul_div,div_le_iff₀ hp,Nat.cast_add]
      linarith only [hu₀,mul_le_mul_of_nonneg_left hu hp.le,
        mul_le_mul_of_nonneg_left hx (show 0 ≤ (j:ℝ)+k by positivity),
        mul_le_mul_of_nonneg_right h' hp.le]
    have h₂ := div_le_div_of_nonneg_right h₁ (show 0 ≤ (k:ℝ)+1 by positivity)
    have hb : 0 < (bot k:ℝ) := by exact_mod_cast bot_pos k
    refine le_trans (b := major n j k u * (b n (j+k)*u / (k+1:ℝ))) ?_
      ((mul_le_mul ih h₂ (by positivity) (by positivity)).trans_eq ?_)
    · rw [major,a_step,major,pow_succ]
      exact le_of_eq (by ring)
    rw [top,bot,Nat.cast_mul (top k),Nat.cast_mul (bot k)]
    push_cast
    field_simp

set_option maxRecDepth 8000 in
private lemma small (hn : 46 ≤ (n:ℝ)) (hjk : j+k = 561) (hk : 559 ≤ k)
    (hu : x^2 ≤ 30) (hx : 4*x^2 ≤ n) : |F n j (x^2) - P n j k (x^2)| ≤ 1/10^145 := by
  refine (residual hn hjk.le (sq_nonneg x) hu hx).trans
    ((major_bound hn (by omega) (sq_nonneg x) hu hx k).trans ?_)
  have hb : 0 < (bot k:ℝ) := by exact_mod_cast bot_pos k
  have ht : k ≤ 561 := by omega
  have h : top k * 10^145 ≤ bot k := by interval_cases k <;> decide +kernel
  rw [div_le_div_iff₀ hb (by norm_num : (0:ℝ) < 10^145),one_mul]
  exact_mod_cast h

theorem accuracy (hn : 46 ≤ (n:ℝ)) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 5.5)
    (hu : x^2 ≤ 30) (hx : 4*x^2 ≤ n) :
    |angularG₀ n x-Gseries n 1122 x| ≤ 1/10^140 ∧
    |Gx n x-deriv (Gseries n 1122) x| ≤ 1/10^140 ∧
    |deriv (Gx n) x-deriv (deriv (Gseries n 1122)) x| ≤ 1/10^140 := by
  have h := positive hn hx
  have h₀ := small hn (by decide : 0+561 = 561) (by decide) hu hx
  have h₁ := small hn (by decide : 1+560 = 561) (by decide) hu hx
  have h₂ := small hn (by decide : 2+559 = 561) (by decide) hu hx
  have h41 : 41 ≤ (n:ℝ) := by linarith
  obtain ⟨hb,hb'⟩ := b_bounds h41 (by decide : 0 ≤ 91)
  obtain ⟨hc,hc'⟩ := b_bounds h41 (by decide : 1 ≤ 91)
  have hp : 0 ≤ 2*x*b n 0 := by positivity
  have hp' : 2*x*b n 0 ≤ 33 :=
    (mul_le_mul (by linarith : 2*x ≤ 11) hb' hb (by norm_num)).trans (by norm_num)
  have hq : 0 ≤ 4*x^2*b n 0*b n 1 := by positivity
  have hq' : 4*x^2*b n 0*b n 1 ≤ 1100 :=
    (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hx₀ hx₁ 2) (by norm_num : (0:ℝ) ≤ 4)) hb' hb (by norm_num))
      hc' hc (by norm_num)).trans (by norm_num)
  have hn' : 0 < (n:ℝ) := by linarith
  rw [show 1122 = 2*(559+2) by decide,series_d hn',even_series hn',gx_eq]
  refine ⟨?_,?_,?_⟩
  · simpa only [F,Nat.cast_zero,sub_zero,angularG₀] using
      h₀.trans (by norm_num : (1:ℝ)/10^145 ≤ 1/10^140)
  · dsimp only
    rw [← mul_assoc,← mul_assoc,← mul_sub,abs_mul,abs_of_nonneg hp]
    exact (mul_le_mul hp' h₁ (abs_nonneg _) (by norm_num)).trans (by norm_num)
  rw [(jet_deriv (F_deriv 1 h)).deriv,(jet_deriv (P_deriv n 1 559 (x^2))).deriv,
    jet,jet,add_sub_add_comm,← mul_sub,← mul_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul (4*x^2*b n 0*b n 1),abs_of_nonneg hq,abs_of_nonneg (by positivity : 0 ≤ 2*b n 0)]
  exact (add_le_add (mul_le_mul (by linarith : 2*b n 0 ≤ 6) h₁ (abs_nonneg _) (by norm_num))
    (mul_le_mul hq' h₂ (abs_nonneg _) (by norm_num))).trans (by norm_num)

theorem scale_axis (hr : R.Covers n K) :
    Two (fun t => angularG₀ n (axis n K t)-Gseries n 1122 (axis n K t))
      (1/10^138) (1/10^138) (1/10^138) ∧
    One (fun t => Gx n (axis n K t)-deriv (Gseries n 1122) (axis n K t))
      (1/10^138) (1/10^138) := by
  let v := Axis.speed n K
  let e₀ := fun t => angularG₀ n (axis n K t)-Gseries n 1122 (axis n K t)
  let e₁ := fun t => Gx n (axis n K t)-deriv (Gseries n 1122) (axis n K t)
  let e₂ := fun t => deriv (Gx n) (axis n K t)-deriv (deriv (Gseries n 1122)) (axis n K t)
  obtain ⟨hv₀,hv,hmax,hu⟩ := speed_bounds hr
  have hv₁ : v ≤ 5.5 := hv.trans hmax
  have hx (t : ℝ) (h : t ∈ Set.Icc (0:ℝ) 1) : (axis n K t)^2 ≤ K :=
    (pow_le_pow_left₀ (axis_bounds hr h).1 ((mul_le_of_le_one_right hv₀ h.2).trans hv) 2).trans_eq
      (sq_sqrt (by linarith [hr.bounds.2.1] : 0 ≤ K))
  have hp (t : ℝ) (h : t ∈ Set.Icc (0:ℝ) 1) : 0 < 1-(axis n K t)^2/(n:ℝ) :=
    positive hr.bounds.1 (by linarith [hx t h])
  have hn (t : ℝ) (h : t ∈ Set.Icc (0:ℝ) 1) : ∀ᶠ u in 𝓝 t, 0 < 1-(axis n K u)^2/(n:ℝ) :=
    (continuousAt_const.sub (((Axis.axis_deriv t).continuousAt.pow 2).div_const _)).eventually
      (eventually_gt_nhds (hp t h))
  have d₀ (t : ℝ) (h : 0 < 1-(axis n K t)^2/(n:ℝ)) : HasDerivAt e₀ (e₁ t*v) t :=
    ((G_deriv h).sub (Gseries_diff n 1122 _).hasDerivAt).comp t (Axis.axis_deriv t)
  have d₁ (t : ℝ) (h : t ∈ Set.Icc (0:ℝ) 1) : HasDerivAt e₁ (e₂ t*v) t :=
    ((Gx_diff (hp t h)).hasDerivAt.sub (Gseries_diff₂ n 1121 _).hasDerivAt).comp t (Axis.axis_deriv t)
  have d₂ (t : ℝ) (h : t ∈ Set.Icc (0:ℝ) 1) : HasDerivAt (deriv e₀) (e₂ t*v*v) t := by
    apply ((d₁ t h).mul_const v).congr_of_eventuallyEq
    filter_upwards [hn t h] with u hu
    exact (d₀ u hu).deriv
  have he (t : ℝ) (h : t ∈ Set.Icc (0:ℝ) 1) :
      |e₀ t| ≤ 1/10^140 ∧ |e₁ t| ≤ 1/10^140 ∧ |e₂ t| ≤ 1/10^140 :=
    accuracy hr.bounds.1 (axis_bounds hr h).1 (axis_bounds hr h).2.1
      ((hx t h).trans hr.bounds.2.2.1) (by linarith [hx t h])
  have hmul {r : ℝ} (hr : |r| ≤ 1/10^140) : |r*v| ≤ 5.5/10^140 := by
    rw [abs_mul,abs_of_nonneg hv₀]
    exact (mul_le_mul hr hv₁ hv₀ (by norm_num)).trans (by norm_num)
  have hc : (1:ℝ)/10^140 ≤ 1/10^138 := by norm_num
  have hc' : (5.5:ℝ)/10^140 ≤ 1/10^138 := by norm_num
  refine ⟨⟨⟨fun t h => (he t h).1.trans hc,fun t h => (d₀ t (hp t h)).differentiableAt,?_⟩,
    fun t h => (hn t h).mono fun u hu => (d₀ u hu).differentiableAt,
    fun t h => (d₂ t h).differentiableAt,?_⟩,
    ⟨fun t h => (he t h).2.1.trans hc,fun t h => (d₁ t h).differentiableAt,?_⟩⟩
  · intro t h
    rw [(d₀ t (hp t h)).deriv]
    exact (hmul (he t h).2.1).trans hc'
  · intro t h
    rw [(d₂ t h).deriv,abs_mul,abs_of_nonneg hv₀]
    exact (mul_le_mul (hmul (he t h).2.2) hv₁ hv₀ (by norm_num)).trans (by norm_num)
  intro t h
  rw [(d₁ t h).deriv]
  exact (hmul (he t h).2.2).trans hc'

end SphericalCovering.AngularLoss.AngularBands.Scale
