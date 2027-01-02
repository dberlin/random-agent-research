module

public import AngularBandsMass
public import ExteriorC14Tail
import all ExteriorC14Tail
import all ExteriorC16

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.AngularBands
open Exterior Exterior.Diagonal Exterior.C14 SignedTangent Real Set

/-! A single real-axis truncation for the six rectangles. Bounding x² and
x²/n separately keeps the recurrence contractive even when the largest
abscissa and the smallest dimension belong to different rectangles. -/

variable {n m j d : ℕ} {K x T : ℝ} {R : Band}

private def top : ℕ → ℕ
  | 0 => 2^31 * Nat.factorial 30
  | k+1 => top k * ((2*k+181)*(2*k+62))

private def bot : ℕ → ℕ
  | 0 => 1
  | k+1 => bot k * ((2*k+1)*(2*k+2)*4)

private lemma bot_pos (k : ℕ) : 0 < bot k := by
  induction k with
  | zero => decide
  | succ k ih => rw [bot]; positivity

set_option maxRecDepth 8000 in
private lemma tail_check : top 560 * 10^130 ≤ bot 560 := by decide +kernel

private lemma step (hn : 46 ≤ (n:ℝ)) (hd : d ≤ 61) (hj : j ≤ 61)
    (hx : x^2 ≤ 30) (hs : 4*x^2 ≤ n) (k : ℕ) :
    |(ratio (invDim n) d j (2*k):ℝ)| * x^2 ≤
      (((2*k+181)*(2*k+62):ℕ):ℝ)/(((2*k+1)*(2*k+2)*4:ℕ):ℝ) := by
  have hp : 0 < (n:ℝ) := by linarith
  have hd' : (d:ℝ) ≤ 61 := by exact_mod_cast hd
  have hj' : (j:ℝ) ≤ 61 := by exact_mod_cast hj
  have hr : 0 ≤ 1+((d:ℝ)+2*k-1)*(1/(n:ℝ)) := by field_simp; linarith
  have hq : x^2 * (1/(n:ℝ)) ≤ 1/4 := by field_simp; linarith
  have hb : (1+((d:ℝ)+2*k-1)*(1/(n:ℝ)))*x^2 ≤ (2*k+181)/4 := by
    linarith only [hx,hd',mul_le_mul_of_nonneg_left hq (show 0 ≤ (d:ℝ)+2*k by positivity),
      show 0 ≤ x^2 * (1/(n:ℝ)) by positivity]
  unfold ratio invDim
  push_cast
  rw [abs_of_nonneg (by positivity)]
  have h := mul_le_mul hb (show (j:ℝ)+2*k+1 ≤ 2*k+62 by linarith) (by positivity) (by positivity)
  field_simp at h ⊢
  linarith only [h]

private lemma bound (hn : 46 ≤ (n:ℝ)) (hd : d ≤ 61) (hj : j ≤ 61)
    (hx : x^2 ≤ 30) (hs : 4*x^2 ≤ n) (k : ℕ) :
    radius n (d+j) j (2*k) x ≤ (top k:ℝ)/bot k := by
  have hn' : 3 < (n:ℝ) := by linarith
  induction k with
  | zero =>
    have hp : 0 < (n:ℝ) := by linarith
    have h₀ : (0:ℝ) ∈ band n := ⟨by linarith [sqrt_pos.mpr hp],sqrt_pos.mpr hp⟩
    simp only [Nat.mul_zero,radius,coef,pow_zero,mul_one,abs_of_nonneg (moment_nonneg hn' h₀ _ _)]
    refine (C14.qbound (by linarith : 41 ≤ (n:ℝ)) d j).trans ?_
    rw [bot,top,Nat.cast_one,div_one]
    have hl : j/2 ≤ 30 := by omega
    exact Nat.cast_le.mpr (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add_right hl 1)) (Nat.factorial_le hl))
  | succ k ih =>
    have hb : 0 < (bot k:ℝ) := by exact_mod_cast bot_pos k
    rw [Nat.mul_succ,radius,coef_step hn',abs_mul,pow_add]
    calc
      _ = radius n (d+j) j (2*k) x * (|(ratio (invDim n) d j (2*k):ℝ)| * x^2) := by
        unfold radius
        ring
      _ ≤ _ := (mul_le_mul ih (step hn hd hj hx hs k) (by positivity) (by positivity)).trans_eq (by
        rw [top,bot,Nat.cast_mul (top k),Nat.cast_mul (bot k),div_mul_div_comm])

private lemma tail (hr : R.Covers n K) (hT : T ∈ Icc (0:ℝ) 1) (hm : m ≤ 61) (hj : j ≤ m) :
    radius n m j 1120 (axis n K T) ≤ 1/10^130 := by
  obtain ⟨hn,hk,hk',_⟩ := hr.bounds
  obtain ⟨hs,hb,_,hu⟩ := speed_bounds hr
  have hx := (pow_le_pow_left₀ (axis_bounds hr hT).1
    ((mul_le_of_le_one_right hs hT.2).trans hb) 2).trans_eq (sq_sqrt (by linarith : 0 ≤ K))
  have h := bound hn (by omega : m-j ≤ 61) (hj.trans hm) (hx.trans hk')
    (by linarith : 4*axis n K T^2 ≤ n) 560
  rw [Nat.sub_add_cancel hj] at h
  refine h.trans ?_
  have hb' : 0 < (bot 560:ℝ) := by exact_mod_cast bot_pos 560
  rw [div_le_div_iff₀ hb' (by norm_num : (0:ℝ) < 10^130),one_mul]
  exact_mod_cast tail_check

/-- Includes the largest degree 56, the additional moment of order 57,
and the two successive derivative shifts (each raising the order by two). -/
theorem moment_accuracy (hr : R.Covers n K) (hT : T ∈ Icc (0:ℝ) 1)
    (hm : m ≤ 57) (hj : j ≤ m) :
    let x := axis n K T
    |moment n x m j - series n m j 1120 x| ≤ 1/10^130 ∧
    |deriv (fun u => moment n u m j) x - deriv (series n m j 1121) x| ≤ 3/10^130 ∧
    |deriv (deriv (fun u => moment n u m j)) x - deriv (deriv (series n m j 1122)) x| ≤ 9/10^130 := by
  have hn := hr.bounds.1
  have hn' : 3 < (n:ℝ) := by linarith
  have hp : 0 < (n:ℝ) := by linarith
  obtain ⟨hz,_,_,hx⟩ := axis_bounds hr hT
  have hf (k : ℕ) (hk : k ≤ 61) : factor n k ≤ 3 := by
    have hk' : (k:ℝ) ≤ 61 := by exact_mod_cast hk
    unfold factor
    field_simp
    linarith
  refine ⟨(truncation hn' hx hz hj 1120).trans (tail hr hT (by omega) hj),
    (deriv_truncation hn' hx hz hj 1120).trans ?_,(deriv₂_truncation hn' hx hz hj 1120).trans ?_⟩
  · exact (mul_le_mul (hf m (by omega))
      (tail hr hT (by omega : m+2 ≤ 61) (by omega : j+1 ≤ m+2))
      (by unfold radius; positivity) (by norm_num)).trans (by norm_num)
  exact (mul_le_mul (mul_le_mul (hf m (by omega)) (hf (m+2) (by omega))
      (factor_pos _ _).le (by norm_num))
    (tail hr hT (by omega : m+4 ≤ 61) (by omega : j+2 ≤ m+4))
    (by unfold radius; positivity) (by norm_num)).trans (by norm_num)

open Exterior.Slope Filter Topology

/-- Use a single polynomial of degree at most 1121 for all three tests.
Both integration constants vanish, so the second derivative budget also
bounds the first derivative and the value on the unit interval. -/
theorem uniform (hr : R.Covers n K) (hm : m ≤ 57) (hj : j ≤ m) :
    Two (fun t => moment n (axis n K t) m j - series n m j 1122 (axis n K t))
      (270/10^130) (270/10^130) (270/10^130) := by
  have hn : 3 < (n:ℝ) := by linarith [hr.bounds.1]
  let f := fun t => moment n (axis n K t) m j - series n m j 1122 (axis n K t)
  let b := Axis.speed n K
  let g := fun t => -factor n m * (moment n (axis n K t) (m+2) (j+1) -
    series n (m+2) (j+1) 1121 (axis n K t)) * b
  let h := fun t => factor n m * factor n (m+2) * (moment n (axis n K t) (m+4) (j+2) -
    series n (m+4) (j+2) 1120 (axis n K t)) * b^2
  have hf (t) (ht : axis n K t ∈ band n) : HasDerivAt f (g t) t := by
    refine (((moment_deriv hn ht hj).sub (series_deriv n m j 1121 _)).comp t
      (Axis.axis_deriv t)).congr_deriv ?_
    simp only [g,b,mul_sub]
    rfl
  have hg (t) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt g (h t) t := by
    have a := (moment_deriv hn (axis_bounds hr ht).2.2.2 (show j+1 ≤ m+2 by omega)).sub
      (series_deriv n (m+2) (j+1) 1120 _)
    refine (((a.comp t (Axis.axis_deriv t)).const_mul (-factor n m)).mul_const b).congr_deriv ?_
    simp only [h,b,factor]
    ring
  have he (t) (ht : t ∈ Icc (0:ℝ) 1) : ∀ᶠ u in 𝓝 t, axis n K u ∈ band n :=
    (Axis.axis_deriv t).continuousAt.eventually (isOpen_Ioo.mem_nhds (axis_bounds hr ht).2.2.2)
  have hd (t) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt (deriv f) (h t) t :=
    (hg t ht).congr_of_eventuallyEq ((he t ht).mono fun u hu => (hf u hu).deriv)
  have hh (t) (ht : t ∈ Icc (0:ℝ) 1) : |h t| ≤ 270/10^130 := by
    have h₀ := (truncation hn (axis_bounds hr ht).2.2.2 (axis_bounds hr ht).1
      (show j+2 ≤ m+4 by omega) 1120).trans (tail hr ht (by omega) (by omega))
    have h₁ : b^2 ≤ 30 := (pow_le_pow_left₀ (speed_bounds hr).1 (speed_bounds hr).2.1 2).trans
      ((sq_sqrt (by linarith [hr.bounds.2.1] : 0 ≤ K)).le.trans hr.bounds.2.2.1)
    have h₂ (i : ℕ) (hi : i ≤ 61) : factor n i ≤ 3 := by
      have hi' : (i:ℝ) ≤ 61 := by exact_mod_cast hi
      have hp : 0 < (n:ℝ) := by linarith
      unfold factor
      field_simp
      linarith [hr.bounds.1]
    dsimp only [h]
    rw [abs_mul,abs_mul,abs_of_pos (mul_pos (factor_pos _ _) (factor_pos _ _)),
      abs_of_nonneg (sq_nonneg b)]
    exact (mul_le_mul (mul_le_mul (mul_le_mul (h₂ m (by omega)) (h₂ (m+2) (by omega))
      (factor_pos _ _).le (by norm_num)) h₀ (abs_nonneg _) (by norm_num)) h₁
      (sq_nonneg _) (by norm_num)).trans (by norm_num)
  have initial (i l k : ℕ) : series n i l (k+1) 0 = moment n 0 i l := by
    simp [series,Finset.sum_range_succ',coef]
  have hz : g 0 = 0 := by simp [g,axis,initial _ _ 1120]
  have hz' : f 0 = 0 := by simp [f,axis,initial _ _ 1121]
  have transfer (u v : ℝ → ℝ) (hu : u 0 = 0)
      (hv : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt u (v t) t)
      (hw : ∀ t ∈ Icc (0:ℝ) 1, |v t| ≤ 270/10^130) (t) (ht : t ∈ Icc (0:ℝ) 1) :
      |u t| ≤ 270/10^130 :=
    (C16.control ht.1 hu (g := v) (fun y hy => hv y ⟨hy.1,hy.2.trans ht.2⟩)
      (fun y hy => hw y ⟨hy.1,hy.2.trans ht.2⟩)).trans (mul_le_of_le_one_right (by norm_num) ht.2)
  have gv := transfer g h hz hg hh
  have df (t) (ht : t ∈ Icc (0:ℝ) 1) := hf t (axis_bounds hr ht).2.2.2
  refine ⟨⟨transfer f g hz' df gv,fun t ht => (df t ht).differentiableAt,?_⟩,
    fun t ht => (he t ht).mono fun u hu => (hf u hu).differentiableAt,
    fun t ht => (hd t ht).differentiableAt,?_⟩
  · intro t ht
    change |deriv f t| ≤ _
    rw [(df t ht).deriv]
    exact gv t ht
  intro t ht
  change |deriv (deriv f) t| ≤ _
  rw [(hd t ht).deriv]
  exact hh t ht

end SphericalCovering.AngularLoss.AngularBands
