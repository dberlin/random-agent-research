module
public import ReadTail
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
@[expose] public section

open Finset SharedSummaries Real
open scoped Classical
noncomputable section
namespace AlignedCells
variable {n : ℕ}

abbrev Weight (n : ℕ) := Fin n → ℝ
def lin (w : Weight n) (x : Word n) := ∑ i, w i * SharedSummaries.sign (x i)
def variance (w : Weight n) := ∑ i, (w i)^2

theorem sign_sw (i j : Fin n) (x : Word n) : SharedSummaries.sign (sw i x j) =
    if j = i then -SharedSummaries.sign (x j) else SharedSummaries.sign (x j) := by
  by_cases h : j = i
  · simp [h,sw,sign_add,show SharedSummaries.sign 1 = -1 by simp [SharedSummaries.sign]]
  simp [sw,h]

theorem lin_sw (w : Weight n) (i : Fin n) (x : Word n) :
    lin w (sw i x) = lin w x - 2*w i*SharedSummaries.sign (x i) := by
  rw [eq_sub_iff_add_eq,← eq_sub_iff_add_eq',lin,lin,← sum_sub_distrib,sum_eq_single i]
  · rw [sign_sw,ite_eq_left rfl]; ring
  · intro j _ hj; rw [sign_sw,ite_eq_right hj,sub_self]
  · simp

theorem lin_second (w : Weight n) : av (fun x => (lin w x)^2) = variance w := by
  have eq (x) : (lin w x)^2 = ∑ i, w i * SharedSummaries.sign (x i) * lin w x := by
    rw [← sum_mul,sq]; rfl
  simp_rw [eq]
  rw [av_sum (f := fun i x => w i * SharedSummaries.sign (x i) * lin w x)]
  refine sum_congr rfl fun i _ => ?_
  rw [← av_pair i,← av_const (n:=n) ((w i)^2)]
  apply av_congr; intro x
  rw [lin_sw,sign_sw,ite_eq_left rfl]
  rcases bit_cases (x i) with h|h <;> simp [SharedSummaries.sign,h] <;> ring

theorem lin_exp (w : Weight n) (t : ℝ) : av (fun x => exp (t*lin w x)) ≤ exp (t^2*variance w/2) := by
  let f := fun (i : Fin n) (x : Word n) => t*(w i * SharedSummaries.sign (x i))
  have h := read_exp univ f (fun i => {i}) (by
    intro i _ j hj x
    simp only [mem_singleton] at hj
    simp [f,sign_sw,Ne.symm hj]) 1 (by norm_num) (by
      intro i
      have h : (univ.filter fun j : Fin n => i ∈ ({j} : Finset _)) = {i} := by ext j; simp [eq_comm]
      rw [h]; simp)
  simp only [f,← mul_sum,div_one] at h
  refine h.trans (exp_le_exp.mpr ?_)
  rw [variance,mul_sum,sum_div]
  apply sum_le_sum; intro i _
  have e : av (fun x => exp (t*(w i * SharedSummaries.sign (x i)))) = cosh (t*w i) := by
    rw [← av_pair i,← av_const (n:=n) (cosh (t*w i))]
    apply av_congr; intro x
    rw [sign_sw,ite_eq_left rfl,cosh_eq]
    rcases bit_cases (x i) with hh|hh <;> simp [hh,SharedSummaries.sign,add_comm]
  rw [e,← mul_pow]
  exact (log_le_log (cosh_pos _) (cosh_le_exp_half_sq _)).trans_eq (log_exp _)

theorem lin_upper (w : Weight n) (t : ℝ) (ht : 0 < t) (hv : variance w ≤ 1) :
    av (fun x => flag (t ≤ lin w x)) ≤ exp (-(t^2)/2) := by
  have h (x) : exp (t^2) * flag (t ≤ lin w x) ≤ exp (t*lin w x) := by
    unfold flag; split
    · rw [mul_one,exp_le_exp,sq]
      exact mul_le_mul_of_nonneg_left (by assumption) ht.le
    · rw [mul_zero]; exact (exp_pos _).le
  have hh := (av_mono h).trans (lin_exp w t)
  rw [av_mul] at hh
  apply le_of_mul_le_mul_left _ (exp_pos (t^2))
  rw [← exp_add]
  exact hh.trans (exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hv (sq_nonneg t)]))

theorem lin_tail (w : Weight n) (t : ℝ) (ht : 0 < t) (hv : variance w ≤ 1) :
    av (fun x => flag (t ≤ |lin w x|)) ≤ 2*exp (-(t^2)/2) := by
  let u := fun i => -w i
  have hn : variance u ≤ 1 := by simpa [variance,u] using hv
  rw [two_mul]
  refine le_trans (av_mono ?_) ((av_add _ _).le.trans (add_le_add (lin_upper w t ht hv) (lin_upper u t ht hn)))
  intro x
  have he : lin u x = -lin w x := by simp [lin,u]
  rw [he]
  by_cases h : t ≤ |lin w x|
  · rcases le_abs.mp h with e|e
    · simp [flag,h,e]; split <;> norm_num
    · simp [flag,h,e]; split <;> norm_num
  · rw [show flag (t ≤ |lin w x|) = 0 by simp [flag,h]]
    exact add_nonneg (flag_nn _) (flag_nn _)

def clip (a x : ℝ) := max (-a) (min x a)

private theorem clip_diff {t x w : ℝ} (ht : 0 ≤ t) :
    flag (|x| ≤ t) * (clip 1 w)^2 ≤ clip 1 w * (clip (t+1) x - clip (t+1) (x-2*w)) := by
  have pos (x w : ℝ) (hw : 0 ≤ w) :
      flag (|x| ≤ t) * (clip 1 w)^2 ≤ clip 1 w * (clip (t+1) x - clip (t+1) (x-2*w)) := by
    rw [sq,← mul_assoc,mul_comm (flag _) _,mul_assoc]
    have hw' : 0 ≤ clip 1 w := le_max_of_le_right (le_min hw (by norm_num))
    apply mul_le_mul_of_nonneg_left _ hw'
    unfold flag clip
    split
    · rename_i h
      obtain ⟨h1,h2⟩ := abs_le.mp h
      simp only [one_mul]
      rw [max_eq_right (by exact le_min (by linarith) (by linarith) : -(t+1) ≤ min x (t+1)),
        min_eq_left (by linarith : x ≤ t+1)]
      apply le_sub_comm.mpr
      apply max_le
      · have hh : max (-1:ℝ) (min w 1) ≤ 1 := max_le (by norm_num) (min_le_right ..)
        linarith
      · apply (min_le_left _ _).trans
        have hh : max (-1:ℝ) (min w 1) ≤ w := max_le (by linarith) (min_le_left ..)
        linarith
    · rw [zero_mul,sub_nonneg]
      exact max_le_max le_rfl (min_le_min (by linarith) le_rfl)
  rcases le_total 0 w with h|h
  · exact pos x w h
  have neg (a u : ℝ) (ha : 0 ≤ a) : clip a (-u) = -clip a u := by
    unfold clip; simp only [max_def,min_def]; split_ifs <;> linarith
  have k := pos (-x) (-w) (by linarith)
  rw [abs_neg,neg 1 w (by norm_num),neg (t+1) x (by linarith),show -x-2*(-w) = -(x-2*w) by ring,
    neg (t+1) _ (by linarith)] at k
  linarith only [k]

/-- Anti-concentration at a given scale, by testing the clipped affine form
    against a sum of clipped weights. No regularity assumption on the weights. -/
theorem small_ball (w : Weight n) (θ t m : ℝ) (ht : 0 ≤ t) (hm : 0 < m)
    (hv : m^2 ≤ variance (fun i => clip 1 (w i))) :
    av (fun x => flag (|lin w x - θ| ≤ t)) ≤ 2*(t+1)/m := by
  let v := fun i => clip 1 (w i)
  let F := fun x => clip (t+1) (lin w x - θ)
  let B := fun x => flag (|lin w x - θ| ≤ t)
  have step (i : Fin n) : (v i)^2 * av B ≤
      2 * av (fun x => v i * SharedSummaries.sign (x i) * F x) := by
    rw [← av_pair i (fun x => v i * SharedSummaries.sign (x i) * F x),← av_mul,← av_mul]
    apply av_mono; intro x
    unfold B F v
    rw [sign_sw,ite_eq_left rfl,lin_sw]
    rcases bit_cases (x i) with h|h
    · simp only [h,show SharedSummaries.sign 0 = 1 by simp [SharedSummaries.sign],mul_one]
      have h := clip_diff (x:=lin w x - θ) (w:=w i) ht
      rw [show lin w x - 2*w i - θ = lin w x - θ - 2*w i by ring]; linarith only [h]
    · simp only [h,show SharedSummaries.sign 1 = -1 by simp [SharedSummaries.sign]]
      have h := clip_diff (x:=lin w x - θ) (w:= -w i) ht
      have neg : clip 1 (-w i) = -clip 1 (w i) := by
        unfold clip; simp only [max_def,min_def]; split_ifs <;> linarith
      rw [neg] at h
      rw [show lin w x - 2*w i*(-1) - θ = lin w x - θ - 2*(-w i) by ring]; linarith only [h]
  have h := sum_le_sum (s:=univ) fun i _ => step i
  rw [← sum_mul,← mul_sum,← av_sum (f:=fun i x => v i * SharedSummaries.sign (x i) * F x)] at h
  simp only [← sum_mul] at h
  change variance v * av B ≤ 2*av (fun x => lin v x * F x) at h
  have var : m^2 ≤ variance v := hv
  have vp : 0 < variance v := lt_of_lt_of_le (by positivity) var
  have upper (x) : 2*m * (lin v x * F x) ≤ (t+1) * ((lin v x)^2 + m^2) := by
    have fb : -(t+1) ≤ F x ∧ F x ≤ t+1 :=
      ⟨le_max_left ..,max_le (by linarith) (min_le_right ..)⟩
    rcases le_total 0 (lin v x) with h|h
    · nlinarith only [mul_le_mul_of_nonneg_left fb.2 (mul_nonneg hm.le h),
        mul_nonneg (show 0 ≤ t+1 by linarith) (sq_nonneg (lin v x - m))]
    · nlinarith only [mul_le_mul_of_nonpos_left fb.1 (mul_nonpos_of_nonneg_of_nonpos hm.le h),
        mul_nonneg (show 0 ≤ t+1 by linarith) (sq_nonneg (lin v x + m))]
  have hu := av_mono upper
  rw [av_mul,av_mul,av_add,av_const,lin_second] at hu
  rw [le_div_iff₀ hm]
  apply le_of_mul_le_mul_left _ vp
  change variance v * (av B * m) ≤ _
  linarith only [mul_le_mul_of_nonneg_left h hm.le,hu,mul_le_mul_of_nonneg_left var (show 0 ≤ t+1 by linarith)]

#print axioms lin_tail
#print axioms small_ball
end AlignedCells
