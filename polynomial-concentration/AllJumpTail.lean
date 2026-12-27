module

public import AllJumpRetention
public import AllJumpIntegral

@[expose] public section
noncomputable section
namespace AllJump
open Finset JumpCharge SpectralThinning Move
open scoped BigOperators

variable {I E F : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {P : Cube I → E} {W : Cube I → F} {d k : ℕ} {ν : Finset I → ℝ} {π : I → ℝ}
  {p q M D r : ℝ}

theorem Law.rate_tail (h : Law ν π p) (hp : Poly univ d P) (hd : 1 ≤ d) (hw : Poly univ k W)
    (he : M*D = ∑ i, π i) (hM : 0 < M) (hM' : M ≤ 1) (hD : 1 ≤ D)
    (hr : 0 < r) (hr' : r ≤ 1) (hq : 0 < q) (hscale : q*M*r^6 = 256*D*p) :
    tail W (chance ν P) (M*r^4) ≤ 36 * (C * (d : ℝ)^2) * Real.sqrt (((k : ℝ)+1)*q) * size W := by
  by_cases hq' : q ≤ 1
  · have hh (x : Cube I) : (if M*r^4 ≤ chance ν P x then (1 : ℝ) else 0) ≤
        2 * splitAvg univ q (fun V => trigger P V x) := by
      split
      · exact h.detect he hM hM' hD hr hr' hq hq' hscale (by assumption)
      · have hl := (split_const (univ : Finset I) q 0).symm.trans_le
          (split_mono hq.le hq' fun V _ => (trigger_bounds P V x).1)
        exact mul_nonneg (by norm_num) hl
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left (iid_trigger hp hd hw hq.le hq')
      (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring))
    rw [iid, split_ex, mul_expect]
    apply expect_le_expect
    intro x _
    rw [split_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hh x) (sq_nonneg _)
  · have hs : 1 ≤ Real.sqrt (((k : ℝ)+1)*q) := by
      simpa using Real.sqrt_le_sqrt (show 1 ≤ ((k : ℝ)+1)*q from one_le_mul_of_one_le_of_one_le
        (by simp) (not_le.mp hq').le)
    refine le_trans ?_ (le_mul_of_one_le_left (size_nonneg W)
      (one_le_mul_of_one_le_of_one_le (by linarith [degree_one hd]) hs))
    apply expect_le_expect
    intro x _
    split <;> simp

theorem Law.scale_tail (h : Law ν π p) (hp : Poly univ d P) (hd : 1 ≤ d) (hw : Poly univ k W)
    (he : M*D = ∑ i, π i) (hM : 0 < M) (hM' : M ≤ 1) (hD : 1 ≤ D)
    (hpos : 0 < p) (hr : 0 < r) (hr' : r ≤ 1) :
    M*r^4 * tail W (chance ν P) (M*r^4) ≤
      576 * (C * (d : ℝ)^2) * Real.sqrt (((k : ℝ)+1)*(∑ i, π i)*p) * size W * r := by
  let q := 256*D*p/(M*r^6)
  have hd0 : 0 < D := by linarith
  have hq : 0 < q := by unfold q; positivity
  have hscale : q*M*r^6 = 256*D*p := by unfold q; field_simp
  have hs : M*r^4 * Real.sqrt (((k : ℝ)+1)*q) =
      16*r * Real.sqrt (((k : ℝ)+1)*(∑ i, π i)*p) := by
    rw [← he, ← sq_eq_sq₀ (by positivity) (by positivity),mul_pow, mul_pow (16*r),
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    linarith only [congrArg (fun z => z * (((k : ℝ)+1)*M*r^2)) hscale]
  refine (mul_le_mul_of_nonneg_left (h.rate_tail hp hd hw he hM hM' hD hr hr' hq hscale)
    (by positivity : 0 ≤ M*r^4)).trans_eq ?_
  linarith only [congrArg (fun z => 36 * (C * (d : ℝ)^2) * z * size W) hs]

end AllJump
#check AllJump.Law.scale_tail
#print axioms AllJump.Law.scale_tail
