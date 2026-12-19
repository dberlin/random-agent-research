module
public import StripScale
public import SurvivalModulus
public import IntegratedTests

@[expose] public section
namespace CriticalOverlap.Walk
noncomputable section
open Real Filter Finset
open scoped Topology Classical
variable {α : Type} [Fintype α] (p : Walk α)

private lemma transfer_width {x z s t n b q l J C B : ℝ}
    (hl : 1 ≤ l) (hj : 0 < J) (hc : 0 < C) (hb : 0 < B)
    (hn : √n ≤ 2*√b) (hn' : √n ≤ 2*√q)
    (hx : |x-s| * √b ≤ J*l) (hz : |z-t| * √b ≤ J*l)
    (hd : |s-t| * √q ≤ C*(2*l)) (hs : s*√q ≤ B*(3*l^2)) (hs' : 0 ≤ s) :
    (x-z)*√n ≤ (4*J+4*C+6*B)*l ∧ x*√n ≤ (4*J+4*C+6*B)*l^2 := by
  have hl0 := zero_lt_one.trans_le hl
  have h1 := mul_le_mul_of_nonneg_left hn (abs_nonneg (x-s))
  have h2 := mul_le_mul_of_nonneg_left hn (abs_nonneg (z-t))
  have h3 := mul_le_mul_of_nonneg_left hn' (abs_nonneg (s-t))
  have h4 := mul_le_mul_of_nonneg_left hn' hs'
  have h5 := mul_le_mul_of_nonneg_right (le_abs_self (x-s)) (sqrt_nonneg n)
  constructor
  · linarith only [h1,h2,h3,h5,hx,hz,hd,mul_pos hb hl0,
      mul_le_mul_of_nonneg_right (neg_le_abs (z-t)) (sqrt_nonneg n),
      mul_le_mul_of_nonneg_right (le_abs_self (s-t)) (sqrt_nonneg n)]
  · linarith only [hx,hs,h1,h4,h5,mul_le_mul_of_nonneg_left (by nlinarith : l ≤ l^2) hj.le,
      mul_pos hj hl0,mul_pos hc (sq_pos_of_pos hl0)]

private lemma survive_nonneg' (m : ℕ) (h : ℝ) : 0 ≤ p.survive m h := by
  rw [← p.avg_const m 0]
  apply p.avg_mono
  intro x
  unfold alive
  split <;> norm_num

/-- Average over the fresh suffix before estimating the upper and lower
endpoint tests. The bound does not depend on the chosen suffix-dependent height. -/
theorem test_width {K : ℝ} (hK : 0 ≤ K) : ∃ N : ℝ, 0 < N ∧ ∀ᶠ n in atTop,
    let b := restTime n
    let m := bridgeTime n
    let T := stripTime n
    let l := logLength n
    let U := p.avg b fun y => p.upperTest m T (l^2) K (4*l) (p.wall b y)
    let L := p.avg b fun y => p.lowerTest m T (l^2) (4*l) (p.wall b y)
    (U-L)*√(n:ℝ) ≤ N*l ∧ U*√(n:ℝ) ≤ N*l^2 := by
  obtain ⟨C,hc,hmod⟩ := p.survival_modulus
  obtain ⟨B,hb,hhalf⟩ := p.half_line
  obtain ⟨M,hm,hint⟩ := p.integrated_tests
  let J := C * (5+2*M) * (6*B)
  have hj : 0 < J := by unfold J; positivity
  have hq : Tendsto (fun n => bridgeTime n + restTime n) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_add_left _ _) restTime_tendsto
  refine ⟨4*J+4*C+6*B, by positivity, ?_⟩
  filter_upwards [bridge_scales, logLength_tendsto.eventually_ge_atTop 1,
    logLength_tendsto.eventually_ge_atTop K, restTime_tendsto.eventually hmod,
    hq.eventually hmod] with n hn hl hk hmodb hmodq
  let l := logLength n
  let b := restTime n
  let m := bridgeTime n
  let T := stripTime n
  have hl0 : 0 < l := zero_lt_one.trans_le hl
  have hqle : m+b ≤ n := by
    have hw := (windowTime n).isLt
    unfold m b bridgeTime restTime
    omega
  have hlog : logLength (m+b) ≤ l := log_le_log (by positivity)
    (add_le_add_left (Nat.cast_le.mpr hqle) 1)
  have hr : logLength b ≤ l := log_le_log (by positivity)
    (add_le_add_left (Nat.cast_le.mpr ((Nat.le_add_left b m).trans hqle)) 1)
  have hx : l^2+K ≤ 2*l^2 := by
    change K ≤ l at hk
    have : 1 ≤ l := hl
    nlinarith
  have he := hint b m T (l^2) K (4*l) C hc.le (by positivity) hmodb
  have hn' : √(n:ℝ) ≤ 2*√((m+b:ℕ):ℝ) := hn.2.2.2.trans
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (Nat.cast_le.mpr (Nat.le_add_left b m))) (by norm_num))
  refine transfer_width hl hj hc hb hn.2.2.2 hn' (he.1.trans ?_) (he.2.trans ?_)
    ((hmodq (l^2+K) (l^2)).trans ?_) ((hhalf (m+b) (l^2+K) (by positivity)).trans ?_)
    (p.survive_nonneg' _ _)
  · exact bridge_cost hm hc hb hl hr hn.2.1 hn.2.2.1 hx (p.survive_nonneg' _ _)
      (hhalf _ _ (by positivity))
  · exact bridge_cost hm hc hb hl hr hn.2.1 hn.2.2.1 (by linarith only [hK,hx] : l^2 ≤ 2*l^2)
      (p.survive_nonneg' _ _) (hhalf _ _ (by positivity))
  · rw [add_sub_cancel_left,abs_of_nonneg hK]
    exact mul_le_mul_of_nonneg_left (by change K ≤ l at hk; change _ ≤ 2*l; linarith only [hk,hlog]) hc.le
  · apply mul_le_mul_of_nonneg_left _ hb.le
    change 1 ≤ l at hl
    change 1+(l^2+K) ≤ 3*l^2
    linarith only [hx,one_le_pow₀ (n := 2) hl]

end
end CriticalOverlap.Walk
