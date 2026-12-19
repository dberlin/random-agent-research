module
public import ExitFactor
public import NormalizeTests
public import TestWidth
public import EndpointEnvelopes

@[expose] public section
namespace CriticalOverlap.Walk
noncomputable section
open Filter Real Finset
open scoped Classical Topology
variable {α : Type} [Fintype α] (p : Walk α)

/-- Probability of completing a fixed suffix, averaged over the prefix. -/
def continuation (n : ℕ) (h : ℝ) (y : Fin (restTime n) → α) :=
  p.run (windowTime n).val (hit (p.wall _ y)) h

lemma continuation_nonneg (n : ℕ) (h : ℝ) (y : Fin (restTime n) → α) :
    0 ≤ p.continuation n h y := by
  rw [← p.avg_const (windowTime n).val 0]
  apply p.avg_mono
  intro x
  unfold alive hit
  split_ifs <;> simp

private lemma remainder_scale : ∀ᶠ n : ℕ in atTop, 2 / (n+1:ℝ) * √(n:ℝ) ≤ 4 / logLength n := by
  filter_upwards [bridge_scales,logLength_tendsto.eventually_ge_atTop 1] with n hn hl
  have hl0 := zero_lt_one.trans_le hl
  have hb : bridgeTime n ≤ n := (Nat.sub_le _ _).trans (Nat.le_of_lt_succ (windowTime n).isLt)
  have he : logLength n ≤ 2*√(n:ℝ) := calc
    _ ≤ logLength n ^ 4 := by simpa using pow_le_pow_right₀ hl (by decide : 1 ≤ 4)
    _ ≤ _ := hn.2.1.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (Nat.cast_le.mpr hb)) (by norm_num))
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hl0]
  linarith only [mul_le_mul_of_nonneg_left he (sqrt_nonneg (n:ℝ)), sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]

/-- The factor depends only on the walk before the upper exit, not on the
suffix. Its value is immaterial once the two measures are normalized. -/
theorem proportional_continuations : ∃ Q : ℝ, ∀ᶠ n in atTop, ∃ w : ℝ,
    p.avg (restTime n) (fun y => |p.continuation n 0 y -
      w * p.continuation n (logLength n ^ 2) y|) * √(n:ℝ) ≤ Q / logLength n := by
  let K := ∑ a, |p.z a|
  have hk : 0 ≤ K := sum_nonneg fun _ _ => abs_nonneg _
  have hz (a) : |p.z a| ≤ K := single_le_sum (f := fun x => |p.z x|)
    (fun _ _ => abs_nonneg _) (mem_univ _)
  obtain ⟨M,hm,hw⟩ := p.test_width hk
  refine ⟨K*M+4, ?_⟩
  filter_upwards [hw, bridge_scales, p.strip_remainder, remainder_scale,
    logLength_tendsto.eventually_ge_atTop 1] with n hw' hn hr hs hl
  let l := logLength n
  let k := (windowTime n).val
  let b := restTime n
  let m := bridgeTime n
  let T := stripTime n
  let U := fun y => p.upperTest m T (l^2) K (4*l) (p.wall b y)
  let L := fun y => p.lowerTest m T (l^2) (4*l) (p.wall b y)
  have heq : m+T = k := hn.1
  have hl0 : 0 < l := zero_lt_one.trans_le hl
  obtain ⟨w,hwp,hwu,hwg⟩ := p.exit_factor k T (by omega) (by positivity : 0 < l^2)
    hk hz 0 le_rfl (sq_nonneg _)
  rw [zero_add] at hwu
  refine ⟨w,?_⟩
  have bound (y : Fin b → α) : |p.continuation n 0 y - w * p.continuation n (l^2) y| ≤
      w * (U y-L y) + 2 / (n+1:ℝ) := by
    have hsand : ∀ j : ℕ, k-T ≤ j → j ≤ k → ∀ x : ℝ, l^2 ≤ x → x ≤ l^2+K →
        L y ≤ p.run j (hit (p.wall b y)) x ∧ p.run j (hit (p.wall b y)) x ≤ U y := by
      intro j hj hj' x hx hx'
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ j by omega)
      simpa only [add_zero] using p.test_envelopes m T t (by omega) (l^2) K (4*l) (p.wall b y)
        0 x (by rw [abs_zero]; positivity) (p.wall_nonneg _ _) hx hx'
    obtain ⟨h₁,h₂⟩ := hwg (hit (p.wall b y)) (by intro x; unfold hit; split <;> norm_num) _ _ hsand
    obtain ⟨h₃,h₄⟩ := hsand k (Nat.sub_le _ _) le_rfl _ le_rfl (le_add_of_nonneg_right hk)
    change |p.run k _ 0 - w * p.run k _ (l^2)| ≤ _
    rw [abs_sub_le_iff]
    constructor
    · linarith only [h₂,hr 0,mul_le_mul_of_nonneg_left h₃ hwp]
    · linarith only [h₁,mul_le_mul_of_nonneg_left h₄ hwp,show 0 ≤ 2/(n+1:ℝ) by positivity]
  apply (mul_le_mul_of_nonneg_right (p.avg_mono bound) (sqrt_nonneg _)).trans
  have sub : p.avg b (fun y => U y-L y) = p.avg b U - p.avg b L := by
    simp only [avg,mul_sub,sum_sub_distrib]
  rw [avg_add,avg_mul,avg_const,sub,add_mul,mul_assoc,add_div]
  apply add_le_add _ hs
  exact (mul_le_mul_of_nonneg_left hw'.1 hwp).trans
    ((mul_le_mul_of_nonneg_right hwu (by positivity : 0 ≤ M*l)).trans_eq (by
      change K/l^2 * (M*l) = K*M/l
      field_simp))

/-- A common clipped suffix statistic has the same asymptotic conditional
mean under both barriers. No convergence assumption on either mean. -/
theorem suffix_smoothing (H : ∀ n, (Fin (restTime n) → α) → ℝ)
    (hh : ∀ n y, 0 ≤ H n y ∧ H n y ≤ logLength n)
    (he : ∀ n h, p.survive n h = p.avg (restTime n) (p.continuation n h)) :
    Tendsto (fun n =>
      p.avg (restTime n) (fun y => H n y * p.continuation n 0 y) / p.survive n 0 / logLength n -
      p.avg (restTime n) (fun y => H n y * p.continuation n (logLength n ^ 2) y) /
        p.survive n (logLength n ^ 2) / logLength n) atTop (𝓝 0) := by
  obtain ⟨Q,hQ⟩ := p.proportional_continuations
  obtain ⟨a,_,ha,_,hb⟩ := p.survival_order
  refine squeeze_zero_norm' ?_ (logLength_tendsto.const_div_atTop (2*Q/a))
  filter_upwards [hQ, eventually_gt_atTop 0, logLength_tendsto.eventually_gt_atTop 0] with n hn hn' hl
  obtain ⟨w,hw⟩ := hn
  have hb' := (hb n hn').1
  have hg := pos_of_mul_pos_left (ha.trans_le hb') (sqrt_nonneg _)
  have hf := hg.trans_le (p.survive_prefix_le le_rfl (sq_nonneg (logLength n)))
  rw [Real.norm_eq_abs, he n 0, he n (logLength n ^ 2)]
  rw [he n 0] at hg hb'
  rw [he n (logLength n ^ 2)] at hf
  apply (p.normalized_test_difference _ _ _ _ hl hf hg (p.continuation_nonneg _ _) (hh n)
    (w := w) le_rfl).trans
  rw [← mul_div_mul_right _ _ (by positivity : 0 < √(n:ℝ)).ne', mul_assoc, div_right_comm (2*Q)]
  apply div_le_div₀ _ _ ha hb'
  · have hnq : 0 ≤ Q/logLength n := le_trans (mul_nonneg (by
      rw [← p.avg_const (restTime n) 0]
      exact p.avg_mono fun _ => abs_nonneg _) (sqrt_nonneg _)) hw
    rw [mul_div_assoc]
    positivity
  · rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hw (by norm_num)

end
end CriticalOverlap.Walk
