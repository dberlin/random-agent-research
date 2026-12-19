module
public import ShiftedBarrier
public import SourceStage
public import TestWidth

@[expose] public section
namespace CriticalOverlap.CriticalSource
noncomputable section
open Real Finset Filter Walk
open scoped Classical Topology
variable (s : CriticalSource)

/-- Uniform in both the clipping shift and the terminal level. No regularity
of the dependence of the initial barrier on the suffix is required. -/
private theorem stage_error (d c : ℕ → ℝ) (restrict : Bool)
    (hc : ∀ n, |c n| ≤ 3 * logLength n) (P : ℕ → ℝ)
    (he : ∀ n, P n = s.stageMass (windowTime n).val (restTime n)
      (s.stageHeight (restTime n) (logLength n ^ 2 + (windowTime n).val * |log (1-s.a)|)
        (d n) (logLength n)) (c n) restrict) :
    Tendsto (s.barrierError P d) atTop (𝓝 0) := by
  let p := s.walk
  let K := ∑ a, |p.z a|
  have hk : 0 ≤ K := sum_nonneg fun _ _ => abs_nonneg _
  have hz (a) : |p.z a| ≤ K := single_le_sum (f := fun x => |p.z x|)
    (fun _ _ => abs_nonneg _) (mem_univ _)
  obtain ⟨M,_,hw⟩ := p.test_width hk
  refine squeeze_zero_norm' ?_ (logLength_tendsto.const_div_atTop (M + K*M + 2))
  filter_upwards [hw, bridge_scales, p.strip_remainder, logLength_tendsto.eventually_ge_atTop 1]
    with n hw' hn hr hl
  let l := logLength n
  let k := (windowTime n).val
  let b := restTime n
  let m := bridgeTime n
  let T := stripTime n
  let H := s.stageHeight b (l^2 + k * |log (1-s.a)|) (d n) l
  let F := fun y => p.run k (hit (p.wall b y)) (l^2)
  let U := fun y => p.upperTest m T (l^2) K (4*l) (p.wall b y)
  let L := fun y => p.lowerTest m T (l^2) (4*l) (p.wall b y)
  let S := fun y => if restrict = true ∧ H y ≤ 0 then 0 else
    p.run k (fun z => hit (p.wall b y) (z + (c n - H y))) (H y)
  have hs (y) : |S y - H y * F y / l^2| ≤ (1/l)*(U y-L y) + K/l^2*U y + 2/(n+1:ℝ) := by
    have hh : H y ∈ Set.Icc 0 l := clippedHeight_mem _ _ (logLength_nonneg n)
    have ht := p.shifted_barrier m T hl hk hz (p.wall_nonneg b y) hh.1 hh.2 (hc n)
      (by positivity : 0 ≤ 2/(n+1:ℝ)) (hr _) restrict
    have heq : m+T = k := hn.1
    rw [heq] at ht
    exact ht
  have h := scaled_test_error hl hk (Nat.cast_nonneg (α := ℝ) n) hw'.1 hw'.2
    (p.average_test_error b L F U H S l K _ hs)
  rw [Real.norm_eq_abs, barrierError, he n]
  have ha : p.avg b (fun y => H y * F y) = p.survive n (l^2) * s.averageHeight n (d n) :=
    (s.weighted_eq n (d n)).symm
  rw [ha] at h
  change |√(n:ℝ)/l * p.avg b S - (√(n:ℝ)/l^2 * p.survive n (l^2)) *
    (s.averageHeight n (d n)/l)| ≤ _
  convert h using 2
  ring

theorem low_barrier_comparison :
    Tendsto (s.barrierError s.lowBarrier (fun n => -windowShift n)) atTop (𝓝 0) := by
  refine s.stage_error _ (fun n => -3 * logLength n) true ?_ _ s.lowBarrier_eq
  intro n
  rw [abs_mul, abs_of_nonneg (logLength_nonneg n)]
  norm_num

theorem high_barrier_comparison :
    Tendsto (s.barrierError s.highBarrier windowShift) atTop (𝓝 0) := by
  refine s.stage_error _ logLength false ?_ _ s.highBarrier_eq
  intro n
  rw [abs_of_nonneg (logLength_nonneg n)]
  linarith only [logLength_nonneg n]

/-- The only input still required for the overlap limit is the entropy rate
of the actual high-barrier mask. -/
theorem overlap_of_largeCost (ha : 1/2 ≤ s.a) {γ : ℝ}
    (hq : Tendsto (fun n => s.largeCost n / logLength n) atTop (𝓝 γ)) :
    Tendsto (fun n : ℕ => √(n:ℝ) / logLength n * bestOverlap (s.law n) (s.mask n))
      atTop (𝓝 (√(2 / π) / s.walk.sigma * γ)) :=
  s.overlap_of_barrier_comparison ha hq s.low_barrier_comparison s.high_barrier_comparison

end
end CriticalOverlap.CriticalSource
