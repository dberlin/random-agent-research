module
public import Packing

@[expose] public section
namespace CriticalOverlap
noncomputable section
open Finset Filter Topology

/-- Condition on the first maximizing time before averaging over masks. -/
theorem survival_penalty_sum {n : ℕ} (p : Source n) (m : Mask n) :
    expect p (fun x => -Real.log (survival p m (tau p m x))) =
      ∑ t, prob p (Record p m t) * survival p m t * (-Real.log (survival p m t)) := by
  rw [expect, ← sum_fiberwise univ (tau p m)]
  refine sum_congr rfl fun t _ => ?_
  rw [← time_factorization, cell, sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

section Tilt
variable {A B : Type*} [Fintype A] [Fintype B]

/-- Finite relative entropy in nats, for laws with `ρ` supported on the support of `ν`. -/
def finiteKL (ρ ν : B → ℝ) : ℝ := ∑ b, ρ b * Real.log (ρ b / ν b)

def survivalMass (ν q : B → ℝ) : ℝ := ∑ b, ν b * q b

/-- Suffix-mask law conditional on survival when the survival mass is positive. -/
def tiltedMask (ν q : B → ℝ) (b : B) : ℝ := ν b * q b / survivalMass ν q

lemma tiltedMask_sum (ν q : B → ℝ) (hs : 0 < survivalMass ν q) :
    ∑ b, tiltedMask ν q b = 1 := by
  simp only [tiltedMask, div_eq_mul_inv, ← sum_mul]
  exact mul_inv_cancel₀ hs.ne'

private lemma tilted_penalty (ν q : B → ℝ) (hν : ∀ b, 0 ≤ ν b) (hq : ∀ b, 0 ≤ q b) :
    (∑ b, ν b * q b * (-Real.log (q b))) =
      survivalMass ν q * (-Real.log (survivalMass ν q) - finiteKL (tiltedMask ν q) ν) := by
  have hw (b : B) (_ : b ∈ univ) := mul_nonneg (hν b) (hq b)
  rcases (show 0 ≤ survivalMass ν q from sum_nonneg hw).eq_or_lt with hs | hs
  · rw [← hs, zero_mul]
    exact sum_eq_zero fun b hb => by rw [(sum_eq_zero_iff_of_nonneg hw).mp hs.symm b hb, zero_mul]
  calc
    _ = (∑ b, ν b * q b * (-Real.log (survivalMass ν q))) -
          survivalMass ν q * finiteKL (tiltedMask ν q) ν := by
      rw [finiteKL, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun b _ => ?_
      by_cases hn : ν b = 0
      · simp [tiltedMask, hn]
      by_cases hz : q b = 0
      · simp [tiltedMask, hz]
      have ratio : tiltedMask ν q b / ν b = q b / survivalMass ν q := by
        unfold tiltedMask
        field_simp
      rw [ratio, Real.log_div hz hs.ne', ← mul_assoc (survivalMass ν q), tiltedMask,
        mul_div_cancel₀ _ hs.ne']
      ring
    _ = _ := by rw [← sum_mul, mul_sub]; rfl

/-- On a product split of masks, `P` is the strict-record probability in the prefix,
and `q` the survival probability in the suffix. The identity also holds when the
whole record time has zero mass, including zero total suffix survival mass. -/
theorem survival_kl_identity (μ P : A → ℝ) (ν q : B → ℝ)
    (hν : ∀ b, 0 ≤ ν b) (hq : ∀ b, 0 ≤ q b) :
    (∑ a, ∑ b, μ a * P a * ν b * q b * (-Real.log (q b))) =
      (∑ a, μ a * P a) * survivalMass ν q *
        (-Real.log (survivalMass ν q) - finiteKL (tiltedMask ν q) ν) := by
  rw [mul_assoc, ← tilted_penalty ν q hν hq, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end Tilt

def logLength (n : ℕ) : ℝ := Real.log (n + 1 : ℝ)

lemma logLength_nonneg (n : ℕ) : 0 ≤ logLength n :=
  Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg n))

lemma logLength_mono : Monotone logLength := fun _ _ h =>
  Real.log_le_log (by positivity) (add_le_add_left (Nat.cast_le.mpr h) 1)

lemma logLength_tendsto : Tendsto logLength atTop atTop := by
  have h : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  exact Real.tendsto_log_atTop.comp h

/-- Absorb the finitely many short suffixes into a single additive constant,
including `m = 0` where `logLength m = 0`. -/
private lemma uniform_error (f : ℕ → ℝ) {γ δ : ℝ}
    (hf : Tendsto (fun m => f m / logLength m) atTop (𝓝 γ)) (hδ : 0 < δ) :
    ∃ B : ℝ, ∀ m, |f m - logLength m * γ| ≤ δ * logLength m + B := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hf δ hδ).and
    (logLength_tendsto.eventually_gt_atTop 0))
  let B := ∑ m ∈ range N, |f m - logLength m * γ|
  have hB : 0 ≤ B := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨B, fun m => ?_⟩
  rcases lt_or_ge m N with hm | hm
  · exact (single_le_sum (f := fun m => |f m - logLength m * γ|)
      (fun _ _ => abs_nonneg _) (mem_range.mpr hm)).trans
        (le_add_of_nonneg_left (mul_nonneg hδ.le (logLength_nonneg m)))
  obtain ⟨he, hl⟩ := hN m hm
  rw [Real.dist_eq, div_sub' hl.ne', abs_div, abs_of_pos hl, div_lt_iff₀ hl] at he
  exact he.le.trans (le_add_of_nonneg_right hB)

variable (p : ∀ n, Time n → ℝ)

def logGap (n : ℕ) : ℝ := ∑ i, p n i * (logLength n - logLength (n - i.val))

variable (hp : ∀ n i, 0 ≤ p n i) (hnorm : ∀ n, ∑ i, p n i = 1)

include hp in
lemma logGap_nonneg (n : ℕ) : 0 ≤ logGap p n :=
  sum_nonneg fun i _ => mul_nonneg (hp n i) (sub_nonneg.mpr (logLength_mono (Nat.sub_le n i.val)))

include hp hnorm in
private lemma weighted_error (f : ℕ → ℝ) {γ δ B : ℝ} (hδ : 0 < δ)
    (he : ∀ m, |f m - logLength m * γ| ≤ δ * logLength m + B) (n : ℕ) :
    |(∑ i, p n i * f (n - i.val)) - logLength n * γ| ≤
      δ * logLength n + B + |γ| * logGap p n := by
  have one (m : ℕ) (hm : m ≤ n) : |f m - logLength n * γ| ≤
      δ * logLength n + B + |γ| * (logLength n - logLength m) := by
    refine (abs_sub_le _ (logLength m * γ) _).trans (add_le_add ?_ ?_)
    · exact (he m).trans (add_le_add_left (mul_le_mul_of_nonneg_left (logLength_mono hm) hδ.le) B)
    · rw [abs_sub_comm, ← sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr (logLength_mono hm)),
        mul_comm]
  calc
    _ = |∑ i, p n i * (f (n - i.val) - logLength n * γ)| := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hnorm, one_mul]
    _ ≤ ∑ i, p n i * (δ * logLength n + B + |γ| * (logLength n - logLength (n - i.val))) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      rw [abs_mul, abs_of_nonneg (hp n i)]
      exact mul_le_mul_of_nonneg_left (one _ (Nat.sub_le _ _)) (hp n i)
    _ = _ := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, hnorm, one_mul, logGap, mul_sum]
      congr 1
      exact sum_congr rfl fun _ _ => by ring

include hp hnorm in
/-- Transfer a suffix asymptotic through an arbitrary triangular array of record-time
laws. It suffices that the mean logarithmic loss be sublogarithmic. -/
theorem transfer_of_small_log_gap (f : ℕ → ℝ) {γ : ℝ}
    (hf : Tendsto (fun m => f m / logLength m) atTop (𝓝 γ))
    (hgap : Tendsto (fun n => logGap p n / logLength n) atTop (𝓝 0)) :
    Tendsto (fun n => (∑ i, p n i * f (n - i.val)) / logLength n) atTop (𝓝 γ) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨B, hB⟩ := uniform_error f hf (half_pos hε)
  have hsmall := (logLength_tendsto.const_div_atTop B).add (hgap.const_mul |γ|)
  rw [mul_zero, add_zero] at hsmall
  filter_upwards [hsmall.eventually_lt_const (half_pos hε),
    logLength_tendsto.eventually_gt_atTop 0] with n hn hl
  rw [Real.dist_eq, div_sub' hl.ne', abs_div, abs_of_pos hl]
  refine (div_le_div_of_nonneg_right (weighted_error p hp hnorm f (half_pos hε) hB n) hl.le).trans_lt ?_
  rw [add_div, add_div, mul_div_cancel_right₀ _ hl.ne', mul_div_assoc]
  linarith only [hn]

include hp hnorm in
/-- In particular a uniformly bounded expected logarithmic loss suffices. -/
theorem transfer_of_log_gap (f : ℕ → ℝ) {γ C : ℝ}
    (hf : Tendsto (fun m => f m / logLength m) atTop (𝓝 γ))
    (hgap : ∀ᶠ n in atTop, (∑ i, p n i * (logLength n - logLength (n - i.val))) ≤ C) :
    Tendsto (fun n => (∑ i, p n i * f (n - i.val)) / logLength n) atTop (𝓝 γ) := by
  apply transfer_of_small_log_gap p hp hnorm f hf
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (logLength_tendsto.const_div_atTop C) (Eventually.of_forall fun n =>
      div_nonneg (logGap_nonneg p hp n) (logLength_nonneg n)) ?_
  exact hgap.mono fun n hn => div_le_div_of_nonneg_right hn (logLength_nonneg n)

include hp hnorm in
/-- A distributional alternative: for each positive `δ`, the probability of a suffix
whose log length is below the fraction `1 - δ` tends to zero. -/
theorem transfer_of_log_tail (f : ℕ → ℝ) {γ : ℝ}
    (hf : Tendsto (fun m => f m / logLength m) atTop (𝓝 γ))
    (htail : ∀ δ : ℝ, 0 < δ → Tendsto
      (fun n => ∑ i : Time n with logLength (n - i.val) < (1 - δ) * logLength n, p n i)
      atTop (𝓝 0)) :
    Tendsto (fun n => (∑ i, p n i * f (n - i.val)) / logLength n) atTop (𝓝 γ) := by
  apply transfer_of_small_log_gap p hp hnorm f hf
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hδ := half_pos hε
  filter_upwards [(htail _ hδ).eventually_lt_const hδ,
    logLength_tendsto.eventually_gt_atTop 0] with n hn hl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (logGap_nonneg p hp n) hl.le),
    div_lt_iff₀ hl]
  let short (i : Time n) := logLength (n - i.val) < (1 - ε / 2) * logLength n
  calc
    _ ≤ ∑ i, (p n i * (ε / 2 * logLength n) +
        (if short i then p n i else 0) * logLength n) := by
      refine sum_le_sum fun i _ => ?_
      by_cases hs : short i
      · rw [ite_eq_left hs]
        exact le_add_of_nonneg_of_le (mul_nonneg (hp n i) (mul_nonneg hδ.le hl.le))
          (mul_le_mul_of_nonneg_left (sub_le_self _ (logLength_nonneg _)) (hp n i))
      · rw [ite_eq_right hs, zero_mul, add_zero]
        exact mul_le_mul_of_nonneg_left (by unfold short at hs; linarith only [hs]) (hp n i)
    _ < _ := by
      rw [sum_add_distrib, ← sum_mul, ← sum_mul, hnorm, one_mul]
      rw [sum_filter] at hn
      change (∑ i, if short i then p n i else 0) < ε / 2 at hn
      linarith only [mul_lt_mul_of_pos_right hn hl]

end
end CriticalOverlap
