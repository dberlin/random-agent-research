import SpectralTail

/-! Incidence of a frequency in a random masked spectrum. No width assumption. -/
namespace AffineCoverRank.Incidence
open Finset
noncomputable section
variable {d : ℕ} {ι : Type*} [Fintype ι]

def present (g : Cube d → ℝ) (u : Cube d) : ℝ := if walsh g u = 0 then 0 else 1

def incidence (h : Cube d → ℝ) (V : ι → Cube d → ℝ) (μ : ι → ℝ) (u : Cube d) : ℝ :=
  ∑ i, μ i * present (h * V i) u

private lemma one_mask (h V : Cube d → ℝ) (hv : ∀ x, V x = 0 ∨ V x = 1) :
    ∑ u, present (h * V) u * walsh h u ^ 2 =
      (∑ u, (present (h * V) u * walsh h u - walsh (h * V) u)^2) +
      2^d * ∑ x, V x * h x ^ 2 := by
  have diff (u) : walsh (h - h * V) u = walsh h u - walsh (h * V) u := by
    simp only [walsh, Pi.sub_apply, sub_mul, sum_sub_distrib]
  have spec : ∑ u, walsh (h - h * V) u ^ 2 = (∑ u, walsh h u ^ 2) -
      (∑ u, present (h * V) u * walsh h u ^ 2) +
      ∑ u, (present (h * V) u * walsh h u - walsh (h * V) u)^2 := by
    rw [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [diff, present]; split <;> simp_all only [zero_mul, one_mul] <;> ring
  have phys : ∑ x, (h - h * V) x ^ 2 = (∑ x, h x ^ 2) - ∑ x, V x * h x ^ 2 := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by rcases hv x with e | e <;> simp [e]
  rw [parseval_walsh, parseval_walsh, phys] at spec
  linarith

/-- Walsh coefficients here are unnormalized: Parseval puts `2^d` on physical sums. -/
theorem identity (h : Cube d → ℝ) (V : ι → Cube d → ℝ) (μ : ι → ℝ)
    (hv : ∀ i x, V i x = 0 ∨ V i x = 1) (γ : ℝ) :
    ∑ u, (incidence h V μ u - γ) * walsh h u ^ 2 =
      (∑ i, μ i * ∑ u, (present (h * V i) u * walsh h u - walsh (h * V i) u)^2) +
      2^d * ∑ x, ((∑ i, μ i * V i x) - γ) * h x ^ 2 := by
  have avg : ∑ u, incidence h V μ u * walsh h u ^ 2 =
      ∑ i, μ i * ∑ u, present (h * V i) u * walsh h u ^ 2 := by
    simp only [incidence, sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]
  have phys : ∑ i, μ i * (2^d * ∑ x, V i x * h x ^ 2) =
      2^d * ∑ x, (∑ i, μ i * V i x) * h x ^ 2 := by
    simp_rw [mul_left_comm (μ _) ((2:ℝ)^d), ← mul_sum]
    congr 1
    simp only [sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, avg, parseval_walsh]
  simp_rw [fun i => one_mask h (V i) (hv i), mul_add, sum_add_distrib, phys]
  ring

/-- The cap forces equality at every occupied frequency and exact projection for
all masks of positive weight. In particular there are no new frequencies. -/
theorem rigidity (h : Cube d → ℝ) (V : ι → Cube d → ℝ) (μ : ι → ℝ)
    (positive : ∀ i, 0 ≤ μ i) (hv : ∀ i x, V i x = 0 ∨ V i x = 1) {γ : ℝ}
    (cover : ∀ x, γ ≤ ∑ i, μ i * V i x)
    (cap : ∀ u ∈ wsupp h, incidence h V μ u ≤ γ) :
    (∀ u ∈ wsupp h, incidence h V μ u = γ) ∧
    (∀ i, 0 < μ i → ∀ u, walsh (h * V i) u = present (h * V i) u * walsh h u) ∧
    ∑ i, μ i * (sp (h * V i) : ℝ) = γ * (sp h : ℝ) := by
  let R (i : ι) (u : Cube d) := present (h * V i) u * walsh h u - walsh (h * V i) u
  have nn (i : ι) (_ : i ∈ univ) : 0 ≤ μ i * ∑ u, R i u ^ 2 :=
    mul_nonneg (positive i) (sum_nonneg fun u _ => sq_nonneg _)
  have neg (u : Cube d) (_ : u ∈ univ) : (incidence h V μ u - γ) * walsh h u ^ 2 ≤ 0 := by
    by_cases hu : walsh h u = 0
    · simp [hu]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (cap u (mem_filter.mpr ⟨mem_univ _,hu⟩)))
      (sq_nonneg _)
  have surplus : 0 ≤ 2^d * ∑ x, ((∑ i, μ i * V i x) - γ) * h x ^ 2 :=
    mul_nonneg (by positivity) (sum_nonneg fun x _ => mul_nonneg (sub_nonneg.mpr (cover x)) (sq_nonneg _))
  have eq := identity h V μ hv γ
  have lower := sum_nonneg nn
  have upper := sum_nonpos neg
  unfold R at lower
  have tight (u) (hu : u ∈ wsupp h) : incidence h V μ u = γ := by
    have zero := (sum_eq_zero_iff_of_nonpos neg).mp (by linarith) u (mem_univ _)
    exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right (pow_ne_zero _ (mem_filter.mp hu).2))
  have proj (i) (hi : 0 < μ i) (u) : walsh (h * V i) u = present (h * V i) u * walsh h u := by
    have z : ∑ i, μ i * ∑ u, R i u ^ 2 = 0 := by unfold R; linarith
    have zero := (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg nn).mp z i (mem_univ _))).resolve_left hi.ne'
    have zu := (sum_eq_zero_iff_of_nonneg (fun u _ => sq_nonneg (R i u))).mp zero u (mem_univ _)
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp zu)).symm
  refine ⟨tight, proj, ?_⟩
  have count (g : Cube d → ℝ) : (sp g : ℝ) = ∑ u, present g u := by
    calc
      _ = ∑ u, if walsh g u ≠ 0 then (1 : ℝ) else 0 := (sum_boole _ _).symm
      _ = _ := sum_congr rfl fun u _ => by by_cases e : walsh g u = 0 <;> simp [present, e]
  have absent (u) (hu : u ∉ wsupp h) : incidence h V μ u = 0 := by
    have zero : walsh h u = 0 := by simpa [wsupp] using hu
    apply sum_eq_zero
    intro i _
    rcases (positive i).eq_or_lt with hi | hi
    · simp [← hi]
    have gone := proj i hi u
    rw [zero, mul_zero] at gone
    simp [present, gone]
  calc
    _ = ∑ u, incidence h V μ u := by simp_rw [count, mul_sum]; rw [sum_comm]; rfl
    _ = ∑ u ∈ wsupp h, incidence h V μ u :=
      (sum_subset (subset_univ _) (fun u _ hu => absent u hu)).symm
    _ = ∑ _u ∈ wsupp h, γ := sum_congr rfl tight
    _ = _ := by simp [sp, mul_comm]

end
end AffineCoverRank.Incidence
