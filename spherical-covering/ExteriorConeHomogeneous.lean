module

public import ExteriorConeDefects

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone

/-- Coefficients are indexed by the exponent of `r`. -/
def homogeneous (m : ℕ) (T r : ℝ) (f : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (m+1), T^(m-j) * r^j * f j

lemma homogeneous_add (m : ℕ) (T r : ℝ) (f g : ℕ → ℝ) :
    homogeneous m T r (f + g) = homogeneous m T r f + homogeneous m T r g := by
  simp only [homogeneous, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma homogeneous_sub (m : ℕ) (T r : ℝ) (f g : ℕ → ℝ) :
    homogeneous m T r (f - g) = homogeneous m T r f - homogeneous m T r g := by
  simp only [homogeneous, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma homogeneous_scale (m : ℕ) (T r c : ℝ) (f : ℕ → ℝ) :
    homogeneous m T r (c • f) = c * homogeneous m T r f := by
  unfold homogeneous
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ c (f j)

/-- Append a zero to the degree `m` coefficient list. -/
def padT (m : ℕ) (f : ℕ → ℝ) (j : ℕ) : ℝ := if j ≤ m then f j else 0

/-- Prepend a zero to the coefficient list. -/
def padR (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => f j

lemma homogeneous_padT (m : ℕ) (T r : ℝ) (f : ℕ → ℝ) :
    homogeneous (m+1) T r (padT m f) = T * homogeneous m T r f := by
  unfold homogeneous
  rw [Finset.sum_range_succ, Finset.mul_sum]
  simp only [padT, Nat.not_succ_le_self, ite_false, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [ite_eq_left h, Nat.succ_sub h, pow_succ']
  simp only [mul_assoc]

lemma homogeneous_padR (m : ℕ) (T r : ℝ) (f : ℕ → ℝ) :
    homogeneous (m+1) T r (padR f) = r * homogeneous m T r f := by
  unfold homogeneous
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [padR, mul_zero, add_zero, Nat.succ_sub_succ_eq_sub, pow_succ']
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma abs_homogeneous_le (m : ℕ) {T r : ℝ} (hT₀ : 0 ≤ T) (hT₁ : T ≤ 1)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (f : ℕ → ℝ) :
    |homogeneous m T r f| ≤ ∑ j ∈ Finset.range (m+1), |f j| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_of_nonneg (mul_nonneg (pow_nonneg hT₀ _) (pow_nonneg hr₀ _))]
  exact mul_le_of_le_one_left (abs_nonneg _)
    ((mul_le_of_le_one_left (pow_nonneg hr₀ _) (pow_le_one₀ hT₀ hT₁)).trans (pow_le_one₀ hr₀ hr₁))

/-- The pure `T` monomial, in any degree. -/
def pureT (j : ℕ) : ℝ := if j = 0 then 1 else 0

lemma homogeneous_pureT (m : ℕ) (T r : ℝ) : homogeneous m T r pureT = T^m := by
  unfold homogeneous
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos m))]
  · simp [pureT]
  · intro j _ hj
    simp [pureT, hj]

/-- At fixed `τ,z`, take `u = w*r` (in particular `w = 2.45*τ`). The two
quadratic elevations act on degree `m-1`; their multiplier vanishes at `m=0`. -/
def qRowCoeff (τ w z : ℝ) (P Q : ℕ → ℕ → ℝ) (m : ℕ) : ℕ → ℝ :=
  ((1+(m:ℝ)*τ)*(1-τ*z^2)) • Q (m+2) -
    (1-τ) • (padT m (P m) - (w*z) • padR (P m)) -
    (m:ℝ) • (τ • padT m (padT (m-1) (Q m)) + w^2 • padR (padR (Q m)) -
      (2*τ*w*z) • padT m (padR (Q m))) -
    (w • padR pureT - (τ*z) • pureT)

def yRowCoeff (τ w z : ℝ) (P Q Y : ℕ → ℕ → ℝ) (k : ℕ) : ℕ → ℝ :=
  (1+((k:ℝ)-1)*τ) • (Y (k+1) + z • Q (k+1)) -
    ((k:ℝ)*w) • padR (P (k-1)) - pureT

lemma homogeneous_qRowCoeff (τ w z T r : ℝ) (P Q : ℕ → ℕ → ℝ) (m : ℕ) :
    homogeneous (m+1) T r (qRowCoeff τ w z P Q m) =
      (1+(m:ℝ)*τ)*(1-τ*z^2)*homogeneous (m+1) T r (Q (m+2)) -
        (1-τ)*(T-w*r*z)*homogeneous m T r (P m) -
        (m:ℝ)*(τ*T^2+(w*r)^2-2*τ*(w*r)*T*z)*homogeneous (m-1) T r (Q m) -
        T^m*(w*r-τ*T*z) := by
  cases m <;>
    simp only [qRowCoeff, homogeneous_sub, homogeneous_add, homogeneous_scale,
      Nat.add_sub_cancel, homogeneous_padT, homogeneous_padR, homogeneous_pureT,
      Nat.cast_zero, zero_mul, pow_succ] <;> ring

lemma homogeneous_yRowCoeff (τ w z T r : ℝ) (P Q Y : ℕ → ℕ → ℝ) (k : ℕ) :
    homogeneous k T r (yRowCoeff τ w z P Q Y k) =
      (1+((k:ℝ)-1)*τ)*(homogeneous k T r (Y (k+1)) + z*homogeneous k T r (Q (k+1))) -
        (k:ℝ)*(w*r)*homogeneous (k-1) T r (P (k-1)) - T^k := by
  cases k <;>
    simp only [yRowCoeff, homogeneous_sub, homogeneous_add, homogeneous_scale,
      Nat.add_sub_cancel, homogeneous_padR, homogeneous_pureT,
      Nat.cast_zero, zero_mul]
  ring

end SphericalCovering.AngularLoss.Exterior.C16.Cone
