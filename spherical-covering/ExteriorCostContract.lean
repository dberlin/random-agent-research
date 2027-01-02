module

public import ExteriorFieldCost

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.FieldCost
open C16 Finset Real

/-! Contract the power index of the C16 field before bounding any modes.
Only the six low modes need their Chebyshev factors evaluated explicitly. -/

/-- Signed combination of the two pieces for power `k`. -/
def A (r τ T : ℝ) (M D : Moments) (k : ℕ) :=
  T * piece r τ T M D k 0 - (1-τ)*r * piece r τ T M D k 1

/-- The constant column of the table is not part of the H block. -/
def B (s : Strip) (a : ℕ → ℝ) (i j : ℕ) :=
  ∑ k ∈ range (degree s+1), (C16.weight s i j (1+k) : ℝ) * a k

def mode (s : Strip) (r τ : ℝ) (b : ℕ → ℕ → ℝ) (i j : ℕ) :=
  b i j * cheb (xCoord s r) i * cheb (yCoord s τ) j

theorem numerator_eq_modes (s : Strip) (r τ T : ℝ) (M D : Moments) :
    numerator s r τ T M D = ∑ i ∈ range (nr s), ∑ j ∈ range (nt s),
      mode s r τ (B s (A r τ T M D)) i j := by
  simp only [numerator,field,mode,B,A,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

/-- Use the same support for a signed real remainder and its integer budget. -/
def tailSum {R : Type*} [AddCommMonoid R] (s : Strip) (f : ℕ → ℕ → R) :=
  ∑ i ∈ range (nr s), ∑ j ∈ range (nt s), if 3 ≤ i ∨ 2 ≤ j then f i j else 0

theorem tailSum_natCast_div (s : Strip) (f : ℕ → ℕ → ℕ) (d : ℝ) :
    tailSum s (fun i j => (f i j : ℝ)/d) = ((tailSum s f : ℕ) : ℝ)/d := by
  simp only [tailSum,Nat.cast_sum,sum_div]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split <;> simp

private lemma short_sum {a n : ℕ} (h : a ≤ n) (g : ℕ → ℝ) :
    ∑ i ∈ range a, g i = ∑ i ∈ range n, if i < a then g i else 0 := by
  rw [← sum_filter]
  congr 1
  ext i
  simp only [mem_filter,Finset.mem_range]
  omega

theorem split_modes (s : Strip) (f : ℕ → ℕ → ℝ) :
    (∑ i ∈ range (nr s), ∑ j ∈ range (nt s), f i j) =
      (∑ i ∈ range 3, ∑ j ∈ range 2, f i j) + tailSum s f := by
  rw [short_sum (show 3 ≤ nr s by cases s <;> decide),tailSum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i < 3
  · rw [ite_eq_left hi,short_sum (show 2 ≤ nt s by cases s <;> decide),← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : j < 2
    · simp [hi.not_ge,hj,hj.not_ge]
    · simp [hj,le_of_not_gt hj]
  · simp [hi,le_of_not_gt hi]

/-- The signed coefficients at the truncated moments of the cell. -/
def contracted (s : Strip) (τ x u v ν : ℝ) :=
  let M := approxM τ u v x
  B s (A (√(scaleSq τ x ν)) τ (center τ x ν) M (divided x M))

/-- Full unnormalized slack, including both reserves in `Test`. -/
def target (s : Strip) (τ x u v ν : ℝ) :=
  let M := approxM τ u v x
  (s.b.delta-0.001)*M 0 0 +
    numerator s (√(scaleSq τ x ν)) τ (center τ x ν) M (divided x M) - 1/10^9

/-- The part that must be bounded jointly, without taking absolute values. -/
def lowTarget (s : Strip) (τ x u v ν : ℝ) :=
  (s.b.delta-0.001)*approxM τ u v x 0 0 +
    (∑ i ∈ range 3, ∑ j ∈ range 2,
      mode s (√(scaleSq τ x ν)) τ (contracted s τ x u v ν) i j) - 1/10^9

theorem target_eq_low_add_tail (s : Strip) (τ x u v ν : ℝ) :
    target s τ x u v ν = lowTarget s τ x u v ν +
      tailSum s (mode s (√(scaleSq τ x ν)) τ (contracted s τ x u v ν)) := by
  simp only [target,lowTarget,contracted,numerator_eq_modes]
  rw [split_modes,← add_assoc,sub_add_eq_add_sub]

theorem test_iff_target_nonneg (s : Strip) (τ x : ℝ) :
    Test s τ x ↔ ∀ w u v ν, Cell s τ x w u v ν → 0 ≤ target s τ x u v ν := by
  have h (a b : ℝ) : -a + 1/10^9 ≤ b ↔ 0 ≤ b + a - 1/10^9 := by
    rw [sub_nonneg,add_comm (-a),← sub_eq_add_neg,sub_le_iff_le_add]
  simp only [Test,target,h]

variable {s : Strip} {τ x w u v ν : ℝ} {bound : ℕ → ℕ → ℝ}

/-- The extended cell, including τ = 0, still uses the source rectangle. -/
theorem Cell.rectangle (hc : Cell s τ x w u v ν) : C16.rectangle s (√(scaleSq τ x ν)) τ := by
  obtain ⟨hl,hu⟩ := hc.strip
  obtain ⟨ht,hτ⟩ := hc.inv_dim
  cases s <;> simp only [C16.rectangle] <;>
    refine ⟨Real.le_sqrt_of_sq_le (le_trans ?_ hl),
      Real.sqrt_le_iff.mpr ⟨by norm_num,hu.trans ?_⟩,ht,hτ.trans ?_⟩ <;> norm_num [Strip.b]

theorem Cell.tail_bound (hc : Cell s τ x w u v ν)
    (hb : ∀ i < nr s, ∀ j < nt s, 3 ≤ i ∨ 2 ≤ j → |contracted s τ x u v ν i j| ≤ bound i j) :
    |target s τ x u v ν - lowTarget s τ x u v ν| ≤ tailSum s bound := by
  obtain ⟨hx,hy⟩ := rectangle_coords hc.rectangle
  rw [target_eq_low_add_tail,add_sub_cancel_left,tailSum,tailSum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  split
  · rename_i h
    rw [mode,abs_mul,abs_mul]
    exact (mul_le_of_le_one_right (by positivity) (cheb_bound hy j)).trans
      ((mul_le_of_le_one_right (abs_nonneg _) (cheb_bound hx i)).trans
        (hb i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) h))
  · exact (abs_zero.le)

theorem Cell.target_nonneg_of_lower (hc : Cell s τ x w u v ν)
    (hb : ∀ i < nr s, ∀ j < nt s, 3 ≤ i ∨ 2 ≤ j → |contracted s τ x u v ν i j| ≤ bound i j)
    (hl : tailSum s bound ≤ lowTarget s τ x u v ν) : 0 ≤ target s τ x u v ν := by
  linarith only [(abs_le.mp (hc.tail_bound hb)).1,hl]

/-- The signed low-mode model may have a separate absolute error. -/
theorem Cell.target_nonneg_of_bounds (hc : Cell s τ x w u v ν) {p err : ℝ}
    (hb : ∀ i < nr s, ∀ j < nt s, 3 ≤ i ∨ 2 ≤ j → |contracted s τ x u v ν i j| ≤ bound i j)
    (hl : |lowTarget s τ x u v ν - p| ≤ err) (hm : tailSum s bound + err ≤ p) :
    0 ≤ target s τ x u v ν := by
  apply hc.target_nonneg_of_lower hb
  linarith only [(abs_le.mp hl).1,hm]

theorem test_of_bounds (h : ∀ w u v ν, Cell s τ x w u v ν →
    ∃ (bound : ℕ → ℕ → ℝ) (p err : ℝ),
      (∀ i < nr s, ∀ j < nt s, 3 ≤ i ∨ 2 ≤ j → |contracted s τ x u v ν i j| ≤ bound i j) ∧
      |lowTarget s τ x u v ν - p| ≤ err ∧ tailSum s bound + err ≤ p) : Test s τ x := by
  apply (test_iff_target_nonneg s τ x).mpr
  intro w u v ν hc
  obtain ⟨_,_,_,hb,hl,hm⟩ := h w u v ν hc
  exact hc.target_nonneg_of_bounds hb hl hm

end SphericalCovering.AngularLoss.Exterior.FieldCost
