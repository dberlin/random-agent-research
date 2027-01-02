module

public import AngularFamilyDivided
public import AngularFamilyMiddle

/-! Compare the exact normalized quotient and the rounded tensor after
zero-extension in all three coordinates. The same certificate therefore
pays for discarded powers and for rounding within the retained box. -/

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Divided
open Finset IntegerMatrix

def padded (dr dx : ℕ) (q : Mid.Powers) (l a j : ℕ) :=
  if l < q.length ∧ a < dr+1 ∧ j < dx+1 then coeff₂ (2^64) (q[l]?.getD []) a j else 0

structure Charge (dr dx n : ℕ) (p : Tensor) (q : Mid.Powers) : Prop where
  radius : dr < n
  spatial : dx < 1123
  parameter : q.length ≤ 54
  error : (∑ l ∈ range 54, ∑ a ∈ range n, ∑ j ∈ range 1123,
    |p l a j-padded dr dx q l a j|) ≤ 0.0249

variable {dr dx n : ℕ} {p : Tensor} {q : Mid.Powers} {z u y : ℝ}

theorem padded_eval (h : Charge dr dx n p q) (z u y : ℝ) :
    eval n (padded dr dx q) z u y = Mid.eval dr dx q z u y := by
  unfold eval Mid.eval Transform.eval
  rw [← sum_subset (range_mono h.parameter) (f := fun l => z^l * ∑ a ∈ range n,
    ∑ j ∈ range 1123, padded dr dx q l a j * u^a * y^j) (by
      intro l _ hl
      simp [padded,mt mem_range.mpr hl])]
  refine sum_congr rfl fun l hl => congrArg (z^l * ·) ?_
  rw [← sum_subset (range_mono (show dr+1 ≤ n from h.radius)) (f := fun a =>
    ∑ j ∈ range 1123, padded dr dx q l a j * u^a * y^j) (by
      intro a _ ha
      simp [padded,mt mem_range.mpr ha])]
  refine sum_congr rfl fun a ha => ?_
  rw [← sum_subset (range_mono (show dx+1 ≤ 1123 from h.spatial)) (f := fun j =>
    padded dr dx q l a j * u^a * y^j) (by
      intro j _ hj
      simp [padded,mt mem_range.mpr hj])]
  refine sum_congr rfl fun j hj => ?_
  rw [padded,ite_eq_left ⟨mem_range.mp hl,mem_range.mp ha,mem_range.mp hj⟩]

theorem Charge.bound (h : Charge dr dx n p q) (hz : |z| ≤ 1) (hu : |u| ≤ 1) (hy : |y| ≤ 1) :
    |eval n p z u y - Mid.eval dr dx q z u y| ≤ 0.0249 := by
  rw [← padded_eval h,eval,eval,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun l _ => ?_).trans h.error)
  rw [← mul_sub,abs_mul,abs_pow,← sum_sub_distrib]
  refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hz)).trans ?_
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [← sub_mul,← sub_mul,abs_mul,abs_pow]
  refine (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hy)).trans ?_
  rw [abs_mul,abs_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hu)

private lemma combine {a b c : ℝ} (h : |a-b| ≤ 1/10^80) (e : |b-c| ≤ 0.0249) :
    |a-c| ≤ 0.025 := by
  rw [show a-c = a-b+(b-c) by ring]
  exact (abs_add_le _ _).trans ((add_le_add h e).trans (by norm_num))

/-- The geometric small-displacement issue is already discharged by the
Taylor fit. Only absolute signed coefficient charges are needed here. -/
theorem transfer {d e : Mid.Powers} (hd : Charge dr dx 2278 D d) (he : Charge dr dx 1155 E e) :
    Mid.Fits dr dx d e := by
  intro K hk r hr x hx hne
  have hz := abs_le.mpr (parameter hk)
  have hu : |r/2.33| ≤ 1 := by
    rw [abs_div,abs_of_nonneg hr.1,abs_of_pos (by norm_num : (0:ℝ) < 2.33)]
    exact (div_le_one (by norm_num)).mpr hr.2
  have hy : |x/3.5| ≤ 1 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 3.5)]
    exact (div_le_one (by norm_num)).mpr (abs_le.mpr hx)
  obtain ⟨hu',hv'⟩ := finite hk hr hx hne
  exact ⟨combine hu' (hd.bound hz hu hy),combine hv' (he.bound hz hu hy)⟩

end SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Divided
