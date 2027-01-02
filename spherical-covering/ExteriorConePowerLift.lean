module

public import ExteriorCheb

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.PowerLift
open Finset Set

/-- Integer numerator at the common denominator `4^d`. -/
def factor (d p j : ℕ) : ℕ :=
  if j ≤ p then (if j = 0 then 1 else 2) * (2*p).fast_choose (p-j) * 4^(d-p) else 0

private lemma pair (p : ℕ) (f : ℕ → ℂ) :
    ∑ i ∈ range (2*p+1), f i =
      f p + ∑ j ∈ range p, (f (p-(j+1)) + f (p+(j+1))) := by
  rw [show 2*p+1 = p+(p+1) by omega, sum_range_add, sum_range_succ' (fun i => f (p+i)) p,
    Nat.add_zero, sum_add_distrib, ← sum_range_reflect f p]
  simp only [Nat.sub_sub, Nat.add_comm 1]
  ring

variable {T : ℝ}

private lemma scaled (p : ℕ) (hT : T ∈ Icc (0:ℝ) 1) :
    (4*T)^p = ∑ j ∈ range (p+1),
      (if j = 0 then (1:ℝ) else 2) * (2*p).choose (p-j) * cheb (2*T-1) j := by
  obtain ⟨z,hz,he⟩ := cheb_circle (show |2*T-1| ≤ 1 by
    rw [abs_le]; constructor <;> linarith [hT.1,hT.2])
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  have base : z * ((4*T:ℝ):ℂ) = (z+1)^2 := by
    have h := he 1
    rw [cheb, pow_one, pow_one] at h
    push_cast at h ⊢
    have hi := mul_inv_cancel₀ hn
    linear_combination z * h + hi
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  apply mul_left_cancel₀ (pow_ne_zero p hn : z^p ≠ 0)
  rw [← mul_pow, base, ← pow_mul, add_pow, pair, sum_range_succ', add_comm _
    ((if 0 = 0 then (1:ℝ) else 2) * _ * _)]
  simp only [one_pow, mul_one, ite_true, Nat.succ_ne_zero, ite_false, Nat.sub_zero, cheb,
    one_mul, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.ofReal_ofNat, mul_add, mul_sum]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have hj' : j+1 ≤ p := mem_range.mp hj
  have hs : (2*p).choose (p+(j+1)) = (2*p).choose (p-(j+1)) := by
    rw [← Nat.choose_symm (show p+(j+1) ≤ 2*p by omega), show 2*p-(p+(j+1)) = p-(j+1) by omega]
  rw [hs, pow_add, pow_sub₀ _ hn hj', ← inv_pow]
  linear_combination -z^p * ((2*p).choose (p-(j+1)):ℂ) * he (j+1)

theorem power_eq {d p : ℕ} (hp : p ≤ d) (hT : T ∈ Icc (0:ℝ) 1) :
    T^p = ∑ j ∈ range (d+1), (factor d p j:ℝ) / 4^d * cheb (2*T-1) j := by
  have h := scaled p hT
  rw [mul_pow] at h
  refine ((eq_div_iff (by positivity : (4:ℝ)^p ≠ 0)).mpr ((mul_comm _ _).trans h)).trans ?_
  rw [sum_div]
  symm
  refine (sum_subset (range_mono (Nat.succ_le_succ hp)) ?_).symm.trans ?_
  · intro j _ hj
    simp [factor, show ¬ j ≤ p by simpa using hj]
  refine sum_congr rfl fun j hj => ?_
  rw [factor, ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hj)), ← Nat.choose_eq_fast_choose,
    show (4:ℝ)^d = 4^(d-p) * 4^p by rw [← pow_add, Nat.sub_add_cancel hp]]
  split <;> push_cast <;> field_simp

theorem power_choose (p : ℕ) (hT : T ∈ Icc (0:ℝ) 1) :
    T^p = ∑ j ∈ range (p+1), (if j = 0 then (1:ℝ) else 2) * (2*p).choose (p-j) / 4^p *
      cheb (2*T-1) j := by
  refine (power_eq (le_refl p) hT).trans (sum_congr rfl fun j hj => ?_)
  rw [factor, ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hj)), ← Nat.choose_eq_fast_choose]
  split <;> simp

end SphericalCovering.AngularLoss.Exterior.C16.Cone.PowerLift
