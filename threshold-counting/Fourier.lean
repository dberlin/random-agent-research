module

public import Counting
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace ThresholdCounting
noncomputable section
open Finset

@[simp] lemma norm_turn (x : ℝ) : ‖turn x‖ = 1 := by
  unfold turn
  rw [← mul_assoc, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  exact Complex.norm_exp_ofReal_mul_I _

@[simp] lemma turn_zero : turn 0 = 1 := by simp [turn]

lemma turn_int (n : ℤ) : turn n = 1 := by
  exact Complex.exp_eq_one_iff.mpr ⟨n, rfl⟩

lemma turn_period (x : ℝ) (n : ℤ) : turn (x + n) = turn x := by
  rw [turn_add, turn_int, mul_one]

lemma turn_mul_nat (x : ℝ) (j : ℕ) : turn (x * j) = turn x ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.cast_succ, mul_add, mul_one, turn_add, ih, pow_succ]

lemma turn_dist (x y : ℝ) : ‖turn x - turn y‖ = ‖turn (x - y) - 1‖ := by
  conv_lhs => arg 1; lhs; rw [← sub_add_cancel x y, turn_add]
  rw [← sub_one_mul, norm_mul, norm_turn, mul_one]

lemma turn_sine (x : ℝ) : ‖turn x - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
  have e : turn x = Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ)) := by
    unfold turn; push_cast; ring_nf
  rw [e, Complex.norm_exp_I_mul_ofReal_sub_one, show 2 * Real.pi * x / 2 = Real.pi * x by ring]
  simp

lemma turn_lower (x : ℝ) (h : |x| ≤ 1 / 2) : 4 * |x| ≤ ‖turn x - 1‖ := by
  rw [turn_sine]
  have a := Real.le_sin_mul (x := 2 * |x|) (by positivity) (by linarith)
  rw [show Real.pi / 2 * (2 * |x|) = Real.pi * |x| by ring] at a
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx] at a ⊢; linarith [le_abs_self (Real.sin (Real.pi * x))]
  · rw [abs_of_nonpos hx, mul_neg Real.pi, Real.sin_neg] at a
    rw [abs_of_nonpos hx]; linarith [neg_le_abs (Real.sin (Real.pi * x))]

lemma turn_upper (x : ℝ) : ‖turn x - 1‖ ≤ 8 * |x| := by
  rw [turn_sine]
  have a := Real.abs_sin_le_abs (x := Real.pi * x)
  rw [abs_mul, abs_of_pos Real.pi_pos] at a
  nlinarith [Real.pi_lt_four, abs_nonneg x]

lemma turn_ne {x : ℝ} (h : |x| < 1) (hx : x ≠ 0) : turn x ≠ 1 := by
  intro e
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp e
  have := mul_right_cancel₀ (show 2 * (Real.pi : ℂ) * Complex.I ≠ 0 from
    mul_ne_zero (by exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      Complex.I_ne_zero) hn
  have he : x = n := Complex.ofReal_injective (by simpa using this)
  rw [he] at h hx
  have ha : |n| < 1 := by exact_mod_cast h
  have hb : n ≠ 0 := by exact_mod_cast hx
  rw [abs_lt] at ha
  omega

lemma turn_sum_zero {m : ℕ} {x : ℝ} (h : turn x ≠ 1) (e : turn (x * m) = 1) :
    ∑ j ∈ range m, turn (x * j) = 0 := by
  simp only [turn_mul_nat] at e ⊢
  exact (mul_eq_zero.mp ((geom_sum_mul (turn x) m).trans (sub_eq_zero.mpr e))).resolve_right
    (sub_ne_zero.mpr h)

/-- Normalized transform; the input need only be specified on the first `m` entries. -/
def coeff (m : ℕ) (f : ℕ → ℂ) (u : ℕ) : ℂ :=
  (m : ℂ)⁻¹ * ∑ j ∈ range m, f j * turn (-((u : ℝ) * j / m))

lemma orthogonal {m j i : ℕ} (hj : j < m) (hi : i < m) :
    (∑ u ∈ range m, turn (((j : ℝ) - i) / m * u)) = if i = j then (m : ℂ) else 0 := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  split
  · subst i; simp
  next hn =>
    apply turn_sum_zero
    · refine turn_ne ?_ (div_ne_zero (sub_ne_zero.mpr (by exact_mod_cast Ne.symm hn)) hm.ne')
      rw [abs_div, abs_of_pos hm, div_lt_iff₀ hm, one_mul, abs_lt]
      constructor <;> linarith [show (i : ℝ) < m by exact_mod_cast hi,
        show (j : ℝ) < m by exact_mod_cast hj, Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j]
    · rw [div_mul_cancel₀ _ hm.ne']
      simpa using turn_int ((j : ℤ) - i)

lemma invert {m : ℕ} (f : ℕ → ℂ) {j : ℕ} (hj : j < m) :
    f j = ∑ u ∈ range m, coeff m f u * turn ((u : ℝ) * j / m) := by
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [coeff, mul_assoc, sum_mul, ← mul_sum]
  rw [sum_comm]
  have e (i u : ℕ) : f i * (turn (-((u : ℝ) * i / m)) * turn ((u : ℝ) * j / m)) =
      f i * turn (((j : ℝ) - i) / m * u) := by rw [← turn_add]; congr 2; ring
  simp_rw [e, ← mul_sum]
  rw [sum_eq_single j]
  · rw [orthogonal hj hj, ite_eq_left rfl]; field_simp
  · intro i hi hn; rw [orthogonal hj (mem_range.mp hi), ite_eq_right hn, mul_zero]
  · simp [hj]

lemma harmonic_dyadic (b : ℕ) :
    (∑ i ∈ range (2 ^ b), ((i : ℝ) + 1)⁻¹) ≤ b + (1 : ℝ) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ, mul_two, sum_range_add, Nat.cast_succ]
    have t : (∑ i ∈ range (2 ^ b), (((2 ^ b + i : ℕ) : ℝ) + 1)⁻¹) ≤ 1 := by
      calc
        _ ≤ ∑ _ ∈ range (2 ^ b), (((2 ^ b : ℕ) : ℝ))⁻¹ := sum_le_sum fun i _ => by
          apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
          push_cast; linarith [Nat.cast_nonneg (α := ℝ) i]
        _ = 1 := by simp
    linarith

/-- Discrete summation by parts. With adjacent jumps at most `δ`, the boundary
terms and all the jumps together cost at most `1 + mδ`. -/
lemma variation {a : ℕ → ℂ} {m : ℕ} {δ : ℝ} (hd : 0 ≤ δ)
    (ha : ∀ i, i < m → ‖a i‖ ≤ 1 / 2)
    (hdiff : ∀ i, i + 1 < m → ‖a (i+1) - a i‖ ≤ δ) (x : ℝ) :
    ‖∑ i ∈ range m, a i * turn (x * i)‖ * ‖turn x - 1‖ ≤ 1 + m * δ := by
  let s := fun n : ℕ => ∑ i ∈ range n, a i * turn (x * i)
  have t (n : ℕ) (hn : n < m) :
      ‖s (n+1) * (turn x - 1) - a n * turn (x * (↑(n+1) : ℝ))‖ ≤ 1 / 2 + n * δ := by
    induction n with
    | zero => simp [s]; ring_nf; simpa using ha 0 hn
    | succ n ih =>
      have e : s (n+2) * (turn x - 1) - a (n+1) * turn (x * (↑(n+2) : ℝ)) =
          (s (n+1) * (turn x - 1) - a n * turn (x * (↑(n+1) : ℝ))) -
            (a (n+1) - a n) * turn (x * (↑(n+1) : ℝ)) := by
        rw [show s (n+2) = s (n+1) + a (n+1) * turn (x * (↑(n+1) : ℝ)) from sum_range_succ _ _,
          Nat.cast_succ (n+1), mul_add, mul_one, turn_add]; ring
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_turn, mul_one, Nat.cast_succ]
      specialize ih (by omega)
      rw [Nat.cast_succ] at ih
      linarith [hdiff n hn]
  cases m with
  | zero => simp
  | succ n =>
    rw [← norm_mul]
    have e := t n (by omega)
    let w := a n * turn (x * (↑(n+1) : ℝ))
    have f : ‖w‖ ≤ 1 / 2 := by simpa [w, norm_mul] using ha n (by omega)
    change ‖s _ * _‖ ≤ _
    refine (norm_le_norm_sub_add _ w).trans ?_
    rw [Nat.cast_succ]; unfold w at *; linarith

private lemma grid_tail {z d t m : ℝ} (hz : 0 ≤ z) (hm : 0 < m) (hd : 0 < d)
    (hb : d ≤ t * m) (hv : z * t ≤ 3) : z / m ≤ 4 / d := by
  rw [div_le_div_iff₀ hm hd]
  refine (mul_le_mul_of_nonneg_left hb hz).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hv.trans (by norm_num)) hm.le

private lemma coeff_grid {m : ℕ} {a : ℕ → ℂ} {y : ℝ} (hy : 0 ≤ y) (hy' : y < 1)
    (ha : ∀ i, i < m → ‖a i‖ ≤ 1 / 2)
    (hdiff : ∀ i, i+1 < m → ‖a (i+1) - a i‖ ≤ 2 / m) (u : Fin m) :
    ‖coeff m (fun j => a j * turn (y / m * j)) u.val‖ ≤
      4 * ((u.val : ℝ) + 1)⁻¹ + 4 * (((m - 1 - u.val : ℕ) : ℝ) + 1)⁻¹ := by
  have hu' := u.isLt
  have hu : (u.val : ℝ) < m := by exact_mod_cast u.isLt
  have hu0 : 0 ≤ (u.val : ℝ) := by positivity
  have hm : (0 : ℝ) < m := hu0.trans_lt hu
  let x := (y - u.val) / m
  let z := ∑ i ∈ range m, a i * turn (x * i)
  have e : coeff m (fun j => a j * turn (y / m * j)) u.val = (m : ℂ)⁻¹ * z := by
    unfold coeff z
    refine congrArg ((m : ℂ)⁻¹ * ·) (sum_congr rfl fun i _ => ?_)
    rw [mul_assoc, ← turn_add]; apply congrArg (a i * ·); apply congrArg turn; unfold x; ring
  rw [e, norm_mul, norm_inv, Complex.norm_natCast, ← div_eq_inv_mul]
  have tr : ‖z‖ / m ≤ 1 / 2 := by
    rw [div_le_iff₀ hm]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ range m, (1 / 2 : ℝ) := sum_le_sum fun i hi => by
        simpa [norm_mul] using ha i (mem_range.mp hi)
      _ = _ := by simp [mul_comm]
  have v : ‖z‖ * ‖turn x - 1‖ ≤ 3 := by
    refine (variation (by positivity) ha hdiff x).trans ?_
    rw [mul_div_cancel₀ _ hm.ne']; norm_num
  by_cases small : (u.val : ℝ) ≤ 1
  · refine tr.trans (le_add_of_le_of_nonneg ?_ (by positivity))
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith
  have h1 : -1 ≤ x := by unfold x; rw [le_div_iff₀ hm]; linarith
  have h2 : x ≤ 0 := by unfold x; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hm.le
  have hx : x * m = y - u.val := div_mul_cancel₀ _ hm.ne'
  rcases le_total (-(1/2)) x with le|le
  · have t := turn_lower x (by rw [abs_le]; constructor <;> linarith)
    rw [abs_of_nonpos h2] at t
    have b : (u.val : ℝ) + 1 ≤ ‖turn x - 1‖ * m := by
      have hu2 : (2 : ℝ) ≤ u.val := by
        have h3 : ¬ u.val ≤ 1 := by exact_mod_cast small
        exact_mod_cast (show 2 ≤ u.val by omega)
      have ht := mul_le_mul_of_nonneg_right t hm.le
      rw [mul_assoc, neg_mul, hx] at ht
      linarith only [ht, hy', hu2]
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [← div_eq_mul_inv]
    exact grid_tail (norm_nonneg z) hm (by positivity) b v
  · have t := turn_lower (x+1) (by rw [abs_le]; constructor <;> linarith)
    rw [abs_of_nonneg (by linarith : 0 ≤ x + 1), turn_add, show turn 1 = 1 by simpa using turn_nat 1,
      mul_one] at t
    have b : (m : ℝ) - u.val ≤ ‖turn x - 1‖ * m := by
      have ht := mul_le_mul_of_nonneg_right t hm.le
      rw [mul_assoc, add_mul, hx, one_mul] at ht
      linarith only [ht, hy, hu]
    refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [← div_eq_mul_inv, Nat.cast_sub (by omega : u.val ≤ m-1),
      Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one,
      show (m : ℝ) - 1 - u.val + 1 = (m : ℝ) - u.val by ring]
    exact grid_tail (norm_nonneg z) hm (sub_pos.mpr hu) b v

lemma turn_mod_nat (n m : ℕ) (h : 0 < m) (j : ℕ) :
    turn (((n % m : ℕ) : ℝ) * j / m) = turn ((n : ℝ) * j / m) := by
  have e : (n : ℝ) = (n % m : ℕ) + m * (↑(n / m) : ℝ) := by exact_mod_cast (Nat.mod_add_div n m).symm
  have t : (n : ℝ) * j / m = ((n % m : ℕ) : ℝ) * j / m + ((n / m * j : ℕ) : ℝ) := by
    rw [e]; push_cast; field_simp
  rw [t, turn_add, turn_nat, mul_one]

/-- Twisted transform estimate by the two tails of one translated frequency grid. -/
theorem twisted_expansion {m b : ℕ} (hm : 0 < m) (size : m ≤ 2 ^ b)
    (a : ℕ → ℂ) (ha : ∀ i, i < m → ‖a i‖ ≤ 1 / 2)
    (hdiff : ∀ i, i+1 < m → ‖a (i+1) - a i‖ ≤ 2 / m) (θ : ℝ) :
    ∃ c : Fin m → ℂ, (∑ u, ‖c u‖) ≤ 8 * ((b : ℝ)+1) ∧ ∀ j : ℕ, j < m →
      a j * turn (θ * j) = ∑ u, c u * turn ((u.val : ℝ) * j / m) := by
  let : NeZero m := ⟨hm.ne'⟩
  let n := ⌊θ * m⌋
  let y := Int.fract (θ * m)
  let f := fun j : ℕ => a j * turn (y / m * j)
  have hp : (0 : ℤ) < m := by omega
  let r : Fin m := ⟨(n % m).toNat, by have := Int.emod_lt_of_pos n hp; omega⟩
  let e := Equiv.addLeft r
  refine ⟨fun u => coeff m f (e.symm u).val, ?_, fun j hj => ?_⟩
  · rw [← Equiv.sum_comp e]
    simp only [Equiv.symm_apply_apply]
    refine (sum_le_sum fun u _ => coeff_grid (Int.fract_nonneg _) (Int.fract_lt_one _) ha hdiff u).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, Fin.sum_univ_eq_sum_range (fun i => ((i : ℝ)+1)⁻¹),
      Fin.sum_univ_eq_sum_range (fun i => (((m-1-i : ℕ) : ℝ)+1)⁻¹),
      sum_range_reflect (fun i => ((i : ℝ)+1)⁻¹)]
    have hh : (∑ i ∈ range m, ((i : ℝ)+1)⁻¹) ≤ b + (1 : ℝ) :=
      (sum_le_sum_of_subset_of_nonneg (range_mono size) (by intros; positivity)).trans (harmonic_dyadic b)
    linarith
  · have hn : (n : ℝ) = r.val + (m : ℝ) * ((n / m : ℤ) : ℝ) := by
      have hr : (r.val : ℤ) = n % m := Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne')
      exact_mod_cast (show n = (r.val : ℤ) + m * (n / m) by rw [hr, Int.emod_add_mul_ediv])
    have hy : y + n = θ * m := Int.fract_add_floor _
    have ht : θ * j = y / m * j + (r.val : ℝ) * j / m + (((n / m : ℤ) * j : ℤ) : ℝ) := by
      rw [hn] at hy; push_cast; field_simp; linear_combination - (j : ℝ) * hy
    rw [ht, turn_period, turn_add, ← mul_assoc]
    change f j * _ = _
    rw [invert f hj, ← Fin.sum_univ_eq_sum_range, sum_mul]
    conv_rhs => rw [← Equiv.sum_comp e]
    refine sum_congr rfl fun u _ => ?_
    simp only [Equiv.symm_apply_apply, mul_assoc, ← turn_add]
    change _ = _ * turn (((r + u).val : ℝ) * j / m)
    rw [Fin.val_add, turn_mod_nat _ _ hm, Nat.cast_add]
    congr 2; ring

end
end ThresholdCounting
