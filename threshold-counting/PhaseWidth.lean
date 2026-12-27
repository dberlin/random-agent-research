module

public import SelectionWidth
public import RationalTurn

@[expose] public section

namespace ThresholdCounting
open Finset

namespace Fits
variable {q : ℚ} {b : ℕ}

lemma abs_le_pow (h : Fits q b) : |q| ≤ (2 : ℚ)^b := by
  have hd : (1:ℚ) ≤ q.den := by exact_mod_cast q.den_pos
  have hn : |(q.num : ℚ)| ≤ (2:ℚ)^b := by
    rw [← Int.cast_abs,← Int.natCast_natAbs]
    exact_mod_cast h.reduced.1
  conv_lhs => rw [← Rat.num_div_den q,abs_div,abs_of_nonneg (show 0 ≤ (q.den : ℚ) by positivity)]
  exact (div_le_self (abs_nonneg _) hd).trans hn

lemma ceil (h : Fits q b) : ⌈q⌉₊ ≤ 2^b := by
  rw [Nat.ceil_le]
  simpa using (le_abs_self q).trans h.abs_le_pow

/-- Subtracting the floor cannot enlarge the denominator, even for negative turns. -/
lemma fract (h : Fits q b) : Fits (Int.fract q) (2*(b+1)) := by
  refine (Fits.of_bits _).weaken (scalarBits_le_of_abs ?_ ?_)
  · have dv : (Int.fract q).den ∣ q.den := by
      unfold Int.fract
      exact (Rat.sub_den_dvd_lcm ..).trans (Nat.lcm_dvd dvd_rfl (by simp))
    exact (Nat.le_of_dvd q.den_pos dv).trans h.reduced.2
  · rw [abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le

lemma small_nat {i n : ℕ} (hi : i ≤ n) : Fits i (n+1) := by
  exact (digits i).weaken (Nat.add_le_add_right ((Nat.log_le_self _ _).trans hi) _)

end Fits

lemma precision_width {δ : ℚ} {b : ℕ} (h : Fits δ b) : phasePrecision δ ≤ b+1 := by
  rw [phasePrecision,one_div]
  exact Nat.add_le_add_right ((Nat.log_mono_right h.inv.ceil).trans_eq (Nat.log_pow (by decide) _)) _

namespace PhaseWidth

def arc (n : ℕ) := (8*(2*n+1) + (2*n+2) + 1)*n

theorem arctan {x : ℚ} (hx : Fits x 8) (n : ℕ) : Fits (arctanSum x n) (arc n) := by
  let f := fun k : ℕ => (-1:ℚ)^k * x^(2*k+1) / ↑(2*k+1 : ℕ)
  have part (j : ℕ) (hj : j ≤ n) : Fits (∑ k ∈ range j, f k) ((8*(2*n+1)+(2*n+2)+1)*j) := by
    induction j with
    | zero => rw [sum_range_zero]; exact Fits.zero
    | succ j ih =>
      have sign : Fits ((-1:ℚ)^j) 0 := by simpa using Fits.one.neg.pow j
      have num := sign.mul (hx.pow (2*j+1))
      have den : Fits (↑(2*j+1 : ℕ)) (2*n+2) := Fits.small_nat (n := 2*n+1) (by omega)
      have term : Fits (f j) (8*(2*n+1)+(2*n+2)) := (num.div den).weaken (by omega)
      rw [sum_range_succ,Nat.mul_succ,← Nat.add_assoc]
      exact (ih (by omega)).add term
  exact part n le_rfl

def angle (p b : ℕ) := 1 + ((4 + arc (p+16)) + (2 + arc (p+16)) + 1) + 2*(b+1)

theorem angle_fits {x : ℚ} {b : ℕ} (hx : Fits x b) (p : ℕ) :
    Fits (rationalAngle p x) (angle p b) := by
  have five : Fits (5:ℚ) 8 := by exact_mod_cast Fits.nat (show 5 ≤ 2^8 by decide)
  have big : Fits (239:ℚ) 8 := by exact_mod_cast Fits.nat (show 239 ≤ 2^8 by decide)
  have a : Fits (16:ℚ) 4 := by exact_mod_cast Fits.nat (show 16 ≤ 2^4 by decide)
  have b' : Fits (4:ℚ) 2 := by exact_mod_cast Fits.nat (show 4 ≤ 2^2 by decide)
  rw [rationalAngle,machin,sub_eq_add_neg]
  exact (Fits.two.mul ((a.mul (arctan five.inv _)).add (b'.mul (arctan big.inv _)).neg)).mul hx.fract

def Pair (z : ℚ × ℚ) (b : ℕ) := Fits z.1 b ∧ Fits z.2 b

/-- Keep the next Taylor term separate from the accumulator: the term is
scaled and rotated once, never multiplied by the accumulated sum. -/
theorem series {x : ℚ} {b n : ℕ} (hx : Fits x b) (j : ℕ) (hj : j ≤ n) :
    Pair (imagSeries x j).1 (j*(n*(b+(n+1))+1)) ∧
    Pair (imagSeries x j).2 (j*(b+(n+1))) := by
  induction j with
  | zero =>
    simp only [imagSeries,zero_mul]
    exact ⟨⟨Fits.zero,Fits.zero⟩,Fits.one,Fits.zero⟩
  | succ j ih =>
    obtain ⟨⟨s,r⟩,⟨u,v⟩⟩ := ih (by omega)
    have h : j*(b+(n+1)) ≤ n*(b+(n+1)) := Nat.mul_le_mul_right _ (by omega)
    have scale : Fits (x / (↑j+1)) (b+(n+1)) := by
      simpa only [Nat.cast_add,Nat.cast_one] using hx.div (Fits.small_nat hj)
    rw [imagSeries,Nat.succ_mul,Nat.succ_mul,← Nat.add_assoc _ (n*(b+(n+1))) 1]
    exact ⟨⟨s.add (u.weaken h),r.add (v.weaken h)⟩,v.neg.mul scale,u.mul scale⟩

def width (p b : ℕ) :=
  (p+64)*((p+64)*(angle p b + (p+64+1))+1) + (0 + ((0+1)*p+2) + 1)

/-- Binary payload of both reduced components of the actual contracted phase. -/
theorem turn_bits {x : ℚ} {b : ℕ} (hx : Fits x b) (p : ℕ) :
    let z := rationalTurn p x
    scalarBits z.1 + scalarBits z.2 ≤ 4*(width p b+1) := by
  obtain ⟨u,v⟩ := (series (angle_fits hx p) (p+64) le_rfl).1
  have four : Fits (4:ℚ) 2 := by exact_mod_cast Fits.nat (show 4 ≤ 2^2 by decide)
  have scale := Fits.one.add (((Fits.one.div Fits.two).pow p).div four)
  have h : Pair (rationalTurn p x) (width p b) := ⟨u.div scale,v.div scale⟩
  exact (Nat.add_le_add h.1.bits h.2.bits).trans_eq (by ring)

end PhaseWidth
end ThresholdCounting
