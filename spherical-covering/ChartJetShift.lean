module

public import ChartJetBall
public import ChartPanels

@[expose] public section
namespace SphericalCovering.ChartGaussian.Moments.Mass.Taylor.JetBall
open TestData Finset

/-- Each Horner step uses only the fixed numerator and denominator of
the shift. The coefficients are ordered by increasing power. -/
def horner (n : ℕ) (xs : List JetBall) (z : ℚ) : JetBall :=
  (xs.take n).foldr (fun a b => ((b.times z.num.natAbs).byNat z.den).add a) zero

/-- Fifteen powers of any step cost at most `2⁻²⁸`. For degree 1560
this leaves a tail factor at most `2⁻²⁹¹¹`, before outward rounding. -/
def budget (J M : ℕ) := 2*M / 2^(28*((J+1)/15)) + 1

def shift (J : ℕ) (xs : List JetBall) (M : ℕ) (z : ℚ) : JetBall :=
  (horner (J+1) xs z).add ⟨0, budget J M⟩

variable {J M : ℕ} {xs : List JetBall} {z : ℚ}

private lemma horner_has (hz : 0 ≤ z) (n : ℕ) (f : ℕ → ℝ)
    (hf : ∀ i < n, (xs[i]?.getD zero).Has (f i)) :
    (horner n xs z).Has (∑ i ∈ range n, f i * (z:ℝ)^i) := by
  induction n generalizing f xs with
  | zero => simpa [horner] using has_zero
  | succ n ih =>
    cases xs with
    | nil =>
      have h (i : ℕ) (hi : i ∈ range (n+1)) : f i * (z:ℝ)^i = 0 := by
        have a : zero.Has (f i) := hf i (mem_range.mp hi)
        simp only [Has, zero, Int.cast_zero, sub_zero, Nat.cast_zero, abs_nonpos_iff] at a
        rw [(mul_eq_zero.mp a).resolve_left pos.ne', zero_mul]
      rw [sum_eq_zero h]
      simpa [horner] using has_zero
    | cons a xs =>
      have hh := ih (xs := xs) (fun i => f (i+1)) (fun i hi => by
        simpa only [List.getElem?_cons_succ] using hf (i+1) (Nat.succ_lt_succ hi))
      have ha : a.Has (f 0) := hf 0 (Nat.succ_pos _)
      have h := ((hh.times z.num.natAbs).byNat z.den_pos).add ha
      rw [mul_div_assoc, Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg
        (show (0:ℝ) ≤ z.num by exact_mod_cast Rat.num_nonneg.mpr hz), ← Rat.cast_def] at h
      rw [sum_range_succ', pow_zero, mul_one]
      simp only [pow_succ, ← mul_assoc, ← sum_mul]
      exact h

private lemma tail_factor {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 27/100) (J : ℕ) :
    t^(J+1) / (1-t) ≤ 2 / (2:ℝ)^(28*((J+1)/15)) := by
  have hpow : t^15 ≤ ((2:ℝ)^28)⁻¹ :=
    (pow_le_pow_left₀ ht hu _).trans (by norm_num)
  have h := pow_le_pow_of_le_one ht (by linarith : t ≤ 1) (Nat.mul_div_le (J+1) 15)
  rw [pow_mul] at h
  have hk := h.trans (pow_le_pow_left₀ (pow_nonneg ht _) hpow _)
  rw [inv_pow, ← pow_mul] at hk
  rw [div_le_iff₀ (by linarith : 0 < 1-t)]
  apply hk.trans
  rw [← one_div, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

private lemma tail_has {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 27/100) (J M : ℕ) :
    Has ⟨0, budget J M⟩ (tail ((M:ℝ)/scale) J t) := by
  let D := 2^(28*((J+1)/15))
  have hd : 0 < D := by unfold D; positivity
  have h : (2:ℝ)*M / (D:ℝ) ≤ (budget J M:ℝ) := by
    rw [div_le_iff₀ (by exact_mod_cast hd : (0:ℝ) < D)]
    have hnat : 2*M ≤ (2*M/D+1)*D := by
      rw [add_mul, one_mul, mul_comm (2*M/D)]
      have := Nat.div_add_mod (2*M) D
      have := Nat.mod_lt (2*M) hd
      omega
    exact_mod_cast hnat
  rw [Has, Int.cast_zero, sub_zero, tail, abs_of_nonneg ht, ← mul_div_assoc,
    ← mul_assoc, mul_div_cancel₀ _ pos.ne', mul_div_assoc]
  have hp : 0 < 1-t := by linarith
  rw [abs_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_left (tail_factor ht hu J) (Nat.cast_nonneg M)).trans
  rw [← mul_div_assoc, mul_comm (M:ℝ)]
  simpa only [D, Nat.cast_pow, Nat.cast_ofNat] using h

/-- Horner propagation covers the entire enclosure evaluated by `Data.eval`,
including the geometric remainder, not just a particular mass value. -/
lemma shift_covers {d : Data} (hx : ∀ i ≤ J, d.x i = (xs[i]?.getD zero).span)
    (hm : d.M = (M:ℝ)/scale) (hz : 0 ≤ z) (hu : z ≤ 27/100) :
    Covers (d.eval J z) (shift J xs M z).span := by
  have ht := Rat.cast_nonneg (K := ℝ) |>.mpr hz
  have ht' : (z:ℝ) ≤ 27/100 := by simpa using (Rat.cast_le (K := ℝ)).mpr hu
  have htail := tail_has ht ht' J M
  have hl := horner_has (xs := xs) hz (J+1) (fun i => (d.x i).lo) (fun i hi => by
    rw [hx i (Nat.le_of_lt_succ hi)]
    exact lo _)
  have hh := horner_has (xs := xs) hz (J+1) (fun i => (d.x i).hi) (fun i hi => by
    rw [hx i (Nat.le_of_lt_succ hi)]
    exact JetBall.hi _)
  have e (i : ℕ) : (d.x i).lower (-((z:ℝ)^i)) = -((d.x i).hi * (z:ℝ)^i) := by
    unfold Enclosure.lower
    split
    · rename_i h
      rw [le_antisymm (neg_nonneg.mp h) (pow_nonneg ht i)]
      simp
    · rw [mul_neg]
  simp only [Covers, Data.eval, hm, e, sum_neg_distrib, neg_neg, sub_eq_add_neg]
  simp only [Enclosure.lower, pow_nonneg ht, ite_true]
  exact ⟨(has_iff.mp (hl.add htail.neg)).1, (has_iff.mp (hh.add htail)).2⟩

end SphericalCovering.ChartGaussian.Moments.Mass.Taylor.JetBall
