module

public import MixedSketchInput

@[expose] public section

/-!
# Parity recovery: the mass estimator through Theorem 6

For a level `lv`, a label `u` and an integer `l`, one Theorem 6 list is built for the doubled
instance `double P lv u l` on the fair law of `2n` bits, at tolerance `tol τ lv`. The estimate
of the prefix mass is the alternating sum over `l` of the signed frequencies, exactly as in
Theorem 4.

`mMassEst_accurate` is the accuracy needed by the prefix search of `SketchSearch`.
-/


namespace ThresholdCounting.Mixed
open Finset ProductPanel Sketch

/-- The fair law as a product of bit laws. -/
lemma bitLaw_half {I : Type} : bitLaw (fun _ : I => (1 / 2 : ℚ)) = fairLaw := by
  funext i b
  cases b <;> norm_num [bitLaw, fairLaw]

lemma half_bounds {I : Type} (_i : I) : 0 ≤ (1 / 2 : ℚ) ∧ (1 / 2 : ℚ) ≤ 1 := by norm_num

/-- The order of the `2n` coordinates. -/
abbrev dIO (n : ℕ) : Order (Pair n) := ordSum (ordFin n) (ordFin n)

section Est
variable {n d R : ℕ} {Jt : Type} [Fintype Jt]
  (P : MixedInput (Fin n) Unit (fun _ => Jt) d) (O : MeanOracle (2 * R)) (q : ℕ)

/-- The sign of the mixed comparison, as a rational. -/
def fQ (x : (Fin n → Bool)) : ℚ := if P.answer x () then 1 else -1

/-- The sign of the mixed comparison. -/
def fR (x : (Fin n → Bool)) : ℝ := if P.answer x () then 1 else -1

lemma fR_eq (x : (Fin n → Bool)) : fR P x = ((fQ P x : ℚ) : ℝ) := by
  unfold fR fQ; split <;> norm_num

lemma fR_cases (x : (Fin n → Bool)) : fR P x = 1 ∨ fR P x = -1 := by
  unfold fR; split <;> simp

lemma sum_fR_sq : ∑ x, fR P x ^ 2 = cubeSize (Fin n) := by
  have h (x : (Fin n → Bool)) : fR P x ^ 2 = 1 := by
    rcases fR_cases P x with e | e <;> rw [e] <;> norm_num
  simp only [h, sum_const, card_univ, nsmul_eq_mul, mul_one]
  exact card_cube

/-- **The Theorem 6 list for one slice**: the doubled instance on `2n` fair bits, at tolerance
`ε`. -/
noncomputable def sliceList (lv : ℕ) (u : Fin n → Bool) (l : ℕ) {ε : ℚ} (he : 0 < ε) :=
  (double P lv u l).mixedList O (dIO n) dOrder (half_bounds (I := Pair n)) q he

/-- Difference of the two empirical frequencies on that list. -/
noncomputable def mSliceEst (lv : ℕ) (u : Fin n → Bool) (l : ℕ) {ε : ℚ} (he : 0 < ε) : ℚ :=
  eventFrequency (sliceList P O q lv u l he) (plusEvent ∘ (double P lv u l).answer) -
    eventFrequency (sliceList P O q lv u l he) (minusEvent ∘ (double P lv u l).answer)

/-- The estimate of the mass above the `lv`-prefix of `u`. -/
noncomputable def mMassEst (τ : ℚ) (hτ : 0 < τ) (lv : ℕ) (u : Fin n → Bool) : ℚ :=
  ∑ l ∈ range (2 * lv + 1), (-1) ^ l * mSliceEst P O q lv u l (tol_pos hτ lv)

/-- Product of the two signs. -/
def mCorrQ (lv : ℕ) (x : (Pair n → Bool)) : ℚ :=
  fQ P (x ∘ Sum.inl) * fQ P (x ∘ mixMap lv)

/-- The exact quantity estimated at level `lv`. -/
noncomputable def mTrueQ (lv : ℕ) (u : Fin n → Bool) : ℚ :=
  ∑ x, wordMass (fairLaw (I := Pair n)) x * mCorrQ P lv x * (-1) ^ Hn lv u x

lemma answer_low (lv : ℕ) (u : Fin n → Bool) (l : ℕ) (x : (Pair n → Bool)) :
    (double P lv u l).answer x .low = decide (l ≤ Hn lv u x) := by
  rw [(double_answer P lv u l x).2.2.1]
  exact decide_eq_decide.mpr Nat.cast_le

lemma answer_high (lv : ℕ) (u : Fin n → Bool) (l : ℕ) (x : (Pair n → Bool)) :
    (double P lv u l).answer x .high = decide (l + 1 ≤ Hn lv u x) := by
  rw [(double_answer P lv u l x).2.2.2]
  refine decide_eq_decide.mpr ?_
  rw [show ((l : ℚ) + 1) = ((l + 1 : ℕ) : ℚ) by push_cast; ring]
  exact Nat.cast_le

/-- The exact difference of the two event masses, on the slice `H = l`. -/
lemma mSlice_true (lv : ℕ) (u : Fin n → Bool) (l : ℕ) :
    eventMass (fairLaw (I := Pair n)) (plusEvent ∘ (double P lv u l).answer) -
      eventMass (fairLaw (I := Pair n)) (minusEvent ∘ (double P lv u l).answer) =
    ∑ x, wordMass (fairLaw (I := Pair n)) x *
      (if Hn lv u x = l then mCorrQ P lv x else 0) := by
  unfold eventMass
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  have hl := answer_low P lv u l x
  have hh := answer_high P lv u l x
  have hle := (double_answer P lv u l x).1
  have hri := (double_answer P lv u l x).2.1
  simp only [Function.comp, plusEvent, minusEvent, hl, hh, hle, hri, mCorrQ, fQ]
  rcases Nat.lt_trichotomy (Hn lv u x) l with h | h | h
  · have h1 : ¬ l ≤ Hn lv u x := by omega
    simp [h1, h.ne]
  · by_cases a1 : P.answer (x ∘ Sum.inl) () <;> by_cases a2 : P.answer (x ∘ mixMap lv) () <;>
      simp [h, a1, a2]
  · have h1 : l ≤ Hn lv u x := by omega
    have h2 : l + 1 ≤ Hn lv u x := by omega
    simp [h1, h2, h.ne']

lemma m_sum_slices (lv : ℕ) (u : Fin n → Bool) :
    ∑ l ∈ range (2 * lv + 1), (-1 : ℚ) ^ l *
      (∑ x, wordMass (fairLaw (I := Pair n)) x *
        (if Hn lv u x = l then mCorrQ P lv x else 0)) = mTrueQ P lv u := by
  unfold mTrueQ
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (Hn lv u x)]
  · simp; ring
  · intro l _ hl
    simp [Ne.symm hl]
  · intro h
    exact absurd (mem_range.mpr (Nat.lt_succ_of_le (Hn_le lv u x))) h

/-- **Finding large coefficients**: the estimated quantity is the prefix mass of the sign of the
mixed comparison. -/
theorem mTrueQ_eq_mass (lv : ℕ) (u : Fin n → Bool) :
    ((mTrueQ P lv u : ℚ) : ℝ) = mass (fR P) (pre lv) u := by
  rw [mass_eq_correlation, mTrueQ, Rat.cast_sum, eq_div_iff
    (mul_pos cubeSize_pos cubeSize_pos).ne', sum_mul]
  have e := Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow (Fin n) (Fin n) Bool)
    (fun x : (Pair n → Bool) => fR P (x ∘ Sum.inl) *
        fR P (Sketch.mix (pre lv) (x ∘ Sum.inl) (x ∘ Sum.inr)) *
      (chi (mask (pre lv) u) (x ∘ Sum.inl) * chi (mask (pre lv) u) (x ∘ Sum.inr)))
    (fun p : (Fin n → Bool) × (Fin n → Bool) => fR P p.1 *
        fR P (Sketch.mix (pre lv) p.1 p.2) *
      (chi (mask (pre lv) u) p.1 * chi (mask (pre lv) u) p.2))
    (fun x => rfl)
  rw [Fintype.sum_prod_type] at e
  rw [← e]
  refine sum_congr rfl fun x _ => ?_
  push_cast
  rw [wordMass_fair, sign_Hn, mCorrQ]
  push_cast
  rw [← fR_eq, ← fR_eq, ← comp_mixMap]
  have := (mul_pos (cubeSize_pos (I := Fin n)) (cubeSize_pos (I := Fin n))).ne'
  generalize cubeSize (Fin n) * cubeSize (Fin n) = N2 at this ⊢
  field_simp

/-- One slice estimate is within `ε/2` of the truth: Theorem 6 for the doubled instance. -/
lemma mSliceEst_spec (hread : P.ReadBound ordUnit q R) (lv : ℕ) (u : Fin n → Bool) (l : ℕ)
    {ε : ℚ} (he : 0 < ε) (hr : ε ≤ 1) :
    |mSliceEst P O q lv u l he -
      (eventMass (fairLaw (I := Pair n)) (plusEvent ∘ (double P lv u l).answer) -
        eventMass (fairLaw (I := Pair n)) (minusEvent ∘ (double P lv u l).answer))| ≤ ε := by
  have hcount := (double P lv u l).mixed_counting O (dIO n) dOrder
    (half_bounds (I := Pair n)) q (double_readBound P lv u l q hread) he hr
  have hp := hcount.2.2 plusEvent
  have hm := hcount.2.2 minusEvent
  rw [bitLaw_half] at hp hm
  simp only [mSliceEst, sliceList]
  have hpa := abs_le.mp hp
  have hma := abs_le.mp hm
  rw [abs_le]
  constructor <;> [linarith [hpa.1, hma.2]; linarith [hpa.2, hma.1]]

/-- **The estimator built from Theorem 6 meets the accuracy needed by the prefix search**:
tolerance `τ²/(16(2 lv + 1))` per list gives total error at most `τ²/4`. -/
theorem mMassEst_accurate (hread : P.ReadBound ordUnit q R) {τ : ℚ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    EstimatorAccurate (mMassEst P O q τ hτ) (fR P) τ := by
  intro lv _ u
  rw [← mTrueQ_eq_mass, ← Rat.cast_sub, ← Rat.cast_abs]
  have goal : |mMassEst P O q τ hτ lv u - mTrueQ P lv u| ≤ τ ^ 2 / 4 := by
    rw [← m_sum_slices, mMassEst, ← sum_sub_distrib]
    have slice (l : ℕ) : |(-1 : ℚ) ^ l * mSliceEst P O q lv u l (tol_pos hτ lv) -
        (-1) ^ l * (∑ x, wordMass (fairLaw (I := Pair n)) x *
          (if Hn lv u x = l then mCorrQ P lv x else 0))| ≤ tol τ lv := by
      rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, ← mSlice_true P lv u l]
      exact mSliceEst_spec P O q hread lv u l (tol_pos hτ lv) (tol_le_one hτ hτ1 lv)
    calc |∑ l ∈ range (2 * lv + 1), ((-1 : ℚ) ^ l * mSliceEst P O q lv u l (tol_pos hτ lv) -
            (-1) ^ l * (∑ x, wordMass (fairLaw (I := Pair n)) x *
              (if Hn lv u x = l then mCorrQ P lv x else 0)))|
        ≤ ∑ _l ∈ range (2 * lv + 1), tol τ lv :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => slice l)
      _ = (2 * lv + 1) * tol τ lv := by
          rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
      _ = τ ^ 2 / 16 := by
          unfold tol
          have : (2 * (lv : ℚ) + 1) ≠ 0 := by positivity
          field_simp
      _ ≤ τ ^ 2 / 4 := by nlinarith [sq_nonneg τ]
  have := (Rat.cast_le (K := ℝ)).mpr goal
  push_cast at this ⊢
  exact this

end Est
end ThresholdCounting.Mixed
