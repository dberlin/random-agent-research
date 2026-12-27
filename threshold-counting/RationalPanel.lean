module

public import RationalLocal
public import FiniteCounting

@[expose] public section

namespace ThresholdCounting
noncomputable section
open Finset
open scoped Classical

variable {K I : Type} [Fintype K] [DecidableEq K] {A : I → Type} {J : K → Type}
    [∀ i, Fintype (J i)] {b : K → ℕ} {d : ℕ} {order : List K} {ε : ℚ}

private def orderedDigits (order : List K) (p : Box b) (o : K → Bool) (s : K → ℤ) :=
  order.map fun i => thresholdDigit (p i) (o i) (s i)

private def orderedWeight (order : List K) (p : Box b) (o : K → Bool) (t : ℕ) :=
  ∏ i, scalar (p i) (o i) (slot p order t i)

private lemma orderedWeight_bound (order : List K) (p : Box b) (o : K → Bool) (t : ℕ) :
    ‖orderedWeight order p o t‖ ≤ (Fintype.card (K → Bool) : ℝ)⁻¹ := by
  rw [orderedWeight, norm_prod]
  calc
    _ ≤ ∏ _ : K, (1/2 : ℝ) := prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ =>
      scalar_bound _ _ _ (slot_bound p _ _ i)
    _ = _ := by simp

private lemma ordered_factorization (ho : order.Perm univ.toList) (f : ∀ i, J i → LocalScore A d)
    (p : Box b) (o : K → Bool) (t : ℕ) (x : Word A) :
    packed (orderedDigits order p o (scores f x)) t =
      orderedWeight order p o t * ∏ r, orderedLocalPhase order f p t r x := by
  rw [orderedDigits, packed_slots _ _ _ _ (ho.nodup_iff.mpr (nodup_toList _)),
    (ho.map _).prod_eq, prod_map_toList, orderedWeight, Fintype.prod_sigma]
  change (∏ i, scalar (p i) (o i) (slot p order t i) *
    turn (freq (p i) (slot p order t i) * scores f x i)) = _
  rw [prod_mul_distrib]
  simp only [scores, Int.cast_sum, mul_sum, turn_sum, orderedLocalPhase]

omit [DecidableEq K] in
/-- The comparison order can be given as data. Reordering the digits preserves
the *uniform* average, but in general not the value at a particular packed index. -/
private lemma ordered_invariants (ho : order.Perm univ.toList)
    (p : Box b) (o : K → Bool) (s : K → ℤ) :
    period (orderedDigits order p o s) = volume p ∧
    budget (orderedDigits order p o s) = allowance b ∧
    mix (uniform (volume p)) (fun j => packed (orderedDigits order p o s) j.val) =
      mix (uniform (volume p)) (fun j => packed (digits p o s) j.val) := by
  have hp : (orderedDigits order p o s).Perm (digits p o s) :=
    ho.map (fun i => thresholdDigit (p i) (o i) (s i))
  have ep (l : List Digit) : period l = (l.map Digit.m).prod := by
    induction l <;> simp_all only [period, List.map_nil, List.prod_nil, List.map_cons, List.prod_cons]
  have eb (l : List Digit) : budget l = (l.map Digit.budget).prod := by
    induction l <;> simp_all only [budget, List.map_nil, List.prod_nil, List.map_cons, List.prod_cons]
  have hv : period (orderedDigits order p o s) = volume p := by
    rw [ep, (hp.map _).prod_eq, ← ep, digit_period]
  refine ⟨hv, ?_, ?_⟩
  · rw [eb, (hp.map _).prod_eq, ← eb, digit_budget]
  · conv_lhs => rw [← hv, packed_mean]
    conv_rhs => rw [← digit_period p o s, packed_mean]
    exact (hp.map _).prod_eq

/-- The actual tests passed to compression, with explicit order and rational
precision. The restriction to sampled indices is solely in the proof interface. -/
def rationalTest (order : List K) (ε : ℚ) (f : ∀ i, J i → LocalScore A d)
    (u : Tests b ε) (x : Word A) :=
  let δ := localAccuracy ε (Fintype.card (Box b)) (Fintype.card (Σ i, J i))
  ∏ r, phaseValue (rationalLocalPhase order (phasePrecision δ) f u.1 u.2.val.val r x)

lemma rationalTest_factors [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)]
    (order : List K) (ε : ℚ) (f : ∀ i, J i → LocalScore A d)
    (u : Tests b ε) : Factors A d (rationalTest order ε f u) :=
  Factors.product (rationalLocalPhase_factors order _ f u.1 u.2.val.val)

private lemma ordered_box_error (ho : order.Perm univ.toList) (he : 0 < ε)
    (f : ∀ i, J i → LocalScore A d) (p : Box b) (o : K → Bool) (x : Word A) :
    let δ := localAccuracy ε (Fintype.card (Box b)) (Fintype.card (Σ i, J i))
    ‖mix (uniform (volume p)) (fun j => packed (digits p o (scores f x)) j.val) -
      mix (panelSampler b ε p) (fun j => orderedWeight order p o j.val *
        ∏ r, phaseValue (rationalLocalPhase order (phasePrecision δ) f p j.val r x))‖ ≤
      (ε : ℝ) / (4 * Fintype.card (K → Bool) * Fintype.card (Box b)) := by
  let δ := localAccuracy ε (Fintype.card (Box b)) (Fintype.card (Σ i, J i))
  have hp : 0 < (ε : ℝ) := by exact_mod_cast he
  have ha := accuracy_pos hp b
  have hv := cyclic_valid (volume_pos p) (volume_bound p) ha
  obtain ⟨hsize, hbudget, hmean⟩ := ordered_invariants ho p o (scores f x)
  let ν := (ε : ℝ) / (8 * Fintype.card (K → Bool) * Fintype.card (Box b))
  rw [← hmean]
  refine (box_error _ hsize hv.1 hv.2.1 ha.le hv.2.2.1 hbudget.le
    (fun j => orderedWeight order p o j.val)
    (fun j => ∏ r, phaseValue (rationalLocalPhase order (phasePrecision δ) f p j.val r x))
    (ν := ν) ?_).trans_eq ?_
  · intro j _
    rw [ordered_factorization ho, ← mul_sub, norm_mul]
    have e := product_error univ (fun r => orderedLocalPhase order f p j.val r x)
      (fun r => phaseValue (rationalLocalPhase order (phasePrecision δ) f p j.val r x))
      (fun _ => by simp [orderedLocalPhase])
      (fun _ => (rationalTurn_spec _ _).1)
    refine (mul_le_mul (orderedWeight_bound order p o j.val) e (norm_nonneg _)
      (by positivity)).trans ?_
    let v := (ε : ℝ) / (8 * Fintype.card (Box b) * (Fintype.card (Σ i, J i) + 1))
    calc
      _ ≤ (Fintype.card (K → Bool) : ℝ)⁻¹ * ∑ _ : (Σ i, J i), v :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun r _ =>
          rationalLocalPhase_counting order he f p j.val r x) (by positivity)
      _ ≤ (Fintype.card (K → Bool) : ℝ)⁻¹ * ((Fintype.card (Σ i, J i) + 1) * v) := by
        simp only [sum_const, card_univ, nsmul_eq_mul]
        have : 0 ≤ v := by unfold v; positivity
        gcongr; linarith
      _ = ν := by unfold v ν; field_simp
  · have := allowance_pos b
    unfold accuracy ν; field_simp; ring

/-- Pointwise event expansion for the concrete sampler and rational local
tables. This is precisely the panel required by `joint_counting`. -/
theorem rational_panel (ho : order.Perm univ.toList) (he : 0 < ε)
    (f : ∀ i, J i → LocalScore A d) (hs : ∀ x i, |scores f x i| < half (b i))
    (event : (K → Bool) → Bool) :
    ∃ a : Tests b ε → ℂ, (∑ u, ‖a u‖) ≤ Fintype.card (Box b) ∧
      ∀ x, ‖(if event (answers (scores f x)) then (1 : ℂ) else 0) -
        ∑ u, a u * rationalTest order ε f u x‖ ≤ (ε : ℝ) / 4 := by
  let w := panelSampler b ε
  let δ := localAccuracy ε (Fintype.card (Box b)) (Fintype.card (Σ i, J i))
  let phase := fun (p : Box b) (j : Fin (volume p)) (x : Word A) =>
    ∏ r, phaseValue (rationalLocalPhase order (phasePrecision δ) f p j.val r x)
  let c := fun (p : Box b) (j : Fin (volume p)) =>
    (w p j : ℂ) * ∑ o, if event o then orderedWeight order p o j.val else 0
  have hp : 0 < (ε : ℝ) := by exact_mod_cast he
  have valid (p : Box b) := cyclic_valid (volume_pos p) (volume_bound p) (accuracy_pos hp b)
  have hw (p : Box b) (j) : 0 ≤ w p j := (valid p).1 j
  have hm (p : Box b) : ∑ j, w p j = 1 := (valid p).2.1
  have cz (p) (j : Fin (volume p)) (hz : w p j = 0) : c p j = 0 := by simp [c,hz]
  refine ⟨fun u => c u.1 u.2.val, ?_, fun x => ?_⟩
  · rw [sum_samples w (fun p j => ‖c p j‖) (by intros; simp [cz _ _ (by assumption)])]
    calc
      _ ≤ ∑ p, ∑ j, w p j := sum_le_sum fun p _ => sum_le_sum fun j _ => by
        unfold c
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw p j)]
        apply mul_le_of_le_one_right (hw p j)
        refine (norm_sum_le _ _).trans ?_
        calc
          _ ≤ ∑ _ : K → Bool, (Fintype.card (K → Bool) : ℝ)⁻¹ := sum_le_sum fun o _ => by
            split
            · exact orderedWeight_bound _ _ _ _
            · rw [norm_zero]; positivity
          _ = 1 := by simp
      _ = _ := by simp [hm]
  · let target := fun (p : Box b) o =>
      mix (uniform (volume p)) (fun j => packed (digits p o (scores f x)) j.val)
    let approx := fun (p : Box b) o =>
      mix (w p) (fun j => orderedWeight order p o j.val * phase p j x)
    have left : (if event (answers (scores f x)) then (1 : ℂ) else 0) =
        ∑ o, if event o then ∑ p, target p o else 0 := by
      unfold target
      simp_rw [← joint_identity _ _ (hs x)]
      rw [sum_eq_single (answers (scores f x))]
      · simp
      · intro o _ ne; simp [Ne.symm ne]
      · simp
    have right : (∑ u : Tests b ε, c u.1 u.2.val * rationalTest order ε f u x) =
        ∑ o, if event o then ∑ p, approx p o else 0 := by
      change (∑ u : Samples w, c u.1 u.2.val * phase u.1 u.2.val x) = _
      rw [sum_samples w (fun p j => c p j * phase p j x) (by intro p j hz; simp [cz p j hz])]
      trans ∑ p, ∑ o, if event o then approx p o else 0
      · refine sum_congr rfl fun p _ => ?_
        simp only [c, mul_sum, sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun o _ => ?_
        cases event o <;> simp [approx, mix, Complex.real_smul, mul_assoc]
      · rw [sum_comm]
        refine sum_congr rfl fun o _ => ?_
        cases event o <;> simp
    rw [left, right, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : K → Bool, ∑ _ : Box b, (ε : ℝ) /
          (4 * Fintype.card (K → Bool) * Fintype.card (Box b)) := sum_le_sum fun o _ => by
        split
        · rw [← sum_sub_distrib]
          exact norm_sum_le_of_le _ fun p _ => ordered_box_error ho he f p o x
        · rw [sub_self, norm_zero]; exact sum_nonneg fun _ _ => by positivity
      _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul]; field_simp

end
end ThresholdCounting
