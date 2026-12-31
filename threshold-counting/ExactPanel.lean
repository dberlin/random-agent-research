module

public import RationalPanel

@[expose] public section

namespace ThresholdCounting
noncomputable section
open Finset
open scoped Classical

variable {K I : Type} [Fintype K] [DecidableEq K] {A : I → Type} {J : K → Type}
    [∀ i, Fintype (J i)] {b : K → ℕ} {d : ℕ} {order : List K} {ε : ℝ}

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

/-- The unrounded product, on exactly the sampled slots used by `rationalTest`. -/
def exactPanelTest (order : List K) (f : ∀ i, J i → LocalScore A d)
    (u : Tests b ε) (x : Word A) :=
  ∏ r, orderedLocalPhase order f u.1 u.2.val.val r x

/-- Lemma 5: the same ordered panel works for every event and input word. -/
theorem exact_panel (ho : order.Perm univ.toList) (he : 0 < ε)
    (f : ∀ i, J i → LocalScore A d) (hs : ∀ x i, |scores f x i| < half (b i))
    (event : (K → Bool) → Bool) :
    ∃ a : Tests b ε → ℂ, (∑ u, ‖a u‖) ≤ Fintype.card (Box b) ∧
      ∀ x, ‖(if event (answers (scores f x)) then (1 : ℂ) else 0) -
        ∑ u, a u * exactPanelTest order f u x‖ ≤ ε / 8 := by
  let w := panelSampler b ε
  let phase := fun (p : Box b) (j : Fin (volume p)) (x : Word A) =>
    ∏ r, orderedLocalPhase order f p j.val r x
  let c := fun (p : Box b) (j : Fin (volume p)) =>
    (w p j : ℂ) * ∑ o, if event o then orderedWeight order p o j.val else 0
  have valid (p : Box b) := cyclic_valid (volume_pos p) (volume_bound p) (accuracy_pos he b)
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
    have right : (∑ u : Tests b ε, c u.1 u.2.val * exactPanelTest order f u x) =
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
    have box (p : Box b) (o : K → Bool) : ‖target p o - approx p o‖ ≤
        ε / (8 * Fintype.card (K → Bool) * Fintype.card (Box b)) := by
      obtain ⟨hper, hbud, hmean⟩ := ordered_invariants ho p o (scores f x)
      have hb := box_error (orderedDigits order p o (scores f x)) hper
        (valid p).1 (valid p).2.1 (accuracy_pos he b).le (valid p).2.2.1 hbud.le
        (fun j => orderedWeight order p o j.val) (fun j => phase p j x) (ν := 0)
        (fun j _ => by simp [phase, ordered_factorization ho])
      unfold target
      rw [← hmean]
      refine hb.trans_eq ?_
      have := allowance_pos b
      unfold accuracy
      field_simp
      ring
    rw [left, right, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : K → Bool, ∑ _ : Box b, (ε : ℝ) /
          (8 * Fintype.card (K → Bool) * Fintype.card (Box b)) := sum_le_sum fun o _ => by
        split
        · rw [← sum_sub_distrib]
          exact norm_sum_le_of_le _ fun p _ => box p o
        · rw [sub_self, norm_zero]; exact sum_nonneg fun _ _ => by positivity
      _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul]; field_simp

/-- Rounding the local phases preserves *any* Lemma 5 witness, with ε/4 error. -/
theorem exact_panel_round {η : ℚ} (he : 0 < η)
    (f : ∀ i, J i → LocalScore A d) (event : (K → Bool) → Bool)
    (a : Tests b η → ℂ) (ha : (∑ u, ‖a u‖) ≤ Fintype.card (Box b))
    (h : ∀ x, ‖(if event (answers (scores f x)) then (1 : ℂ) else 0) -
        ∑ u, a u * exactPanelTest order f u x‖ ≤ (η : ℝ) / 8) (x : Word A) :
    ‖(if event (answers (scores f x)) then (1 : ℂ) else 0) -
        ∑ u, a u * rationalTest order η f u x‖ ≤ (η : ℝ) / 4 := by
  have hp : 0 < (η : ℝ) := by exact_mod_cast he
  let v := (η : ℝ) / (8 * Fintype.card (Box b) * (Fintype.card (Σ i, J i) + 1))
  let δ := localAccuracy η (Fintype.card (Box b)) (Fintype.card (Σ i, J i))
  have point (u : Tests b η) : ‖exactPanelTest order f u x - rationalTest order η f u x‖ ≤
      (η : ℝ) / (8 * Fintype.card (Box b)) := by
    refine (product_error univ (fun r => orderedLocalPhase order f u.1 u.2.val.val r x)
      (fun r => phaseValue (rationalLocalPhase order (phasePrecision δ) f u.1 u.2.val.val r x))
      (fun _ => by simp [orderedLocalPhase]) (fun _ => (rationalTurn_spec _ _).1)).trans ?_
    calc
      _ ≤ ∑ _ : (Σ i, J i), v := sum_le_sum fun r _ =>
        rationalLocalPhase_counting order he f u.1 u.2.val.val r x
      _ ≤ (Fintype.card (Σ i, J i) + 1) * v := by
        simp only [sum_const, card_univ, nsmul_eq_mul]
        have : 0 ≤ v := by unfold v; positivity
        gcongr; linarith
      _ = _ := by unfold v; field_simp
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ u, a u * exactPanelTest order f u x) _).trans ?_
  rw [← sum_sub_distrib]
  refine (add_le_add (h x) (norm_sum_le _ _)).trans ?_
  calc
    _ ≤ (η : ℝ) / 8 + ∑ u, ‖a u‖ * ((η : ℝ) / (8 * Fintype.card (Box b))) := by
      apply add_le_add_right
      exact sum_le_sum fun u _ => by
        rw [← mul_sub, norm_mul]
        exact mul_le_mul_of_nonneg_left (point u) (norm_nonneg _)
    _ ≤ (η : ℝ) / 8 + Fintype.card (Box b) * ((η : ℝ) / (8 * Fintype.card (Box b))) := by
      rw [← sum_mul]
      gcongr
    _ = _ := by field_simp; ring

#print axioms exact_panel
#print axioms exact_panel_round

end
end ThresholdCounting
