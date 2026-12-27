module

public import MixedNormal
public import FiniteCounting

@[expose] public section

/-!
# The Lemma 5 panel for mixed scores, with an explicit comparison order, without rounding

Paper, Theorem 6: "Lemma 5 gives `H` tests with uniform event error `ε/8` and coefficient sum at
most `P`. At a sampled tuple of integer frequencies `r_i` the test is
`∏_{i,j} e(r_i T_ij(x)/2^{b_i}) · ∏_a exp(iπ u_a χ_a(x))`, `u_a = 2 Σ_i r_i c_ia / 2^{b_i}`."

`opanelTest order f mask c p t` is this test at the packed index `t` of box `p`, where the
packed index is decoded into the per-comparison slots along the explicit list `order` of the
comparisons (so that the algorithm is explicit; `ParityScope.panelTest` uses `univ.toList`).
The packed digit product in that order equals the scalar weight times the test value exactly
(`opacked_value`); its uniform mean does not depend on the order (`ordered_mean`). Hence the
panel error is only the sampler bias (`omixed_panel`).
-/

namespace ThresholdCounting.Mixed
noncomputable section
open Finset ParityScope
open scoped Classical

variable {I M K : Type} [Fintype M] [Fintype K] [DecidableEq K] {b : K → ℕ} {d : ℕ}
    {L : K → Type} [∀ i, Fintype (L i)]

/-- Digits in the order `order`. -/
def oDigits (order : List K) (p : Box b) (o : K → Bool) (s : K → ℤ) :=
  order.map fun i => thresholdDigit (p i) (o i) (s i)

/-- The scalar weight of the packed index `t`, slots decoded along `order`. -/
def oWeight (order : List K) (p : Box b) (o : K → Bool) (t : ℕ) :=
  ∏ i, scalar (p i) (o i) (slot p order t i)

lemma oWeight_bound (order : List K) (p : Box b) (o : K → Bool) (t : ℕ) :
    ‖oWeight order p o t‖ ≤ (Fintype.card (K → Bool) : ℝ)⁻¹ := by
  rw [oWeight, norm_prod]
  calc
    _ ≤ ∏ _ : K, (1/2 : ℝ) := prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ =>
      scalar_bound _ _ _ (slot_bound p _ _ i)
    _ = _ := by simp

omit [DecidableEq K] in
lemma ordered_mean {order : List K} (ho : order.Perm univ.toList)
    (p : Box b) (o : K → Bool) (s : K → ℤ) :
    period (oDigits order p o s) = volume p ∧
    budget (oDigits order p o s) = allowance b ∧
    mix (uniform (volume p)) (fun j => packed (oDigits order p o s) j.val) =
      mix (uniform (volume p)) (fun j => packed (digits p o s) j.val) := by
  have hp : (oDigits order p o s).Perm (digits p o s) :=
    ho.map (fun i => thresholdDigit (p i) (o i) (s i))
  have ep (l : List Digit) : period l = (l.map Digit.m).prod := by
    induction l <;> simp_all only [period, List.map_nil, List.prod_nil, List.map_cons, List.prod_cons]
  have eb (l : List Digit) : budget l = (l.map Digit.budget).prod := by
    induction l <;> simp_all only [budget, List.map_nil, List.prod_nil, List.map_cons, List.prod_cons]
  have hv : period (oDigits order p o s) = volume p := by
    rw [ep, (hp.map _).prod_eq, ← ep, digit_period]
  refine ⟨hv, ?_, ?_⟩
  · rw [eb, (hp.map _).prod_eq, ← eb, digit_budget]
  · conv_lhs => rw [← hv, packed_mean]
    conv_rhs => rw [← digit_period p o s, packed_mean]
    exact (hp.map _).prod_eq

variable (f : ∀ i, L i → LocalScore (fun _ : I => Bool) d) (mask : M → Finset I) (c : K → M → ℤ)

/-- The mixed test at packed index `t` of box `p`, slots decoded along `order`. -/
def opanelTest (order : List K) (p : Box b) (t : ℕ) : Test I (Σ i, L i) M :=
  let r := fun i => rationalFreq (p i) (slot p order t i)
  ⟨fun j => ⟨(f j.1 j.2).scope, fun x => r j.1 * (f j.1 j.2).value x,
    fun x y h => by rw [(f j.1 j.2).localValue x y h]⟩,
   fun a => ⟨mask a, 2 * ∑ i, r i * c i a⟩⟩

theorem opacked_value {order : List K} (ho : order.Perm univ.toList) (p : Box b) (o : K → Bool)
    (t : ℕ) (x : Bits I) :
    packed (oDigits order p o (mixedScore f mask c x)) t =
      oWeight order p o t * (opanelTest f mask c order p t).value x := by
  rw [oDigits, packed_slots _ _ _ _ (ho.nodup_iff.mpr (nodup_toList _)),
    (ho.map _).prod_eq, prod_map_toList, oWeight]
  change (∏ i, scalar (p i) (o i) (slot p order t i) *
    turn (freq (p i) (slot p order t i) * mixedScore f mask c x i)) = _
  rw [prod_mul_distrib, Test.value, ← turn_sum]
  congr 2
  simp only [Test.angle, opanelTest, Rotation.angle, Fintype.sum_sigma, mixedScore, scores,
    Rat.cast_add, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_intCast,
    rationalFreq_cast, Int.cast_add, Int.cast_sum, Int.cast_mul, mul_add,
    mul_sum, sum_add_distrib]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [← mul_sum, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), sum_mul]
  simp only [mul_assoc]

/-- **Mixed panel.** For every event of the answers there are coefficients on the sampled tests,
of total size at most `|Box b|`, whose combination of the exact test phases is uniformly within
`ε/8` of the event indicator. -/
theorem omixed_panel {order : List K} (ho : order.Perm univ.toList) {ε : ℝ} (he : 0 < ε)
    (hs : ∀ x i, |mixedScore f mask c x i| < half (b i)) (event : (K → Bool) → Bool) :
    ∃ a : Tests b ε → ℂ, (∑ u, ‖a u‖) ≤ Fintype.card (Box b) ∧
      ∀ x, ‖(if event (answers (mixedScore f mask c x)) then (1 : ℂ) else 0) -
        ∑ u, a u * (opanelTest f mask c order u.1 u.2.val).value x‖ ≤ ε / 8 := by
  let w := panelSampler b ε
  let phase := fun (p : Box b) (j : Fin (volume p)) (x : Bits I) =>
    (opanelTest f mask c order p j.val).value x
  let cf := fun (p : Box b) (j : Fin (volume p)) =>
    (w p j : ℂ) * ∑ o, if event o then oWeight order p o j.val else 0
  have valid (p : Box b) := cyclic_valid (volume_pos p) (volume_bound p) (accuracy_pos he b)
  have hw (p : Box b) (j) : 0 ≤ w p j := (valid p).1 j
  have hm (p : Box b) : ∑ j, w p j = 1 := (valid p).2.1
  have cz (p) (j : Fin (volume p)) (hz : w p j = 0) : cf p j = 0 := by simp [cf, hz]
  refine ⟨fun u => cf u.1 u.2.val, ?_, fun x => ?_⟩
  · rw [sum_samples w (fun p j => ‖cf p j‖) (by intros; simp [cz _ _ (by assumption)])]
    calc
      _ ≤ ∑ p, ∑ j, w p j := sum_le_sum fun p _ => sum_le_sum fun j _ => by
        unfold cf
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw p j)]
        apply mul_le_of_le_one_right (hw p j)
        refine (norm_sum_le _ _).trans ?_
        calc
          _ ≤ ∑ _ : K → Bool, (Fintype.card (K → Bool) : ℝ)⁻¹ := sum_le_sum fun o _ => by
            split
            · exact oWeight_bound _ _ _ _
            · rw [norm_zero]; positivity
          _ = 1 := by simp
      _ = _ := by simp [hm]
  · let target := fun (p : Box b) o =>
      mix (uniform (volume p)) (fun j => packed (digits p o (mixedScore f mask c x)) j.val)
    let approx := fun (p : Box b) o =>
      mix (w p) (fun j => oWeight order p o j.val * phase p j x)
    have left : (if event (answers (mixedScore f mask c x)) then (1 : ℂ) else 0) =
        ∑ o, if event o then ∑ p, target p o else 0 := by
      unfold target
      simp_rw [← joint_identity _ _ (hs x)]
      rw [sum_eq_single (answers (mixedScore f mask c x))]
      · simp
      · intro o _ ne; simp [Ne.symm ne]
      · simp
    have right : (∑ u : Tests b ε, cf u.1 u.2.val *
        (opanelTest f mask c order u.1 u.2.val).value x) =
        ∑ o, if event o then ∑ p, approx p o else 0 := by
      change (∑ u : Samples w, cf u.1 u.2.val * phase u.1 u.2.val x) = _
      rw [sum_samples w (fun p j => cf p j * phase p j x) (by intro p j hz; simp [cz p j hz])]
      trans ∑ p, ∑ o, if event o then approx p o else 0
      · refine sum_congr rfl fun p _ => ?_
        simp only [cf, mul_sum, sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun o _ => ?_
        cases event o <;> simp [approx, mix, Complex.real_smul, mul_assoc]
      · rw [sum_comm]
        refine sum_congr rfl fun o _ => ?_
        cases event o <;> simp
    have box (p : Box b) (o : K → Bool) : ‖target p o - approx p o‖ ≤
        ε / (8 * Fintype.card (K → Bool) * Fintype.card (Box b)) := by
      obtain ⟨hper, hbud, hmean⟩ := ordered_mean ho p o (mixedScore f mask c x)
      have hb := box_error (oDigits order p o (mixedScore f mask c x)) hper
        (valid p).1 (valid p).2.1 (accuracy_pos he b).le (valid p).2.2.1 hbud.le
        (fun j => oWeight order p o j.val) (fun j => phase p j x) (ν := 0)
        (fun j _ => by simp [phase, opacked_value f mask c ho])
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
      _ ≤ ∑ _ : K → Bool, ∑ _ : Box b, ε /
          (8 * Fintype.card (K → Bool) * Fintype.card (Box b)) := sum_le_sum fun o _ => by
        split
        · rw [← sum_sub_distrib]
          exact norm_sum_le_of_le _ fun p _ => box p o
        · rw [sub_self, norm_zero]; exact sum_nonneg fun _ _ => by positivity
      _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul]; field_simp

omit [Fintype K] in
lemma freq_num' {b : ℕ} (p : Block b) (j : ℕ) :
    ∃ z : ℤ, rationalFreq p j = (z : ℚ) / (2 * half b) := by
  cases p with
  | none => exact ⟨0, by simp [rationalFreq]⟩
  | some p =>
    refine ⟨(if p.1 then 1 else -1) * (2 * ((start p.2.val : ℤ) + j) + 1), ?_⟩
    cases h : p.1 <;> simp [rationalFreq, h]
    ring

omit [Fintype M] [∀ i, Fintype (L i)] in
theorem opanel_grid (order : List K) (p : Box b) (t : ℕ) (a : M) (q : ℕ)
    (hg : ∀ i, Grid q (2 * (c i a : ℚ) / (2 * half (b i)))) :
    Grid q ((opanelTest f mask c order p t).rot a).u := by
  choose n hn using hg
  choose z hz using fun i => freq_num' (p i) (slot p order t i)
  refine ⟨∑ i, z i * n i, ?_⟩
  simp only [opanelTest, mul_sum, Int.cast_sum, Int.cast_mul]
  apply sum_congr rfl
  intro i _
  rw [hz, ← hn]
  ring

end
end ThresholdCounting.Mixed
