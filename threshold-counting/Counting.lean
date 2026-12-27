module

public import Packing

@[expose] public section

namespace ThresholdCounting
noncomputable section
open Finset
open scoped Classical

variable {B Ω I : Type} [Fintype B] [Fintype Ω] [Fintype I] [DecidableEq I]
  {A : I → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
  {N : B → ℕ}

/-- Only frequencies actually sampled are passed to recursive compression. -/
abbrev Samples (w : ∀ b, Fin (N b) → ℝ) := Σ b, {j // w b j ≠ 0}

lemma sum_samples {M : Type} [AddCommMonoid M] (w : ∀ b, Fin (N b) → ℝ)
    (z : ∀ b, Fin (N b) → M) (zero : ∀ b j, w b j = 0 → z b j = 0) :
    (∑ p : Samples w, z p.1 p.2.val) = ∑ b, ∑ j, z b j := by
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun b _ => Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ (fun _ => rfl)
  intro j hj
  apply zero
  by_contra h
  exact hj ⟨⟨j,h⟩,rfl⟩

def Bias {n : ℕ} (w : Fin n → ℝ) (η : ℝ) : Prop :=
  ∀ k : ℕ, ‖mix w (fun t => turn ((k : ℝ) * t.val / n)) -
      mix (uniform n) (fun t => turn ((k : ℝ) * t.val / n))‖ ≤ η

lemma box_error {n : ℕ} (l : List Digit) (e : period l = n) {w : Fin n → ℝ}
    (hw : ∀ j, 0 ≤ w j) (h : ∑ j, w j = 1) {η Q ν : ℝ} (hη : 0 ≤ η)
    (bias : Bias w η) (hb : budget l ≤ Q) (a phase : Fin n → ℂ)
    (approx : ∀ j, w j ≠ 0 → ‖packed l j.val - a j * phase j‖ ≤ ν) :
    ‖mix (uniform n) (fun t => packed l t.val) - mix w (fun j => a j * phase j)‖ ≤ Q * η + ν := by
  subst n
  refine (norm_sub_le_norm_sub_add_norm_sub _ (mix w (fun j => packed l j.val)) _).trans
    (add_le_add ?_ ?_)
  · rw [norm_sub_rev]
    exact (packed_sampling l hw h hη bias).trans (mul_le_mul_of_nonneg_right hb hη)
  · unfold mix
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ j, w j * ν := sum_le_sum fun j _ => by
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw j)]
        by_cases hz : w j = 0
        · simp [hz]
        exact mul_le_mul_of_nonneg_left (approx j hz) (hw j)
      _ = ν := by rw [← sum_mul, h, one_mul]

omit [Fintype I] [DecidableEq I] [(i : I) → Fintype (A i)] in
omit [∀ i, Nonempty (A i)] in
lemma Factors.product {J : Type} [Fintype J] {d : ℕ} {f : J → Word A → ℂ}
    (hf : ∀ j, Factors A d (f j)) : Factors A d (fun x => ∏ j, f j x) := by
  have h := prod_induction (s := univ) f (Factors A d) (fun _ _ x y => x.mul y)
    Factors.one (fun j _ => hf j)
  simpa only [← Finset.prod_apply] using h

/-- Joint counting from full-box identities, single-digit twists, character
bias and rounded local products. Neither a sparse panel expansion nor its
accuracy, coefficient bound or empirical accuracy is a premise. -/
theorem packed_counting [Nonempty B] [Nonempty Ω] {d : ℕ}
    {μ : ∀ i, A i → ℝ} (hμ : ∀ i a, 0 ≤ μ i a) (mass : ∀ i, ∑ a, μ i a = 1)
    (answers : Word A → Ω) {ε Q : ℝ} (hε : 0 < ε) (hQ : 0 < Q)
    (w : ∀ b, Fin (N b) → ℝ) (hw : ∀ b j, 0 ≤ w b j) (h : ∀ b, ∑ j, w b j = 1)
    (bias : ∀ b, Bias (w b) (ε / (8 * Fintype.card Ω * Fintype.card B * Q)))
    {J : Type} [Fintype J] (exactPhase rounded : ∀ b, Fin (N b) → J → Word A → ℂ)
    (contract : ∀ b j r x, ‖exactPhase b j r x‖ ≤ 1)
    (locality : ∀ b j, w b j ≠ 0 → ∀ r, Factors A d (rounded b j r))
    (digits : B → Ω → Word A → List Digit)
    (size : ∀ b o x, period (digits b o x) = N b) (hb : ∀ b o x, budget (digits b o x) ≤ Q)
    (full : ∀ o x, (if answers x = o then (1 : ℂ) else 0) =
      ∑ b, mix (uniform (N b)) (fun j => packed (digits b o x) j.val))
    (a : ∀ b, Ω → Fin (N b) → ℂ) (ha : ∀ b o j, ‖a b o j‖ ≤ (Fintype.card Ω : ℝ)⁻¹)
    (factor : ∀ b o j x, packed (digits b o x) j.val = a b o j * ∏ r, exactPhase b j r x)
    (round : ∀ b j, w b j ≠ 0 → ∀ r x,
      ‖exactPhase b j r x - rounded b j r x‖ ≤ ε / (8 * Fintype.card B * (Fintype.card J + 1))) :
    (∃ D : Fin (trials I (Samples w) (ε / (4 * Fintype.card B))) → Word A, ∀ event : Ω → Bool,
      ‖mix (uniform _) (fun j => if event (answers (D j)) then 1 else 0) -
        mix (law μ) (fun x => if event (answers x) then 1 else 0)‖ ≤ 3 * ε / 4) ∧
    (ε ≤ 1 → ∀ M : ℝ, 1 ≤ M → (∀ i, (Fintype.card (A i) : ℝ) ≤ M) →
      (calls A (Samples w) (ε / (4 * Fintype.card B)) d : ℝ) ≤
        (64 * Fintype.card (Samples w) * (max 1 (Fintype.card I : ℝ)) ^ 2 * M *
          Fintype.card B / ε) ^ (9 * (2 ^ d - 1))) := by
  have hp : 0 < (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos
  have hk : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  have hn : Nonempty (Samples w) := by
    let b := Classical.arbitrary B
    by_contra he
    have ez : ∀ j, w b j = 0 := fun j => by by_contra ne; exact he ⟨⟨b,j,ne⟩⟩
    have t := h b
    simp [ez] at t
  constructor
  case right =>
    intro h1 M hm ha'
    have hb1 : 1 ≤ (Fintype.card B : ℝ) := by
      exact_mod_cast (show 1 ≤ Fintype.card B from Fintype.card_pos)
    have hr : ε / (4 * Fintype.card B) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    refine (calls_bound (U := Samples w) d (by positivity) hr hm ha').trans ?_
    apply le_of_eq
    congr 1
    field_simp
    ring
  let phase := fun b (j : Fin (N b)) (x : Word A) => ∏ r, rounded b j r x
  have rounding (b o) (j : Fin (N b)) (hj : w b j ≠ 0) (x : Word A) :
      ‖packed (digits b o x) j.val - a b o j * phase b j x‖ ≤ ε / (8 * Fintype.card Ω * Fintype.card B) := by
    rw [factor, ← mul_sub, norm_mul]
    let ν := ε / (8 * Fintype.card B * (Fintype.card J + 1))
    have hv : 0 ≤ ν := by unfold ν; positivity
    have e := product_error univ (fun r => exactPhase b j r x) (fun r => rounded b j r x)
      (fun r => contract b j r x) (fun r => (locality b j hj r).bound x)
    refine (mul_le_mul (ha b o j) e (norm_nonneg _) (by positivity)).trans ?_
    calc
      _ ≤ (Fintype.card Ω : ℝ)⁻¹ * ∑ _ : J, ν :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun r _ => round b j hj r x) (by positivity)
      _ ≤ (Fintype.card Ω : ℝ)⁻¹ * ((Fintype.card J + 1) * ν) := by
        simp only [sum_const, card_univ, nsmul_eq_mul]
        gcongr; linarith
      _ = _ := by unfold ν; field_simp
  refine joint_counting hμ mass hε hp (fun p : Samples w => phase p.1 p.2.val)
    (fun p => Factors.product (locality _ _ p.2.property)) answers ?_
  intro event
  let c := fun b (j : Fin (N b)) => (w b j : ℂ) * ∑ o, if event o then a b o j else 0
  have cz (b) (j : Fin (N b)) (hz : w b j = 0) : c b j = 0 := by simp [c,hz]
  refine ⟨fun p => c p.1 p.2.val, ?_, fun x => ?_⟩
  · rw [sum_samples w (fun b j => ‖c b j‖) (by intros; simp [cz _ _ (by assumption)])]
    calc
      _ ≤ ∑ b, ∑ j, w b j := sum_le_sum fun b _ => sum_le_sum fun j _ => by
        unfold c
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw b j)]
        apply mul_le_of_le_one_right (hw b j)
        refine (norm_sum_le _ _).trans ?_
        calc
          _ ≤ ∑ _ : Ω, (Fintype.card Ω : ℝ)⁻¹ := sum_le_sum fun o _ => by
            split
            · exact ha _ _ _
            · rw [norm_zero]; positivity
          _ = 1 := by simp
      _ = _ := by simp [h]
  · let target := fun b o => mix (uniform (N b)) (fun j => packed (digits b o x) j.val)
    let approx := fun b o => mix (w b) (fun j => a b o j * phase b j x)
    let η := ε / (8 * Fintype.card Ω * Fintype.card B * Q)
    let ν := ε / (8 * Fintype.card Ω * Fintype.card B)
    have e (b o) : ‖target b o - approx b o‖ ≤ Q * η + ν :=
      box_error _ (size b o x) (hw b) (h b) (by positivity) (bias b) (hb b o x)
        (a b o) (fun j => phase b j x) (fun j hj => rounding b o j hj x)
    have left : (if event (answers x) then (1 : ℂ) else 0) =
        ∑ o, if event o then ∑ b, target b o else 0 := by
      unfold target
      simp_rw [← full]
      rw [sum_eq_single (answers x)]
      · simp
      · intro o _ ne; simp [Ne.symm ne]
      · simp
    have right : (∑ p : Samples w, c p.1 p.2.val * phase p.1 p.2.val x) =
        ∑ o, if event o then ∑ b, approx b o else 0 := by
      rw [sum_samples w (fun b j => c b j * phase b j x) (by intro b j hz; simp [cz b j hz])]
      simp only [c, approx, mix, Complex.real_smul, sum_mul, mul_sum, ite_mul, zero_mul,
        mul_ite, mul_zero, mul_assoc]
      trans ∑ b, ∑ o, if event o then approx b o else 0
      · refine sum_congr rfl fun b _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun o _ => ?_
        cases event o <;> simp [approx, mix, Complex.real_smul]
      · rw [sum_comm]
        refine sum_congr rfl fun o _ => ?_
        cases event o <;> simp [approx, mix, Complex.real_smul]
    rw [left, right, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Ω, ∑ _ : B, (Q * η + ν) := sum_le_sum fun o _ => by
        split
        · rw [← sum_sub_distrib]; exact norm_sum_le_of_le _ fun b _ => e b o
        · rw [sub_self, norm_zero]; exact sum_nonneg fun _ _ => by unfold η ν; positivity
      _ = ε / 4 := by simp only [sum_const, card_univ, nsmul_eq_mul, η, ν]; field_simp; ring

end
end ThresholdCounting
