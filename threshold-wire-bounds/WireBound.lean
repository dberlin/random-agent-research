import WireFinite

/-! Wire lower bounds under the independent, ordered uniform prime-pair law. -/
noncomputable section
namespace Wire
open Finset Real Filter
open scoped Classical BigOperators Topology

lemma exp_dominates {r : ℝ} (hr : 0 < r) (c : ℝ) (q : ℕ) :
    ∀ᶠ b : ℕ in atTop, c*(b:ℝ)^q ≤ exp ((b:ℝ)^r) := by
  have h := (tendsto_exp_div_rpow_atTop ((q:ℝ)/r)).comp
    ((tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop)
  filter_upwards [h.eventually (eventually_ge_atTop c),eventually_ge_atTop 1] with b hb h1
  have bp : 0 < (b:ℝ) := Nat.cast_pos.mpr h1
  change c ≤ exp ((b:ℝ)^r) / ((b:ℝ)^r)^((q:ℝ)/r) at hb
  rw [← Real.rpow_mul bp.le,mul_div_cancel₀ _ hr.ne',Real.rpow_natCast] at hb
  exact (le_div_iff₀ (by positivity)).mp hb

lemma errors {b a t : ℝ} (hb : 1 ≤ b) (ha : 0 < a) (hab : a ≤ b) (ht : 2 ≤ t)
    (h : 1000*b^3 ≤ exp t) :
    2 * exp (-(t^2)/2) * b ≤ 1 ∧ (b*a/t^7)*err (2*b) t ≤ 1/16 ∧
    (b*a/t^7) * exp (-t) ≤ 1 := by
  have tp : 0 < t := by linarith
  have bp : 0 < b := by linarith
  have b2 : b ≤ b^2 := by nlinarith
  have b3 : b^2 ≤ b^3 := pow_le_pow_right₀ hb (by decide)
  have ht7 : 1 ≤ t^7 := one_le_pow₀ (by linarith)
  have hw : b*a/t^7 ≤ b^2 := (div_le_self (by positivity) ht7).trans
    (by rw [sq]; exact mul_le_mul_of_nonneg_left hab bp.le)
  have he : exp (-(t^2)/2) ≤ (exp t)⁻¹ := by rw [← exp_neg,exp_le_exp]; nlinarith
  refine ⟨?_,?_,?_⟩
  · have a := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)) bp.le
    apply a.trans; rw [mul_right_comm,← div_eq_mul_inv,div_le_one (exp_pos _)]; linarith
  · unfold err
    apply (mul_le_mul hw (mul_le_mul (show 2*b+1 ≤ 3*b by linarith)
      (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)) (by positivity) (by positivity))
      (by positivity) (by positivity)).trans
    rw [← mul_assoc,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    linarith
  · rw [exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)]; linarith

lemma strong_bound (d : ℕ) (δ η K : ℝ) (hd : 2 ≤ d) (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (hη : 0 < η) (hη' : η < 1/(D d : ℝ)) :
    ∀ᶠ b : ℕ in atTop, ∀ (C : Word (2*b) → Word b) (w : ℝ), DAG b (d-1) (Fin (2*b)) C w →
      w ≤ K * (b:ℝ)^(1+1/(D d:ℝ)-η) →
      prob b (succeeds δ C) ≤ 360 * (b:ℝ)^2 * exp (-(3*(b:ℝ)^(η/8))) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' hd
  let r := δ^2/16
  let F := max 1 (4/r^2)
  have rp : 0 < r := by unfold r; positivity
  have f1 : 1 ≤ F := le_max_left _ _
  have fp : 0 < F := by linarith
  have fr : 4 ≤ F*r^2 := (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
  have hD : (3:ℝ) ≤ (D (d+2):ℝ) := by
    unfold D; rw [Nat.add_sub_cancel]; exact_mod_cast den_ge d 0 1 0
  have dp : 0 < (D (d+2):ℝ) := by linarith
  have hr : 0 < η/8 := by linarith
  have ht := (tendsto_rpow_atTop hr).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 21,exp_dominates hr 1000 3,
    ht.eventually (eventually_ge_atTop (1000000*F*8^d)),ht.eventually (eventually_ge_atTop (F*(3+K)))]
    with b hb he h1 h2
  intro C w net hw
  let t := (b:ℝ)^(η/8)
  let a := (b:ℝ)^(1/(D (d+2):ℝ))
  have bp : 0 < (b:ℝ) := Nat.cast_pos.mpr (by omega)
  have b1 : 1 ≤ (b:ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
  change 1000000*F*8^d ≤ t at h1
  change F*(3+K) ≤ t at h2
  have tp : 0 < t := by unfold t; positivity
  have ap : 0 < a := by unfold a; positivity
  have ft : 1000000*F ≤ t := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))).trans h1
  have ht2 : 2 ≤ t := by linarith
  have at8 : t^8 ≤ a := by
    unfold t a; rw [← Real.rpow_mul_natCast bp.le]
    apply Real.rpow_le_rpow_of_exponent_le b1; push_cast; linarith
  have ab : a ≤ b := by
    apply le_trans _ (Real.rpow_one (b:ℝ)).le
    exact Real.rpow_le_rpow_of_exponent_le b1 ((div_le_one dp).mpr (by linarith))
  have ad : a^(D (d+2)) ≤ b := by
    unfold a; rw [← Real.rpow_mul_natCast bp.le,one_div,inv_mul_cancel₀ dp.ne',Real.rpow_one]
  have tf : 3*t*F ≤ b := by
    apply le_trans _ (at8.trans ab)
    apply le_trans _ (pow_le_pow_right₀ (show 1 ≤ t by linarith) (show 2 ≤ 8 by decide)); nlinarith
  obtain ⟨hq,herr,hw'⟩ := errors b1 ap ab ht2 he
  have eq : (b:ℝ)^(1+1/(D (d+2):ℝ)-η) = b*a/t^8 := by
    unfold a t; rw [Real.rpow_sub bp,Real.rpow_add bp,Real.rpow_one,← Real.rpow_mul_natCast bp.le]
    norm_num
  rw [eq] at hw
  have wire : F*(2*b+b+w) ≤ b*a/t^7 := by
    have e : (b:ℝ) ≤ b*a/t^8 := (le_div_iff₀ (by positivity)).mpr (mul_le_mul_of_nonneg_left at8 bp.le)
    have v := mul_le_mul_of_nonneg_right h2 (show 0 ≤ b*a/t^8 by positivity)
    rw [show t*(b*a/t^8) = b*a/t^7 by field_simp] at v
    linarith only [v,mul_le_mul_of_nonneg_left e fp.le,mul_le_mul_of_nonneg_left hw fp.le]
  exact finite_bound d δ r F a t w C hb hδ hδ' rfl f1 fr h1 tf at8 ad hq herr hw' wire net

/-- Theorem 1, for each fixed depth. `D` uses the simultaneous integer recurrence. -/
theorem threshold_wire_bound (d : ℕ) (δ η K : ℝ) (hd : 2 ≤ d) (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (hη : 0 < η) (hη' : η < 1/(D d : ℝ)) :
    ∀ᶠ b : ℕ in atTop, ∀ (C : Word (2*b) → Word b) (w : ℝ), DAG b (d-1) (Fin (2*b)) C w →
      w ≤ K * (b:ℝ)^(1+1/(D d:ℝ)-η) → prob b (succeeds δ C) ≤ exp (-((b:ℝ)^(η/8))) := by
  filter_upwards [strong_bound d δ η K hd hδ hδ' hη hη',
    exp_dominates (show 0 < η/8 by linarith) 360 2] with b h he
  intro C w net hw
  apply (h C w net hw).trans
  apply (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]; linarith [Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) b) (η/8)]

theorem depth_three (δ η K : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hη : 0 < η) (hη' : η < 1/7) :
    ∀ᶠ b : ℕ in atTop, ∀ (C : Word (2*b) → Word b) (w : ℝ), DAG b 2 (Fin (2*b)) C w →
      w ≤ K * (b:ℝ)^(8/7-η) → prob b (succeeds δ C) ≤ exp (-((b:ℝ)^(η/8))) := by
  rw [show (8:ℝ)/7 = 1 + 1/(D 3:ℝ) by norm_num [D,denominator]]
  exact threshold_wire_bound 3 δ η K (by decide) hδ hδ' hη (by norm_num [D,denominator]; exact hη')

theorem depth_two (δ η K : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hη : 0 < η) (hη' : η < 1/3) :
    ∀ᶠ b : ℕ in atTop, ∀ (C : Word (2*b) → Word b) (w : ℝ), DAG b 1 (Fin (2*b)) C w →
      w ≤ K * (b:ℝ)^(4/3-η) → prob b (succeeds δ C) ≤ exp (-((b:ℝ)^(η/8))) := by
  rw [show (4:ℝ)/3 = 1 + 1/(D 2:ℝ) by norm_num [D,denominator]]
  exact threshold_wire_bound 2 δ η K (by decide) hδ hδ' hη (by norm_num [D,denominator]; exact hη')

#print axioms threshold_wire_bound
#print axioms depth_three
#print axioms depth_two
end Wire
