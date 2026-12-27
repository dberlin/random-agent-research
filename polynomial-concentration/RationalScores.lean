module

public import RationalWalsh
public import TransportPin

@[expose] public section
noncomputable section
namespace RationalScores
open Finset Function JumpCharge SignedPairing TransportPin SpectralThinning
open RationalWalsh (Degree)
open scoped BigOperators RealInnerProductSpace

variable {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X : I → Type*} {d e : ℕ}

private theorem ip {f g : (∀ i, X i) → E} (h : Degree d f) (k : Degree e g) :
    Degree (d+e) (fun x => ⟪f x, g x⟫) := by
  induction h with
  | add _ _ ih ig => simp only [inner_add_left]; exact .add ih ig
  | localize S hs hf =>
    induction k with
    | add _ _ ih ig => simp only [inner_add_right]; exact .add ih ig
    | localize T ht hg =>
      classical
      apply Degree.localize (S ∪ T) ((card_union_le ..).trans (Nat.add_le_add hs ht))
      intro x y he
      rw [hf x y (fun i hi => he i (mem_union_left _ hi)), hg x y (fun i hi => he i (mem_union_right _ hi))]

omit [InnerProductSpace ℝ E] in
theorem mono {f : (∀ i, X i) → E} (h : Degree d f) (he : d ≤ e) : Degree e f := by
  induction h with
  | localize S hs hf => exact .localize S (hs.trans he) hf
  | add _ _ ih ig => exact .add ih ig

variable [Fintype I] [DecidableEq I] {P : Cube I → E}

omit [DecidableEq I] in
private theorem at_fill (hP : Poly univ d P) (z : Cube I) : Degree d (fun x => P (fill x z)) := by
  induction hP with
  | add _ _ ih ig => exact .add ih ig
  | term S _ hs c =>
    apply Degree.localize S hs
    intro x y he
    apply congrArg (· • c)
    exact prod_congr rfl fun i hi => congrArg
      (fun s : Option Bool => if s.getD (z i) then (-1 : ℝ) else 1) (he i hi)

theorem mass_degree (hP : Poly univ d P) : Degree (d+d) (SignedPairing.mass P) := by
  have he : SignedPairing.mass P = (fun x => (Fintype.card (Cube I) : ℝ)⁻¹ •
      ∑ z, ⟪P (fill x z), P (fill x z)⟫) := by
    funext x
    simp only [SignedPairing.mass, Fintype.expect_eq_sum_div_card, div_eq_inv_mul,
      smul_eq_mul, real_inner_self_eq_norm_sq]
  rw [he]
  exact (Degree.sum _ (f := fun z x => ⟪P (fill x z), P (fill x z)⟫)
    (fun z _ => ip (at_fill hP z) (at_fill hP z))).scale _

theorem spectrum_degree (hP : Poly univ d P) (S : Finset I) : Degree d (fun x => spectrum P x S) := by
  exact (Degree.sum univ (f := fun z x => walsh S z • P (fill x z))
    (fun z _ => (at_fill hP z).scale _)).scale (Fintype.card (Cube I) : ℝ)⁻¹

def numerator (P : Cube I → E) (k : ℕ → ℝ) (x : State I) :=
  raw univ (SpectralThinning.energy (spectrum P x)) k

theorem numerator_degree (hP : Poly univ d P) (k : ℕ → ℝ) : Degree (d+d) (numerator P k) := by
  unfold numerator raw
  apply Degree.sum
  intro S _
  have h := spectrum_degree hP S
  simpa only [real_inner_self_eq_norm_sq, smul_eq_mul, SpectralThinning.energy, mul_comm] using
    (ip h h).scale (k S.card)

omit [InnerProductSpace ℝ E] in
theorem mass_pos (P : Cube I → E) (x : State I) : 0 ≤ SignedPairing.mass P x :=
  expect_nonneg fun _ _ => sq_nonneg _

theorem numerator_zero (hP : Poly univ d P) (k : ℕ → ℝ) (x : State I)
    (hx : SignedPairing.mass P x = 0) : numerator P k x = 0 :=
  raw_zero (m := SpectralThinning.energy (spectrum P x)) (fun _ => sq_nonneg _)
    ((spectrum_mass hP x).trans hx) k

omit [InnerProductSpace ℝ E] in
private theorem pinned_zero (P : Cube I → E) (x : State I) (hx : SignedPairing.mass P x = 0)
    (i : I) (hi : x i = none) (s : Bool) : SignedPairing.mass P (update x i (some s)) = 0 := by
  unfold SignedPairing.mass at hx ⊢
  rw [Fintype.expect_eq_sum_div_card, div_eq_zero_iff] at hx
  have he := (sum_eq_zero_iff_of_nonneg (f := fun z => ‖P (fill x z)‖ ^ 2)
    (s := univ) (fun _ _ => sq_nonneg _)).mp (hx.resolve_right (by positivity))
  have hfill (z : Cube I) : fill (update x i (some s)) z = fill x (update z i s) := by
    funext j
    by_cases h : j = i
    · subst j; simp [fill, hi]
    · simp [fill, h]
  simp only [hfill, he _ (mem_univ _), expect_const univ_nonempty]

omit [Fintype I] in
private theorem pin_degree {g : Test I} (hg : Degree d g) (i : I) (s : Option Bool) :
    Degree d (fun x => g (update x i s)) := by
  let v (j : I) (u : Option Bool) := if j = i then s else u
  have he (x : State I) : update x i s = fun j => v j (x j) := by
    funext j
    by_cases h : j = i <;> simp [v, h]
  simp only [he]
  exact hg.comp v

/-- The additional site indicator costs at most one extra degree. -/
theorem bias_degree (hP : Poly univ d P) (i : I) :
    Degree (d+d+1) (fun x => SignedPairing.mass P x * bias P i x) := by
  let m := SignedPairing.mass P
  have h := mass_degree hP
  have hv : Degree (d+d) (contrast i m) := by
    have ht := pin_degree h i (some true)
    have hf := pin_degree h i (some false)
    unfold contrast
    simpa only [m, smul_eq_mul, neg_one_mul, sub_eq_add_neg, div_eq_inv_mul]
      using (ht.add (hf.scale (-1))).scale (2 : ℝ)⁻¹
  let live : Test I := fun x => if x i = none then 1 else 0
  have hl : Degree 1 live := by
    apply Degree.localize {i} (by simp)
    intro x y he; simp only [live, he i (mem_singleton_self i)]
  have he : (fun x => SignedPairing.mass P x * bias P i x) = fun x => contrast i m x • live x := by
    funext x
    by_cases hi : x i = none
    · by_cases hx : SignedPairing.mass P x = 0
      · simp [bias, live, hi, hx, contrast, m, pinned_zero P x hx i hi]
      · simp [bias, live, hi, m, mul_div_cancel₀ _ hx]
    · simp [bias, hi, live]
  rw [he]
  exact hv.mulVec hl

theorem first_degree (hP : Poly univ d P) (k : ℕ → ℝ) :
    Degree (d+d) (fun x => SignedPairing.mass P x * test P k x) := by
  have he : (fun x => SignedPairing.mass P x * test P k x) = numerator P k := by
    funext x
    change SignedPairing.mass P x * (numerator P k x / SignedPairing.mass P x) = _
    by_cases hx : SignedPairing.mass P x = 0
    · rw [hx, zero_mul, numerator_zero hP k x hx]
    exact mul_div_cancel₀ _ hx
  rw [he]
  exact numerator_degree hP k

theorem gen_pos {v : ℝ} (hv : 0 ≤ v) (P : Cube I → E) (x : State I) :
    0 ≤ numerator P (gen v) x :=
  sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _)
    (sub_nonneg.mpr (one_le_pow₀ (by linarith : 1 ≤ 1+v)))

theorem smooth_degree (hP : Poly univ d P) {v : ℝ} (hv : 0 ≤ v) :
    Degree (d+d) (fun x => (SignedPairing.mass P x + numerator P (gen v) x) * smoothed P v x) := by
  have he : (fun x => (SignedPairing.mass P x + numerator P (gen v) x) * smoothed P v x) =
      numerator P (gen v) := by
    funext x
    change (SignedPairing.mass P x + numerator P (gen v) x) *
      smooth (numerator P (gen v) x / SignedPairing.mass P x) = _
    rcases (mass_pos P x).eq_or_lt with hx | hx
    · rw [← hx, numerator_zero hP _ x hx.symm, add_zero, zero_mul]
    have hp := add_pos_of_pos_of_nonneg hx (gen_pos hv P x)
    rw [smooth, one_add_div hx.ne', div_div_div_cancel_right₀ hx.ne', mul_div_cancel₀ _ hp.ne']
  rw [he]
  exact numerator_degree hP _

end RationalScores
