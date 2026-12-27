module

public import Move

@[expose] public section
noncomputable section
namespace AllJump
open Finset JumpCharge SpectralThinning Move
open scoped BigOperators

variable {I F : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] {W : Cube I → F} {f : Finset I → Cube I → ℝ}
  {k : ℕ} {p q t a L : ℝ}

/-- Uniform control on every pinned cube. The event can depend on all the live signs. -/
structure Uniform (f : Finset I → Cube I → ℝ) (L : ℝ) : Prop where
  bounds : ∀ H x, 0 ≤ f H x ∧ f H x ≤ 1
  large : 1 ≤ L
  restricted : ∀ q : ℝ, 0 ≤ q → q ≤ 1 → ∀ G x,
    splitAvg G q (fun H => 𝔼 y, f H (overwrite x G y)) ≤ L * Real.sqrt q

theorem Uniform.outside_bound (hf : Uniform f L) (hw : Poly univ k W)
    (ht : 0 ≤ t) (ht' : (k : ℝ)*t ≤ 1/2) (hq : 0 ≤ q) (hq' : q ≤ 1) (G : Finset I) :
    splitAvg G q (fun H => 𝔼 x, ‖outside W t G x‖^2 * f H x) ≤
      L * Real.sqrt q * (4 * size W) := by
  have hl := zero_le_one.trans hf.large
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (outside_energy hw ht ht' G) (by positivity))
  have h (H : Finset I) : (𝔼 x, ‖outside W t G x‖^2 * f H x) =
      𝔼 x, ‖outside W t G x‖^2 * (𝔼 y, f H (overwrite x G y)) := by
    rw [← fresh G (fun x => ‖outside W t G x‖^2 * f H x)]
    simp only [outside_fixed, ← mul_expect]
  simp only [h]
  rw [split_ex, mul_expect]
  simp only [split_mul]
  apply expect_le_expect
  intro x _
  rw [mul_comm (L * Real.sqrt q)]
  exact mul_le_mul_of_nonneg_left (hf.restricted q hq hq' G x) (sq_nonneg _)

theorem Uniform.enlarge_bound (hf : Uniform f L) (hw : Poly univ k W)
    (ht : 0 ≤ t) (ht' : (k : ℝ)*t ≤ 1/2) (ht1 : t < 1)
    (h : 0 ≤ p) (h' : p ≤ 1) (ha : a = p+(1-p)*t) (ha' : a ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (he : a*q = p) :
    iid W p f ≤ 2 * (L * Real.sqrt q * (4 * size W)) + 2 * (k*p * size W) := by
  let g (G H : Finset I) := 𝔼 x, ‖outside W t G x‖^2 * f H x
  have step (H : Finset I) : (𝔼 x, ‖W x‖^2 * f H x) ≤
      2 * splitAvg univ t (fun B => g (H ∪ B) H) + 2 * (𝔼 x, ‖W x - outside W 0 H x‖^2) := by
    unfold g
    rw [split_ex, mul_expect, mul_expect, ← expect_add_distrib]
    apply expect_le_expect
    intro x _
    obtain ⟨h₀,h₁⟩ := hf.bounds H x
    simp_rw [mul_comm _ (f H x), split_mul]
    linarith only [mul_le_mul_of_nonneg_left (norm_pair (W x) (outside W 0 H x)) h₀,
      mul_le_mul_of_nonneg_left (outside_jensen W ht ht1 H x) h₀,
      mul_le_mul_of_nonneg_right h₁ (sq_nonneg ‖W x - outside W 0 H x‖)]
  refine (split_mono h h' (H := univ) fun H _ => step H).trans ?_
  rw [split_add, split_mul, split_mul, enlarge univ ha he g]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    (mul_le_mul_of_nonneg_left (outside_error hw h h') (by norm_num))
  have ha0 : 0 ≤ a := by rw [ha]; exact add_nonneg h (mul_nonneg (sub_nonneg.mpr h') ht)
  exact (split_mono ha0 ha' fun G _ => hf.outside_bound hw ht ht' hq hq' G).trans_eq
    (split_const _ _ _)

theorem Uniform.transfer (hf : Uniform f L) (hw : Poly univ k W) (h : 0 ≤ p) (h' : p ≤ 1) :
    iid W p f ≤ 18 * L * Real.sqrt (((k : ℝ)+1)*p) * size W := by
  let u := (k : ℝ)+1
  let r := Real.sqrt (u*p)
  have hu : 1 ≤ u := by unfold u; simp
  have hu0 : 0 < u := by linarith
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = u*p := Real.sq_sqrt (by positivity)
  have hs := size_nonneg W
  change _ ≤ 18 * L * r * size W
  by_cases hr' : 1 ≤ r
  · exact (iid_one W h h' (fun H x => (hf.bounds H x).2)).trans
      (le_mul_of_one_le_left hs (one_le_mul_of_one_le_of_one_le (by linarith [hf.large]) hr'))
  let t := 1/(2*u)
  have ht : 0 < t := by unfold t; positivity
  have het : 2*u*t = 1 := by unfold t; field_simp
  have ht1 : t < 1 := by nlinarith
  have hkt : (k : ℝ)*t ≤ 1/2 := by unfold u at het; nlinarith
  let a := p+(1-p)*t
  have hat : t ≤ a := by unfold a; nlinarith
  have ha : 0 < a := ht.trans_le hat
  have ha' : a ≤ 1 := by unfold a; nlinarith
  have hq : p/a ≤ 1 := (div_le_iff₀ ha).mpr (by unfold a; nlinarith)
  have hq' : p/a ≤ 2*u*p := (div_le_iff₀ ha).mpr (by
    nlinarith only [mul_le_mul_of_nonneg_left hat (show 0 ≤ 2*u*p by positivity),
      congrArg (· * p) het])
  have hrq : Real.sqrt (p/a) ≤ 2*r := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hkr : (k : ℝ)*p ≤ r := by unfold u at hr2; nlinarith
  refine (hf.enlarge_bound hw ht.le hkt ht1 h h' (a := a) rfl ha' (by positivity) hq
    (mul_div_cancel₀ _ ha.ne')).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hrq (mul_nonneg (zero_le_one.trans hf.large) hs),
    mul_le_mul_of_nonneg_right hkr hs, mul_le_mul_of_nonneg_right hf.large (mul_nonneg hr hs)]

end AllJump
#check AllJump.Uniform.transfer
#print axioms AllJump.Uniform.transfer
