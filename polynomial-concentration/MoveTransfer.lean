module

public import MoveFiber
public import MoveWeight

@[expose] public section
noncomputable section
namespace Move
open Finset JumpCharge SpectralThinning TransportPin
open scoped BigOperators

variable {I E F : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {P : Cube I → E} {W : Cube I → F} {f : Finset I → Cube I → ℝ}
  {v p t q a : ℝ} {d k : ℕ}

def size (W : Cube I → F) : ℝ := 𝔼 x, ‖W x‖^2

omit [InnerProductSpace ℝ F] in
theorem size_nonneg (W : Cube I → F) : 0 ≤ size W := expect_nonneg fun _ _ => sq_nonneg _

def iid (W : Cube I → F) (p : ℝ) (f : Finset I → Cube I → ℝ) :=
  splitAvg univ p (fun H => 𝔼 x, ‖W x‖^2 * f H x)

def C : ℝ := 2000 * factor 192 32

theorem C_one : 1 ≤ C := by unfold C factor; linarith [Real.sqrt_nonneg (2*(4+192)*32)]

theorem C_pos : 0 < C := lt_of_lt_of_le zero_lt_one C_one

theorem degree_one (hd : 1 ≤ d) : (1 : ℝ) ≤ C * (d : ℝ)^2 := by
  have h : (1 : ℝ) ≤ d := by exact_mod_cast hd
  exact one_le_mul_of_one_le_of_one_le C_one (one_le_pow₀ h)

theorem Paid.weighted (hf : Paid P v f) (hp : Poly univ d P) (hd : 1 ≤ d) (hv : 1 ≤ v)
    (hw : Poly univ k W) (ht : 0 ≤ t) (ht' : (k : ℝ)*t ≤ 1/2)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (G : Finset I) :
    splitAvg G q (fun H => 𝔼 x, ‖outside W t G x‖^2 * f H x) ≤
      120 * factor 192 32 * (d : ℝ)^2 * Real.sqrt (q*v) * (4 * size W) := by
  let b := 120 * factor 192 32 * (d : ℝ)^2 * Real.sqrt (q*v)
  have hb : 0 ≤ b := by unfold b factor; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (outside_energy hw ht ht' G) hb)
  have h (H : Finset I) : (𝔼 x, ‖outside W t G x‖^2 * f H x) =
      𝔼 x, ‖outside W t G x‖^2 * (𝔼 y, f H (overwrite x G y)) := by
    rw [← fresh G (fun x => ‖outside W t G x‖^2 * f H x)]
    simp only [outside_fixed, ← mul_expect]
  simp only [h]
  rw [split_ex, mul_expect]
  simp only [split_mul]
  apply expect_le_expect
  intro x _
  rw [mul_comm b]
  exact mul_le_mul_of_nonneg_left (hf.restricted hp hd hv hq hq' G x) (sq_nonneg _)

theorem Paid.enlarged (hf : Paid P v f) (hp : Poly univ d P) (hd : 1 ≤ d) (hv : 1 ≤ v)
    (hw : Poly univ k W) (ht : 0 ≤ t) (ht' : (k : ℝ)*t ≤ 1/2) (ht1 : t < 1)
    (h : 0 ≤ p) (h' : p ≤ 1) (ha : a = p+(1-p)*t) (ha' : a ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (he : a*q = p) :
    iid W p f ≤ 2 * (120 * factor 192 32 * (d : ℝ)^2 * Real.sqrt (q*v) * (4 * size W)) +
      2 * (k*p * size W) := by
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
  exact (split_mono ha0 ha' fun G _ => hf.weighted hp hd hv hw ht ht' hq hq' G).trans_eq
    (split_const _ _ _)

omit [InnerProductSpace ℝ F] in
theorem iid_one (W : Cube I → F) (h : 0 ≤ p) (h' : p ≤ 1) (hf : ∀ H x, f H x ≤ 1) :
    iid W p f ≤ size W := by
  have hu (H : Finset I) : (𝔼 x, ‖W x‖^2 * f H x) ≤ size W :=
    expect_le_expect fun x _ => mul_le_of_le_one_right (sq_nonneg _) (hf H x)
  exact (split_mono h h' (H := univ) fun H _ => hu H).trans_eq (split_const _ _ _)

theorem Paid.transfer (hf : Paid P v f) (hp : Poly univ d P) (hd : 1 ≤ d) (hv : 1 ≤ v)
    (hw : Poly univ k W) (h : 0 ≤ p) (h' : p ≤ 1) :
    iid W p f ≤ C * (d : ℝ)^2 * Real.sqrt (((k : ℝ)+1)*p*v) * size W := by
  let u := (k : ℝ)+1
  let r := Real.sqrt (u*p*v)
  have hu : 1 ≤ u := by unfold u; simp
  have hu0 : 0 < u := by linarith
  have hv0 : 0 ≤ v := by linarith
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = u*p*v := Real.sq_sqrt (by positivity)
  have hs := size_nonneg W
  change _ ≤ C * (d : ℝ)^2 * r * size W
  by_cases hr' : 1 ≤ r
  · exact (iid_one W h h' (fun H x => (hf.bounds H x).2)).trans
      (le_mul_of_one_le_left hs (one_le_mul_of_one_le_of_one_le (degree_one hd) hr'))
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
  have hrq : Real.sqrt (p/a*v) ≤ 2*r := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [mul_le_mul_of_nonneg_right hq' hv0]⟩
  have hkr : (k : ℝ)*p ≤ r := by
    have h₁ : (k : ℝ)*p ≤ u*p := by unfold u; linarith
    nlinarith [mul_le_mul_of_nonneg_left hv (show 0 ≤ u*p by positivity)]
  refine (hf.enlarged hp hd hv hw ht.le hkt ht1 h h' (a := a) rfl ha' (by positivity) hq
    (mul_div_cancel₀ _ ha.ne')).trans ?_
  have hb : 1 ≤ factor 192 32 * (d : ℝ)^2 := one_le_mul_of_one_le_of_one_le
    (by unfold factor; linarith [Real.sqrt_nonneg (2*(4+192)*32)])
    (one_le_pow₀ (by exact_mod_cast hd))
  have hb0 := zero_le_one.trans hb
  unfold C
  linarith only [mul_le_mul_of_nonneg_right hrq (mul_nonneg hb0 hs),
    mul_le_mul_of_nonneg_right hkr hs, mul_le_mul_of_nonneg_right hb (mul_nonneg hr hs),
    mul_nonneg hr hs]

end Move
#print axioms Move.Paid.transfer
