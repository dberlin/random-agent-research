module

public import AngularFamilyPositive
public import AngularFamilyNegative
public import AngularFamilySupport
public import AngularRootMiddle
import all AngularRootCorrection

/-! Assembly on the entire initial parameter interval at dimension 46.
The two tail proofs own the cuts. Middle tests use the moving axis of the
actual parameter, not the axis of the point calibration at 6.5. -/

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Family46
open AngularBands Exterior Real Set BernsteinCone
open Exterior.C16.Cone (diffAt)

variable {K t T x : ℝ}
local notation "I" => Icc (0:ℝ) 1
local notation "A" => Icc (6:ℝ) 7
local notation "J" => Icc (-3.5:ℝ) 3.5
local notation "P" => family.data 46

/-- Only noncoincident, feasible middle points need to be certified. -/
def Middle (K : ℝ) : Prop :=
  ∀ T ∈ I, ∀ x ∈ Ioo (-3.5:ℝ) 3.5,
    T ≤ √K*x/46 + √((1-K/46)*(1-x^2/46)) → T ≤ 1-(√K-x)^2/(2*46) →
    x ≠ axis 46 K T →
    0 ≤ (P K).D 46 K T x ∧
    K * angularN 46 x ^ 2 ≤ 500 * (P K).weight 46 K 0.75 x * (P K).D 46 K T x ∧
    (P K).E 46 K T x ^ 2 ≤ (18/100) * (P K).weight 46 K 0.75 x * (P K).D 46 K T x

theorem Middle.cones (hm : Middle K) (hk : K ∈ A) (hb : (P K).Budgets 46 K) :
    (P K).Cones .initial 46 K 0.75 := by
  intro T ht x hx hf hg hne
  simp only [Nat.cast_ofNat] at hx hf hg
  rcases le_or_gt x (-3.5) with h|h
  · have hx' : x ∈ SignedTangent.band 46 :=
      abs_lt.mp ((lt_sqrt (abs_nonneg _)).mpr (by rw [sq_abs]; exact hx))
    exact negative_cones hk (by norm_num : (0.55:ℝ) ≤ 0.75) hb ht hx' h hf
  rcases le_or_gt 3.5 x with h'|h'
  · exact positive_sound hk hb ht hx h'
  exact hm T ht x ⟨h,h'⟩ hf hg hne

/-- The same fixed scalar minorant as for the pointwise cone. Its
positivity on the negative side will follow from the checked controls. -/
theorem minorant_le (hk : K ∈ A) (hx : x ∈ J) (hp : 0 ≤ minorant x) :
    minorant x ≤ (P K).weight 46 K 0.75 x := by
  have h : x ∈ SignedTangent.band 46 := abs_lt.mp (lt_of_le_of_lt (abs_le.mpr hx)
    ((lt_sqrt (by norm_num)).mpr (by norm_num)))
  unfold minorant at hp ⊢
  split_ifs at hp ⊢
  · exact (P K).mass_le_weight _ _ _ _
  have hr : 2.44 ≤ √K := le_sqrt_of_sq_le (by linarith only [hk.1])
  exact (P K).linear_le_weight (covers hk) h (L_pos hk) (by norm_num) (by norm_num) hk.1
    (by norm_num) (by linarith only [hr]) hp

/-- Compare the actual corrected quotients to the normalized raw forms.
No factor blows up as the two abscissae approach each other. -/
theorem correction (hk : K ∈ A) (hb : (P K).Budgets 46 K) (ht : T ∈ I)
    (hx : x ∈ J) (hne : x ≠ axis 46 K T) :
    let r := axis 46 K T
    |(P K).D 46 K T x - diffAt r (diffAt r (family.rawU 46 K r)) x| ≤ 1e-8 ∧
    |(P K).E 46 K T x - diffAt r (family.rawV 46 K r) x| ≤ 1e-8 := by
  have ha : axis 46 K T ∈ J := Icc_subset_Icc (by norm_num) (by norm_num)
    (Family.axis_initial (covers hk) ht)
  obtain ⟨hf,hg,hj⟩ := hb.bounds (covers hk)
  have hF := mul_le_mul (hf.val T ht) (middleDiffMM ha hx hne) (abs_nonneg _) (by norm_num)
  have hr : √K ≤ 2.646 := sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hk.2]⟩
  have hG := mul_le_mul (mul_le_mul hr (hg.val T ht) (abs_nonneg _) (by norm_num))
    (middleDiffN ha hx hne) (abs_nonneg _) (by norm_num)
  have hJ := mul_le_mul (hj.val T ht) (middleDiffM ha hx hne) (abs_nonneg _) (by norm_num)
  have hu : (P K).U 46 K T = family.rawU 46 K (axis 46 K T) :=
    funext (family.U_eq_raw (covers hk) T)
  have hv : (P K).V 46 K T = family.rawV 46 K (axis 46 K T) :=
    funext (family.V_eq_raw (covers hk) T)
  dsimp only [Data.D,Data.E]
  rw [hu,hv]
  constructor
  · apply (two_charges _ _ _).trans
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    exact (add_le_add hF hG).trans (by norm_num)
  rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul]
  exact hJ.trans (by norm_num)

/-- Common Bernstein weights for the four signed fields. All input tests
are on the normalized family, with the same margins as `Cell.ControlAt`. -/
structure MiddleControl (K r x : ℝ) where
  count : ℕ
  w : Weights (Fin count)
  d : Fin count → ℝ
  e : Fin count → ℝ
  v : Fin count → ℝ
  z : Fin count → ℝ
  price : w.mean d - 9.9e-7 ≤ diffAt r (diffAt r (family.rawU 46 K r)) x
  aux : |diffAt r (family.rawV 46 K r) x - w.mean e| ≤ 9.9e-7
  weight : w.mean v - 1e-6 ≤ minorant x
  mass : |angularN 46 x - w.mean z| ≤ 1e-6
  checked : ∀ i, Cone 7 500 18 (d i - 1e-6) (v i - 1e-6) (|z i| + 1e-6) (|e i| + 1e-6)

theorem MiddleControl.sound (a : MiddleControl K (axis 46 K T) x)
    (hk : K ∈ A) (hb : (P K).Budgets 46 K) (ht : T ∈ I) (hx : x ∈ J)
    (hne : x ≠ axis 46 K T) :
    Cone K 500 18 ((P K).D 46 K T x) ((P K).weight 46 K 0.75 x)
      (angularN 46 x) ((P K).E 46 K T x) := by
  obtain ⟨hd,he⟩ := correction hk hb ht hx hne
  have hp := a.w.mean_pos fun i => (a.checked i).weight_pos
  rw [Weights.mean_sub,Weights.mean_const] at hp
  refine BernsteinCone.uniform a.w (by linarith only [hk.1]) hk.2 a.checked ?_
    (a.weight.trans (minorant_le hk hx (hp.le.trans a.weight))) a.mass ?_
  · linarith only [a.price,(abs_le.mp hd).1]
  exact (abs_sub_le _ _ _).trans ((add_le_add he a.aux).trans (by norm_num))

def MiddleControls (K : ℝ) : Prop :=
  ∀ T ∈ I, ∀ x ∈ Ioo (-3.5:ℝ) 3.5,
    T ≤ √K*x/46 + √((1-K/46)*(1-x^2/46)) → T ≤ 1-(√K-x)^2/(2*46) →
    x ≠ axis 46 K T → Nonempty (MiddleControl K (axis 46 K T) x)

theorem MiddleControls.middle (h : MiddleControls K) (hk : K ∈ A) (hb : (P K).Budgets 46 K) :
    Middle K := by
  intro T ht x hx hf hg hne
  obtain ⟨a⟩ := h T ht x hx hf hg hne
  have hc := a.sound hk hb ht ⟨hx.1.le,hx.2.le⟩ hne
  exact ⟨hc.price_pos.le,by linarith only [hc.price],by linarith only [hc.auxiliary]⟩

/-- The two remaining normalization inequalities at the true root. The
center signs, beta cap and support cost need no independent hypotheses. -/
def CenterPrice (K t : ℝ) : Prop :=
  family.L K * angularG₀ 46 t ∈ Icc
    ((1 - Band.initial.row.center/46) * angularM 46 t) (angularM 46 t)

theorem centerPrice_iff (ht : t ∈ SignedTangent.band 46) :
    CenterPrice K t ↔ 46*(1-tangentValue 46 ((P K).c 46) t) ≤ Band.initial.row.center ∧
      tangentValue 46 ((P K).c 46) t ≤ 1 := by
  have hm := ConeTransfer.mass_pos_ray (n := 46) (by norm_num) ht
  rw [CenterPrice,mem_Icc,tangentValue_eq (n := 46) (by norm_num) ht,(P K).scale (by norm_num),
    show (P K).L = family.L K from rfl,div_le_iff₀ hm,one_mul]
  have h : (1-Band.initial.row.center/46)*angularM 46 t ≤ family.L K*angularG₀ 46 t ↔
      1-Band.initial.row.center/46 ≤ family.L K*angularG₀ 46 t/angularM 46 t :=
    (le_div_iff₀ hm).symm
  rw [h]
  exact and_congr_left' (by constructor <;> intro h₀ <;> linarith only [h₀])

theorem checks (hk : K ∈ A) (ht : t ∈ SignedTangent.band 46) (ht₀ : 0 < t)
    (he : SignedTangent.H 46 t = K * SignedTangent.L 46 t) (hp : CenterPrice K t)
    (hb : (P K).Budgets 46 K) (hm : Middle K) :
    Nonempty ((P K).Checks .initial 46 K t) := by
  have h := AngularRoot.bounds (covers hk) ht ht₀ he
  obtain ⟨h₁,h₂⟩ := (centerPrice_iff ht).mp hp
  obtain ⟨hz⟩ := h.signs _ (by norm_num only [Nat.cast_ofNat]; exact h₁)
  obtain ⟨hs,hc,hu⟩ := support_checks hk ht ht₀ he
  refine ⟨⟨L_pos hk,hz,h₂,0.75,?_,hb,hm.cones hk hb,5,hs,hc,hu⟩⟩
  exact (h.beta _ h₂).trans (by norm_num [Box.ofBand,Box.maxBeta])

theorem inputs (hk : K ∈ A) (hb : (P K).Budgets 46 K) (hm : Middle K)
    (hp : ∀ t ∈ SignedTangent.band 46, 0 < t →
      SignedTangent.H 46 t = K * SignedTangent.L 46 t → CenterPrice K t) :
    AngularInputs 46 K .initial :=
  angularInputs (covers hk) fun t ht ht₀ he =>
    ⟨P K,checks hk ht ht₀ he (hp t ht ht₀ he) hb hm⟩

end SphericalCovering.AngularLoss.AngularRoot.Cell.Family46
