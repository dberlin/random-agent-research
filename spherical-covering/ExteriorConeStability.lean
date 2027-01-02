module

public import ExteriorConeDefects

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Hermite

lemma norm_le_iff {p : Hermite} {E : ℝ} :
    p.norm ≤ E ↔ |p.v| ≤ E ∧ |p.b| ≤ 4*E ∧ |p.d| ≤ 16*E := by
  rw [norm, max_le_iff, max_le_iff, div_le_iff₀ (by norm_num : (0:ℝ) < 4),
    div_le_iff₀ (by norm_num : (0:ℝ) < 16), mul_comm E 4, mul_comm E 16]

lemma norm_nonneg (p : Hermite) : 0 ≤ p.norm := (abs_nonneg p.v).trans (le_max_left _ _)

lemma norm_add (p q : Hermite) : (p+q).norm ≤ p.norm + q.norm := by
  obtain ⟨pv,pb,pd⟩ := norm_le_iff.mp (le_refl p.norm)
  obtain ⟨qv,qb,qd⟩ := norm_le_iff.mp (le_refl q.norm)
  rw [norm_le_iff, mul_add, mul_add]
  exact ⟨(abs_add_le p.v q.v).trans (add_le_add pv qv),
    (abs_add_le p.b q.b).trans (add_le_add pb qb),
    (abs_add_le p.d q.d).trans (add_le_add pd qd)⟩

lemma norm_smul (c : ℝ) (p : Hermite) : (c • p).norm = |c| * p.norm := by
  change max |c*p.v| (max (|c*p.b|/4) (|c*p.d|/16)) = _
  simp only [norm, abs_mul, mul_max_of_nonneg _ _ (abs_nonneg c), mul_div_assoc]

lemma norm_sub (p q : Hermite) : (p-q).norm ≤ p.norm + q.norm := by
  have he : p-q = p + (-1:ℝ) • q := by
    change (⟨p.v-q.v, p.b-q.b, p.d-q.d⟩ : Hermite) =
      ⟨p.v + -1*q.v, p.b + -1*q.b, p.d + -1*q.d⟩
    simp [sub_eq_add_neg]
  rw [he]
  exact (norm_add _ _).trans_eq (by simp [norm_smul])

private lemma recover (p q : Hermite) : p.norm ≤ (p-q).norm + q.norm := by
  have he : p-q+q = p := by
    change (⟨p.v-q.v+q.v, p.b-q.b+q.b, p.d-q.d+q.d⟩ : Hermite) = p
    simp
  have hn := norm_add (p-q) q
  rw [he] at hn
  exact hn

variable {t u T a x : ℝ} {P Q Y : ℕ → Hermite}

namespace Domain
variable (h : Domain t u T a x)
include h

lemma norm_timesX (p : Hermite) : (timesX a x p).norm ≤ 3.5*p.norm := by
  obtain ⟨hv,hb,hd⟩ := norm_le_iff.mp (le_refl p.norm)
  have bound {z w E : ℝ} (hz : |z| ≤ 3.25) (hw : |w| ≤ E) : |z*w| ≤ 3.25*E := by
    rw [abs_mul]
    exact mul_le_mul hz hw (abs_nonneg _) (by norm_num)
  rw [norm_le_iff, timesX]
  dsimp only
  refine ⟨?_, (abs_add_le _ _).trans ?_, (abs_add_le _ _).trans ?_⟩
  · linarith only [bound h.center hv, norm_nonneg p]
  · linarith only [bound h.center hb, hv]
  · linarith only [bound h.arg hd, hb]

/-- Charge both triangular multiplications before inverting the radial row. -/
lemma radial_lower (p : Hermite) : 0.70*p.norm ≤ (radial t a x p).norm := by
  have hr := recover p (t • timesX a x (timesX a x p))
  rw [norm_smul, abs_of_nonneg h.t₀] at hr
  have hu := mul_le_mul h.t₁ (h.norm_timesX (timesX a x p)) (norm_nonneg _) (by norm_num)
  unfold radial
  linarith only [hr, hu, h.norm_timesX p, norm_nonneg p]

private lemma main_bound (p : Hermite) :
    ((1-t) • (T • p - u • timesX a x p)).norm ≤ 1.21*p.norm := by
  rw [norm_smul, abs_of_nonneg (by linarith only [h.t₁] : 0 ≤ 1-t)]
  refine (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ h.t₀)).trans
    ((norm_sub _ _).trans ?_)
  rw [norm_smul, norm_smul, abs_of_nonneg h.T₀, abs_of_nonneg h.u₀]
  linarith only [mul_le_of_le_one_left (norm_nonneg p) h.T₁,
    mul_le_mul h.u₁ (h.norm_timesX p) (norm_nonneg _) (by norm_num)]

private lemma prev_bound (q : Hermite) :
    ((t*T^2+u^2) • q - (2*t*u*T) • timesX a x q).norm ≤ 1.57*t*q.norm := by
  have ht := h.t₀
  have hu := h.u₀
  have hT := h.T₀
  have hc : t*T^2+u^2 + (2*t*u*T)*3.5 ≤ 1.57*t := by
    have h₁ := mul_le_of_le_one_right ht (pow_le_one₀ hT h.T₁ (n := 2))
    have h₂ := mul_le_mul h.u₁ h.u₂ hu (by norm_num)
    have h₃ := mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right hu h.T₁).trans h.u₁) ht
    linarith only [h₁, h₂, h₃, ht]
  refine (norm_sub _ _).trans ?_
  have hz : 0 ≤ 2*t*u*T := by positivity
  rw [norm_smul, norm_smul, abs_of_nonneg hz, abs_of_nonneg (by positivity : 0 ≤ t*T^2+u^2)]
  linarith only [mul_le_mul_of_nonneg_right hc (norm_nonneg q),
    mul_le_mul_of_nonneg_left (h.norm_timesX q) hz]

end Domain

namespace Defects
variable {D : ℕ} (hd : Defects D t u T a x P Q Y) (h : Domain t u T a x)
include hd h

private lemma y_bound {k : ℕ} (hk : k ≤ D) :
    (Y (k+1)).norm ≤ 3.5*(Q (k+1)).norm + 1.5*(P (k-1)).norm + 2/10^14 := by
  let v := Y (k+1) + timesX a x (Q (k+1))
  have hk₀ : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have hk₁ : (k:ℝ) ≤ 24 := by exact_mod_cast hk.trans hd.degree_le
  have hf : 0.975 ≤ 1+((k:ℝ)-1)*t := by linarith only [h.t₁, mul_nonneg hk₀ h.t₀]
  have hn := recover ((1+((k:ℝ)-1)*t) • v) (((k:ℝ)*u) • P (k-1))
  change _ ≤ (yRow t u a x P Q Y k).norm + _ at hn
  rw [norm_smul, norm_smul, abs_of_nonneg (mul_nonneg hk₀ h.u₀),
    abs_of_nonneg (by linarith only [hf] : 0 ≤ 1+((k:ℝ)-1)*t)] at hn
  have hv : v.norm ≤ 1.5*(P (k-1)).norm + 2/10^14 := by
    have hu := mul_le_mul hk₁ h.u₁ h.u₀ (by norm_num)
    linarith only [hn, hd.rowY k hk, mul_le_mul_of_nonneg_right hf (norm_nonneg v),
      mul_le_mul_of_nonneg_right hu (norm_nonneg (P (k-1))), norm_nonneg (P (k-1))]
  have he : v - timesX a x (Q (k+1)) = Y (k+1) := by
    let p := Y (k+1)
    let q := timesX a x (Q (k+1))
    change (⟨p.v+q.v-q.v, p.b+q.b-q.b, p.d+q.d-q.d⟩ : Hermite) = p
    simp
  have hy := norm_sub v (timesX a x (Q (k+1)))
  rw [he] at hy
  linarith only [hy, hv, h.norm_timesX (Q (k+1))]

private lemma p_bound {k : ℕ} (hk : k ≤ D) :
    (P (k+1)).norm ≤ (Q (k+1)).norm + 0.06*(Y (k+1)).norm := by
  rw [hd.exactP k hk]
  refine (norm_add _ _).trans ?_
  rw [norm_smul, norm_smul, abs_of_nonneg h.T₀, abs_of_nonneg h.u₀]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) h.T₁)
    (mul_le_mul_of_nonneg_right h.u₁ (norm_nonneg _))

/-- Keep the factor `1+m*t` through the numerator estimate. At `m = 0`
the entire previous Q term vanishes, so Q₀ is unconstrained. -/
private lemma q_bound {m : ℕ} {E : ℝ} (hm : m < D) (hp : (P m).norm ≤ E)
    (hq : 0 < m → (Q m).norm ≤ E) : (Q (m+2)).norm ≤ 1.94*E + 2/10^14 := by
  have hE := (norm_nonneg _).trans hp
  have hm₀ : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have hm₁ : (m:ℝ) ≤ 23 := by exact_mod_cast Nat.le_of_lt_succ (hm.trans_le hd.degree_le)
  have ht := h.t₀
  have hf : 0 < 1+(m:ℝ)*t := by positivity
  let A := (1-t) • (T • P m - u • timesX a x (P m))
  let B := (m:ℝ) • ((t*T^2+u^2) • Q m - (2*t*u*T) • timesX a x (Q m))
  have hA : A.norm ≤ 1.21*E := (h.main_bound _).trans (by gcongr)
  have hB : B.norm ≤ (m:ℝ)*(1.57*t*E) := by
    unfold B
    rw [norm_smul, abs_of_nonneg hm₀]
    by_cases hm' : 0 < m
    · exact mul_le_mul_of_nonneg_left ((h.prev_bound _).trans
        (mul_le_mul_of_nonneg_left (hq hm') (by positivity))) hm₀
    simp [Nat.eq_zero_of_not_pos hm']
  have hab : (A+B).norm ≤ 1.35*(1+(m:ℝ)*t)*E := by
    have hu := mul_le_mul hm₁ h.t₁ ht (by norm_num)
    linarith only [norm_add A B, hA, hB, mul_le_mul_of_nonneg_right hu hE, hE]
  have hr := recover ((1+(m:ℝ)*t) • radial t a x (Q (m+2))) (A+B)
  change _ ≤ (qRow t u T a x P Q m).norm + _ at hr
  rw [norm_smul, abs_of_pos hf] at hr
  apply le_of_mul_le_mul_left _ hf
  linarith only [hr, hd.rowQ m hm, hab, mul_le_mul_of_nonneg_left (h.radial_lower (Q (m+2))) hf.le,
    mul_nonneg hf.le hE, mul_nonneg hm₀ ht]

private lemma two_step {m : ℕ} {E : ℝ} (hm : m < D) (hp : (P m).norm ≤ E)
    (hq : 0 < m → (Q m).norm ≤ E) :
    (P (m+2)).norm ≤ 2.5*E + 4/10^14 ∧ (Q (m+2)).norm ≤ 2.5*E + 4/10^14 := by
  have hE := (norm_nonneg _).trans hp
  have hq' := hd.q_bound h hm hp hq
  have hy := hd.y_bound h (k := m+1) hm
  rw [Nat.add_sub_cancel] at hy
  have hp' := hd.p_bound h (k := m+1) hm
  constructor <;> linarith only [hE, hp, hq', hy, hp']

omit hd h in
private def budget (m : ℕ) := (5*2.5^(m/2) - 3) / (10^14 : ℝ)

omit hd h in
private lemma budget_step (m : ℕ) : 2.5*budget m + 4/10^14 ≤ budget (m+2) := by
  unfold budget
  rw [show (m+2)/2 = m/2+1 by omega, pow_succ (2.5:ℝ) (m/2)]
  linarith

private lemma parity (m : ℕ) (hm : m ≤ D+1) :
    (P m).norm ≤ budget m ∧ (0 < m → (Q m).norm ≤ budget m) := by
  induction m using Nat.twoStepInduction with
  | zero => exact ⟨hd.seedP.trans (by norm_num [budget]), fun h₀ => False.elim (by omega)⟩
  | one =>
    have hp := hd.p_bound h (k := 0) (Nat.zero_le _)
    have hy := hd.y_bound h (k := 0) (Nat.zero_le _)
    constructor
    · norm_num [budget]
      linarith only [hp, hy, hd.seedP, hd.seedQ]
    exact fun _ => hd.seedQ.trans (by norm_num [budget])
  | more m ih _ =>
    obtain ⟨hp,hq⟩ := ih (by omega)
    have hh := hd.two_step h (by omega) hp hq
    exact ⟨hh.1.trans (budget_step m), fun _ => hh.2.trans (budget_step m)⟩

private lemma uniform (m : ℕ) (hm : m ≤ D+1) :
    (P m).norm ≤ 1/10^8 ∧ (0 < m → (Q m).norm ≤ 1/10^8) := by
  have hb : budget m ≤ 1/10^8 := by
    have := hd.degree_le
    have hu := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2.5) (show m/2 ≤ 12 by omega)
    unfold budget
    linarith only [hu]
  obtain ⟨hp,hq⟩ := hd.parity h m hm
  exact ⟨hp.trans hb, fun h₀ => (hq h₀).trans hb⟩

/-- At most twelve two-step transitions are needed in either parity. -/
theorem stable (k : ℕ) (hk : k ≤ D) :
    (P k).norm ≤ 1/10^8 ∧ (Q (k+1)).norm ≤ 1/10^8 ∧ (Y (k+1)).norm ≤ 1/10^7 := by
  have hp := (hd.uniform h k (by omega)).1
  have hq := (hd.uniform h (k+1) (by omega)).2 (by omega)
  have hp' := (hd.uniform h (k-1) (by omega)).1
  exact ⟨hp, hq, by linarith only [hd.y_bound h hk, hq, hp']⟩

end Defects
end SphericalCovering.AngularLoss.Exterior.C16.Cone.Hermite
