module

public import CapAxis

@[expose] public section
noncomputable section
namespace PachSelection.LiftBound.Cap
open MeasureTheory Metric WithLp Finset
variable {k : ℕ}
local notation "ι" => Fin (k+1)
local notation "F" => PachPoint (k+1)

private lemma scalar {S B a t D : ℝ} (hD : 64 ≤ D) (hs : 0 ≤ S) (hl : B/3 ≤ S)
    (hu : S ≤ B) (he : D*t = B) (ha : a ≤ t) (hb : t ≤ 2*a + (1/D)^2*B) :
    S ≤ 5/2*D*a ∧ 2*a ≤ S := by
  have hp : 0 < D := by linarith
  have hn : 0 ≤ t := nonneg_of_mul_nonneg_right (he.trans_ge (hs.trans hu)) hp
  have h : (1/D)^2*B = t/D := by rw [← he]; field_simp
  rw [h] at hb
  have h₂ : 2*a ≤ S := by nlinarith only [ha,hD,hn,hl,he]
  have ha' : D*t ≤ 2*D*a+t := by
    have h₁ := (le_div_iff₀ hp).mp ((sub_le_iff_le_add'.mpr hb) : t-2*a ≤ t/D)
    linarith only [h₁]
  exact ⟨by nlinarith only [ha',hD,hn,he,hu],h₂⟩

lemma axis_estimates (hk : 63 ≤ k) :
    volume.real (source k) ≤ 5/2*((k:ℝ)+1)*mass (source k) 0 ∧
      2*mass (source k) 0 ≤ volume.real (source k) := by
  have hs := (measureReal_mono (μ:=volume) (source_ball k) measure_ball_lt_top.ne).trans_eq (ball_volume k)
  have hd : 64 ≤ (k:ℝ)+1 := by exact_mod_cast (show 64 ≤ k+1 by omega)
  exact scalar hd measureReal_nonneg (source_large hk) hs (ball_mass 0) axial_upper axial_lower

lemma diagonal (hk : 63 ≤ k) (i : ι) :
    volume.real (source k) / (5/2*((k:ℝ)+1)) ≤ mass (source k) i := by
  obtain ⟨h₁,h₂⟩ := axis_estimates hk
  rw [div_le_iff₀ (by positivity),mul_comm]
  cases i using Fin.cases with
  | zero => exact h₁
  | succ i =>
    have he (j : Fin k) : mass (source k) j.succ = mass (source k) i.succ := by
      apply equal_mass
      intro U hu
      exact fixes_cap U fun x => by rw [hu,Equiv.swap_apply_of_ne_of_ne (Ne.symm (Fin.succ_ne_zero j))
        (Ne.symm (Fin.succ_ne_zero i))]
    have ht := trace (source_finite k)
    rw [Fin.sum_univ_succ] at ht
    simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
    have hn : 0 ≤ mass (source k) i.succ := integral_nonneg fun _ => sq_nonneg _
    nlinarith only [ht,h₂,hn,Nat.cast_nonneg (α:=ℝ) k]

lemma orthogonal (i j : ι) (h : j ≠ i) :
    (∫ x in source k, ray x i * ray x j) = 0 := by
  by_cases hi : i = 0
  · simp_rw [mul_comm (ray _ i)]
    exact cross_zero j i h (hi ▸ h)
  · exact cross_zero i j h.symm hi

end PachSelection.LiftBound.Cap
