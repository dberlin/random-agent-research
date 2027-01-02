module

public import AngularBands

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.AngularBands.Data
open Exterior Exterior.Diagonal Real Set

variable {n : ℕ} {K T x β : ℝ} {R : Band} (p : Data)

/-- The two tail scales are different. Cost, projected displacement,
auxiliary field and weight are all normalized by the same positive scale. -/
structure RayBounds (hr : R.Covers n K) (h : p.Budgets n K) (β T x : ℝ) where
  scale : ℝ
  price : ℝ
  weight : ℝ
  displacement : ℝ
  aux : ℝ
  pos : 0 < scale
  price_nonneg : 0 ≤ price
  weight_nonneg : 0 ≤ weight
  cost : price*scale ≤ (p.fields hr h).rayP (p.c n) (value p.degree p.H) (value p.degree p.C) T x
  mass : weight*scale*angularM n x ≤ p.weight n K β x
  projected : |rayV n K T x * angularN n x| ≤ displacement*scale*angularM n x
  balance : |(p.fields hr h).rayJ (value p.degree p.C) (value p.degree p.B) T x| ≤ aux*scale
  av : displacement^2 ≤ R.row.av*weight*price
  aj : aux^2 ≤ R.row.aj*weight*price

private lemma lift {a w m P W u v s c : ℝ} (hw : 0 ≤ w) (hu : 0 ≤ u) (ha : 0 ≤ a)
    (hs : 0 < s) (hm : 0 < m) (hp : u*s ≤ P) (hb : w*s*m ≤ W)
    (hv : |v| ≤ c*s*m) (hc : c^2 ≤ a*w*u) : v^2 ≤ a*W*(m*P) := by
  have hp' := mul_nonneg hu hs.le
  have hb' := mul_nonneg (mul_nonneg hw hs.le) hm.le
  calc
    v^2 = |v|^2 := (sq_abs _).symm
    _ ≤ (c*s*m)^2 := pow_le_pow_left₀ (abs_nonneg _) hv _
    _ = c^2*(s*m)^2 := by ring
    _ ≤ a*w*u*(s*m)^2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    _ = a*(w*s*m)*(m*(u*s)) := by ring
    _ ≤ a*W*(m*P) := mul_le_mul (mul_le_mul_of_nonneg_left hb ha)
      (mul_le_mul_of_nonneg_left hp hm.le) (mul_nonneg hm.le hp') (mul_nonneg ha (hb'.trans hb))

variable {p}

theorem RayBounds.sound {hr : R.Covers n K} {h : p.Budgets n K} (b : p.RayBounds hr h β T x)
    (hT : T ∈ Icc (0:ℝ) 1) (hx : x ∈ SignedTangent.band n) (hne : x ≠ axis n K T) :
    0 ≤ p.D n K T x ∧
    K * angularN n x ^ 2 ≤ R.row.av * p.weight n K β x * p.D n K T x ∧
    p.E n K T x ^ 2 ≤ R.row.aj * p.weight n K β x * p.D n K T x := by
  have hm := ConeTransfer.mass_pos_ray (by linarith [hr.bounds.1]) hx
  have hr₂ := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  obtain ⟨hp,hj⟩ := p.factors hr h hT hx
  have h₀ := mul_nonneg hm.le ((mul_nonneg b.price_nonneg b.pos.le).trans b.cost)
  rw [hp] at h₀
  refine ⟨nonneg_of_mul_nonneg_right h₀ hr₂,?_,?_⟩
  · have hv := lift b.weight_nonneg b.price_nonneg (by cases R <;> norm_num [Band.row])
      b.pos hm b.cost b.mass b.projected b.av
    rw [hp,rayV,mul_pow,mul_pow,sq_sqrt (by linarith [hr.bounds.2.1] : 0 ≤ K)] at hv
    apply le_of_mul_le_mul_left _ hr₂
    convert hv using 1 <;> unfold axis <;> ring
  · have ha := mul_le_mul_of_nonneg_right b.balance hm.le
    rw [← abs_of_pos hm,← abs_mul,abs_of_pos hm,mul_comm _ (angularM n x),hj] at ha
    have hj' := lift b.weight_nonneg b.price_nonneg (by cases R <;> norm_num [Band.row])
      b.pos hm b.cost b.mass ha b.aj
    rw [hp,mul_pow] at hj'
    apply le_of_mul_le_mul_left _ hr₂
    convert hj' using 1
    ring

end SphericalCovering.AngularLoss.AngularBands.Data
