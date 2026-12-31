module

public import ArcDrop

@[expose] public section
noncomputable section
namespace PachSelection.Spherical.Arc
open MeasureTheory Matrix Orthant Real Set

def ray (t : ℝ) : Bool → ℝ := fun b => if b then cos t else sin t

def mass (t : ℝ) := drop (ray 0) (ray t)

lemma dot (s t : ℝ) : ray s ⬝ᵥ ray t = cos (s-t) := by
  simp [ray,dotProduct,cos_sub]

lemma unit (t : ℝ) : ray t ⬝ᵥ ray t = 1 := by rw [dot,sub_self,cos_zero]

lemma nonzero (t : ℝ) : ray t ≠ 0 := by
  intro h
  have e := unit t
  simp [h] at e

lemma end_ray : ray π = -ray 0 := by funext b; cases b <;> simp [ray]

lemma interpolate (s t : ℝ) (x : Bool → ℝ) :
    sin (s+t) * (ray s ⬝ᵥ x) = sin t * (ray 0 ⬝ᵥ x) + sin s * (ray (s+t) ⬝ᵥ x) := by
  simp only [ray,dotProduct,Fintype.sum_bool,Bool.false_eq_true,ite_true,ite_false,
    sin_add,cos_add,sin_zero,cos_zero]
  linear_combination sin t * x true * (sin_sq_add_cos_sq s)

lemma between {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (h : s+t ≤ π)
    {x : Bool → ℝ} (ha : 0 < ray 0 ⬝ᵥ x) (hc : 0 < ray (s+t) ⬝ᵥ x) : 0 < ray s ⬝ᵥ x := by
  rcases hs.eq_or_lt with e|hs
  · rwa [← e]
  rcases ht.eq_or_lt with e|ht
  · simpa only [← e,add_zero] using hc
  have p := sin_pos_of_pos_of_lt_pi hs (by linarith)
  have q := sin_pos_of_pos_of_lt_pi ht (by linarith)
  apply pos_of_mul_pos_right _ (sin_nonneg_of_nonneg_of_le_pi (add_nonneg hs.le ht.le) h)
  rw [interpolate]
  exact add_pos (mul_pos q ha) (mul_pos p hc)

lemma mass_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (h : s+t ≤ π) :
    mass (s+t) = mass s + mass t := by
  have shift : mass t = drop (ray s) (ray (s+t)) := transport
    (by rw [unit,unit]) (by rw [unit,unit]) (by rw [dot,dot,show s-(s+t) = 0-t by ring])
  rw [shift]
  let a := ray 0
  let b := ray s
  let c := ray (s+t)
  change (∫ x, cut a c x ∂iid Bool) = (∫ x, cut a b x ∂iid Bool) + (∫ x, cut b c x ∂iid Bool)
  rw [← integral_add (show Integrable (cut a b) (iid Bool) from mask_integrable _ _)
    (show Integrable (cut b c) (iid Bool) from mask_integrable _ _)]
  apply integral_congr_ae
  filter_upwards [row_nonzero_ae a (nonzero _),row_nonzero_ae b (nonzero _),
    row_nonzero_ae c (nonzero _)] with x ha hb hc
  refine cut_chain ha hb hc (between hs ht h) ?_
  intro p q
  have e := between hs ht h (x:=-x) (by rw [dotProduct_neg]; exact neg_pos.mpr p)
    (by rw [dotProduct_neg]; exact neg_pos.mpr q)
  rwa [dotProduct_neg,neg_pos] at e

lemma mass_continuous : Continuous mass := by
  let f (t : ℝ) := pair (ray 0) (ray t)
  have hc : Continuous f := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    cases i <;> cases j <;> simp [f,pair,ray] <;> fun_prop
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have hn (i : Bool) : f t i ≠ 0 := by
    cases i
    · exact neg_ne_zero.mpr (nonzero t)
    · exact nonzero 0
  exact (chance_continuous Finset.univ hn).comp hc.continuousAt

/-- A continuous additive function vanishing at the two endpoints
    cannot have a positive maximum: doubling modulo π doubles the value. -/
lemma maximum_zero {f : ℝ → ℝ} (hc : Continuous f) (endpt : f π = 0)
    (add : ∀ s t, 0 ≤ s → 0 ≤ t → s+t ≤ π → f (s+t) = f s + f t)
    {x : ℝ} (hx : x ∈ Icc 0 π) : f x ≤ 0 := by
  obtain ⟨t,ht,h⟩ := isCompact_Icc.exists_isMaxOn ⟨x,hx⟩ hc.continuousOn
  refine (h hx).trans ?_
  obtain ⟨lo,hi⟩ := ht
  by_cases le : t+t ≤ π
  · have u : f (t+t) ≤ f t := h (show t+t ∈ Icc 0 π from ⟨by linarith,le⟩)
    rw [add t t lo lo le] at u
    linarith
  have v : f (t+t-π) ≤ f t := h (show t+t-π ∈ Icc 0 π from ⟨by linarith,by linarith⟩)
  have p := add t (π-t) lo (by linarith) (by linarith)
  have q := add (t+t-π) (π-t) (by linarith) (by linarith) (by linarith)
  rw [show t+(π-t) = π by ring,endpt] at p
  rw [show t+t-π+(π-t) = t by ring] at q
  linarith

end PachSelection.Spherical.Arc
