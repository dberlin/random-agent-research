module

public import ExteriorConeHomogeneous
public import ExteriorConeStability
import all ExteriorConeHermite

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone

variable {a x T r : ℝ} {f g : ℝ → ℝ} {ι : Type*}

open Hermite in
private lemma hermite_eq_of_represents {p : Hermite} (hne : x ≠ a) (h : Represents a x f p) :
    hermite a x f = p := by
  have hv : (hermite a x f).v = p.v := h.base
  have hb : (hermite a x f).b = p.b := h.slope.deriv
  refine Hermite.ext hv hb ?_
  have hz := (value_hermite a x f).trans h.eval
  rw [value, value, first, first, hv, hb] at hz
  have hd := sub_ne_zero.mpr hne
  exact mul_left_cancel₀ hd (add_left_cancel (mul_left_cancel₀ hd (add_left_cancel hz)))

lemma hermite_add (hne : x ≠ a) (hf : DifferentiableAt ℝ f a) (hg : DifferentiableAt ℝ g a) :
    hermite a x (fun z => f z + g z) = hermite a x f + hermite a x g :=
  hermite_eq_of_represents hne ((Hermite.actual x hf).add (Hermite.actual x hg))

lemma hermite_sub (hne : x ≠ a) (hf : DifferentiableAt ℝ f a) (hg : DifferentiableAt ℝ g a) :
    hermite a x (fun z => f z - g z) = hermite a x f - hermite a x g :=
  hermite_eq_of_represents hne ((Hermite.actual x hf).sub (Hermite.actual x hg))

lemma hermite_scale (hne : x ≠ a) (hf : DifferentiableAt ℝ f a) (c : ℝ) :
    hermite a x (fun z => c * f z) = c • hermite a x f :=
  hermite_eq_of_represents hne ((Hermite.actual x hf).scale c)

lemma hermite_timesX (hne : x ≠ a) (hf : DifferentiableAt ℝ f a) :
    hermite a x (fun z => z * f z) = Hermite.timesX a x (hermite a x f) :=
  hermite_eq_of_represents hne (Hermite.actual x hf).times

/-- Componentwise finite sum, without requiring an additive monoid instance. -/
def Hermite.sum (s : Finset ι) (p : ι → Hermite) : Hermite :=
  ⟨∑ i ∈ s, (p i).v, ∑ i ∈ s, (p i).b, ∑ i ∈ s, (p i).d⟩

lemma hermite_sum (hne : x ≠ a) (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) a) :
    hermite a x (fun z => ∑ i ∈ s, f i z) = Hermite.sum s (fun i => hermite a x (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Hermite.sum]
    exact hermite_eq_of_represents hne (Hermite.constant a x 0)
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, DifferentiableAt ℝ (f j) a :=
      fun j hj => hf j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    rw [hermite_add hne (hf i (Finset.mem_insert_self ..)) (DifferentiableAt.fun_sum hs), ih hs]
    simp only [Hermite.sum, Finset.sum_insert hi]
    rfl

lemma Hermite.norm_sum_le (s : Finset ι) (p : ι → Hermite) :
    (Hermite.sum s p).norm ≤ ∑ i ∈ s, (p i).norm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Hermite.sum, Hermite.norm]
  | @insert i s hi ih =>
    have he : Hermite.sum (insert i s) p = p i + Hermite.sum s p := by
      simp only [Hermite.sum, Finset.sum_insert hi]
      rfl
    rw [he, Finset.sum_insert hi]
    exact (Hermite.norm_add ..).trans (add_le_add le_rfl ih)

lemma norm_hermite_homogeneous_le (hne : x ≠ a) (hT₀ : 0 ≤ T) (hT₁ : T ≤ 1)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (m : ℕ) (f : ℕ → ℝ → ℝ)
    (hf : ∀ j ∈ Finset.range (m+1), DifferentiableAt ℝ (f j) a) :
    (hermite a x (fun z => homogeneous m T r (fun j => f j z))).norm ≤
      ∑ j ∈ Finset.range (m+1), (hermite a x (f j)).norm := by
  unfold homogeneous
  rw [hermite_sum hne _ (fun j z => T^(m-j) * r^j * f j z)
    (fun j hj => (hf j hj).const_mul _)]
  refine (Hermite.norm_sum_le ..).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [hermite_scale hne (hf j hj), Hermite.norm_smul,
    abs_of_nonneg (mul_nonneg (pow_nonneg hT₀ _) (pow_nonneg hr₀ _))]
  exact mul_le_of_le_one_left (Hermite.norm_nonneg _)
    ((mul_le_of_le_one_right (pow_nonneg hT₀ _) (pow_le_one₀ hr₀ hr₁)).trans (pow_le_one₀ hT₀ hT₁))

end SphericalCovering.AngularLoss.Exterior.C16.Cone
