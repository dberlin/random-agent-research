module

public import Mathlib

/-! Sharp radial integration by comparing the outer shell with smaller homothetic copies. -/

@[expose] public section
namespace PachSelection
open MeasureTheory Filter Finset WithLp Module
open scoped Pointwise Topology

variable {d n : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))} {M : ℝ}
  {f : EuclideanSpace ℝ (Fin d) → ℝ}

theorem light_scaled_integral (hf : ∀ s : ℝ, 0 < s → ∀ x, f (s • x) = s ^ n * f x)
    (A : Set (EuclideanSpace ℝ (Fin d))) {s : ℝ} (hs : 0 < s) :
    (∫ x in s • A, f x) = s ^ (d+n) * ∫ x in A, f x := by
  have he := Measure.setIntegral_comp_smul_of_pos volume f A hs
  simp only [hf s hs, integral_const_mul, smul_eq_mul, finrank_euclideanSpace, Fintype.card_fin] at he
  rw [pow_add, mul_assoc, he, mul_inv_cancel_left₀ (pow_ne_zero _ hs.ne')]

/-- Equivalent to integrating the radial function to the power `d`. The factor `d+n`
comes from the weighted Jacobian, and disappears exactly, not asymptotically. -/
theorem light_shell_integral (hA : IsCompact A) (hc : Convex ℝ A) (hz : 0 ∈ A)
    (hf : ∀ s : ℝ, 0 < s → ∀ x, f (s • x) = s ^ n * f x) (hcont : Continuous f)
    (hbound : ∀ x ∈ A, f x ≤ M) :
    ((d+n : ℕ) : ℝ) * (∫ x in A, f x) ≤ d * (volume.real A * M) := by
  let G (k : ℕ) (t : ℝ) := ∑ j ∈ range k, t ^ j
  have hG (k : ℕ) : Tendsto (G k) (𝓝[<] 1) (𝓝 (k : ℝ)) := by
    have h : Continuous (G k) := by unfold G; fun_prop
    simpa [G] using (h.continuousWithinAt (x := 1) (s := Set.Iio 1)).tendsto
  apply le_of_tendsto_of_tendsto ((hG (d+n)).mul_const (∫ x in A, f x))
    ((hG d).mul_const (volume.real A * M))
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with t ht
  have hsub : t • A ⊆ A := by
    rintro _ ⟨x,hx,rfl⟩
    simpa using hc hx hz ht.1.le (sub_nonneg.mpr ht.2.le) (show t + (1-t) = 1 by ring)
  have hm := (hA.smul t).measurableSet
  have h := setIntegral_mono_on (μ := volume) ((hcont.continuousOn.integrableOn_compact hA).mono_set
    (Set.sdiff_subset (s := A) (t := t • A)))
    ((continuous_const (y := M)).continuousOn.integrableOn_compact hA |>.mono_set Set.sdiff_subset)
    (hA.measurableSet.diff hm) (fun x hx => hbound x hx.1)
  rw [setIntegral_const, smul_eq_mul] at h
  have hv := light_scaled_integral (n := 0) (f := fun _ => (1 : ℝ)) (fun _ _ _ => by simp) A ht.1
  simp only [setIntegral_const, smul_eq_mul, mul_one, Nat.add_zero] at hv
  rw [setIntegral_sdiff hm (hcont.continuousOn.integrableOn_compact hA) hsub,
    light_scaled_integral hf A ht.1, measureReal_sdiff hsub hm hA.measure_lt_top.ne, hv] at h
  apply le_of_mul_le_mul_right _ (sub_pos.mpr ht.2)
  change G (d+n) t * _ * _ ≤ G d t * _ * _
  rw [mul_right_comm, mul_right_comm (G d t), show ∀ k, G k t * (1-t) = 1-t^k from
    fun k => geom_sum_mul_neg _ k, show G d t * (1-t) = 1-t^d from geom_sum_mul_neg _ d]
  linarith only [h]

end PachSelection
