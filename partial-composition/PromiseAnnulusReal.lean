module

public import PromiseAnnulusCoefficients

@[expose] public section
noncomputable section
namespace PartialComposition.PromiseGuard.Annulus
open Finset
open scoped Classical

variable {G : Type} [Fintype G] {K R : ℕ}

def asSeries (u : (G → Fin R) → ℂ) (e : ℝ) : Series G where
  support := (univ.filter fun x => u x ≠ 0).image exponent
  coeff := Function.extend exponent (fun x => (u x).re / (1+e)) (fun _ => 0)

lemma asSeries_mass (u : (G → Fin R) → ℂ) {e : ℝ} (en : 0 ≤ e) :
    (asSeries u e).mass ≤ ∑ x, ‖u x‖ := by
  simp only [Series.mass,asSeries]
  rw [sum_image exponent_inj.injOn]
  refine le_trans (b:=∑ x ∈ univ.filter (fun x => u x ≠ 0), ‖u x‖) ?_
    (sum_le_univ_sum_of_nonneg (fun x => norm_nonneg (u x)))
  apply sum_le_sum
  intro x _
  rw [exponent_inj.extend_apply,abs_div,abs_of_pos (by positivity : 0 < 1+e)]
  exact (div_le_self (abs_nonneg _) (by linarith : 1 ≤ 1+e)).trans (Complex.abs_re_le_norm _)

lemma asSeries_eval (u : (G → Fin R) → ℂ) (e : ℝ) (t : G → ℝ) :
    (asSeries u e).value t =
      (∑ x, u x * (mon (exponent x) t:ℂ)).re/(1+e) := by
  simp only [Series.value,asSeries]
  rw [sum_image exponent_inj.injOn,Complex.re_sum,sum_div]
  simp only [exponent_inj.extend_apply,div_mul_eq_mul_div,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero]
  apply sum_subset (filter_subset _ _)
  intro x hx miss
  have z : u x = 0 := by by_contra h; exact miss (mem_filter.mpr ⟨hx,h⟩)
  simp [z]

lemma normalize {x q e : ℝ} (qn : 0 ≤ q) (qu : q ≤ 1) (en : 0 ≤ e) (h : |x-q| ≤ e) :
    |x/(1+e)| ≤ 1 ∧ |x/(1+e)-q| ≤ 2*e := by
  have a : 0 < 1+e := by positivity
  have b := abs_le.mp h
  constructor
  · rw [abs_div,abs_of_pos a,div_le_iff₀ a,abs_le]
    constructor <;> linarith
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ a]
    nlinarith [mul_le_mul_of_nonneg_right qu en]
  rw [sub_le_iff_le_add,div_le_iff₀ a]
  nlinarith [mul_nonneg qn en]

structure Annular (v w : G → ℕ) (L D d : ℕ) (target : (G → ℝ) → ℝ) (e : ℝ) where
  P : Series G
  low : ∀ α ∈ P.support, L < ∑ i, v i*α i
  high : ∀ α ∈ P.support, (∑ i, w i*α i) ≤ D
  mass : P.mass ≤ 4*Real.exp d
  unit : ∀ t, (∀ i, |t i| ≤ 1) → |P.value t| ≤ 1
  near : ∀ t, (∀ i, |t i| ≤ 1) → |P.value t - target t| ≤ e

lemma real_polynomial (u : (G → Fin R) → ℂ) (v w : G → ℕ) {L D d : ℕ}
    (low : ∀ x, order v x ≤ L → u x = 0) (high : ∀ x, D < order w x → u x = 0)
    (mass : ∑ x, ‖u x‖ ≤ 4*Real.exp d) {e : ℝ} (en : 0 ≤ e)
    (target : (G → ℝ) → ℝ) (ok : ∀ t, (∀ i, |t i| ≤ 1) →
      0 ≤ target t ∧ target t ≤ 1 ∧ |(∑ x, u x * (mon (exponent x) t:ℂ)).re - target t| ≤ e) :
    Nonempty (Annular v w L D d target (2*e)) := by
  have good (t) (ht : ∀ i, |t i| ≤ 1) :
      |(asSeries u e).value t| ≤ 1 ∧ |(asSeries u e).value t - target t| ≤ 2*e := by
    obtain ⟨l,h,a⟩ := ok t ht
    rw [asSeries_eval]
    exact normalize l h en a
  refine ⟨⟨asSeries u e,?_,?_,(asSeries_mass u en).trans mass,
    fun t h => (good t h).1,fun t h => (good t h).2⟩⟩
  · intro α h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact lt_of_not_ge fun bad => (mem_filter.mp hx).2 (low x bad)
  intro α h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  exact le_of_not_gt fun bad => (mem_filter.mp hx).2 (high x bad)

end PartialComposition.PromiseGuard.Annulus
