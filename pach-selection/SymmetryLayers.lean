module

public import SymmetryBeta

@[expose] public section
noncomputable section
namespace PachSelection.OrthantWitness.Symmetry
open MeasureTheory Set Filter
variable {X : Type*} [MeasureSpace X] {f : X → ℝ} {d : ℕ}

def level (d : ℕ) (f : X → ℝ) (s : ℝ) := {x | s^d ≤ f x}

def profile (d : ℕ) (f : X → ℝ) (s : ℝ) := volume.real (level d f s)

private lemma substitution {m : ℕ} (hm : 0 < m) (G : ℝ → ℝ) :
    (∫ t in (0:ℝ)..1, weight m t * G (t^m)) = ∫ t in (0:ℝ)..1, G t := by
  have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a:=0) (b:=1) (f:=fun s : ℝ => s^m) (f':=weight m) (g:=G) (by fun_prop)
    (fun t _ => hasDerivAt_pow m t) (fun t ht => by
      have h₀ : 0 < t := by simpa only [min_eq_left zero_le_one] using ht.1
      unfold weight
      positivity)
  rw [zero_pow hm.ne',one_pow] at h
  simpa only [Function.comp_apply,mul_comm] using h

lemma layer_moment (hd : 0 < d) {m : ℕ} (hm : 0 < m) (hn : ∀ x, 0 ≤ f x)
    (hb : ∀ x, f x ≤ 1) (hi : Integrable fun x => f x ^ m) :
    (∫ t in (0:ℝ)..1, weight (m*d) t * profile d f t) = ∫ x, f x ^ m := by
  rw [hi.integral_eq_integral_Ioc_meas_le (Eventually.of_forall fun x => pow_nonneg (hn x) m)
    (M:=1) (Eventually.of_forall fun x => pow_le_one₀ (hn x) (hb x)),
    ← intervalIntegral.integral_of_le zero_le_one,← substitution (Nat.mul_pos hm hd)
      (fun t => volume.real {x | t ≤ f x ^ m})]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  have e : {x | t^(m*d) ≤ f x ^ m} = level d f t := by
    ext x
    change t^(m*d) ≤ f x ^ m ↔ t^d ≤ f x
    rw [Nat.mul_comm,pow_mul]
    exact pow_le_pow_iff_left₀ (pow_nonneg ht.1 _) (hn x) hm.ne'
  change weight (m*d) t * profile d f t = weight (m*d) t * volume.real {x | t^(m*d) ≤ f x ^ m}
  rw [e]
  rfl

lemma layer_first (hd : 0 < d) (hn : ∀ x, 0 ≤ f x) (hb : ∀ x, f x ≤ 1) (hi : Integrable f) :
    (∫ t in (0:ℝ)..1, weight d t * profile d f t) = ∫ x, f x := by
  simpa only [one_mul,pow_one] using layer_moment hd (by decide : 0 < 1) hn hb (by simpa using hi)

lemma layer_second (hd : 0 < d) (hn : ∀ x, 0 ≤ f x) (hb : ∀ x, f x ≤ 1) (hi : Integrable f)
    (hp : 0 < ∫ x, f x) :
    (∫ t in (0:ℝ)..1, weight (2*d) t * profile d f t) = (∫ x, f x ^ 2) ∧ 0 < ∫ x, f x ^ 2 := by
  have hi₂ : Integrable fun x => f x ^ 2 := by
    simp only [sq]
    exact hi.mul_bdd hi.aestronglyMeasurable (c:=1) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hn x)]; exact hb x)
  refine ⟨layer_moment hd (by decide) hn hb hi₂,?_⟩
  rw [integral_pos_iff_support_of_nonneg (fun x => sq_nonneg (f x)) hi₂]
  have he : Function.support (fun x => f x ^ 2) = Function.support f := by
    ext x
    simp [Function.support]
  rw [he]
  exact (integral_pos_iff_support_of_nonneg hn hi).mp hp

end PachSelection.OrthantWitness.Symmetry
