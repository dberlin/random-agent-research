module

public import PromiseAnnulusReal

@[expose] public section
noncomputable section
namespace PartialComposition.PromiseGuard.Annulus
open Finset
open scoped Classical

variable {Ω G : Type} [Fintype Ω] [Fintype G] {R : ℕ}

/-- Finite signed cubature, used with the same coordinates for all inputs. -/
structure Quadrature (Ω : Type) [Fintype Ω] (v w : G → ℕ) (L d : ℕ)
    (target : (G → ℝ) → ℝ) (δ : ℝ) where
  σ : Ω → ℂ
  y : Ω → G → ℝ
  tv : ∑ s, ‖σ s‖ ≤ 4
  budget : ∀ s, ∑ i, w i*|y s i| ≤ d
  kill : ∀ α : G → ℕ, (∑ i, v i * α i) ≤ L → ∑ s, σ s * ∏ i, (y s i:ℂ)^α i = 0
  err : 0 ≤ δ
  smooth : ∀ t, (∀ i, |t i| ≤ 1) → 0 ≤ target t ∧ target t ≤ 1 ∧
    ‖(∑ s, σ s * phase (y s) t) - (target t:ℂ)‖ ≤ δ

variable {v w : G → ℕ} {L D d K : ℕ} {target : (G → ℝ) → ℝ} {δ : ℝ}

lemma transfer (Q : Quadrature Ω v w L d target δ) (wp : ∀ i, 1 ≤ w i)
    (keep : Ω → (G → Fin R) → Prop)
    (fixed : ∀ x, order v x ≤ L → ∃ b : Prop, ∀ s, keep s x ↔ b)
    (price : ∀ s x, keep s x → order w x ≤ D)
    {e : ℝ} (en : 0 ≤ e)
    (approx : ∀ s t, (∀ i, |t i| ≤ 1) →
      ‖partialSum (keep s) (Q.y s) t - phase (Q.y s) t‖ ≤ e) :
    Nonempty (Annular v w L D d target (2*(4*e+δ))) := by
  refine real_polynomial (joint Q.σ Q.y keep) v w ?_ ?_
    (joint_mass _ _ _ Q.tv (fun s => (priced_to_plain wp _).trans (Q.budget s)))
    (add_nonneg (mul_nonneg (by norm_num) en) Q.err) target ?_
  · intro x h
    exact annihilate _ _ _ x (fixed x h) (Q.kill (exponent x) h)
  · intro x h
    apply sum_eq_zero
    intro s _
    rw [ite_eq_right (fun a => h.not_ge (price s x a)),mul_zero]
  · intro t h
    obtain ⟨tn,tu,near⟩ := Q.smooth t h
    refine ⟨tn,tu,?_⟩
    rw [joint_eval]
    have z (x : ℂ) : |x.re - target t| ≤ ‖x-(target t:ℂ)‖ :=
      Complex.abs_re_le_norm (x-(target t:ℂ))
    apply (z _).trans
    apply (norm_sub_le_norm_sub_add_norm_sub _ (∑ s, Q.σ s * phase (Q.y s) t) _).trans
    apply add_le_add _ near
    rw [← sum_sub_distrib]
    apply (norm_sum_le ..).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right Q.tv en)
    rw [sum_mul]
    apply sum_le_sum
    intro s _
    rw [← mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_left (approx s t h) (norm_nonneg _)

lemma inflation_nn (K n : ℕ) : 0 ≤ inflation K n :=
  sub_nonneg.mpr (one_le_pow₀ (le_add_of_nonneg_right (by unfold tol; positivity)))

theorem from_ordinary (Q : Quadrature Ω v (fun _ => 1) L d target δ) (K : ℕ) :
    Nonempty (Annular v (fun _ => 1) L (8*d) d target
      (2*(4*(tol (4*d)+inflation K (Fintype.card G))+δ))) := by
  apply transfer Q (fun _ => le_rfl)
    (fun _ (x : G → Fin (8*d+K)) => order (fun _ => 1) x ≤ 8*d)
    (fun _ _ => ⟨_,fun _ => Iff.rfl⟩) (fun _ _ a => a)
    (add_nonneg (by unfold tol; positivity) (inflation_nn ..))
  intro s t unit
  exact ordinary _ _ unit (by simpa using Q.budget s) le_rfl

theorem from_weighted (Q : Quadrature Ω v v L d target δ) (vp : ∀ i, 1 ≤ v i)
    (room : (K+1)*(∑ i, v i)+L ≤ 2*d) :
    Nonempty (Annular v v L (10*d) d target (2*(4*inflation K (Fintype.card G)+δ))) := by
  apply transfer Q vp (fun s => retain (R:=8*d+K) v K L (Q.y s))
    (fun x h => ⟨True,fun s => iff_true_intro (retained_low v K (Q.y s) x h)⟩)
    (fun s x => retained_high x (Q.budget s) room) (inflation_nn ..)
  exact fun s t unit => weighted v vp L _ _ unit (Q.budget s) le_rfl

end PartialComposition.PromiseGuard.Annulus
