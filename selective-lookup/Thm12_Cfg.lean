module

public import Thm12_Core

/-!
# Theorem 12: the data of one configuration

`Thm12.Data.cfg_data` chooses, for every configuration, a direction space on
which the row law of the scale `iOf S` has small Fourier coefficients, and
`Thm12.Data.bad_le` is the resulting bound on the number of bad choices, in the
shape `Thm12.Data.exists_sel` consumes.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset Matrix
open scoped Classical

noncomputable section

namespace Thm12

open Thm6S (Vec Form FS toZ VA ofVA)
open Thm6B (wt)

variable {b B : ℕ} (D : Data b B)

namespace Data

/-- The number of choices for one scale. -/
theorem card_block (v : ℕ) :
    Fintype.card (Fin D.E → Fin 2 → Fin v) = v ^ (2 * D.E) := by
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin, ← pow_mul, mul_comm 2 D.E]

/-- **The bad choices of one configuration and one table.** -/
theorem bad_le (S : Finset (Fin B × Fin b)) (Γ : Finset (ℕ × ℕ)) (hΓ : ∀ g ∈ Γ, g.1 ≤ 2)
    {d : ℕ} (A : Vec d →ₗ[ZMod 2] Vec (D.base.pdim S Γ hΓ)) (i₀ : Fin D.J)
    (y : Word b → Bool) (s j g R : ℕ) (γ : ℝ)
    (hv : 0 < (D.am i₀).v) (hfs : FS (D.ltS S Γ hΓ A i₀) γ) (hγ : 0 ≤ γ)
    (hγR : γ * 2 ^ (R + 2) ≤ 1) (hj : 1 ≤ j) (hjs : j ≤ d - s)
    (hg : 2 * (d + 1) + 1 ≤ g) (hgA : 2 * g ≤ (D.act y).card) :
    ((univ.filter fun sel : D.Sel =>
      2 ^ (d - s) < (kerZ (D.muF S Γ hΓ A sel) (D.actF y)).card).card : ℝ) ≤
      ((2 : ℝ) ^ (j * d) * (1 / 2 ^ R : ℝ) ^ g + 2 ^ (j * (j + 1) / 2) * 2 ^ (4 * d + 6)) /
        2 ^ ((d - s - 1) * j) * Fintype.card D.Sel := by
  have h := D.bad_frac S Γ hΓ A i₀ y s j g R γ hv hfs hγ hγR hj hjs hg hgA
  rw [D.card_block] at h
  have hvpos : (0 : ℝ) < ((D.am i₀).v : ℝ) ^ (2 * D.E) := by
    have : (0 : ℝ) < ((D.am i₀).v : ℝ) := by exact_mod_cast hv
    positivity
  have h2 : ((univ.filter fun sel : D.Sel =>
      2 ^ (d - s) < (kerZ (D.muF S Γ hΓ A sel) (D.actF y)).card).card : ℝ) *
      ((D.am i₀).v : ℝ) ^ (2 * D.E) ≤
      (((2 : ℝ) ^ (j * d) * (1 / 2 ^ R : ℝ) ^ g + 2 ^ (j * (j + 1) / 2) * 2 ^ (4 * d + 6)) /
        2 ^ ((d - s - 1) * j) * Fintype.card D.Sel) * ((D.am i₀).v : ℝ) ^ (2 * D.E) := by
    refine le_trans (by push_cast at h ⊢; exact h) (le_of_eq ?_)
    field_simp
  exact le_of_mul_le_mul_right h2 hvpos

/-- **The direction space of every configuration.** -/
theorem cfg_data (capm tmax r : ℕ) (iOf : Finset (Fin B × Fin b) → Fin D.J)
    (Wm Tm : Fin D.J → ℕ) (γ : ℝ)
    (hmap : ∀ i : Fin D.J, ∀ X : Fin (B * b) → Bool, Wm i ≤ wt X → wt X ≤ Tm i →
      |(∑ p : Fin (D.am i).v, tableSign (mapVal (D.am i).f (D.am i).h X p)) /
        (D.am i).v| ≤ γ)
    (hW2 : ∀ i, 2 ≤ Wm i)
    (hdir : ∀ i : Fin D.J, Real.exp ((Wm i - 1 : ℕ)) *
      ((((B * b : ℕ) : ℝ) + ((Wm i - 1 : ℕ) : ℝ)) / ((Wm i - 1 : ℕ) : ℝ)) ^ (Wm i - 1) < 2 ^ r)
    (hT : ∀ S : Finset (Fin B × Fin b), S.card ≤ capm → S.card ≤ Tm (iOf S)) :
    ∀ (S : Finset (Fin B × Fin b)) (Γ : Finset (ℕ × ℕ)) (hΓ : ∀ g ∈ Γ, g.1 ≤ 2),
      ∃ (d : ℕ) (A : Vec d →ₗ[ZMod 2] Vec (D.base.pdim S Γ hΓ)), Function.Injective A ∧
        ((S, Γ) ∈ D.cfgs capm tmax →
          D.base.pdim S Γ hΓ ≤ d + r ∧ FS (D.ltS S Γ hΓ A (iOf S)) γ) := by
  intro S Γ hΓ
  obtain ⟨d, A, hA, hd, hlow⟩ :=
    D.pick_space S Γ hΓ (Wm (iOf S)) r (hW2 _) (hdir (iOf S))
  refine ⟨d, A, hA, fun hc => ⟨hd, ?_⟩⟩
  obtain ⟨-, hS, -⟩ := D.mem_cfgs.mp hc
  exact D.pick_fs S Γ hΓ A (iOf S) (Wm (iOf S)) (Tm (iOf S)) γ (hmap _) hlow (hT S hS)

end Data

end Thm12

end

end SelectiveLookup
