module

public import Thm12_FS

/-!
# Theorem 12: the count of bad choices for one scale

`Thm12.bad_count_clean` is `Thm12.bad_kernel_count_fix` with the good set the
whole index set (so the sampling term vanishes) and `KK 0 = 2` evaluated:
for `1 ≤ j ≤ d - s`, `2 (d+1) + 1 ≤ g` and `2 g ≤ |Act|`,

`#{a | 2^(d-s) < |kerF Z₀ (lt ∘ a) Act|} · 2^((d-s-1) j)
    ≤ v^(2 |Act index|) · (2^(j d) / 2^(R g) + 2^(j (j+1)/2) · 2^(4d+6))`.

`Thm12.Data.bad_frac` is this for the row law of one address scale of an
assembled net, in the form `Thm12.Data.count_bad` consumes.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset Matrix
open scoped Classical

noncomputable section

namespace Thm12

open Thm6S (Vec Form FS sgn avg nu KK)

variable {d : ℕ}

/-- `FS` passes to the full good set. -/
theorem fs_univ' {Λ : Type} [Fintype Λ] (lt : Λ → Vec d) (γ : ℝ) (h : FS lt γ) :
    FS (nu lt (univ : Finset Λ)) γ := by
  intro c hc
  have he : avg (fun i : (univ : Finset Λ) => sgn (c ⬝ᵥ nu lt univ i)) =
      avg fun i : Λ => sgn (c ⬝ᵥ lt i) := by
    unfold avg
    rw [Fintype.card_coe, card_univ]
    congr 1
    exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv mem_univ) _ _ fun i => rfl
  rw [he]
  exact h c hc

/-- **The count of bad row laws for one scale.** -/
theorem bad_count_clean {w' v' : ℕ} (lt : Fin v' → Vec d) (hv : 0 < v')
    (Act : Finset (Fin w')) (Z₀ : Form d 2) (γ : ℝ) (hfs : FS lt γ) (hγ : 0 ≤ γ)
    (s j g R : ℕ) (hγR : γ * 2 ^ (R + 2) ≤ 1) (hj : 1 ≤ j) (hjs : j ≤ d - s)
    (hg : 2 * (d + 1) + 1 ≤ g) (hgA : 2 * g ≤ Act.card) :
    ((univ.filter fun a : Fin w' → Fin 2 → Fin v' =>
        2 ^ (d - s) < (kerF Z₀ (fun l jj => lt (a l jj)) Act).card).card : ℝ) *
          2 ^ ((d - s - 1) * j) ≤
      (v' : ℝ) ^ (2 * w') * (2 ^ (j * d) * (1 / 2 ^ R : ℝ) ^ g +
        2 ^ (j * (j + 1) / 2) * 2 ^ (4 * d + 6)) := by
  have hne : (univ : Finset (Fin v')).Nonempty := ⟨⟨0, hv⟩, mem_univ _⟩
  have hK : KK 0 = 2 := rfl
  have h := bad_kernel_count_fix lt univ hne Act Z₀ γ (fs_univ' lt γ hfs) hγ s j g R hγR hj hjs
    (by rw [hK]; omega) hgA
  refine h.trans (le_of_eq ?_)
  have hcard : (Fintype.card (Fin v') : ℝ) = v' := by simp
  have hGq : (((univ : Finset (Fin v')).card : ℝ) / Fintype.card (Fin v')) = 1 := by
    rw [card_univ, hcard]
    field_simp
  have hAct : 1 ≤ Act.card / 2 := by omega
  have hz : (1 - (((univ : Finset (Fin v')).card : ℝ) / Fintype.card (Fin v')) ^ 2) ^
      (Act.card / 2) = 0 := by
    rw [hGq]
    norm_num
    omega
  have hut : (2 : ℝ) ^ (ut j).card = 2 ^ (j * (j + 1) / 2) := by
    have h := card_ut_two j
    have : (ut j).card = j * (j + 1) / 2 := by omega
    rw [this]
  rw [hz, hcard, hut, hK]
  have h2 : ((2 : ℝ) ^ (2 * 2 * (d + 1) + 2)) = 2 ^ (4 * d + 6) := by
    congr 1
  rw [h2]
  field_simp
  ring

namespace Data

variable {b B : ℕ} (D : Data b B) (S : Finset (Fin B × Fin b)) (Γ : Finset (ℕ × ℕ))
  (hΓ : ∀ g ∈ Γ, g.1 ≤ 2) (A : Vec d →ₗ[ZMod 2] Vec (D.base.pdim S Γ hΓ))

/-- **The fraction of bad choices at one configuration.** -/
theorem bad_frac (i₀ : Fin D.J) (y : Word b → Bool) (s j g R : ℕ) (γ : ℝ)
    (hv : 0 < (D.am i₀).v) (hfs : FS (D.ltS S Γ hΓ A i₀) γ) (hγ : 0 ≤ γ)
    (hγR : γ * 2 ^ (R + 2) ≤ 1) (hj : 1 ≤ j) (hjs : j ≤ d - s)
    (hg : 2 * (d + 1) + 1 ≤ g) (hgA : 2 * g ≤ (D.act y).card) :
    ((univ.filter fun sel : D.Sel =>
      2 ^ (d - s) < (kerZ (D.muF S Γ hΓ A sel) (D.actF y)).card).card : ℝ) *
        Fintype.card (Fin D.E → Fin 2 → Fin (D.am i₀).v) ≤
      ((D.am i₀).v : ℝ) ^ (2 * D.E) * (2 ^ (j * d) * (1 / 2 ^ R : ℝ) ^ g +
        2 ^ (j * (j + 1) / 2) * 2 ^ (4 * d + 6)) / 2 ^ ((d - s - 1) * j) *
          Fintype.card D.Sel := by
  refine D.count_bad S Γ hΓ A i₀ y s _ fun Z₀ => ?_
  have h := bad_count_clean (D.ltS S Γ hΓ A i₀) hv (D.act y) Z₀ γ hfs hγ s j g R hγR hj hjs hg hgA
  rw [le_div_iff₀ (by positivity)]
  exact h

end Data

end Thm12

end

end SelectiveLookup
