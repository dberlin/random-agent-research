module

public import Thm12_Poly

/-!
# Theorem 12: the row law of one scale

For one address scale `i₀` the linear forms `Data.ltS` of its row gates are the
values of its map at the address vector of the direction, so the uniform law on
them has small Fourier coefficients (`Data.fs_ltS`) as soon as the map of that
scale is good at every weight in `[W, T]` and no nonzero coordinate vector `c`
has address weight outside `[W, T]`.  The weights are bounded above by `|S|`
(`Data.wt_le_card`), and the low-weight directions are avoided by `exists_avoid`.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset Matrix
open scoped Classical

noncomputable section

namespace Thm12

open Thm6S (toZ VA ofVA Vec sgn avg FS tableSign_eq)
open Thm6 (addrWeight)
open Thm6B (Xa wt wt_Xa)
open Net5 (zeroTable)

variable {b B : ℕ} (D : Data b B)

namespace Data

variable (S : Finset (Fin B × Fin b)) (Γ : Finset (ℕ × ℕ)) (hΓ : ∀ g ∈ Γ, g.1 ≤ 2)
  {d : ℕ} (A : Vec d →ₗ[ZMod 2] Vec (D.base.pdim S Γ hΓ))

/-- The address vector of the direction with coordinates `c`. -/
def XofC (c : Vec d) : Fin (B * b) → Bool := Xa (ofVA (D.base.phi S Γ hΓ A c))

/-- Directions are supported in `S`. -/
theorem wt_le_card (c : Vec d) : wt (D.XofC S Γ hΓ A c) ≤ S.card := by
  show wt (Xa (ofVA (D.base.phi S Γ hΓ A c))) ≤ S.card
  rw [wt_Xa]
  unfold addrWeight
  refine card_le_card fun p hp => ?_
  by_contra hS
  rw [mem_filter] at hp
  have h := D.base.phi_supp S Γ hΓ A c p hS
  simp only [ofVA, decide_eq_true_eq] at hp
  rw [h] at hp
  exact absurd hp.2 (by decide)

theorem dot_ltS (i₀ : Fin D.J) (q : Fin (D.am i₀).v) (c : Vec d) :
    c ⬝ᵥ D.ltS S Γ hΓ A i₀ q =
      toZ (mapVal (D.am i₀).f (D.am i₀).h (D.XofC S Γ hΓ A c) q) := by
  unfold ltS
  rw [D.base.dot_ltG S Γ hΓ A, Net5.valL_apply,
    D.val2_addr (zeroTable, ofVA (D.base.phi S Γ hΓ A c)) i₀ q (lt_of_lt_of_le q.2 (D.hV i₀))]
  simp only [mapN, q.2, ↓reduceDIte, XofC]

/-- **The row law of a scale has small Fourier coefficients.** -/
theorem fs_ltS (i₀ : Fin D.J) (W T : ℕ) (δ : ℝ)
    (hmap : ∀ X : Fin (B * b) → Bool, W ≤ wt X → wt X ≤ T →
      |(∑ p : Fin (D.am i₀).v, tableSign (mapVal (D.am i₀).f (D.am i₀).h X p)) /
        (D.am i₀).v| ≤ δ)
    (hlow : ∀ c : Vec d, c ≠ 0 → W ≤ wt (D.XofC S Γ hΓ A c))
    (hhigh : S.card ≤ T) :
    FS (D.ltS S Γ hΓ A i₀) δ := by
  intro c hc
  have h1 : avg (fun q : Fin (D.am i₀).v => sgn (c ⬝ᵥ D.ltS S Γ hΓ A i₀ q)) =
      (∑ p : Fin (D.am i₀).v, tableSign (mapVal (D.am i₀).f (D.am i₀).h
        (D.XofC S Γ hΓ A c) p)) / (D.am i₀).v := by
    unfold avg
    rw [Fintype.card_fin]
    congr 1
    refine sum_congr rfl fun q _ => ?_
    show sgn (c ⬝ᵥ D.ltS S Γ hΓ A i₀ q) = _
    rw [D.dot_ltS S Γ hΓ A i₀ q c, tableSign_eq]
  rw [h1]
  exact hmap _ (hlow c hc) (le_trans (D.wt_le_card S Γ hΓ A c) hhigh)

end Data

end Thm12

end

end SelectiveLookup
