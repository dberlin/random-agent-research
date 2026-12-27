module

public import Thm12_Star

/-!
# Theorem 12: choosing the direction space of one configuration

For a configuration `(S, Γ)` the directions of low address weight are few, so
`Thm12.exists_avoid` provides a subspace of codimension at most `r` avoiding
them: `Thm12.Data.pick_space`.  On it the row law of every address scale whose
map is good above the weight `W` has small Fourier coefficients
(`Thm12.Data.pick_fs`).
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset Matrix
open scoped Classical

noncomputable section

namespace Thm12

open Thm6S (Vec Form FS toZ VA ofVA ofVA_injective)
open Thm6B (Xa wt wt_Xa eA card_wt_le)

theorem Xa_injective {b B : ℕ} : Function.Injective (Xa (b := b) (B := B)) := by
  intro x x' h
  funext i j
  have := congrFun h ((eA b B).symm (i, j))
  simpa [Xa] using this

variable {b B : ℕ} (D : Data b B)

namespace Data

variable (S : Finset (Fin B × Fin b)) (Γ : Finset (ℕ × ℕ)) (hΓ : ∀ g ∈ Γ, g.1 ≤ 2)

/-- The address vector of the direction of `T` with coordinates `c`. -/
def XofP (c : Vec (D.base.pdim S Γ hΓ)) : Fin (B * b) → Bool :=
  Xa (ofVA (D.base.psiV S Γ hΓ c))

theorem XofP_injective : Function.Injective (D.XofP S Γ hΓ) :=
  fun _ _ h => D.base.psiV_injective S Γ hΓ (ofVA_injective (Xa_injective h))

theorem XofC_eq {d : ℕ} (A : Vec d →ₗ[ZMod 2] Vec (D.base.pdim S Γ hΓ)) (c : Vec d) :
    D.XofC S Γ hΓ A c = D.XofP S Γ hΓ (A c) := rfl

/-- The bad directions of a configuration: nonzero, of low address weight. -/
def badDir (W : ℕ) : Finset (Vec (D.base.pdim S Γ hΓ)) :=
  univ.filter fun c => c ≠ 0 ∧ wt (D.XofP S Γ hΓ c) < W

theorem zero_not_badDir (W : ℕ) : (0 : Vec (D.base.pdim S Γ hΓ)) ∉ D.badDir S Γ hΓ W := by
  simp [badDir]

/-- Few directions have low address weight. -/
theorem card_badDir_le (W : ℕ) (hW : 2 ≤ W) :
    ((D.badDir S Γ hΓ W).card : ℝ) ≤
      Real.exp ((W - 1 : ℕ)) * ((((B * b : ℕ) : ℝ) + ((W - 1 : ℕ) : ℝ)) / ((W - 1 : ℕ) : ℝ)) ^ (W - 1) := by
  have h1 : (D.badDir S Γ hΓ W).card ≤
      (univ.filter fun X : Fin (B * b) → Bool => wt X ≤ W - 1).card := by
    refine card_le_card_of_injOn (D.XofP S Γ hΓ) (fun c hc => ?_)
      (fun c _ c' _ h => D.XofP_injective S Γ hΓ h)
    have := (mem_filter.mp hc).2.2
    exact mem_filter.mpr ⟨mem_univ _, by omega⟩
  have h2 := card_wt_le (α := Fin (B * b)) (W - 1) (by omega)
  have h1' : ((D.badDir S Γ hΓ W).card : ℝ) ≤
      ((univ.filter fun X : Fin (B * b) → Bool => wt X ≤ W - 1).card : ℝ) := by
    exact_mod_cast h1
  refine le_trans h1' ?_
  simpa using h2

/-- **The direction space of a configuration.** -/
theorem pick_space (W r : ℕ) (hW : 2 ≤ W)
    (hcard : Real.exp ((W - 1 : ℕ)) *
      ((((B * b : ℕ) : ℝ) + ((W - 1 : ℕ) : ℝ)) / ((W - 1 : ℕ) : ℝ)) ^ (W - 1) < 2 ^ r) :
    ∃ (d : ℕ) (A : Vec d →ₗ[ZMod 2] Vec (D.base.pdim S Γ hΓ)), Function.Injective A ∧
      D.base.pdim S Γ hΓ ≤ d + r ∧ ∀ c : Vec d, c ≠ 0 → W ≤ wt (D.XofC S Γ hΓ A c) := by
  have hlt : (D.badDir S Γ hΓ W).card < 2 ^ r := by
    have h := lt_of_le_of_lt (D.card_badDir_le S Γ hΓ W hW) hcard
    have h2 : ((D.badDir S Γ hΓ W).card : ℝ) < ((2 ^ r : ℕ) : ℝ) := by push_cast; exact h
    exact_mod_cast h2
  obtain ⟨d, A, hA, hd, hav⟩ := exists_avoid (D.badDir S Γ hΓ W) (D.zero_not_badDir S Γ hΓ W) hlt
  refine ⟨d, A, hA, hd, fun c hc => ?_⟩
  have h0 : A c ≠ 0 := fun h => hc (hA (by rw [h, map_zero]))
  have := hav c
  simp only [badDir, mem_filter, mem_univ, true_and, not_and, not_lt] at this
  rw [D.XofC_eq S Γ hΓ A c]
  exact this h0

/-- **The row law on the chosen space.** -/
theorem pick_fs {d : ℕ} (A : Vec d →ₗ[ZMod 2] Vec (D.base.pdim S Γ hΓ)) (i₀ : Fin D.J)
    (W T : ℕ) (δ : ℝ)
    (hmap : ∀ X : Fin (B * b) → Bool, W ≤ wt X → wt X ≤ T →
      |(∑ p : Fin (D.am i₀).v, tableSign (mapVal (D.am i₀).f (D.am i₀).h X p)) /
        (D.am i₀).v| ≤ δ)
    (hlow : ∀ c : Vec d, c ≠ 0 → W ≤ wt (D.XofC S Γ hΓ A c)) (hhigh : S.card ≤ T) :
    FS (D.ltS S Γ hΓ A i₀) δ :=
  D.fs_ltS S Γ hΓ A i₀ W T δ hmap hlow hhigh

end Data

end Thm12

end

end SelectiveLookup
