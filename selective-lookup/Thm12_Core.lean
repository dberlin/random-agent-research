module

public import Thm12_Pick
public import Thm6S_Main

/-!
# Theorem 12: one choice for every configuration

`Thm12.Data.cfgs` are the configurations (a set `S` of address bits with a set
`Γ` of address gates of the linear layers) and `Thm12.Data.heavy` the tables of
weight at least `t₀`.  Given, for every configuration, a direction space
(`dF`, `AF`), a rank threshold (`sF`) and a bound `Qmax` on the fraction of
choices whose polar kernel is too large, `Thm12.Data.exists_sel` produces one
choice `sel` good for every configuration and every heavy table at once
(`Thm12.Data.GoodSel`), provided `|cfgs| · |heavy| · Qmax < 1`.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset Matrix
open scoped Classical

noncomputable section

namespace Thm12

open Thm6S (Vec Form FS toZ VA ofVA card_small_le)

variable {b B : ℕ} (D : Data b B)

namespace Data

/-- The configurations: a set of address bits and a set of address gates. -/
def cfgs (capm tmax : ℕ) : Finset (Finset (Fin B × Fin b) × Finset (ℕ × ℕ)) :=
  ((univ : Finset (Fin B × Fin b)).powerset ×ˢ D.gatesD.powerset).filter
    fun c => c.1.card ≤ capm ∧ c.2.card ≤ tmax

theorem mem_cfgs {capm tmax : ℕ} {c : Finset (Fin B × Fin b) × Finset (ℕ × ℕ)} :
    c ∈ D.cfgs capm tmax ↔
      c.2 ⊆ D.gatesD ∧ c.1.card ≤ capm ∧ c.2.card ≤ tmax := by
  unfold cfgs
  simp only [mem_filter, mem_product, mem_powerset, subset_univ, true_and]

/-- The number of configurations. -/
theorem card_cfgs_le (capm tmax : ℕ) (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ((D.cfgs capm tmax).card : ℝ) ≤
      ((1 / t) ^ capm * Real.exp ((B * b : ℕ) * t)) *
        ((1 / t) ^ tmax * Real.exp (D.gatesD.card * t)) := by
  have hsub : D.cfgs capm tmax ⊆
      ((univ : Finset (Fin B × Fin b)).powerset.filter fun S => S.card ≤ capm) ×ˢ
        (D.gatesD.powerset.filter fun Γ => Γ.card ≤ tmax) := by
    intro c hc
    obtain ⟨h1, h2, h3⟩ := D.mem_cfgs.mp hc
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), h2⟩,
      mem_filter.mpr ⟨mem_powerset.mpr h1, h3⟩⟩
  have hc := card_le_card hsub
  rw [card_product] at hc
  have e1 := card_small_le (univ : Finset (Fin B × Fin b)) capm t ht0 ht1
  have e2 := card_small_le D.gatesD tmax t ht0 ht1
  have hcard : ((univ : Finset (Fin B × Fin b)).card : ℝ) = ((B * b : ℕ) : ℝ) := by
    rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [hcard] at e1
  calc ((D.cfgs capm tmax).card : ℝ)
      ≤ (((univ : Finset (Fin B × Fin b)).powerset.filter fun S => S.card ≤ capm).card : ℝ) *
          ((D.gatesD.powerset.filter fun Γ => Γ.card ≤ tmax).card : ℝ) := by
        rw [← Nat.cast_mul]
        exact_mod_cast hc
    _ ≤ _ := mul_le_mul e1 e2 (by positivity) (by positivity)

/-- The tables of weight at least `t₀`. -/
def heavy (_D : Data b B) (t₀ : ℕ) : Finset (Word b → Bool) := univ.filter fun y => t₀ ≤ wtT y

theorem card_heavy_le (t₀ : ℕ) : ((D.heavy t₀).card : ℝ) ≤ 2 ^ 2 ^ b := by
  have h : (D.heavy t₀).card ≤ Fintype.card (Word b → Bool) := by
    simpa using card_le_card (subset_univ (D.heavy t₀))
  have h2 : Fintype.card (Word b → Bool) = 2 ^ 2 ^ b := by
    rw [Fintype.card_fun]
    simp [Word]
  rw [h2] at h
  exact_mod_cast h

/-- **One choice for every configuration.** -/
theorem exists_sel (t₀ capm tmax : ℕ) (τf : ℕ → ℕ → ℝ) (Qmax : ℝ)
    (dF : Finset (Fin B × Fin b) → ∀ Γ : Finset (ℕ × ℕ), (∀ g ∈ Γ, g.1 ≤ 2) → ℕ)
    (AF : ∀ (S : Finset (Fin B × Fin b)) (Γ : Finset (ℕ × ℕ)) (hΓ : ∀ g ∈ Γ, g.1 ≤ 2),
      Vec (dF S Γ hΓ) →ₗ[ZMod 2] Vec (D.base.pdim S Γ hΓ))
    (sF : Finset (Fin B × Fin b) → ∀ Γ : Finset (ℕ × ℕ), (∀ g ∈ Γ, g.1 ≤ 2) → ℕ)
    (hinj : ∀ S Γ hΓ, Function.Injective (AF S Γ hΓ))
    (hsle : ∀ S Γ hΓ, sF S Γ hΓ ≤ dF S Γ hΓ)
    (hτ : ∀ S Γ hΓ, (S, Γ) ∈ D.cfgs capm tmax → (1 / 2 ^ sF S Γ hΓ : ℝ) ≤ τf S.card Γ.card ^ 4)
    (hmono : ∀ m g g' : ℕ, g ≤ g' → τf m g ≤ τf m g')
    (hτ0 : ∀ m g : ℕ, 0 ≤ τf m g)
    (hbad : ∀ (S : Finset (Fin B × Fin b)) (Γ : Finset (ℕ × ℕ)) (hΓ : ∀ g ∈ Γ, g.1 ≤ 2),
      (S, Γ) ∈ D.cfgs capm tmax → ∀ y ∈ D.heavy t₀,
      ((univ.filter fun sel : D.Sel => 2 ^ (dF S Γ hΓ - sF S Γ hΓ) <
        (kerZ (D.muF S Γ hΓ (AF S Γ hΓ) sel) (D.actF y)).card).card : ℝ) ≤
          Qmax * Fintype.card D.Sel)
    (_hQ0 : 0 ≤ Qmax) (hv : ∀ i, 0 < (D.am i).v)
    (hsum : ((D.cfgs capm tmax).card : ℝ) * (D.heavy t₀).card * Qmax < 1) :
    ∃ sel : D.Sel, ∀ m t : ℕ, m ≤ capm → t ≤ tmax → D.GoodSel sel m t t₀ (τf m t) := by
  classical
  set CY := (D.cfgs capm tmax) ×ˢ (D.heavy t₀) with hCY
  have hΓof : ∀ i : CY, ∀ g ∈ (i.1 : (Finset (Fin B × Fin b) × Finset (ℕ × ℕ)) ×
      (Word b → Bool)).1.2, g.1 ≤ 2 := by
    intro i g hg
    have h := (D.mem_cfgs.mp (mem_product.mp i.2).1).1 hg
    exact ((D.mem_gatesD g).mp h).1
  set Bad : CY → Finset D.Sel := fun i =>
    univ.filter fun sel => 2 ^ (dF i.1.1.1 i.1.1.2 (hΓof i) - sF i.1.1.1 i.1.1.2 (hΓof i)) <
      (kerZ (D.muF i.1.1.1 i.1.1.2 (hΓof i) (AF i.1.1.1 i.1.1.2 (hΓof i)) sel)
        (D.actF i.1.2)).card with hBad
  have hSelpos : (0 : ℝ) < Fintype.card D.Sel := by
    have hne : Nonempty D.Sel := ⟨fun i _ _ => ⟨0, hv i⟩⟩
    have : 0 < Fintype.card D.Sel := Fintype.card_pos_iff.mpr hne
    exact_mod_cast this
  have hterm : ∀ i : CY, ((Bad i).card : ℝ) ≤ Qmax * Fintype.card D.Sel := by
    intro i
    obtain ⟨hc, hy⟩ := mem_product.mp i.2
    exact hbad _ _ (hΓof i) hc _ hy
  have hsumBad : ∑ i : CY, ((Bad i).card : ℝ) < Fintype.card D.Sel := by
    calc ∑ i : CY, ((Bad i).card : ℝ) ≤ ∑ _i : CY, Qmax * Fintype.card D.Sel :=
          sum_le_sum fun i _ => hterm i
      _ = (CY.card : ℝ) * (Qmax * Fintype.card D.Sel) := by
          rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ = (((D.cfgs capm tmax).card : ℝ) * (D.heavy t₀).card * Qmax) * Fintype.card D.Sel := by
          rw [hCY, card_product]
          push_cast
          ring
      _ < 1 * Fintype.card D.Sel := by
          exact mul_lt_mul_of_pos_right hsum hSelpos
      _ = Fintype.card D.Sel := one_mul _
  obtain ⟨sel, hsel⟩ := exists_good Bad hsumBad
  refine ⟨sel, fun m t hm ht S Γ hΓ hScard hΓcard hΓsub => ?_⟩
  have hcmem : (S, Γ) ∈ D.cfgs capm tmax :=
    D.mem_cfgs.mpr ⟨hΓsub, by simp only; omega, by simp only; omega⟩
  refine ⟨dF S Γ hΓ, AF S Γ hΓ, sF S Γ hΓ, hinj S Γ hΓ, hsle S Γ hΓ, ?_, ?_⟩
  · refine le_trans (hτ S Γ hΓ hcmem) ?_
    rw [hScard]
    exact pow_le_pow_left₀ (hτ0 _ _) (hmono m Γ.card t hΓcard) 4
  · intro y hy
    have hymem : y ∈ D.heavy t₀ := mem_filter.mpr ⟨mem_univ _, hy⟩
    have hi : ((S, Γ), y) ∈ CY := mem_product.mpr ⟨hcmem, hymem⟩
    have h := hsel ⟨((S, Γ), y), hi⟩
    simp only [hBad, mem_filter, mem_univ, true_and, not_lt] at h
    exact h

end Data

end Thm12

end

end SelectiveLookup
