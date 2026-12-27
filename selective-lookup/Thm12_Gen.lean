module

public import Thm12_Build

/-!
# Theorem 12: the net of a regime, general form

`Thm12.Data.net_of_data'` is `Thm12.Data.net_of_data` with three changes needed
by the regime of Theorem 12:
* the codimension budget `r` of the direction spaces depends on the scale,
* the bound `Qf y` on the bad fraction depends on the table `y`, and only its
  sum over the heavy tables enters the union bound,
* the per-configuration bound is only asked for when the rank threshold is
  positive (when it is `0` the bad event is empty).
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset Matrix Module
open scoped Classical

noncomputable section

namespace Thm12

open Thm6S (Vec Form FS toZ VA ofVA)
open Thm6B (wt)

variable {b B : ℕ} (D : Data b B)

namespace Data

/-- `exists_sel` with a table-dependent bound. -/
theorem exists_sel' (t₀ capm tmax : ℕ) (τf : ℕ → ℕ → ℝ) (Qf : (Word b → Bool) → ℝ)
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
          Qf y * Fintype.card D.Sel)
    (hv : ∀ i, 0 < (D.am i).v)
    (hsum : ((D.cfgs capm tmax).card : ℝ) * (∑ y ∈ D.heavy t₀, Qf y) < 1) :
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
  have hterm : ∀ i : CY, ((Bad i).card : ℝ) ≤ Qf i.1.2 * Fintype.card D.Sel := by
    intro i
    obtain ⟨hc, hy⟩ := mem_product.mp i.2
    exact hbad _ _ (hΓof i) hc _ hy
  have hsumBad : ∑ i : CY, ((Bad i).card : ℝ) < Fintype.card D.Sel := by
    calc ∑ i : CY, ((Bad i).card : ℝ) ≤ ∑ i : CY, Qf i.1.2 * Fintype.card D.Sel :=
          sum_le_sum fun i _ => hterm i
      _ = ∑ i ∈ CY, Qf i.2 * Fintype.card D.Sel := by
          rw [Finset.sum_coe_sort CY (fun i => Qf i.2 * Fintype.card D.Sel)]
      _ = (((D.cfgs capm tmax).card : ℝ) * (∑ y ∈ D.heavy t₀, Qf y)) * Fintype.card D.Sel := by
          rw [hCY, Finset.sum_product]
          simp only [← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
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

/-- `cfg_data` with a scale-dependent codimension budget. -/
theorem cfg_data' (capm tmax : ℕ) (r : Fin D.J → ℕ) (iOf : Finset (Fin B × Fin b) → Fin D.J)
    (Wm Tm : Fin D.J → ℕ) (γ : ℝ)
    (hmap : ∀ i : Fin D.J, ∀ X : Fin (B * b) → Bool, Wm i ≤ wt X → wt X ≤ Tm i →
      |(∑ p : Fin (D.am i).v, tableSign (mapVal (D.am i).f (D.am i).h X p)) /
        (D.am i).v| ≤ γ)
    (hW2 : ∀ i, 2 ≤ Wm i)
    (hdir : ∀ i : Fin D.J, Real.exp ((Wm i - 1 : ℕ)) *
      ((((B * b : ℕ) : ℝ) + ((Wm i - 1 : ℕ) : ℝ)) / ((Wm i - 1 : ℕ) : ℝ)) ^ (Wm i - 1) < 2 ^ r i)
    (hT : ∀ S : Finset (Fin B × Fin b), S.card ≤ capm → S.card ≤ Tm (iOf S)) :
    ∀ (S : Finset (Fin B × Fin b)) (Γ : Finset (ℕ × ℕ)) (hΓ : ∀ g ∈ Γ, g.1 ≤ 2),
      ∃ (d : ℕ) (A : Vec d →ₗ[ZMod 2] Vec (D.base.pdim S Γ hΓ)), Function.Injective A ∧
        ((S, Γ) ∈ D.cfgs capm tmax →
          D.base.pdim S Γ hΓ ≤ d + r (iOf S) ∧ FS (D.ltS S Γ hΓ A (iOf S)) γ) := by
  intro S Γ hΓ
  obtain ⟨d, A, hA, hd, hlow⟩ :=
    D.pick_space S Γ hΓ (Wm (iOf S)) (r (iOf S)) (hW2 _) (hdir (iOf S))
  refine ⟨d, A, hA, fun hc => ⟨hd, ?_⟩⟩
  obtain ⟨-, hS, -⟩ := D.mem_cfgs.mp hc
  exact D.pick_fs S Γ hΓ A (iOf S) (Wm (iOf S)) (Tm (iOf S)) γ (hmap _) hlow (hT S hS)

/-- A kernel inside `Vec d` has at most `2^d` elements. -/
theorem card_kerZ_le {w' d : ℕ} (μ : Fin w' → Fin 2 → Vec d) (Act : Finset (Fin w')) :
    (kerZ μ Act).card ≤ 2 ^ d := by
  have h := card_le_univ (kerZ μ Act)
  simpa [Vec] using h

/-- **The net of a regime** (general form). -/
theorem net_of_data' (t₀ capm tmax R' : ℕ) (r : Fin D.J → ℕ) (γ : ℝ) (Qf : (Word b → Bool) → ℝ)
    (τf : ℕ → ℕ → ℝ)
    (sF' : ℕ → ℕ) (iOf : Finset (Fin B × Fin b) → Fin D.J) (Wm Tm : Fin D.J → ℕ)
    (hv : ∀ i, 0 < (D.am i).v)
    (hmap : ∀ i : Fin D.J, ∀ X : Fin (B * b) → Bool, Wm i ≤ wt X → wt X ≤ Tm i →
      |(∑ p : Fin (D.am i).v, tableSign (mapVal (D.am i).f (D.am i).h X p)) /
        (D.am i).v| ≤ γ)
    (hW2 : ∀ i, 2 ≤ Wm i)
    (hdir : ∀ i : Fin D.J, Real.exp ((Wm i - 1 : ℕ)) *
      ((((B * b : ℕ) : ℝ) + ((Wm i - 1 : ℕ) : ℝ)) / ((Wm i - 1 : ℕ) : ℝ)) ^ (Wm i - 1) < 2 ^ r i)
    (hT : ∀ S : Finset (Fin B × Fin b), S.card ≤ capm → S.card ≤ Tm (iOf S))
    (hγ0 : 0 ≤ γ) (hγR : γ * 2 ^ (R' + 2) ≤ 1)
    (hsd : ∀ d, sF' d ≤ d)
    (hτ0 : ∀ m g : ℕ, 0 ≤ τf m g) (hmono : ∀ m g g' : ℕ, g ≤ g' → τf m g ≤ τf m g')
    (hτs : ∀ (S : Finset (Fin B × Fin b)) (Γ : Finset (ℕ × ℕ)) (d : ℕ),
      S.card ≤ capm → Γ.card ≤ tmax → S.card ≤ Γ.card + r (iOf S) + d → d ≤ S.card →
      (1 / 2 ^ sF' d : ℝ) ≤ τf S.card Γ.card ^ 4)
    (hQ : ∀ (d : ℕ) (y : Word b → Bool), d ≤ capm → 1 ≤ sF' d → t₀ ≤ wtT y →
      ∃ j g : ℕ, 1 ≤ j ∧ j ≤ d - sF' d ∧ 2 * (d + 1) + 1 ≤ g ∧ 2 * g ≤ (D.act y).card ∧
        ((2 : ℝ) ^ (j * d) * (1 / 2 ^ R' : ℝ) ^ g + 2 ^ (j * (j + 1) / 2) * 2 ^ (4 * d + 6)) /
          2 ^ ((d - sF' d - 1) * j) ≤ Qf y)
    (hQ0 : ∀ y, 0 ≤ Qf y)
    (hsum : ((D.cfgs capm tmax).card : ℝ) * (∑ y ∈ D.heavy t₀, Qf y) < 1) :
    ∃ N : Net5 b B, N.WF ∧ N.Typed ∧
      N.wireCount = (B * b + 2 ^ b) + (D.J * (16 * (B * b)) + 2 ^ b + D.JT * (16 * 2 ^ b)) +
        ((∑ i : Fin D.J, (D.am i).v * (D.am i).K) + 2 ^ b +
          ∑ j : Fin D.JT, (D.tm j).v * (D.tm j).K) + 4 * (D.J * D.E) ∧
      ∀ (free : Finset (Fin B × Fin b)) (pin : Fin B → Word b) (m t : ℕ),
        m ≤ capm → t ≤ tmax → m ≤ free.card → N.AffSep free pin t t₀ (τf m t) := by
  classical
  have hdata := D.cfg_data' capm tmax r iOf Wm Tm γ hmap hW2 hdir hT
  choose dF AF hinj hcfg using hdata
  have hτall : ∀ S Γ hΓ, (S, Γ) ∈ D.cfgs capm tmax →
      (1 / 2 ^ sF' (dF S Γ hΓ) : ℝ) ≤ τf S.card Γ.card ^ 4 := by
    intro S Γ hΓ hc
    obtain ⟨-, hS, hΓc⟩ := D.mem_cfgs.mp hc
    have h1 : S.card ≤ Γ.card + r (iOf S) + dF S Γ hΓ := by
      have h2 := D.base.card_le_pdim S Γ hΓ
      have h3 := (hcfg S Γ hΓ hc).1
      omega
    exact hτs S Γ (dF S Γ hΓ) hS hΓc h1
      (le_trans (D.dim_le_pdim (hinj S Γ hΓ)) (D.base.pdim_le S Γ hΓ))
  have hbadall : ∀ (S : Finset (Fin B × Fin b)) (Γ : Finset (ℕ × ℕ)) (hΓ : ∀ g ∈ Γ, g.1 ≤ 2),
      (S, Γ) ∈ D.cfgs capm tmax → ∀ y ∈ D.heavy t₀,
      ((univ.filter fun sel : D.Sel => 2 ^ (dF S Γ hΓ - sF' (dF S Γ hΓ)) <
        (kerZ (D.muF S Γ hΓ (AF S Γ hΓ) sel) (D.actF y)).card).card : ℝ) ≤
          Qf y * Fintype.card D.Sel := by
    intro S Γ hΓ hc y hy
    obtain ⟨-, hS, hΓc⟩ := D.mem_cfgs.mp hc
    obtain ⟨hp, hfs⟩ := hcfg S Γ hΓ hc
    have hdle : dF S Γ hΓ ≤ S.card :=
      le_trans (D.dim_le_pdim (hinj S Γ hΓ)) (D.base.pdim_le S Γ hΓ)
    rcases Nat.eq_zero_or_pos (sF' (dF S Γ hΓ)) with h0 | hpos
    · have hempty : (univ.filter fun sel : D.Sel => 2 ^ (dF S Γ hΓ - sF' (dF S Γ hΓ)) <
          (kerZ (D.muF S Γ hΓ (AF S Γ hΓ) sel) (D.actF y)).card) = ∅ := by
        refine filter_eq_empty_iff.mpr fun sel _ => ?_
        rw [h0, Nat.sub_zero, not_lt]
        exact card_kerZ_le _ _
      rw [hempty, card_empty, Nat.cast_zero]
      exact mul_nonneg (hQ0 y) (Nat.cast_nonneg _)
    obtain ⟨j, g, hj, hjs, hg, hgA, hQv⟩ :=
      hQ (dF S Γ hΓ) y (le_trans hdle hS) hpos (mem_filter.mp hy).2
    refine le_trans (D.bad_le S Γ hΓ (AF S Γ hΓ) (iOf S) y _ j g R' γ (hv _) hfs hγ0 hγR
      hj hjs hg hgA) ?_
    exact mul_le_mul_of_nonneg_right hQv (by positivity)
  obtain ⟨sel, hsel⟩ := D.exists_sel' t₀ capm tmax τf Qf dF AF (fun S Γ hΓ => sF' (dF S Γ hΓ))
    hinj (fun S Γ hΓ => hsd _) hτall hmono hτ0 hbadall hv hsum
  refine ⟨D.net sel, D.net_WF sel, D.net_typed sel, D.wireCount_eq sel, ?_⟩
  intro free pin m t hm ht hmf
  exact D.affSep_of_goodSel sel free pin t t₀ m (τf m t) (hτ0 m t) hmf (hsel m t hm ht)

end Data

end Thm12

end

end SelectiveLookup
