module

public import Thm12_Cfg

/-!
# Theorem 12: the net of a regime

`Thm12.Data.net_of_data` assembles everything: from the maps of the scales and
the numerical facts of a regime it produces one net, with its exact wire count,
which is well formed, typed, and affinely separating at every pair of
parameters `(m, t)` in range.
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

theorem dim_le_pdim {S : Finset (Fin B × Fin b)} {Γ : Finset (ℕ × ℕ)} {hΓ : ∀ g ∈ Γ, g.1 ≤ 2}
    {d : ℕ} {A : Vec d →ₗ[ZMod 2] Vec (D.base.pdim S Γ hΓ)} (hA : Function.Injective A) :
    d ≤ D.base.pdim S Γ hΓ := by
  have h := LinearMap.finrank_le_finrank_of_injective (f := A) hA
  rwa [Module.finrank_fin_fun, Module.finrank_fin_fun] at h

/-- **The net of a regime.** -/
theorem net_of_data (t₀ capm tmax r R' : ℕ) (γ Qmax : ℝ) (τf : ℕ → ℕ → ℝ)
    (sF' : ℕ → ℕ) (iOf : Finset (Fin B × Fin b) → Fin D.J) (Wm Tm : Fin D.J → ℕ)
    (hv : ∀ i, 0 < (D.am i).v)
    (hmap : ∀ i : Fin D.J, ∀ X : Fin (B * b) → Bool, Wm i ≤ wt X → wt X ≤ Tm i →
      |(∑ p : Fin (D.am i).v, tableSign (mapVal (D.am i).f (D.am i).h X p)) /
        (D.am i).v| ≤ γ)
    (hW2 : ∀ i, 2 ≤ Wm i)
    (hdir : ∀ i : Fin D.J, Real.exp ((Wm i - 1 : ℕ)) *
      ((((B * b : ℕ) : ℝ) + ((Wm i - 1 : ℕ) : ℝ)) / ((Wm i - 1 : ℕ) : ℝ)) ^ (Wm i - 1) < 2 ^ r)
    (hT : ∀ S : Finset (Fin B × Fin b), S.card ≤ capm → S.card ≤ Tm (iOf S))
    (hγ0 : 0 ≤ γ) (hγR : γ * 2 ^ (R' + 2) ≤ 1)
    (hsd : ∀ d, sF' d ≤ d)
    (hτ0 : ∀ m g : ℕ, 0 ≤ τf m g) (hmono : ∀ m g g' : ℕ, g ≤ g' → τf m g ≤ τf m g')
    (hτs : ∀ (S : Finset (Fin B × Fin b)) (Γ : Finset (ℕ × ℕ)) (d : ℕ),
      S.card ≤ capm → Γ.card ≤ tmax → S.card ≤ Γ.card + r + d → d ≤ S.card →
      (1 / 2 ^ sF' d : ℝ) ≤ τf S.card Γ.card ^ 4)
    (hQ : ∀ (S : Finset (Fin B × Fin b)) (Γ : Finset (ℕ × ℕ)) (d : ℕ) (y : Word b → Bool),
      S.card ≤ capm → Γ.card ≤ tmax → S.card ≤ Γ.card + r + d → d ≤ S.card → t₀ ≤ wtT y →
      ∃ j g : ℕ, 1 ≤ j ∧ j ≤ d - sF' d ∧ 2 * (d + 1) + 1 ≤ g ∧ 2 * g ≤ (D.act y).card ∧
        ((2 : ℝ) ^ (j * d) * (1 / 2 ^ R' : ℝ) ^ g + 2 ^ (j * (j + 1) / 2) * 2 ^ (4 * d + 6)) /
          2 ^ ((d - sF' d - 1) * j) ≤ Qmax)
    (hQ0 : 0 ≤ Qmax)
    (hsum : ((D.cfgs capm tmax).card : ℝ) * (D.heavy t₀).card * Qmax < 1) :
    ∃ N : Net5 b B, N.WF ∧ N.Typed ∧
      N.wireCount = (B * b + 2 ^ b) + (D.J * (16 * (B * b)) + 2 ^ b + D.JT * (16 * 2 ^ b)) +
        ((∑ i : Fin D.J, (D.am i).v * (D.am i).K) + 2 ^ b +
          ∑ j : Fin D.JT, (D.tm j).v * (D.tm j).K) + 4 * (D.J * D.E) ∧
      ∀ (free : Finset (Fin B × Fin b)) (pin : Fin B → Word b) (m t : ℕ),
        m ≤ capm → t ≤ tmax → m ≤ free.card → N.AffSep free pin t t₀ (τf m t) := by
  classical
  have hdata := D.cfg_data capm tmax r iOf Wm Tm γ hmap hW2 hdir hT
  choose dF AF hinj hcfg using hdata
  have hτall : ∀ S Γ hΓ, (S, Γ) ∈ D.cfgs capm tmax →
      (1 / 2 ^ sF' (dF S Γ hΓ) : ℝ) ≤ τf S.card Γ.card ^ 4 := by
    intro S Γ hΓ hc
    obtain ⟨-, hS, hΓc⟩ := D.mem_cfgs.mp hc
    have h1 : S.card ≤ Γ.card + r + dF S Γ hΓ := by
      have h2 := D.base.card_le_pdim S Γ hΓ
      have h3 := (hcfg S Γ hΓ hc).1
      omega
    exact hτs S Γ (dF S Γ hΓ) hS hΓc h1
      (le_trans (D.dim_le_pdim (hinj S Γ hΓ)) (D.base.pdim_le S Γ hΓ))
  have hbadall : ∀ (S : Finset (Fin B × Fin b)) (Γ : Finset (ℕ × ℕ)) (hΓ : ∀ g ∈ Γ, g.1 ≤ 2),
      (S, Γ) ∈ D.cfgs capm tmax → ∀ y ∈ D.heavy t₀,
      ((univ.filter fun sel : D.Sel => 2 ^ (dF S Γ hΓ - sF' (dF S Γ hΓ)) <
        (kerZ (D.muF S Γ hΓ (AF S Γ hΓ) sel) (D.actF y)).card).card : ℝ) ≤
          Qmax * Fintype.card D.Sel := by
    intro S Γ hΓ hc y hy
    obtain ⟨-, hS, hΓc⟩ := D.mem_cfgs.mp hc
    obtain ⟨hp, hfs⟩ := hcfg S Γ hΓ hc
    have hdle : dF S Γ hΓ ≤ S.card :=
      le_trans (D.dim_le_pdim (hinj S Γ hΓ)) (D.base.pdim_le S Γ hΓ)
    have h1 : S.card ≤ Γ.card + r + dF S Γ hΓ := by
      have h2 := D.base.card_le_pdim S Γ hΓ
      omega
    obtain ⟨j, g, hj, hjs, hg, hgA, hQv⟩ :=
      hQ S Γ (dF S Γ hΓ) y hS hΓc h1 hdle (mem_filter.mp hy).2
    refine le_trans (D.bad_le S Γ hΓ (AF S Γ hΓ) (iOf S) y _ j g R' γ (hv _) hfs hγ0 hγR
      hj hjs hg hgA) ?_
    exact mul_le_mul_of_nonneg_right hQv (by positivity)
  obtain ⟨sel, hsel⟩ := D.exists_sel t₀ capm tmax τf Qmax dF AF (fun S Γ hΓ => sF' (dF S Γ hΓ))
    hinj (fun S Γ hΓ => hsd _) hτall hmono hτ0 hbadall hQ0 hv hsum
  refine ⟨D.net sel, D.net_WF sel, D.net_typed sel, D.wireCount_eq sel, ?_⟩
  intro free pin m t hm ht hmf
  exact D.affSep_of_goodSel sel free pin t t₀ m (τf m t) (hτ0 m t) hmf (hsel m t hm ht)

end Data

end Thm12

end

end SelectiveLookup
