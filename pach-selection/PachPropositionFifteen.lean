module

public import PachUnitRows

@[expose] public section
noncomputable section
namespace PachSelection.Spherical
open Finset Real
variable {n : ℕ}

lemma regular_volume {S : Simplex n} {r : ℝ} (hS : S.Regular r) (hr : 0 ≤ r) (hr' : r < 1) :
    S.volume = (factor (√r / √(1-r))).moment n := by
  simpa only [Simplex.volume,card_univ,Fintype.card_fin] using
    regular_chance univ S.independent hr hr' hS

lemma regular_angle {S : Simplex n} {r : ℝ} (hS : S.Regular r) (hr : 0 ≤ r) (hr' : r < 1)
    (i : Fin n) : S.angle i = (factor (√r / √(1-r))).moment (n-1) := by
  simpa only [Simplex.angle,deletion,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
    using regular_chance (univ.erase i) S.independent hr hr' hS

/-- The regular product of the `n` deletion probabilities is strictly
below the coplanar benchmark, even when `r=0`. -/
theorem regular_product_gap (hn : 4 ≤ n) {S : Simplex n} {r : ℝ} (hS : S.Regular r)
    (hr : 0 ≤ r) (hr' : r < 1) : 0 < S.volume ∧ S.volume < 1/2 ∧
    (∏ i, S.angle i) < S.volume^(n-2)*(1/4+S.volume/2)^2 := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+4 := ⟨n-4,by omega⟩
  let F := factor (√r / √(1-r))
  simp only [regular_volume hS hr hr',regular_angle hS hr hr',prod_const,card_univ,Fintype.card_fin]
  exact ⟨F.moment_pos _,F.moment_lt_half (m+2),F.strict_product m⟩

/-- Proposition 15. At precisely the same normalized spherical volume,
a nondegenerate simplex has strictly larger geometric mean of all its
vertex angles. No statement about improving their minimum is made. -/
theorem proposition15 (hn : 4 ≤ n) {S : Simplex n} {r : ℝ} (hS : S.Regular r)
    (hr : 0 ≤ r) (hr' : r < 1) :
    ∃ U : Simplex n, U.volume = S.volume ∧ S.geometricMean < U.geometricMean := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
  obtain ⟨hp,hp',hq⟩ := regular_product_gap hn hS hr hr'
  obtain ⟨U,hU,hgt⟩ := Simplex.realize m hp hp' hq
  refine ⟨U,hU,rpow_lt_rpow ?_ hgt (by positivity)⟩
  exact prod_nonneg fun _ _ => chance_nonneg _ _

end PachSelection.Spherical
