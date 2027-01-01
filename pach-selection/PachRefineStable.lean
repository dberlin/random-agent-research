module

public import PachRefineCenterLaw

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Finset WithLp

theorem stable_centers {d : ℕ} {Ω : Type} [Fintype Ω] (X : Ω → Fin d → ℝ) (p : Ω → ℝ)
    (hd : 16 ≤ d) (hu : ∀ j, ‖toLp 2 (X j)‖ = 1) (hp : ∀ j, 0 < p j) (hs : ∑ j, p j = 1)
    {r : ℝ} (hr : 2 ≤ r*d) (hr' : r ≤ 1) : Nonempty (Stable X p r) := by
  classical
  obtain ⟨S,core,locality⟩ := stable_core X p hd hu hs hr hr'
  have pos : 0 < d := by omega
  have rp := radius_pos hr
  have hb := mul_pos (ballKappa_pos pos) (pow_pos rp d)
  let K := keptCells X p r S
  have lower : (∑ j ∈ S, p j)-1/(d:ℝ)^12 ≤ ∑ t ∈ K, joint X p r S t :=
    mass_kept X p r S pos rp hb
  have paid : 1-1/(d:ℝ)^10 ≤ ∑ t ∈ K, joint X p r S t :=
    (le_sub_iff_add_le.mpr core).trans lower
  have ne : K.Nonempty := by
    have hi : 1 < (d:ℝ) := by exact_mod_cast (show 1 < d by omega)
    have small : 0 < 1-1/(d:ℝ)^10 := by
      rw [sub_pos,div_lt_iff₀ (pow_pos (zero_lt_one.trans hi) 10),one_mul]
      exact one_lt_pow₀ hi (by decide)
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at paid
    exact small.not_ge paid
  choose A hA using fun t : ↥K => representative X p r S t.property
  refine ⟨{
    I := ↥K
    fin := inferInstance
    ne := ⟨⟨ne.choose,ne.choose_spec⟩⟩
    A := A
    ν := fun t => posterior p t.val
    L := fun t => joint X p r S t.val
    V := size X r S
    nn := fun t j => div_nonneg (portion_nn p hp t.val j) (mass_pos X p r S pos rp t.property).le
    total := fun t => posterior_total p (mass_pos X p r S pos rp t.property)
    support := hA
    lnn := fun t => joint_nn X p r S hp hb t.val
    dom := posterior_dom X p r S pos rp hp
    kept := paid.trans_eq (sum_attach K (joint X p r S)).symm
    density := fun t => posterior_bound X p r S pos rp hp t.property
    stable := fun T h => locality T (lower.trans (covered_mass X p r S pos rp hp T h))
  }⟩

end PachSelection.Refine
