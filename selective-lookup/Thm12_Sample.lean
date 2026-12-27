module

public import Thm12_Kernel

/-!
# Theorem 12: the sampled bound for one direction space

`Thm12.sample_good12`: outside the bad choices (those whose polar form has a
big kernel) every translate of the direction space has bias at most
`2 ^ (-s/4)`; `Thm12.badSel12_card` is the count of bad choices, from
`Thm12.bad_kernel_count`.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped Classical

noncomputable section

namespace Thm12

open Thm6S

variable {d w' : ℕ} {Λ : Type} [Fintype Λ]

/-- The choices whose polar form has a big kernel. -/
def badSel12 (lt : Λ → Vec d) (Act : Finset (Fin w')) (s : ℕ) :
    Finset (Fin w' → Fin 2 → Λ) :=
  univ.filter fun sel => 2 ^ (d - s) < (kerZ (fun l jj => lt (sel l jj)) Act).card

/-- **Outside the bad choices every translate has small bias.** -/
theorem sample_good12 (lt : Λ → Vec d) (Act : Finset (Fin w')) (s : ℕ) (hs : s ≤ d)
    (sel : Fin w' → Fin 2 → Λ) (hsel : sel ∉ badSel12 lt Act s)
    (α : Fin w' → Fin 2 → ZMod 2) :
    |avg fun c : Vec d => sgn (∑ i ∈ Act, ∏ jj, (α i jj + lt (sel i jj) ⬝ᵥ c))| ^ 4 ≤
      1 / 2 ^ s := by
  have h1 := gcs_poly (k' := 1) α (fun i jj => lt (sel i jj)) Act
  have h2 : bias (fun v : Vec d => v) (Zf (fun i jj => lt (sel i jj)) Act) =
      (kerZ (fun l jj => lt (sel l jj)) Act).card / 2 ^ d := bias_eq_ker _ Act
  have h3 : (kerZ (fun l jj => lt (sel l jj)) Act).card ≤ 2 ^ (d - s) := by
    by_contra hc
    exact hsel (mem_filter.mpr ⟨mem_univ _, by omega⟩)
  have h4 : ((kerZ (fun l jj => lt (sel l jj)) Act).card : ℝ) / 2 ^ d ≤ 1 / 2 ^ s := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have h5 : ((kerZ (fun l jj => lt (sel l jj)) Act).card : ℝ) ≤ 2 ^ (d - s) := by
      exact_mod_cast h3
    calc ((kerZ (fun l jj => lt (sel l jj)) Act).card : ℝ) * 2 ^ s ≤ 2 ^ (d - s) * 2 ^ s :=
          mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = 2 ^ d := by
          rw [← pow_add]
          congr 1
          omega
  calc |avg fun c : Vec d => sgn (∑ i ∈ Act, ∏ jj, (α i jj + lt (sel i jj) ⬝ᵥ c))| ^ 4
      ≤ bias (fun v : Vec d => v) (Zf (fun i jj => lt (sel i jj)) Act) := by
        simpa using h1
    _ ≤ 1 / 2 ^ s := by rw [h2]; exact h4

/-- **The count of bad choices.** -/
theorem badSel12_card (lt : Λ → Vec d) (G : Finset Λ) (hG : G.Nonempty) (Act : Finset (Fin w'))
    (γ : ℝ) (hν : FS (nu lt G) γ) (hγ : 0 ≤ γ) (s j g R : ℕ)
    (hγR : γ * 2 ^ (R + 2) ≤ 1) (hj : 1 ≤ j) (hjs : j ≤ d - s)
    (hg : KK 0 * (d + 1) + 1 ≤ g) (hgA : 2 * g ≤ Act.card) :
    ((badSel12 lt Act s).card : ℝ) * 2 ^ ((d - s - 1) * j) ≤
      2 ^ (j * d) * ((Fintype.card Λ : ℝ) ^ (2 * w') *
        (2 ^ Act.card * (1 - ((G.card : ℝ) / Fintype.card Λ) ^ 2) ^ (Act.card / 2) +
          (2 ^ (j * d) * (1 / 2 ^ R : ℝ) ^ g +
            2 ^ (ut j).card * 2 ^ (2 * KK 0 * (d + 1) + 2)) / 2 ^ (j * d))) :=
  bad_kernel_count lt G hG Act γ hν hγ s j g R hγR hj hjs hg hgA

end Thm12

end

end SelectiveLookup
