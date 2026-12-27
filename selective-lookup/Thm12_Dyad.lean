module

public import Thm12_Polar

/-!
# Theorem 12: the dyadic sum over the kernel characters

`Thm12.dyadic_fam` bounds `∑_c |bias ν (bilU u (wOf c))| ^ g`, the sum that
feeds `Thm12.anti_fam`.  The point is that the characters are indexed by
`Fin j × Fin d` rather than by all pairs of coordinates, so the sum has only
`2 ^ (j * d)` terms, and the map to bilinear forms has fibres of size at most
`2 ^ (j (j+1) / 2)` (`Thm12.card_ker_bil`).
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped Classical

noncomputable section

namespace Thm12

open Thm6S

variable {d j : ℕ}

theorem bilU_add (u : Fin j → Vec d) (c c' : Fin j × Fin d → ZMod 2) :
    bilU u (wOf (c + c')) = bilU u (wOf c) + bilU u (wOf c') := by
  funext h
  unfold bilU
  simp only [Pi.add_apply]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold pol
  rw [wOf_add]
  rw [add_dotProduct, add_dotProduct]
  ring

/-- The characters with a biased bilinear form are few. -/
theorem card_bias_le {ι : Type} [Fintype ι] [Nonempty ι] (ν : ι → Vec d) (γ : ℝ)
    (hν : FS ν γ) (hγ : 0 ≤ γ) {u : Fin j → Vec d} (hu : Indep u) (r : ℕ)
    (hγr : γ * 2 ^ (r + 2) ≤ 1) :
    (univ.filter fun c : Fin j × Fin d → ZMod 2 =>
        1 / 2 ^ r ≤ |bias ν (bilU u (wOf c))|).card ≤
      2 ^ (ut j).card * 2 ^ (KK 0 * (r + 1) * (d + 1)) := by
  set s : Finset (Fin j × Fin d → ZMod 2) :=
    univ.filter fun c => 1 / 2 ^ r ≤ |bias ν (bilU u (wOf c))| with hs
  set f : (Fin j × Fin d → ZMod 2) → Form d 2 := fun c => bilU u (wOf c) with hf
  have hfib : ∀ A ∈ s.image f, (s.filter fun c => f c = A).card ≤ 2 ^ (ut j).card := by
    intro A hA
    obtain ⟨c₀, hc₀, rfl⟩ := mem_image.mp hA
    refine le_trans (card_le_card_of_injOn (fun c => c + c₀) ?_ ?_) (card_ker_bil hu)
    · intro c hc
      have hfc : f c = f c₀ := (mem_filter.mp hc).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have := bilU_add u c c₀
      rw [show bilU u (wOf (c + c₀)) = bilU u (wOf c) + bilU u (wOf c₀) from this]
      rw [show bilU u (wOf c) = bilU u (wOf c₀) from hfc]
      funext h
      have : ∀ a : ZMod 2, a + a = 0 := by decide
      simpa using this (bilU u (wOf c₀) h)
    · intro a _ b _ hab
      exact add_right_cancel hab
  have himg : (s.image f).card ≤ (badSet 2 ν (1 / 2 ^ r)).card := by
    refine card_le_card fun A hA => ?_
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hA
    exact mem_filter.mpr ⟨mem_univ _, isML_bilU _ _, (mem_filter.mp hc).2⟩
  have hbad : (badSet 2 ν (1 / 2 ^ r)).card ≤ 2 ^ (KK 0 * (r + 1) * (d + 1) ^ 1) :=
    count1_two ν γ r hν hγ hγr
  have h1 := card_le_mul_card_image (f := f) s (2 ^ (ut j).card) hfib
  calc s.card ≤ 2 ^ (ut j).card * (s.image f).card := h1
    _ ≤ 2 ^ (ut j).card * 2 ^ (KK 0 * (r + 1) * (d + 1)) := by
        refine Nat.mul_le_mul_left _ (himg.trans ?_)
        simpa using hbad

/-- **The dyadic sum of the kernel-character biases.** -/
theorem dyadic_fam {ι : Type} [Fintype ι] [Nonempty ι] (ν : ι → Vec d) (γ : ℝ)
    (hν : FS ν γ) (hγ : 0 ≤ γ) {u : Fin j → Vec d} (hu : Indep u) (g R : ℕ)
    (hg : KK 0 * (d + 1) + 1 ≤ g) (hγR : γ * 2 ^ (R + 2) ≤ 1) :
    (∑ c : Fin j × Fin d → ZMod 2, |bias ν (bilU u (wOf c))| ^ g) ≤
      2 ^ (j * d) * (1 / 2 ^ R : ℝ) ^ g +
        2 ^ (ut j).card * 2 ^ (2 * KK 0 * (d + 1) + 2) := by
  have hcnt : ∀ r ∈ range R, ((univ.filter fun c : Fin j × Fin d → ZMod 2 =>
      1 / 2 ^ (r + 1) ≤ |bias ν (bilU u (wOf c))|).card : ℝ) ≤
        2 ^ (ut j).card * 2 ^ (KK 0 * (r + 2) * (d + 1)) := by
    intro r hr
    have hrR := mem_range.mp hr
    have hc := card_bias_le ν γ hν hγ hu (r + 1) (by
      calc γ * 2 ^ (r + 1 + 2) ≤ γ * 2 ^ (R + 2) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hγ
        _ ≤ 1 := hγR)
    exact_mod_cast hc
  have hpt := fun c : Fin j × Fin d → ZMod 2 =>
    pointwise_dyadic (bias ν (bilU u (wOf c))) (abs_bias_le_one _ _) g R
  calc (∑ c : Fin j × Fin d → ZMod 2, |bias ν (bilU u (wOf c))| ^ g)
      ≤ ∑ c : Fin j × Fin d → ZMod 2, ((1 / 2 ^ R) ^ g + ∑ r ∈ range R,
          (if 1 / 2 ^ (r + 1) ≤ |bias ν (bilU u (wOf c))| then (1 / 2 ^ r : ℝ) ^ g else 0)) :=
        sum_le_sum fun c _ => hpt c
    _ = 2 ^ (j * d) * (1 / 2 ^ R : ℝ) ^ g + ∑ r ∈ range R,
          ((univ.filter fun c : Fin j × Fin d → ZMod 2 =>
            1 / 2 ^ (r + 1) ≤ |bias ν (bilU u (wOf c))|).card : ℝ) * (1 / 2 ^ r) ^ g := by
        rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fun, ZMod.card,
          Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Finset.sum_comm]
        congr 1
        · push_cast; ring
        · refine sum_congr rfl fun r _ => ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ (j * d) * (1 / 2 ^ R : ℝ) ^ g +
          ∑ r ∈ range R, (2 : ℝ) ^ (ut j).card * ((2 : ℝ) ^ (2 * KK 0 * (d + 1)) * (1 / 2) ^ r) := by
        refine add_le_add le_rfl (sum_le_sum fun r hr => ?_)
        refine (mul_le_mul_of_nonneg_right (hcnt r hr) (by positivity)).trans ?_
        rw [div_pow, one_pow, ← pow_mul, mul_one_div, div_pow, one_pow, mul_one_div]
        rw [mul_assoc, mul_div_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, ← pow_add]
        refine pow_le_pow_right₀ (by norm_num) ?_
        have hkey : KK 0 * ((r + 2) * (d + 1)) + r ≤ 2 * KK 0 * (d + 1) + r * g := by
          have e : KK 0 * ((r + 2) * (d + 1)) = 2 * KK 0 * (d + 1) + r * (KK 0 * (d + 1)) := by
            ring
          have hr2 : r * (KK 0 * (d + 1)) + r ≤ r * g := by
            calc r * (KK 0 * (d + 1)) + r = r * (KK 0 * (d + 1) + 1) := by ring
              _ ≤ r * g := Nat.mul_le_mul_left _ hg
          omega
        omega
    _ ≤ 2 ^ (j * d) * (1 / 2 ^ R : ℝ) ^ g +
          2 ^ (ut j).card * 2 ^ (2 * KK 0 * (d + 1) + 2) := by
        refine add_le_add le_rfl ?_
        rw [← mul_sum, ← mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [pow_add]
        have hgeo : (∑ r ∈ range R, ((1 : ℝ) / 2) ^ r) ≤ 2 := sum_geometric_two_le R
        have h1 : (0 : ℝ) ≤ 2 ^ (2 * KK 0 * (d + 1)) := by positivity
        nlinarith

end Thm12

end

end SelectiveLookup
