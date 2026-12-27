module

public import Theorem8Statement

/-!
# Theorem 8: sampling masks, as counting

Two ingredients of "Covering read patterns".

* `exists_hitting_list`: if each pattern is avoided by a `π`-fraction of the sample space
  and `|Pat| (1 - π)^N < 1`, then some list of `N` samples avoids every pattern. This is the
  union bound, proved as a count of the `N`-tuples that fail.
* `choose_ratio_ge`: `binom(u, ℓ) / binom(b, ℓ) ≥ (u/b)^(2ℓ)` for `2ℓ ≤ u ≤ b`, the chance
  that a uniform `ℓ`-subset of a row avoids all its read bits.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

namespace ReadPrice

open Finset Real
open scoped Classical BigOperators

noncomputable section

/-- The union bound as a count of failing samples. -/
theorem exists_hitting_list {Ω Pat : Type*} [Fintype Ω] [Nonempty Ω] [Fintype Pat]
    (Good : Pat → Finset Ω) (N : ℕ) (pr : ℝ)
    (hpr : ∀ P, pr * (Fintype.card Ω : ℝ) ≤ ((Good P).card : ℝ))
    (h : (Fintype.card Pat : ℝ) * (1 - pr) ^ N < 1) :
    ∃ f : Fin N → Ω, ∀ P, ∃ i, f i ∈ Good P := by
  classical
  have hΩ : 0 < Fintype.card Ω := Fintype.card_pos
  have hΩR : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast hΩ
  set Bad : Pat → Finset (Fin N → Ω) := fun P => Fintype.piFinset fun _ => univ \ Good P
    with hBad
  have hcardBad : ∀ P, ((Bad P).card : ℝ) ≤ ((1 - pr) * (Fintype.card Ω : ℝ)) ^ N := by
    intro P
    have hsub : (Good P).card ≤ Fintype.card Ω := (card_le_univ (Good P)).trans_eq card_univ
    have hsubR : ((Good P).card : ℝ) ≤ (Fintype.card Ω : ℝ) := by exact_mod_cast hsub
    have hc : (Bad P).card = (Fintype.card Ω - (Good P).card) ^ N := by
      rw [hBad]
      simp only [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
      congr 1
      rw [Finset.card_univ_sdiff]
    rw [hc, Nat.cast_pow, Nat.cast_sub hsub]
    refine pow_le_pow_left₀ (by linarith) ?_ N
    nlinarith [hpr P]
  have hsum : ((univ.biUnion Bad).card : ℝ) < ((Fintype.card Ω : ℝ)) ^ N := by
    calc ((univ.biUnion Bad).card : ℝ) ≤ ∑ P : Pat, ((Bad P).card : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ ∑ _P : Pat, ((1 - pr) * (Fintype.card Ω : ℝ)) ^ N :=
          sum_le_sum fun P _ => hcardBad P
      _ = (Fintype.card Pat : ℝ) * ((1 - pr) ^ N * (Fintype.card Ω : ℝ) ^ N) := by
          rw [sum_const, card_univ, nsmul_eq_mul, mul_pow]
      _ < 1 * (Fintype.card Ω : ℝ) ^ N := by
          rw [← mul_assoc]
          exact mul_lt_mul_of_pos_right h (pow_pos hΩR N)
      _ = (Fintype.card Ω : ℝ) ^ N := one_mul _
  have hlt : (univ.biUnion Bad).card < Fintype.card (Fin N → Ω) := by
    have hcf : ((Fintype.card Ω : ℝ)) ^ N = (Fintype.card (Fin N → Ω) : ℝ) := by
      simp
    rw [hcf] at hsum
    exact_mod_cast hsum
  have hex : ∃ f : Fin N → Ω, f ∉ univ.biUnion Bad := by
    by_contra hall
    have hsub : (univ : Finset (Fin N → Ω)) ⊆ univ.biUnion Bad :=
      fun f _ => not_not.mp fun hf => hall ⟨f, hf⟩
    have hcc := card_le_card hsub
    rw [card_univ] at hcc
    omega
  obtain ⟨f, hf⟩ := hex
  refine ⟨f, fun P => ?_⟩
  have hnb : f ∉ Bad P := fun hb => hf (mem_biUnion.mpr ⟨P, mem_univ P, hb⟩)
  rw [hBad] at hnb
  simp only [Fintype.mem_piFinset, mem_sdiff, mem_univ, true_and, not_forall, not_not] at hnb
  exact hnb

/-- `binom(u, ℓ) / binom(b, ℓ) ≥ (u/b)^(2ℓ)` for `2 ℓ ≤ u ≤ b`. -/
theorem choose_ratio_ge (b u ℓ : ℕ) (hu : 2 * ℓ ≤ u) (hub : u ≤ b) (hb : 0 < b) :
    ((u : ℝ) / b) ^ (2 * ℓ) * (b.choose ℓ : ℝ) ≤ (u.choose ℓ : ℝ) := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hfac : (0 : ℝ) < (Nat.factorial ℓ : ℝ) := by exact_mod_cast Nat.factorial_pos ℓ
  have hdb : (Nat.factorial ℓ : ℝ) * (b.choose ℓ : ℝ) = ∏ i ∈ range ℓ, ((b : ℝ) - i) := by
    have h2 : ((b.descFactorial ℓ : ℕ) : ℝ) = ∏ i ∈ range ℓ, ((b : ℝ) - i) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      refine prod_congr rfl fun i hi => ?_
      have hir := mem_range.mp hi
      exact Nat.cast_sub (by omega)
    rw [← h2, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    ring
  have hdu : (Nat.factorial ℓ : ℝ) * (u.choose ℓ : ℝ) = ∏ i ∈ range ℓ, ((u : ℝ) - i) := by
    have h2 : ((u.descFactorial ℓ : ℕ) : ℝ) = ∏ i ∈ range ℓ, ((u : ℝ) - i) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      refine prod_congr rfl fun i hi => ?_
      have hir := mem_range.mp hi
      exact Nat.cast_sub (by omega)
    rw [← h2, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    ring
  have hkey : ((u : ℝ) / b) ^ (2 * ℓ) * ((Nat.factorial ℓ : ℝ) * (b.choose ℓ : ℝ))
      ≤ (Nat.factorial ℓ : ℝ) * (u.choose ℓ : ℝ) := by
    rw [hdb, hdu, show (2 * ℓ) = ℓ * 2 from Nat.mul_comm 2 ℓ, pow_mul',
      show (((u : ℝ) / b) ^ 2) ^ ℓ = ∏ _i ∈ range ℓ, ((u : ℝ) / b) ^ 2 by
        rw [prod_const, card_range],
      ← prod_mul_distrib]
    refine prod_le_prod₀ (fun i hi => ?_) (fun i hi => ?_)
    · have hir := mem_range.mp hi
      have hib : (i : ℝ) ≤ b := by exact_mod_cast (by omega : i ≤ b)
      have h0 : (0 : ℝ) ≤ (b : ℝ) - i := by linarith
      positivity
    · have hir := mem_range.mp hi
      have hiR : (i : ℝ) < (ℓ : ℝ) := by exact_mod_cast hir
      have h2l : (2 : ℝ) * (ℓ : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
      have hubR : (u : ℝ) ≤ (b : ℝ) := by exact_mod_cast hub
      have hu0 : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg u
      have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have hA : (0 : ℝ) ≤ (b : ℝ) - u := by linarith
      have h2i : (2 : ℝ) * (i : ℝ) ≤ (u : ℝ) := by linarith
      have hB : (0 : ℝ) ≤ (b : ℝ) * u - i * ((b : ℝ) + u) := by
        nlinarith [mul_nonneg hu0 hA,
          mul_le_mul_of_nonneg_right h2i (by linarith : (0 : ℝ) ≤ (b : ℝ) + u)]
      nlinarith [mul_nonneg hA hB]
  refine le_of_mul_le_mul_left ?_ hfac
  calc (Nat.factorial ℓ : ℝ) * (((u : ℝ) / b) ^ (2 * ℓ) * (b.choose ℓ : ℝ))
      = ((u : ℝ) / b) ^ (2 * ℓ) * ((Nat.factorial ℓ : ℝ) * (b.choose ℓ : ℝ)) := by ring
    _ ≤ (Nat.factorial ℓ : ℝ) * (u.choose ℓ : ℝ) := hkey

end

end ReadPrice

end SelectiveLookup
