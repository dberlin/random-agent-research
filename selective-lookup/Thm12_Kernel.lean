module

public import Thm12_Dyad
public import Thm12_Anti

/-!
# Theorem 12: the polar-kernel bound

`Thm12.bad_kernel_count` bounds the number of choices of row pairs whose polar
form has a kernel of size more than `2 ^ (d - s)`.  The route is: a large
kernel contains many linearly independent `j`-tuples (`Thm12.card_indep_ge`),
for a fixed independent tuple the vanishing of the `j * d` coordinates
`(i,k) ↦ Z(u_i, e_k)` is an anticoncentration event (`Thm12.anti_fam`), and
the characters of those coordinates have small bias sum (`Thm12.dyadic_fam`).
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped Classical

noncomputable section

namespace Thm12

open Thm6S

variable {d : ℕ}

/-- **The polar-kernel count.** -/
theorem bad_kernel_count {w' : ℕ} {Λ : Type} [Fintype Λ]
    (lt : Λ → Vec d) (G : Finset Λ) (hG : G.Nonempty) (Act : Finset (Fin w'))
    (γ : ℝ) (hν : FS (nu lt G) γ) (hγ : 0 ≤ γ) (s j g R : ℕ)
    (hγR : γ * 2 ^ (R + 2) ≤ 1) (hj : 1 ≤ j) (hjs : j ≤ d - s)
    (hg : KK 0 * (d + 1) + 1 ≤ g) (hgA : 2 * g ≤ Act.card) :
    ((univ.filter fun sel : Fin w' → Fin 2 → Λ =>
        2 ^ (d - s) < (kerZ (fun l jj => lt (sel l jj)) Act).card).card : ℝ) *
          2 ^ ((d - s - 1) * j) ≤
      2 ^ (j * d) * ((Fintype.card Λ : ℝ) ^ (2 * w') *
        (2 ^ Act.card * (1 - ((G.card : ℝ) / Fintype.card Λ) ^ 2) ^ (Act.card / 2) +
          (2 ^ (j * d) * (1 / 2 ^ R : ℝ) ^ g +
            2 ^ (ut j).card * 2 ^ (2 * KK 0 * (d + 1) + 2)) / 2 ^ (j * d))) := by
  classical
  have hNe : Nonempty G := hG.coe_sort
  set K : (Fin w' → Fin 2 → Λ) → Finset (Vec d) :=
    fun sel => kerZ (fun l jj => lt (sel l jj)) Act with hK
  set Bad : Finset (Fin w' → Fin 2 → Λ) := univ.filter fun sel => 2 ^ (d - s) < (K sel).card
    with hBad
  set Sb : ℝ := 2 ^ (j * d) * (1 / 2 ^ R : ℝ) ^ g +
      2 ^ (ut j).card * 2 ^ (2 * KK 0 * (d + 1) + 2) with hSb
  set B₀ : ℝ := (Fintype.card Λ : ℝ) ^ (2 * w') *
      (2 ^ Act.card * (1 - ((G.card : ℝ) / Fintype.card Λ) ^ 2) ^ (Act.card / 2) +
        Sb / 2 ^ (j * d)) with hB₀
  -- a large kernel has many independent tuples
  have hA : ∀ sel ∈ Bad, 2 ^ ((d - s - 1) * j) ≤ (indepIn (K sel) j).card := by
    intro sel hsel
    have hKc : 2 ^ (d - s) < (K sel).card := (mem_filter.mp hsel).2
    refine le_trans ?_ (card_indep_ge (K sel) j)
    have hterm : ∀ i ∈ range j, 2 ^ (d - s - 1) ≤ (K sel).card - 2 ^ i := by
      intro i hi
      have hij : i ≤ d - s - 1 := by have := mem_range.mp hi; omega
      have h2 : (2 : ℕ) ^ i ≤ 2 ^ (d - s - 1) := Nat.pow_le_pow_right (by norm_num) hij
      have h3 : (2 : ℕ) ^ (d - s) = 2 ^ (d - s - 1) * 2 := by
        rw [← pow_succ]
        congr 1
        omega
      omega
    calc (2 : ℕ) ^ ((d - s - 1) * j) = ∏ _i ∈ range j, 2 ^ (d - s - 1) := by
          rw [prod_const, card_range, ← pow_mul]
      _ ≤ ∏ i ∈ range j, ((K sel).card - 2 ^ i) := Finset.prod_le_prod hterm
  -- the anticoncentration bound for a fixed independent tuple
  have hone : ∀ u : Fin j → Vec d, Indep u →
      ((Bad.filter fun sel => (∀ i, u i ∈ K sel) ∧ Indep u).card : ℝ) ≤ B₀ := by
    intro u hu
    have hsub : (Bad.filter fun sel => (∀ i, u i ∈ K sel) ∧ Indep u) ⊆
        univ.filter fun sel : Fin w' → Fin 2 → Λ =>
          Xu u (fun l jj => lt (sel l jj)) Act = 0 := by
      intro sel hsel
      have h2 := (mem_filter.mp hsel).2.1
      exact mem_filter.mpr ⟨mem_univ _, (Xu_eq_zero_iff u _ Act).mpr h2⟩
    have hS : ∀ g' : ℕ, Act.card ≤ 2 * g' →
        (∑ c : Fin j × Fin d → ZMod 2, |bias (nu lt G) (bilU u (wOf c))| ^ g') ≤ Sb := by
      intro g' hg'
      have hgg : g ≤ g' := by omega
      refine (dyadic_fam (nu lt G) γ hν hγ hu g' R (by omega) hγR).trans ?_
      refine add_le_add ?_ le_rfl
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact pow_le_pow_of_le_one (by positivity) (by
        rw [div_le_one (by positivity)]
        exact one_le_pow₀ (by norm_num)) hgg
    have hmain := anti_fam (κ := Fin j × Fin d) lt G hG Act
      (fun sel => Xu u (fun l jj => lt (sel l jj)) Act)
      (fun c => bilU u (wOf c)) 0
      (by
        intro c sel
        rw [char_X u (fun l jj => lt (sel l jj)) Act c]
        refine sum_congr rfl fun l _ => ?_
        congr 1
        exact pv_eta (fun jj => lt (sel l jj)))
      Sb hS
    have hcard : (Fintype.card (Fin j × Fin d) : ℕ) = j * d := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    rw [hcard] at hmain
    calc ((Bad.filter fun sel => (∀ i, u i ∈ K sel) ∧ Indep u).card : ℝ)
        ≤ ((univ.filter fun sel : Fin w' → Fin 2 → Λ =>
            Xu u (fun l jj => lt (sel l jj)) Act = 0).card : ℝ) := by
          exact_mod_cast card_le_card hsub
      _ ≤ B₀ := hmain
  have hGle : (G.card : ℝ) ≤ Fintype.card Λ := by exact_mod_cast card_le_univ G
  have hΛpos : (0 : ℝ) < Fintype.card Λ := by
    obtain ⟨x, -⟩ := hG
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨x⟩
  have hq0 : (0 : ℝ) ≤ 1 - ((G.card : ℝ) / Fintype.card Λ) ^ 2 := by
    have h1 : (G.card : ℝ) / Fintype.card Λ ≤ 1 := div_le_one_of_le₀ hGle hΛpos.le
    have h2 : (0 : ℝ) ≤ (G.card : ℝ) / Fintype.card Λ := by positivity
    nlinarith
  have hSbnn : (0 : ℝ) ≤ Sb := by rw [hSb]; positivity
  have hB₀nn : 0 ≤ B₀ := by
    rw [hB₀]
    have h1 : (0 : ℝ) ≤ 2 ^ Act.card * (1 - ((G.card : ℝ) / Fintype.card Λ) ^ 2) ^ (Act.card / 2) :=
      mul_nonneg (by positivity) (pow_nonneg hq0 _)
    have h2 : (0 : ℝ) ≤ Sb / 2 ^ (j * d) := by positivity
    have h3 : (0 : ℝ) ≤ (Fintype.card Λ : ℝ) ^ (2 * w') := by positivity
    exact mul_nonneg h3 (by linarith)
  -- double counting
  have hswap : ∑ sel ∈ Bad, ((indepIn (K sel) j).card : ℝ) =
      ∑ u : Fin j → Vec d, ((Bad.filter fun sel => (∀ i, u i ∈ K sel) ∧ Indep u).card : ℝ) := by
    have e1 : ∀ sel, ((indepIn (K sel) j).card : ℝ) =
        ∑ u : Fin j → Vec d, if (∀ i, u i ∈ K sel) ∧ Indep u then (1 : ℝ) else 0 := by
      intro sel
      rw [indepIn, card_filter]
      push_cast
      rfl
    simp only [e1]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [card_filter]
    push_cast
    rfl
  have hle1 : (Bad.card : ℝ) * 2 ^ ((d - s - 1) * j) ≤
      ∑ sel ∈ Bad, ((indepIn (K sel) j).card : ℝ) := by
    calc (Bad.card : ℝ) * 2 ^ ((d - s - 1) * j) = ∑ _sel ∈ Bad, (2 : ℝ) ^ ((d - s - 1) * j) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ sel ∈ Bad, ((indepIn (K sel) j).card : ℝ) :=
          sum_le_sum fun sel hsel => by exact_mod_cast hA sel hsel
  have hle2 : ∑ u : Fin j → Vec d,
      ((Bad.filter fun sel => (∀ i, u i ∈ K sel) ∧ Indep u).card : ℝ) ≤ 2 ^ (j * d) * B₀ := by
    have hterm : ∀ u : Fin j → Vec d,
        ((Bad.filter fun sel => (∀ i, u i ∈ K sel) ∧ Indep u).card : ℝ) ≤ B₀ := by
      intro u
      by_cases hu : Indep u
      · exact hone u hu
      · have he : (Bad.filter fun sel => (∀ i, u i ∈ K sel) ∧ Indep u) = ∅ :=
          filter_false_of_mem fun sel _ hcon => hu hcon.2
        rw [he]
        simpa using hB₀nn
    calc ∑ u : Fin j → Vec d, ((Bad.filter fun sel => (∀ i, u i ∈ K sel) ∧ Indep u).card : ℝ)
        ≤ ∑ _u : Fin j → Vec d, B₀ := sum_le_sum fun u _ => hterm u
      _ = (Fintype.card (Fin j → Vec d) : ℝ) * B₀ := by rw [sum_const, card_univ, nsmul_eq_mul]
      _ = 2 ^ (j * d) * B₀ := by
          congr 1
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fun, ZMod.card, Fintype.card_fin]
          push_cast
          rw [← pow_mul, Nat.mul_comm d j]
  calc (Bad.card : ℝ) * 2 ^ ((d - s - 1) * j)
      ≤ ∑ sel ∈ Bad, ((indepIn (K sel) j).card : ℝ) := hle1
    _ = ∑ u : Fin j → Vec d,
          ((Bad.filter fun sel => (∀ i, u i ∈ K sel) ∧ Indep u).card : ℝ) := hswap
    _ ≤ 2 ^ (j * d) * B₀ := hle2

end Thm12

end

end SelectiveLookup
