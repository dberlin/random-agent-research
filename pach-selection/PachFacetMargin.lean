module

public import PachFacetChoice

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights
open Finset

variable {n : ℕ} (F : FacetWeights n)
local notation "ι" => Fin (n+2)

theorem S_le_B (I : Finset ι) : F.S I ≤ F.B I := by
  unfold S B
  exact div_le_div_of_nonneg_right (sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
    le_max_right _ _) (by norm_num)

/-- A uniform bound on one step. The smaller surplus `1/(8q)` still pays for
all negative vertex weights. This avoids summing an arithmetic progression. -/
lemma increment_lower {q r A b e : ℝ} (hq : 4 ≤ q) (hr : 2 ≤ r) (hrq : r ≤ q)
    (hA : 1 ≤ A) (hAq : A ≤ q) (hbq : b ≤ q)
    (he : e = 1 / (8*q)) (hM : q^3 * F.M ≤ 1/100) (hp : 0 ≤ F.P A)
    {d : ℝ} (hd : 0 ≤ d) :
    -(0.15 * F.U + 2 * q^2 * F.M * F.P A) ≤ F.increment r A b e d := by
  have hq0 : 0 < q := by linarith
  have hr0 : 0 ≤ r := by linarith
  have hm := F.M_pos
  have h2 : q^2 * F.M ≤ 1/100 := (mul_le_mul_of_nonneg_right
    (show q^2 ≤ q^3 by nlinarith [mul_nonneg (sq_nonneg q) (show 0 ≤ q-1 by linarith)]) hm.le).trans hM
  have h1 : r * F.M ≤ 1/100 := (mul_le_mul_of_nonneg_right (by nlinarith : r ≤ q^2) hm.le).trans h2
  have den : 0 < 1-r*F.M := by linarith
  have bound (t : ℝ) (htq : t ≤ q) :
      t * r * F.M / (1-r*F.M) ≤ 2 * q^2 * F.M := by
    apply (div_le_iff₀ den).mpr
    have hh : t*r ≤ q^2 := by rw [sq]; exact mul_le_mul htq hrq hr0 hq0.le
    have hh' := mul_le_mul_of_nonneg_right hh hm.le
    nlinarith only [hh', mul_nonneg (show 0 ≤ q^2 * F.M by positivity)
      (show 0 ≤ 1-2*r*F.M by linarith)]
  have costU : e*r + b*r*F.M / (1-r*F.M) ≤ 0.15 := by
    have her : e*r ≤ 1/8 := by rw [he, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
    linarith [bound b hbq]
  have costP : r*(r-1)*F.M / (1-r*F.M) ≤ 2*q^2*F.M := by
    rw [mul_comm r (r-1)]
    exact bound _ (by linarith)
  have costD : 0 ≤ e - (r*F.M + 2*F.M*(r-1)*A)/(1-r*F.M) := by
    have hprod : (r-1)*A ≤ q^2 := by
      rw [sq]
      exact mul_le_mul (by linarith) hAq (by linarith) hq0.le
    have hnum : r*F.M + 2*F.M*(r-1)*A ≤ 3*q^2*F.M := by
      linarith only [mul_le_mul_of_nonneg_right hprod hm.le,
        mul_le_mul_of_nonneg_right (by nlinarith : r ≤ q^2) hm.le]
    rw [sub_nonneg, he, div_le_div_iff₀ den (by positivity)]
    linarith only [hM, h1, mul_le_mul_of_nonneg_right hnum hq0.le]
  unfold increment
  linarith only [mul_le_mul_of_nonneg_right costU F.U_nonneg,
    mul_le_mul_of_nonneg_right costP hp, mul_nonneg costD hd]

/-- Theorem 13: a strict and quantitative margin on a selected set, allowing
both signs of the correlations. `n+2` here is the number of facets. -/
theorem small_selection (q : ℕ) (hq : 4 ≤ q)
    (hM : F.M ≤ 1 / (100 * (q : ℝ)^4)) (hn : ∃ i j, i ≠ j ∧ F.x i j ≠ s n) :
    ∃ I : Finset ι, I.card = q ∧ 0 < F.B I ∧ F.B I ≤ 5 * (q : ℝ)^2 * F.S I := by
  let Q : ℝ := q
  let e := 1 / (8*Q)
  let A := a q e 2
  have hQ : 4 ≤ Q := by unfold Q; exact_mod_cast hq
  have hQ0 : 0 < Q := by linarith
  have he : 0 < e := by unfold e; positivity
  have hm := F.M_pos
  have hM4 : Q^4 * F.M ≤ 1/100 := by
    change F.M ≤ 1 / (100 * Q^4) at hM
    rw [le_div_iff₀ (by positivity)] at hM
    linarith only [hM]
  have hM3 : Q^3 * F.M ≤ 1/100 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hm.le) hM4
    nlinarith [mul_nonneg (show 0 ≤ Q^3 by positivity) (show 0 ≤ Q-1 by linarith)]
  have hM1 : Q * F.M ≤ 1/100 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hm.le) hM3
    nlinarith [mul_nonneg hQ0.le (show 0 ≤ Q^2 - 1 by nlinarith)]
  have heQ : Q * e = 1/8 := by unfold e; field_simp
  have hAe : A = (Q-2)*(1+e) + 1/5 := by simp [A, a, Q]
  have hA : 1 ≤ A := by nlinarith
  have hAq : A ≤ Q := by nlinarith
  have hcoef : Q-1 ≤ coeff A F.M := by
    unfold coeff
    have hh : 0.8 ≤ (1 - A * F.M) / (1 - F.M) := by
      rw [le_div_iff₀ (by nlinarith : 0 < 1 - F.M)]
      linarith [mul_le_mul_of_nonneg_right hAq hm.le]
    nlinarith [mul_nonneg (show 0 ≤ Q-2 by linarith) he.le]
  obtain ⟨hP, I, cards, _, _, htotal⟩ := F.selection q hq e he
    (show (Q-1)*F.M < 1 by linarith) (show 0 < coeff A F.M by linarith) hn
  have hU : Q * F.U ≤ 4/3 * F.P A := by
    have hbound := (mul_le_mul_of_nonneg_right hcoef F.U_nonneg).trans
      (F.start_bound A hA (by nlinarith))
    nlinarith only [hbound, mul_nonneg (show 0 ≤ Q-4 by linarith) F.U_nonneg]
  let loss := 0.15 * F.U + 2*Q^2*F.M*F.P A
  have hloss : 0 ≤ loss := add_nonneg (mul_nonneg (by norm_num) F.U_nonneg)
    (mul_nonneg (by positivity) hP.le)
  have hs : -Q * loss ≤ ∑ r ∈ Ico 2 q,
      F.increment r A (a q e (r+1)) e (F.D (I r)) := by
    calc
      _ ≤ ∑ _r ∈ Ico 2 q, -loss := by
        rw [sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.cast_sub (by omega : 2 ≤ q)]
        change -Q * loss ≤ (Q - ↑(2 : ℕ)) * -loss
        push_cast
        linarith only [hloss]
      _ ≤ _ := by
        apply sum_le_sum
        intro r hr
        obtain ⟨hr₂, hrq⟩ := mem_Ico.mp hr
        have hr' : 2 ≤ (r : ℝ) := by exact_mod_cast hr₂
        have hrq' : (r : ℝ) + 1 ≤ Q := by unfold Q; exact_mod_cast hrq
        have hb : a q e (r+1) = (Q-(r+1))*(1+e)+1/5 := by simp [a, Q]
        exact F.increment_lower (b := a q e (r+1)) hQ hr' (by linarith) hA hAq
          (by nlinarith) rfl hM3 hP.le (F.D_nonneg _)
  have hcard := cards q (by omega) le_rfl
  have hY := F.positive_parts (I q)
  have hB := F.B_bound (I q) A (by linarith) hP.le
  rw [hcard] at hY hB
  change 0 < F.P A at hP
  have hS : 0.5 * F.P A + 1/5 * F.D (I q) ≤ F.S (I q) := by
    have hcost : Q * loss ≤ 0.22 * F.P A := by
      unfold loss
      linarith only [hU, mul_le_mul_of_nonneg_right hM3 hP.le]
    change F.Y (I q) + F.D (I q) ≤ Q * F.U at hY
    have hgain := (add_le_add_right hs (F.P A)).trans htotal
    linarith only [hgain, hcost, hY, hU, hP]
  have hd := F.D_nonneg (I q)
  refine ⟨I q, hcard, (show 0 < F.S (I q) by linarith).trans_le (F.S_le_B _), ?_⟩
  have hAD : (Q-1)*A ≤ Q^2 := by
    rw [sq]
    exact mul_le_mul (by linarith) hAq (by linarith) hQ0.le
  refine hB.trans ?_
  change Q * (Q - 1) / 2 * F.P A + (Q - 1) * A * F.D (I q) ≤ 5 * Q^2 * F.S (I q)
  linarith only [mul_le_mul_of_nonneg_right hAD hd, mul_le_mul_of_nonneg_left hS (sq_nonneg Q),
    mul_nonneg hQ0.le hP.le, mul_nonneg (sq_nonneg Q) hP.le]

end PachSelection.FacetWeights
