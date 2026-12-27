module

public import BoundedDiff

/-!
# Sequential trimming by multiplicative loss

Each row has a set of discarded labels. In a new round, discard also the
columns whose untrimmed load *before* the row exceeds `R L`, where `L` bounds
the pooled surviving mean. The product of `1 + R (discarded mass)` increases
in expectation by a factor of at most `exp B`. This accounts for both rounds
without conditioning on the number of rows that pass a loss test.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup.Thm7

open Finset BoundedDiff
open scoped BigOperators Classical

noncomputable section

variable {B : ℕ} {A W : Type*} [Fintype A] [Fintype W] [Nonempty W]

/-- Successive conditioning on a uniform product, in decreasing row order. -/
theorem expect_prod_step (J : Finset (Fin B)) (f : (Fin B → W) → Fin B → ℝ)
    (c : Fin B → ℝ) (hf : ∀ X i, 0 ≤ f X i)
    (hdep : ∀ X i j w, i < j → f (Function.update X j w) i = f X i)
    (hstep : ∀ X i, (𝔼 w, f (Function.update X i w) i) ≤ c i) :
    (𝔼 X, ∏ i ∈ J, f X i) ≤ ∏ i ∈ J, c i := by
  induction J using Finset.strongInductionOn
  · rename_i J ih
    rcases J.eq_empty_or_nonempty with rfl | hJ
    · simp
    let j := J.max' hJ
    have hj : j ∈ J := J.max'_mem hJ
    have hI := ih (J.erase j) (erase_ssubset hj)
    have hc : 0 ≤ c j := (expect_nonneg fun w _ => hf _ _).trans
      (hstep (fun _ => Classical.arbitrary W) j)
    have h1 (X : Fin B → W) :
        (𝔼 w, ∏ i ∈ J, f (Function.update X j w) i) ≤ c j * ∏ i ∈ J.erase j, f X i := by
      have he (w : W) : (∏ i ∈ J, f (Function.update X j w) i) =
          f (Function.update X j w) j * ∏ i ∈ J.erase j, f X i := by
        rw [← mul_prod_erase J _ hj]
        congr 1
        exact prod_congr rfl fun i hi => hdep X i j w
          (lt_of_le_of_ne (le_max' J i (mem_erase.mp hi).2) (mem_erase.mp hi).1)
      simp only [he]
      rw [← expect_mul]
      exact mul_le_mul_of_nonneg_right (hstep X j) (prod_nonneg fun i _ => hf X i)
    rw [← expect_update j (fun X => ∏ i ∈ J, f X i)]
    refine (expect_le_expect (fun X _ => h1 X)).trans ?_
    rw [← mul_expect, ← mul_prod_erase J c hj]
    exact mul_le_mul_of_nonneg_left hI hc

variable (P : Fin B → A → ℝ) (D : Fin B → Finset A)

def earlier (i : Fin B) (a : A) : ℝ := ∑ j ∈ univ.filter (· < i), P j a

def discard (T : ℝ) (i : Fin B) : Finset A :=
  D i ∪ univ.filter fun a => T < earlier P i a

def retained (i : Fin B) (a : A) : ℝ := if a ∈ D i then 0 else P i a

def charge (R : ℝ) (i : Fin B) : ℝ := 1 + R * ∑ a ∈ D i, P i a

omit [Fintype A] in
theorem charge_one_le (hp : ∀ i a, 0 ≤ P i a) {R : ℝ} (hR : 0 ≤ R) (i : Fin B) :
    1 ≤ charge P D R i := le_add_of_nonneg_right (mul_nonneg hR (sum_nonneg fun a _ => hp i a))

omit [Fintype A] in
theorem retained_nn (hp : ∀ i a, 0 ≤ P i a) (i : Fin B) (a : A) : 0 ≤ retained P D i a := by
  unfold retained; split <;> simp [hp]

/-- A surviving column can overshoot only at the last row retained there. -/
theorem retained_le (hp : ∀ i a, 0 ≤ P i a) (J : Finset (Fin B)) {T : ℝ} (hT : 0 ≤ T)
    (hcap : ∀ i ∈ J, ∀ a, P i a ≤ T) (a : A) :
    ∑ i ∈ J, retained P (discard P D T) i a ≤ 2 * T := by
  let S := J.filter fun i => a ∉ discard P D T i
  have he : ∑ i ∈ J, retained P (discard P D T) i a = ∑ i ∈ S, P i a := by
    unfold S retained
    rw [sum_filter]
    simp only [ite_not]
  rw [he]
  rcases S.eq_empty_or_nonempty with hs | hs
  · rw [hs, sum_empty]; positivity
  let i := S.max' hs
  have hi : i ∈ S := S.max'_mem hs
  have h1 : earlier P i a ≤ T := le_of_not_gt fun h => (mem_filter.mp hi).2
    (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩))
  have h2 : ∑ j ∈ S.erase i, P j a ≤ earlier P i a := by
    refine sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => hp j a
    exact fun j hj => mem_filter.mpr ⟨mem_univ _,
      lt_of_le_of_ne (le_max' S j (mem_erase.mp hj).2) (mem_erase.mp hj).1⟩
  rw [← add_sum_erase S _ hi]
  linarith [hcap i (mem_filter.mp hi).1 a]

/-- Conditional cost in a newly overloaded column. -/
def debit (Q : Fin B → A → ℝ) (L : ℝ) (i : Fin B) : ℝ :=
  (∑ a, retained P D i a * earlier Q i a) / L

theorem charge_step (hp : ∀ i a, 0 ≤ P i a) (Q : Fin B → A → ℝ)
    (hq : ∀ i a, 0 ≤ Q i a) {L R : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (i : Fin B) :
    charge P (discard Q D (R * L)) R i ≤ charge P D R i * Real.exp (debit P D Q L i) := by
  have h0 (a : A) : 0 ≤ earlier Q i a := sum_nonneg fun j _ => hq j a
  have hd : 0 ≤ debit P D Q L i := div_nonneg (sum_nonneg fun a _ =>
    mul_nonneg (retained_nn P D hp i a) (h0 a)) hL.le
  have hle : charge P (discard Q D (R * L)) R i ≤ charge P D R i + debit P D Q L i := by
    unfold charge debit
    rw [add_assoc, add_le_add_iff_left]
    have hsum (U : Finset A) : ∑ a ∈ U, P i a = ∑ a, if a ∈ U then P i a else 0 := by
      rw [← sum_filter]; simp
    rw [hsum (discard Q D (R * L) i), hsum (D i), mul_sum, mul_sum, sum_div, ← sum_add_distrib]
    refine sum_le_sum fun a _ => ?_
    by_cases h : a ∈ D i
    · have h' : a ∈ discard Q D (R * L) i := mem_union_left _ h
      simp [h, h', retained]
    · simp only [retained, h, ↓reduceIte, mul_zero, zero_add]
      split_ifs with h'
      · have hq' : R * L < earlier Q i a := (mem_filter.mp ((mem_union.mp h').resolve_left h)).2
        rw [le_div_iff₀ hL]
        linarith only [mul_le_mul_of_nonneg_left hq'.le (hp i a)]
      · rw [mul_zero]
        exact div_nonneg (mul_nonneg (hp i a) (h0 a)) hL.le
  have hc := charge_one_le P D hp hR i
  refine hle.trans ?_
  linarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (debit P D Q L i))
    (show 0 ≤ charge P D R i by linarith), mul_le_mul_of_nonneg_right hc hd]

theorem sum_debit_le (hp : ∀ i a, 0 ≤ P i a) (Q : Fin B → A → ℝ)
    (hq : ∀ i a, 0 ≤ Q i a) (hq1 : ∀ i, ∑ a, Q i a = 1) (J : Finset (Fin B))
    {L : ℝ} (hL : 0 < L) (hpool : ∀ a, ∑ i ∈ J, retained P D i a ≤ L) :
    ∑ i ∈ J, debit P D Q L i ≤ B := by
  unfold debit
  rw [← sum_div, div_le_iff₀ hL, sum_comm]
  calc ∑ a, ∑ i ∈ J, retained P D i a * earlier Q i a
      ≤ ∑ a, ∑ i ∈ J, retained P D i a * ∑ j, Q j a := by
        refine sum_le_sum fun a _ => sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left ?_ (retained_nn P D hp i a)
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => hq j a
    _ ≤ ∑ a, L * ∑ j, Q j a := by
        refine sum_le_sum fun a _ => ?_
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (hpool a) (sum_nonneg fun j _ => hq j a)
    _ = B * L := by rw [← mul_sum, sum_comm]; simp [hq1, mul_comm]

/-- One round. The row index set is fixed before the round starts. -/
theorem expect_charge_le (hp : ∀ i a, 0 ≤ P i a) (Q : (Fin B → W) → Fin B → A → ℝ)
    (hq : ∀ X i a, 0 ≤ Q X i a) (hq1 : ∀ X i, ∑ a, Q X i a = 1)
    (hrow : ∀ X Y i, X i = Y i → Q X i = Q Y i)
    (hmean : ∀ X i a, (𝔼 w, Q (Function.update X i w) i a) = P i a)
    (J : Finset (Fin B)) {L R : ℝ} (hL : 0 < L) (hR : 0 ≤ R)
    (hpool : ∀ a, ∑ i ∈ J, retained P D i a ≤ L) :
    (𝔼 X, ∏ i ∈ J, charge (Q X) (discard (Q X) D (R * L)) R i) ≤
      Real.exp B * ∏ i ∈ J, charge P D R i := by
  let f := fun (X : Fin B → W) i =>
    charge (Q X) (discard (Q X) D (R * L)) R i / Real.exp (debit P D (Q X) L i)
  have hf (X : Fin B → W) (i) : 0 ≤ f X i := div_nonneg
    (zero_le_one.trans (charge_one_le _ _ (hq X) hR i)) (Real.exp_pos _).le
  have hprev (X : Fin B → W) (i j : Fin B) (w : W) (h : i ≤ j) :
      earlier (Q (Function.update X j w)) i = earlier (Q X) i := by
    funext a
    refine sum_congr rfl fun k hk => ?_
    rw [hrow _ X k (Function.update_of_ne (lt_of_lt_of_le (mem_filter.mp hk).2 h).ne _ _)]
  have hdep (X : Fin B → W) (i j : Fin B) (w : W) (h : i < j) :
      f (Function.update X j w) i = f X i := by
    simp only [f, charge, discard, debit, hprev X i j w h.le,
      hrow (Function.update X j w) X i (Function.update_of_ne h.ne _ _)]
  have hstep (X : Fin B → W) (i : Fin B) : (𝔼 w, f (Function.update X i w) i) ≤ charge P D R i := by
    have he : (𝔼 w, f (Function.update X i w) i) =
        charge P (discard (Q X) D (R * L)) R i / Real.exp (debit P D (Q X) L i) := by
      simp only [f, charge, discard, debit, hprev X i i _ le_rfl, div_eq_mul_inv]
      rw [← expect_mul, expect_add_distrib, expect_const univ_nonempty, ← mul_expect,
        expect_sum_comm]
      simp only [hmean]
    rw [he, div_le_iff₀ (Real.exp_pos _)]
    exact charge_step P D hp _ (hq X) hL hR i
  have h := expect_prod_step J f _ hf hdep hstep
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)
  rw [mul_expect]
  refine expect_le_expect fun X _ => ?_
  have haux := Real.exp_le_exp.mpr (sum_debit_le P D hp (Q X) (hq X) (hq1 X) J hL hpool)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right haux (prod_nonneg fun i _ => hf X i))
  simp only [f, prod_div_distrib, ← Real.exp_sum]
  rw [mul_div_cancel₀ _ (Real.exp_pos _).ne']

end

end SelectiveLookup.Thm7
