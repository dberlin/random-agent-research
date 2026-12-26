module

public import PathMoment

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped Classical BigOperators

noncomputable section

variable {I A P : Type*} [Fintype I] [Fintype A]

/-- Averaging over all Boolean tables is the uniform finite expectation. -/
theorem tableMean_eq_expect (f : (A → Bool) → ℝ) :
    tableMean f = 𝔼 g, f g := by
  rw [expect_eq_sum_div_card, card_univ, Fintype.card_fun, Fintype.card_bool,
    Nat.cast_pow, Nat.cast_ofNat]
  rfl

private theorem tableMean_root_le (f : (A → Bool) → ℝ) (hf : ∀ g, 0 ≤ f g)
    {q : ℕ} (hq : 0 < q) :
    tableMean (fun g => (f g) ^ (1 / (q : ℝ))) ≤ (tableMean f) ^ (1 / (q : ℝ)) := by
  let w := ((2 : ℝ) ^ Fintype.card A)⁻¹
  have hw : (∑ _g : A → Bool, w) = 1 := by
    rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_bool,
      Nat.cast_pow, Nat.cast_ofNat]
    exact mul_inv_cancel₀ (by positivity)
  have hw₀ : 0 ≤ w := by unfold w; positivity
  have hr (g) : 0 ≤ f g ^ (q : ℝ)⁻¹ := Real.rpow_nonneg (hf g) _
  rw [one_div, tableMean, tableMean, div_eq_inv_mul, div_eq_inv_mul,
    Real.le_rpow_inv_iff_of_pos (mul_nonneg hw₀ (sum_nonneg fun g _ => hr g))
      (mul_nonneg hw₀ (sum_nonneg fun g _ => hf g)) (by positivity), Real.rpow_natCast]
  simpa only [Real.rpow_inv_natCast_pow (hf _) hq.ne', ← mul_sum] using
    Real.pow_arith_mean_le_arith_mean_pow univ (fun _ => w)
      (fun g => f g ^ (q : ℝ)⁻¹) (fun _ _ => hw₀) hw (fun g _ => hr g) q

/-- The table may choose both the paths and a fiber of a fixed labeling.
Only paths, not possible labels, contribute to the description count. -/
theorem tableMean_selectedFibers_le {V : Type*} [Fintype V]
    (tag : (I → A) → V) (pick : (A → Bool) → V)
    (p : I → A → ℝ) (hp : ∀ i a, 0 ≤ p i a)
    (paths : Finset P) (t : P → (I → A) → ℝ) (ht : ∀ j ∈ paths, ∀ x, |t j x| ≤ 1)
    (selected : (A → Bool) → Finset P) (hsub : ∀ g, selected g ⊆ paths)
    {K : ℕ} (hK : ∀ g, (selected g).card ≤ K) {q : ℕ} (hq : 0 < q) (he : Even q) :
    tableMean (fun g => |∑ j ∈ selected g, pathValue p (fun x => if tag x = pick g then t j x else 0) g|) ≤
      (K : ℝ) * ((paths.card : ℝ) * tableMean (fun g => ∏ i, |rowForm (p i) g| ^ q)) ^
        (1 / (q : ℝ)) := by
  let Q (j : P) (v : V) (g : A → Bool) := |pathValue p (fun x => if tag x = v then t j x else 0) g| ^ q
  let F (g : A → Bool) := ∑ j ∈ paths, ∑ v, Q j v g
  have hQ (j v g) : 0 ≤ Q j v g := by unfold Q; positivity
  have hF (g) : 0 ≤ F g := sum_nonneg fun _ _ => sum_nonneg fun _ _ => hQ _ _ _
  have each (g) (j) (hj : j ∈ selected g) :
      |pathValue p (fun x => if tag x = pick g then t j x else 0) g| ≤ F g ^ (1 / (q : ℝ)) := by
    rw [one_div, Real.le_rpow_inv_iff_of_pos (abs_nonneg _) (hF g) (by positivity),
      Real.rpow_natCast]
    exact (single_le_sum (f := fun v => Q j v g) (fun _ _ => hQ _ _ _) (mem_univ (pick g))).trans
      (single_le_sum (f := fun k => ∑ v, Q k v g)
        (fun _ _ => sum_nonneg fun _ _ => hQ _ _ _) (hsub g hj))
  have total : tableMean F ≤
      (paths.card : ℝ) * tableMean (fun g => ∏ i, |rowForm (p i) g| ^ q) := by
    calc
      tableMean F = ∑ j ∈ paths, ∑ v, tableMean (Q j v) := by
        unfold F tableMean
        rw [sum_comm, sum_div]
        refine sum_congr rfl fun _ _ => ?_
        rw [sum_comm, sum_div]
      _ ≤ paths.card • tableMean (fun g => ∏ i, |rowForm (p i) g| ^ q) :=
        sum_le_card_nsmul _ _ _ fun j hj => fiberEvenMoment_le p hp (t j) (ht j hj) tag hq he
      _ = _ := nsmul_eq_mul _ _
  calc
    _ ≤ (K : ℝ) * tableMean (fun g => F g ^ (1 / (q : ℝ))) := by
      unfold tableMean
      rw [← mul_div_assoc, mul_sum]
      refine div_le_div_of_nonneg_right (sum_le_sum fun g _ => ?_) (by positivity)
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ (each g)).trans ?_)
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hK g)) (Real.rpow_nonneg (hF g) _)
    _ ≤ _ := mul_le_mul_of_nonneg_left ((tableMean_root_le F hF hq).trans
      (Real.rpow_le_rpow (by unfold tableMean; positivity) total (by positivity))) (by positivity)

/-- The choice of at most `K` paths can depend on the entire table. Only the
candidate set and its bounded tensors must be fixed before sampling the table. -/
theorem tableMean_selectedPaths_le (p : I → A → ℝ) (hp : ∀ i a, 0 ≤ p i a)
    (paths : Finset P) (t : P → (I → A) → ℝ) (ht : ∀ j ∈ paths, ∀ x, |t j x| ≤ 1)
    (selected : (A → Bool) → Finset P) (hsub : ∀ g, selected g ⊆ paths)
    {K : ℕ} (hK : ∀ g, (selected g).card ≤ K) {q : ℕ} (hq : 0 < q) (he : Even q) :
    tableMean (fun g => |∑ j ∈ selected g, pathValue p (t j) g|) ≤
      (K : ℝ) * ((paths.card : ℝ) * tableMean (fun g => ∏ i, |rowForm (p i) g| ^ q)) ^
        (1 / (q : ℝ)) := by
  simpa only [ite_true] using tableMean_selectedFibers_le (fun _ => ()) (fun _ => ())
    p hp paths t ht selected hsub hK hq he

/-- When the path labels form a finite type, all labels are eligible. -/
theorem expect_selectedPaths_le [Fintype P] (p : I → A → ℝ) (hp : ∀ i a, 0 ≤ p i a)
    (t : P → (I → A) → ℝ) (ht : ∀ j x, |t j x| ≤ 1)
    (selected : (A → Bool) → Finset P) {K : ℕ} (hK : ∀ g, (selected g).card ≤ K)
    {q : ℕ} (hq : 0 < q) (he : Even q) :
    (𝔼 g, |∑ j ∈ selected g, pathValue p (t j) g|) ≤
      (K : ℝ) * ((Fintype.card P : ℝ) * (𝔼 g, ∏ i, |rowForm (p i) g| ^ q)) ^
        (1 / (q : ℝ)) := by
  simpa only [card_univ, tableMean_eq_expect] using
    tableMean_selectedPaths_le p hp univ t (fun j _ => ht j) selected
      (fun _ => subset_univ _) hK hq he

end

end SelectiveLookup
