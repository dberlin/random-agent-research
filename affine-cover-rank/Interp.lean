import Walsh

/-!
# Algebraic identities behind the interpolation lemma (Lemma 5 of the paper)

* `walsh_inversion`: `∑ u, walsh g u * chi u x = 2^d g x`.
* `sp_add_le`, `sp_sum_le`, `sp_mul_le`: sparsity is subadditive and submultiplicative.
* `telescope`: in any ring, `∏ x_j - ∏ y_j = ∑_k (∏_{j<k} y_j)(x_k - y_k)(∏_{k<j<t} x_j)`
  (ordered products), the identity used to commute a character past the product operator.
* `commutator_vanishes`: if `P` reproduces every input on `E`, then `P(χ g) - χ P(g)` vanishes on
  `E`.
* `signed_partition`: identity (4.2): `1 = ∑ V_i P(a_i) + ∑ (P(V_i a_i) - V_i P(a_i))` when
  `P 1 = 1` and `∑ V_i a_i = 1`.
* `prod_one_sub_le`: `∏ (1 - ρ_j) ≤ 2^(-∑ ρ_j)` for `ρ_j ∈ [0, 1]`.
-/

namespace AffineCoverRank

open Finset

variable {d : ℕ}

/-- Fourier inversion: `∑ u, walsh g u * chi u x = 2^d g x`. -/
theorem walsh_inversion (g : Cube d → ℝ) (x : Cube d) :
    ∑ u, walsh g u * chi u x = 2 ^ d * g x := by
  simp only [walsh, Finset.sum_mul]
  rw [Finset.sum_comm]
  have : ∀ y, ∑ u, g y * chi u y * chi u x = g y * (if y + x = 0 then (2 : ℝ) ^ d else 0) := by
    intro y
    rw [← sum_chi (y + x), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [chi_comm (y + x) u, chi_add_right]; ring
  simp_rw [this, add_eq_zero_iff_eq']
  simp [mul_comm]

lemma walsh_add (f g : Cube d → ℝ) (u : Cube d) : walsh (f + g) u = walsh f u + walsh g u := by
  simp [walsh, add_mul, Finset.sum_add_distrib]

/-- Sparsity is subadditive. -/
theorem sp_add_le (f g : Cube d → ℝ) : sp (f + g) ≤ sp f + sp g := by
  unfold sp
  refine le_trans (card_le_card (fun u hu => ?_)) (card_union_le _ _)
  simp only [wsupp, mem_filter, mem_univ, true_and, mem_union, walsh_add] at hu ⊢
  by_contra h
  push Not at h
  rw [h.1, h.2, add_zero] at hu
  exact hu rfl

/-- Sparsity of a finite sum is at most the sum of the sparsities. -/
theorem sp_sum_le {ι : Type*} (I : Finset ι) (f : ι → Cube d → ℝ) :
    sp (∑ i ∈ I, f i) ≤ ∑ i ∈ I, sp (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    have : sp (0 : Cube d → ℝ) = 0 := by
      simp [sp, wsupp, walsh]
    simpa using this
  | insert i I hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (sp_add_le _ _).trans (by omega)

/-- Sparsity is submultiplicative: `sp (f g) ≤ sp f · sp g`. -/
theorem sp_mul_le (f g : Cube d → ℝ) : sp (f * g) ≤ sp f * sp g := by
  classical
  have hsub : wsupp (f * g) ⊆ ((wsupp f) ×ˢ (wsupp g)).image (fun p => p.1 + p.2) := by
    intro w hw
    by_contra hnot
    simp only [mem_image, mem_product, Prod.exists] at hnot
    have hf : ∀ x, f x = (2 ^ d)⁻¹ * ∑ u, walsh f u * chi u x := by
      intro x
      rw [walsh_inversion]; field_simp
    have key : walsh (f * g) w = (2 ^ d)⁻¹ * ∑ u, walsh f u * walsh g (u + w) := by
      calc walsh (f * g) w = ∑ x, f x * g x * chi w x := rfl
        _ = ∑ x, ((2 ^ d)⁻¹ * ∑ u, walsh f u * chi u x) * g x * chi w x :=
            Finset.sum_congr rfl (fun x _ => by rw [← hf x])
        _ = (2 ^ d)⁻¹ * ∑ u, walsh f u * ∑ x, g x * chi (u + w) x := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun x _ => ?_))
            rw [chi_add_left]; ring
        _ = (2 ^ d)⁻¹ * ∑ u, walsh f u * walsh g (u + w) := rfl
    have hw' : walsh (f * g) w ≠ 0 := by simpa [wsupp] using hw
    rw [key] at hw'
    have hsum : ∑ u, walsh f u * walsh g (u + w) ≠ 0 := by
      intro h0; apply hw'; rw [h0, mul_zero]
    obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    apply hnot
    refine ⟨u, u + w, ⟨?_, ?_⟩, ?_⟩
    · simp only [wsupp, mem_filter, mem_univ, true_and]; exact left_ne_zero_of_mul hu
    · simp only [wsupp, mem_filter, mem_univ, true_and]; exact right_ne_zero_of_mul hu
    · rw [← add_assoc, add_self_cube, zero_add]
  unfold sp
  calc (wsupp (f * g)).card ≤ (((wsupp f) ×ˢ (wsupp g)).image (fun p => p.1 + p.2)).card :=
        card_le_card hsub
    _ ≤ ((wsupp f) ×ˢ (wsupp g)).card := card_image_le
    _ = (wsupp f).card * (wsupp g).card := card_product _ _

/-! ## Ring identities -/

/-- **Telescoping.** In any (not necessarily commutative) ring, with ordered products,
`∏_{j<t} x_j - ∏_{j<t} y_j = ∑_{k<t} (∏_{j<k} y_j) (x_k - y_k) (∏_{k<j<t} x_j)`. -/
theorem telescope {R : Type*} [Ring R] (x y : ℕ → R) (t : ℕ) :
    ((List.range t).map x).prod - ((List.range t).map y).prod =
      ∑ k ∈ range t, ((List.range k).map y).prod * (x k - y k) *
        ((List.range' (k + 1) (t - k - 1)).map x).prod := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_append, List.prod_append,
      sum_range_succ]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    have hsuf : ∀ k ∈ range t, ((List.range' (k + 1) (t + 1 - k - 1)).map x).prod =
        ((List.range' (k + 1) (t - k - 1)).map x).prod * x t := by
      intro k hk
      have hk' := mem_range.mp hk
      rw [show t + 1 - k - 1 = (t - k - 1) + 1 by omega, List.range'_concat, List.map_append,
        List.prod_append]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      congr 3; omega
    rw [sum_congr rfl (fun k hk => by rw [hsuf k hk])]
    simp only [← mul_assoc]
    rw [← Finset.sum_mul, ← ih, show t + 1 - t - 1 = 0 by omega]
    simp only [List.range'_zero, List.map_nil, List.prod_nil, mul_one]
    noncomm_ring

/-- **The changed block.** If `P` reproduces every input on `E`, then `P (χ g) - χ P g` vanishes
on `E`; hence each telescoped difference is supported on the violations of its block. -/
theorem commutator_vanishes {α : Type*} (P : (α → ℝ) → (α → ℝ)) (E : Set α)
    (hP : ∀ g, ∀ e ∈ E, P g e = g e) (χ g : α → ℝ) :
    ∀ e ∈ E, (P (χ * g) - χ * P g) e = 0 := by
  intro e he
  simp [hP _ e he]

/-- **Identity (4.2).** If `P` is linear with `P 1 = 1` and `∑ V_i a_i = 1`, then
`1 = ∑ V_i P(a_i) + ∑ (P(V_i a_i) - V_i P(a_i))`. -/
theorem signed_partition {α ι : Type*} (P : (α → ℝ) →ₗ[ℝ] (α → ℝ)) (hP : P 1 = 1)
    (I : Finset ι) (V a : ι → α → ℝ) (hpart : ∑ i ∈ I, V i * a i = 1) :
    ∑ i ∈ I, V i * P (a i) + ∑ i ∈ I, (P (V i * a i) - V i * P (a i)) = 1 := by
  rw [← sum_add_distrib]
  simp only [add_sub_cancel]
  rw [← map_sum, hpart, hP]

/-- `∏ (1 - ρ_j) ≤ 2^(-∑ ρ_j)` for `0 ≤ ρ_j ≤ 1`. -/
theorem prod_one_sub_le {ι : Type*} (J : Finset ι) (ρ : ι → ℝ) (h0 : ∀ j ∈ J, 0 ≤ ρ j)
    (h1 : ∀ j ∈ J, ρ j ≤ 1) : ∏ j ∈ J, (1 - ρ j) ≤ (2 : ℝ) ^ (-∑ j ∈ J, ρ j) := by
  have hexp : ∏ j ∈ J, (1 - ρ j) ≤ ∏ j ∈ J, Real.exp (-ρ j) := by
    apply prod_le_prod₀ (fun j hj => by linarith [h1 j hj])
    intro j _
    have := Real.add_one_le_exp (-ρ j)
    linarith
  rw [← Real.exp_sum, sum_neg_distrib] at hexp
  refine hexp.trans ?_
  rw [Real.rpow_def_of_pos (by norm_num)]
  apply Real.exp_le_exp.mpr
  have hS : 0 ≤ ∑ j ∈ J, ρ j := sum_nonneg h0
  have hl := Real.log_two_lt_d9
  nlinarith [Real.log_two_gt_d9]

end AffineCoverRank
