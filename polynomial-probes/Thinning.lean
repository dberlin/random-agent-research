module

public import Model

@[expose] public section

namespace Probes
noncomputable section
open Finset
open scoped Classical BigOperators

private theorem split_expect {U V : Type} [Fintype U] [Fintype V] (f : U × V → ℝ) :
    (𝔼 z, f z) = 𝔼 u, 𝔼 v, f (u, v) :=
  expect_product univ univ f

private def affine {K : Type} [Field K] (z : K × K) (u : K) : K := z.1 * u + z.2

private theorem affine_average {K : Type} [Field K] [Fintype K] (u : K) (f : K → ℝ) :
    (𝔼 z : K × K, f (affine z u)) = 𝔼 w, f w := by
  rw [split_expect]
  refine (expect_congr rfl ?_).trans (Fintype.expect_const (ι := K) (𝔼 w, f w))
  intro a _
  exact Fintype.expect_bijective (fun b => a * u + b)
    (Finite.injective_iff_bijective.mp fun _ _ h => add_left_cancel h) _ f (fun _ => rfl)

private theorem affine_pair {K : Type} [Field K] [Fintype K] {u v : K} (huv : u ≠ v)
    (f : K → ℝ) : (𝔼 z : K × K, f (affine z u) * f (affine z v)) =
      (𝔼 w, f w) * (𝔼 w, f w) := by
  have hbij : Function.Bijective (fun z : K × K => (affine z u, affine z v)) := by
    apply Finite.injective_iff_bijective.mp
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    change (a * u + b, a * v + b) = (c * u + d, c * v + d) at h
    obtain ⟨hu, hv⟩ := Prod.mk.inj h
    have hac : a = c := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr huv)
      calc
        a * (u - v) = (a * u + b) - (a * v + b) := by ring
        _ = (c * u + d) - (c * v + d) := by rw [hu, hv]
        _ = c * (u - v) := by ring
    subst c
    exact Prod.ext rfl (add_left_cancel hu)
  calc
    _ = 𝔼 w : K × K, f w.1 * f w.2 := Fintype.expect_bijective _ hbij _ _ (fun _ => rfl)
    _ = _ := by rw [split_expect, Fintype.expect_mul_expect]

theorem thinning {B n : ℕ} (hB : 4 ≤ B) {K : Type} [Field K] [Fintype K]
    (hk : Fintype.card K = B^10)
    (hc : ∀ x y : Addr n, x ≠ y →
      (𝔼 t : K, if evalAddr t x = evalAddr t y then (1:ℝ) else 0) ≤ 1 / (B : ℝ)^9) :
    ∃ (R : Type) (_ : Fintype R) (_ : Nonempty R) (T : R → Table (Addr n)),
      Fintype.card R ≤ B^30 ∧ (∀ r, ∃ t : K, Entry (T r) t) ∧ Thin T B := by
  have hB₁ : 1 ≤ B := by omega
  have hBr : (1 : ℝ) ≤ B := by exact_mod_cast hB₁
  have hsize : B^8 ≤ (univ : Finset K).card := by
    rw [card_univ, hk]
    exact Nat.pow_le_pow_right hB₁ (by decide)
  obtain ⟨S, _, hS⟩ := exists_subset_card_eq hsize
  let keep : K → Bool := fun w => decide (w ∈ S)
  let weight : K → ℝ := fun w => if keep w then 1 else 0
  have hmean : (𝔼 w, weight w) = 1 / (B : ℝ)^2 := by
    simp only [Fintype.expect_eq_sum_div_card, weight, keep, decide_eq_true_eq,
      sum_boole, filter_mem_eq_inter, univ_inter, hS, hk, Nat.cast_pow]
    field_simp
  refine ⟨K × K × K, inferInstance, inferInstance,
    fun r x => keep (affine r.2 (evalAddr r.1 x)), ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_prod, hk, ← pow_add, ← pow_add]
  · exact fun r => ⟨r.1, fun w => keep (affine r.2 w), fun _ => rfl⟩
  · intro x
    change (𝔼 r : K × K × K, weight (affine r.2 (evalAddr r.1 x))) = _
    rw [split_expect]
    simp only [affine_average, hmean, Fintype.expect_const]
  · intro x y hxy
    have hpair (u v : K) :
        (𝔼 z : K × K, if keep (affine z u) && keep (affine z v) then (1 : ℝ) else 0) ≤
          1 / (B : ℝ)^4 + (if u = v then 1 else 0) := by
      by_cases huv : u = v
      · rw [ite_eq_left huv]
        apply expect_le univ_nonempty
        intro z _
        split <;> linarith [show 0 ≤ 1 / (B : ℝ)^4 by positivity]
      · have hind (s t : K) : (if keep s && keep t then (1 : ℝ) else 0) = weight s * weight t := by
          unfold weight
          cases keep s <;> cases keep t <;> simp
        simp only [hind, affine_pair huv, hmean, ite_eq_right huv, add_zero, div_mul_div_comm,
          one_mul, ← pow_add, Nat.reduceAdd, le_refl]
    rw [split_expect]
    refine (expect_le_expect fun t _ => hpair (evalAddr t x) (evalAddr t y)).trans ?_
    rw [expect_add_distrib, Fintype.expect_const]
    exact add_le_add le_rfl ((hc x y hxy).trans
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hBr (by decide))))

end
end Probes
