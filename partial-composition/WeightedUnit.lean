module
public import WeightedWave
@[expose] public section
namespace PartialComposition.Spectral
open Finset Complex
open scoped Classical ComplexConjugate
noncomputable section

namespace Pair
variable {Ω I : Type} [Fintype Ω] {x : I → Ω → ℝ} {h : Promise Ω} {k : ℕ}
variable (B : Pair x h k)

private theorem wave_pairing (p q : V Ω) (z : ℂ) (nz : z ≠ 0) :
    ∑ y, B.wave p z y * B.wave q z⁻¹ y = (dot p q : ℂ) := by
  calc
    _ = ∑ a ∈ range (k+1), ∑ b ∈ range (k+1), z^(k-a) * (z⁻¹)^(k-b) *
        (dot (layer x B.v k a p) (layer x B.v k b q) : ℂ) := by
      simp only [wave, dot, ofReal_sum, ofReal_mul, mul_sum, sum_mul]
      rw [sum_comm (s := univ), sum_comm (s := range (k+1)) (t := range (k+1))]
      apply sum_congr rfl; intro a _; rw [sum_comm (s := univ)]
      apply sum_congr rfl; intro b _; apply sum_congr rfl; intros; ring
    _ = ∑ a ∈ range (k+1), (dot (layer x B.v k a p) q : ℂ) := by
      apply sum_congr rfl; intro a ha
      have la := Nat.le_of_lt_succ (mem_range.mp ha)
      rw [sum_eq_single_of_mem a ha, ← mul_pow, mul_inv_cancel₀ nz, one_pow, one_mul,
        ← component x B.v k la]
      intro b hb ne
      rw [orth x B.v k la (Nat.le_of_lt_succ (mem_range.mp hb)) (Ne.symm ne), ofReal_zero, mul_zero]
    _ = _ := by
      rw [← ofReal_sum]; unfold dot; rw [sum_comm (s := range (k+1))]
      simp only [← sum_mul, resolve]

private theorem cross_total (s t : Bool) (z : ℂ) (nz : z ≠ 0) :
    ∑ y, B.crossWave s t z y = if s = t then 1 else 0 := by
  have disj : dot B.plus B.minus = 0 := by
    apply sum_eq_zero; intro y _
    by_cases e : h y = some true
    · rw [B.right y (by simp [e]), mul_zero]
    · rw [B.left y e, zero_mul]
  unfold crossWave
  rw [B.wave_pairing _ _ z nz]
  cases s <;> cases t <;> simp [side, B.unitL, B.unitR, disj, sym B.minus B.plus]
end Pair

variable {ι : Type} [Fintype ι] {J : ι → Type} [∀ i, Fintype (J i)]
variable {g : (i : ι) → Promise (Cube (J i))} {r : ι → ℕ}
variable (P : Waves g r)

private def superposition (u : Cube ι → ℝ) (z : ℂ) (x : Blocks J) :=
  ∑ s, (u s : ℂ) * ∏ i, (P i).wave ((P i).side (s i)) z (x i)

private theorem matrix_expansion (p : Blocks J → ℝ) (u v : Cube ι → ℝ) (z : ℂ) (hz : ‖z‖ = 1) :
    matrixCoeff P p u v z = ∑ x, (p x : ℂ) * (superposition P u z x * conj (superposition P v z x)) := by
  have e : conj z = z⁻¹ := (inv_eq_of_mul_eq_one_right (by rw [mul_conj, normSq_eq_norm_sq, hz]; norm_num)).symm
  simp only [matrixCoeff, entry, Pair.crossWave, prod_mul_distrib, superposition, map_sum,
    map_mul, map_prod, conj_ofReal, sum_mul, mul_sum]
  simp only [Pair.wave, map_sum, map_mul, map_pow, e, conj_ofReal]
  rw [sum_comm, sum_comm (f := fun x s => ∑ t, (p x : ℂ) * _)]
  apply sum_congr rfl; intro s _; rw [sum_comm (f := fun x t => (p x : ℂ) * _)]
  apply sum_congr rfl; intro t _; apply sum_congr rfl; intros; ring

private theorem superposition_unit (u : Cube ι → ℝ) (hu : ∑ s, u s ^ 2 = 1)
    (z : ℂ) (hz : ‖z‖ = 1) : ∑ x, ‖superposition P u z x‖ ^ 2 = 1 := by
  have nz : z ≠ 0 := norm_ne_zero_iff.mp (hz ▸ one_ne_zero)
  have delta (s t : Cube ι) : entry P (fun _ => 1) s t z = if s = t then 1 else 0 := by
    simp only [entry, ofReal_one, one_mul]
    rw [← Fintype.prod_sum (fun i y => (P i).crossWave (s i) (t i) z y)]
    simp only [Pair.cross_total _ _ _ z nz]
    split
    · next e => simp [e]
    · next e =>
        obtain ⟨i, hi⟩ := Function.ne_iff.mp e
        exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  have h := matrix_expansion P (fun _ => 1) u u z hz
  simp only [matrixCoeff, delta, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true,
    ofReal_one, one_mul, mul_conj, normSq_eq_norm_sq, ← sq] at h
  exact_mod_cast h.symm.trans (by exact_mod_cast hu : (∑ s, (u s : ℂ) ^ 2) = 1)

theorem matrixCoeff_unit (p : Blocks J → ℝ) (u v : Cube ι → ℝ) (b : ∀ x, |p x| ≤ 1)
    (hu : ∑ s, u s ^ 2 = 1) (hv : ∑ s, v s ^ 2 = 1) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖matrixCoeff P p u v z‖ ≤ 1 := by
  rw [matrix_expansion P p u v z hz]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ x, (‖superposition P u z x‖ ^ 2 + ‖superposition P v z x‖ ^ 2) / 2 := by
      apply sum_le_sum; intro x _
      rw [norm_mul, norm_real, Real.norm_eq_abs]
      refine (mul_le_of_le_one_left (norm_nonneg _) (b x)).trans ?_
      rw [norm_mul, norm_conj]
      nlinarith [sq_nonneg (‖superposition P u z x‖ - ‖superposition P v z x‖)]
    _ = 1 := by
      rw [← sum_div, sum_add_distrib, superposition_unit P u hu z hz, superposition_unit P v hv z hz]
      norm_num

#check matrixCoeff_unit
#print axioms matrixCoeff_unit
end
end PartialComposition.Spectral
