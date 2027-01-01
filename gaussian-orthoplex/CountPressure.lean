module

public import CountMomentPressure
public import CountDefinitions

@[expose] public section
open ProbabilityTheory MeasureTheory Set
open scoped RealInnerProductSpace

namespace GaussianOrthoplex.Count

variable {d m : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin m

theorem count_factor (d m : ℕ) [NeZero d] : (m : ℝ) = 2 * d * (1 + z d m) := by
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  unfold z
  rw [show 1 + (m / (2 * (d : ℝ)) - 1) = m / (2 * (d : ℝ)) by ring,
    mul_div_cancel₀ _ (mul_pos zero_lt_two hd).ne']

private theorem pressure_constant {P B t φ Q : ℝ}
    (hp : P = 2 * t * φ / Q) (hb : B + B ^ 2 = z d m * (P * (1 - P))) :
    t * (m * ((1 - P) * φ / Q)) + d * (P + B) ^ 2 = d * (1 + 2 * B) * (P + B) := by
  calc
    _ = d * ((1 + z d m) * (P * (1 - P)) + (P + B) ^ 2) := by
      rw [count_factor d m, hp]
      ring
    _ = _ := by linear_combination -(d : ℝ) * hb

private theorem pressure_incompatible [NeZero m] (hm : m ≠ 2 * d) {P B : ℝ} (hp : 0 < P)
    (hb : B + B ^ 2 = z d m * (P * (1 - P))) (he : d * (P + B) = m * (P / 2)) : False := by
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  rw [count_factor d m] at he
  have hv : B = z d m * P := by
    apply mul_left_cancel₀ hd.ne'
    linear_combination he
  rw [hv] at hb
  have hz : 0 < 1 + z d m := by linarith only [z_gt_neg_one (d := d) (m := m)]
  apply mul_ne_zero (mul_ne_zero (z_ne_zero hm) hz.ne') (pow_ne_zero 2 hp.ne')
  linear_combination hb

/-- Center the frame residual at the upper quadratic root, not the mean eigenvalue.
The residual then enters linearly and no division by an almost-zero discriminant is needed. -/
theorem strict_pressure [NeZero m] (hm : m ≠ 2 * d) {u : I → E} {θ : I → ℝ}
    {t φ Q P B : ℝ} (ht : 0 < t) (hq : 0 < Q) (hp : P = 2 * t * φ / Q) (hpp : 0 < P)
    (hb : B + B ^ 2 = z d m * (P * (1 - P))) (hb' : -1 / 2 < B)
    (hu : ∀ i, ‖u i‖ = 1) (hθ : ∀ i, 0 < θ i)
    (hrow : ∀ i, (1 - P) * (2 - φ / (Q * θ i)) ≤ pressureRow u θ t i)
    (heq : ∀ i, (1 - P) * (2 - φ / (Q * θ i)) = pressureRow u θ t i → θ i = φ / Q) :
    t * (∑ i, θ i) < d * (P + B) := by
  let g (i : I) := θ i * (pressureRow u θ t i - (1 - P) * (2 - φ / (Q * θ i)))
  have hg (i : I) : 0 ≤ g i := mul_nonneg (hθ i).le (sub_nonneg.mpr (hrow i))
  have hG : 0 ≤ ∑ i, g i := Finset.sum_nonneg fun i _ => hg i
  obtain ⟨D, hD, hdef, _⟩ := frame_deficit u θ hu ((P + B) / t)
  let V := ∑ i, θ i * (∑ j, θ j * ⟪u i, u j⟫)
  have hV : 0 ≤ V := pressure_mean_nonneg u θ
  have hid : t * (∑ i, g i) + t ^ 2 * (D + V) =
      (1 + 2 * B) * (d * (P + B) - t * (∑ i, θ i)) := by
    unfold g V
    rw [pressure_slack hq hθ, hdef]
    have hc := pressure_constant hp hb
    calc
      _ = t * (m * ((1 - P) * φ / Q)) + d * (P + B) ^ 2 - (1 + 2 * B) * (t * ∑ i, θ i) := by
        generalize (∑ i, θ i * (∑ j, θ j * ⟪u i, u j⟫ ^ 2)) = X
        generalize (∑ i, θ i * (∑ j, θ j * ⟪u i, u j⟫)) = Y
        generalize (∑ i, θ i) = S
        field_simp
        ring
      _ = _ := by rw [hc]; ring
  by_contra! hrev
  have hpos : 0 < 1 + 2 * B := by linarith only [hb']
  have hnon := mul_nonpos_of_nonneg_of_nonpos hpos.le (sub_nonpos.mpr hrev)
  have htn := mul_nonneg ht.le hG
  have hdn := mul_nonneg (sq_nonneg t) (add_nonneg hD hV)
  have he : d * (P + B) = t * (∑ i, θ i) := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (1 + 2 * B) * (d * (P + B) - t * (∑ i, θ i)) = 0 from
      le_antisymm hnon (hid ▸ add_nonneg htn hdn))).resolve_left hpos.ne'
  have hz : ∑ i, g i = 0 := by
    apply (mul_eq_zero.mp (show t * (∑ i, g i) = 0 from le_antisymm
      ((le_add_of_nonneg_right hdn).trans (hid.trans_le hnon)) htn)).resolve_left ht.ne'
  have hval (i : I) : θ i = φ / Q := by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hg j)).mp hz i (Finset.mem_univ i)
    exact heq i (sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left (hθ i).ne')).symm
  apply pressure_incompatible hm hpp hb
  rw [he, Finset.mul_sum]
  have hterm (i : I) : t * θ i = P / 2 := by rw [hval i, hp]; ring
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end GaussianOrthoplex.Count
