module
public import Packing

@[expose] public section
namespace CriticalOverlap
noncomputable section
open Finset
open scoped Classical

variable {n : ℕ}

/-- Truncating a retained atom at the uniform mass loses at most its
squared mass times the reciprocal threshold. -/
private lemma atom_bound {a b q : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) (hq : 0 < q) :
    a - a * (q * a) ≤ min b q⁻¹ := by
  have h := sub_le_self a (mul_nonneg ha (mul_nonneg hq.le ha))
  refine le_min (h.trans hb) ?_
  rcases le_total a q⁻¹ with h' | h'
  · exact h.trans h'
  · have hqa : 1 ≤ q * a := by
      rw [mul_comm]
      exact (inv_le_iff_one_le_mul₀ hq).mp h'
    exact (sub_nonpos.mpr (le_mul_of_one_le_right ha hqa)).trans (inv_nonneg.mpr hq.le)

private lemma overlap_retained (p : Source n) (m : Mask n) (w : Bits n → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hp : ∀ x, w x ≤ mass p x) (f : Bits n → Bits n) :
    (∑ x, w x) - (∑ x, w x * ((2:ℝ)^m.card * cell w (observe m f) (observe m f x))) ≤
      overlap p m f := by
  let g := observe m f
  have hg : ∀ x ∈ (univ : Finset (Bits n)), g x ∈ univ := fun x _ => mem_univ _
  rw [← sum_sub_distrib, ← sum_fiberwise_of_maps_to hg]
  refine sum_le_sum fun y _ => ?_
  calc
    _ = cell w g y - cell w g y * ((2:ℝ)^m.card * cell w g y) := by
      rw [cell, sum_mul, ← sum_sub_distrib]
      refine sum_congr rfl fun x hx => ?_
      have he : observe m f x = y := (mem_filter.mp hx).2
      rw [he]
      rfl
    _ ≤ _ := atom_bound (sum_nonneg fun x _ => hw x)
      (sum_le_sum fun x _ => hp x) (by positivity)

/-- Sum the pairwise collision estimate against the retained mass of the
second word. Prefix coincidences then give exactly the sum of loads. -/
private lemma collision_load (m : Mask n) (w : Bits n → ℝ) (hw : ∀ x, 0 ≤ w x)
    {I : Type} [Fintype I] (f : I → Bits n → Bits n) (x : Bits n)
    (h : ∀ y, (2:ℝ)^m.card * (∑ i : I, if observe m (f i) y = observe m (f i) x then
        (1:ℝ) else 0) ≤ (Fintype.card I : ℝ) *
          ∑ t : Time n, if stamp t y = stamp t x then factor m t else 0) :
    (∑ i : I, (2:ℝ)^m.card * cell w (observe m (f i)) (observe m (f i) x)) ≤
      (Fintype.card I : ℝ) * ∑ t, load m w x t := by
  simp only [load, cell, sum_filter, mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun y _ => ?_
  have hy := mul_le_mul_of_nonneg_right (h y) (hw y)
  simpa only [mul_sum, sum_mul, mul_assoc, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    mul_one] using hy

/-- A pointwise upper bound on ensemble collisions implies a lower bound
on total overlap, for arbitrary subweights of the source law. -/
theorem energy_bound (p : Source n) (m : Mask n) (w : Bits n → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hp : ∀ x, w x ≤ mass p x)
    {I : Type} [Fintype I] (f : I → Bits n → Bits n)
    (h : ∀ x y, (2:ℝ)^m.card * (∑ i : I, if observe m (f i) x = observe m (f i) y then
        (1:ℝ) else 0) ≤ (Fintype.card I : ℝ) *
          ∑ t : Time n, if stamp t x = stamp t y then factor m t else 0) :
    (Fintype.card I : ℝ) * ((∑ x, w x) - energy m w) ≤ ∑ i : I, overlap p m (f i) := by
  refine le_trans ?_ (sum_le_sum fun i _ => overlap_retained p m w hw hp (f i))
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_sub]
  apply sub_le_sub_left
  rw [sum_comm, energy, mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_sum, mul_left_comm (Fintype.card I : ℝ)]
  exact mul_le_mul_of_nonneg_left (collision_load m w hw f x (fun y => h y x)) (hw x)

end
end CriticalOverlap
