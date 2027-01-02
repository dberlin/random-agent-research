module

public import AngularRootDivision

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Division
open Exterior.C16.Cone (diffAt)
open Finset

/-- Swap the triangular sums, then translate the surviving values of `l`.
Zero extension makes the upper endpoint independent of the cut `u`. -/
private lemma rectangle (n m : ℕ) (f : ℕ → ℕ → ℝ) (hf : ∀ l u, n ≤ l → f l u = 0) :
    ∑ l ∈ range n, ∑ u ∈ range (l-m), f l u =
      ∑ u ∈ range n, ∑ j ∈ range n, f (j+u+(m+1)) u := by
  have expand (l : ℕ) (hl : l ∈ range n) :
      ∑ u ∈ range (l-m), f l u = ∑ u ∈ range n, if u+m < l then f l u else 0 := by
    have := mem_range.mp hl
    rw [← sum_filter, show (range n).filter (fun u => u+m < l) = range (l-m) by
      ext u; simp only [mem_filter, mem_range]; omega]
  rw [sum_congr rfl expand, sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_subset (range_mono (show n ≤ u+m+1+n by omega)) (fun l _ hl => by
    have : n ≤ l := not_lt.mp (mt mem_range.mpr hl)
    simp [hf l u this]), sum_range_add]
  have hz : (∑ l ∈ range (u+m+1), if u+m < l then f l u else 0) = 0 := by
    exact sum_eq_zero fun l hl => ite_eq_right (by have := mem_range.mp hl; omega)
  rw [hz, zero_add]
  refine sum_congr rfl fun j _ => ?_
  rw [ite_eq_left (by omega), show u+m+1+j = j+u+(m+1) by omega]

private lemma normalized (n a : ℕ) (p : ℕ → ℝ) (T : ℝ) :
    (fun z : ℝ => T^a * ∑ l ∈ range n, p l * (z/3.5)^l) =
      (fun z => ∑ l ∈ range n, (p l / 3.5^l) * T^a * z^l) := by
  funext z
  rw [mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [div_pow]
  ring

variable {N : ℕ} {b T x : ℝ}

theorem first_row (a : ℕ) (p : ℕ → ℝ) (hp : ∀ l, N ≤ l → p l = 0) (hx : x ≠ b*T) :
    diffAt (b*T) (fun z => T^a * ∑ l ∈ range N, p l * (z/3.5)^l) x =
      ∑ u ∈ range N, ∑ j ∈ range N,
        ((b/3.5)^u / 3.5 * p (j+u+1)) * T^(a+u) * (x/3.5)^j := by
  rw [normalized, first_sum _ _ (fun _ => a) (fun l => l) hx]
  simp only [first, mul_sum]
  have h := rectangle N 0 (fun l u =>
    p l / 3.5^l * (T^(a+u) * b^u * x^(l-1-u))) (fun l _ hl => by simp [hp l hl])
  simp only [Nat.sub_zero, Nat.zero_add] at h
  rw [h]
  refine sum_congr rfl fun u _ => sum_congr rfl fun j _ => ?_
  rw [show j+u+1-1-u = j by omega, pow_add (3.5:ℝ), pow_add (3.5:ℝ), div_pow, div_pow]
  ring

theorem second_row (a : ℕ) (p : ℕ → ℝ) (hp : ∀ l, N ≤ l → p l = 0) (hx : x ≠ b*T) :
    diffAt (b*T) (diffAt (b*T) (fun z => T^a * ∑ l ∈ range N, p l * (z/3.5)^l)) x =
      ∑ u ∈ range N, ∑ j ∈ range N,
        (((u:ℝ)+1) * (b/3.5)^u / 3.5^2 * p (j+u+2)) * T^(a+u) * (x/3.5)^j := by
  rw [normalized, second_sum _ _ (fun _ => a) (fun l => l) hx]
  simp only [second, mul_sum]
  rw [rectangle N 1 (fun l u =>
    p l / 3.5^l * (((u:ℝ)+1) * T^(a+u) * b^u * x^(l-2-u))) (fun l _ hl => by simp [hp l hl])]
  refine sum_congr rfl fun u _ => sum_congr rfl fun j _ => ?_
  rw [show j+u+(1+1)-2-u = j by omega, pow_add (3.5:ℝ), pow_add (3.5:ℝ), div_pow, div_pow]
  ring

end SphericalCovering.AngularLoss.AngularRoot.Cell.Division
end
