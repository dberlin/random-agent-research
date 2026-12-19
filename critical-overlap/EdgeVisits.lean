module
public import PeakVisits

@[expose] public section
namespace CriticalOverlap
noncomputable section
open Finset Real
open scoped Classical

namespace Walk
variable {α : Type} [Fintype α] (p : Walk α)

/-- A near minimum in the last `R` steps costs only a square-root edge term.
Count backwards from time `n` to keep the short suffix factor in the sum. -/
theorem peakGap_edge : ∃ C : ℝ, 0 < C ∧ ∀ (n R : ℕ), R ≤ n → ∀ h : ℝ, 0 ≤ h →
    p.avg n (fun x => if ∃ j : Time n, n < j.val + R ∧ p.peakGap n j x ≤ h then 1 else 0) ≤
      C * (1+h)^2 * √(R+1:ℝ) / √((n-R:ℕ)+1:ℝ) := by
  obtain ⟨A,hA,hleft⟩ := p.reversedSign.half_line_succ
  obtain ⟨B,hB,hright⟩ := p.half_line_succ
  refine ⟨2*A*B, by positivity, fun n R hR h hh => ?_⟩
  let t : Time R → Time n := fun j => ⟨n-j.val, by omega⟩
  let f := fun (j : Time R) (x : Fin n → α) => if p.peakGap n (t j) x ≤ h then (1:ℝ) else 0
  have hf (j : Time R) (x : Fin n → α) : 0 ≤ f j x := by unfold f; split <;> norm_num
  have hu : p.avg n (fun x => if ∃ j : Time n, n < j.val + R ∧ p.peakGap n j x ≤ h
      then 1 else 0) ≤ ∑ j, p.avg n (f j) := by
    apply le_trans (b := p.avg n (fun x => ∑ j, f j x))
    · refine p.avg_mono fun x => ?_
      split
      · next hx =>
          obtain ⟨k,hk,hg⟩ := hx
          let j : Time R := ⟨n-k.val, by omega⟩
          have he : t j = k := Fin.ext (by dsimp [t, j]; omega)
          refine le_trans ?_ (single_le_sum (fun i _ => hf i x) (mem_univ j))
          simp [f, he, hg]
      · exact sum_nonneg fun i _ => hf i x
    · simp only [avg, mul_sum]
      rw [sum_comm]
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right hu (sqrt_nonneg _)).trans ?_
  rw [sum_mul]
  calc
    _ ≤ ∑ j : Time R, A*B*(1+h)^2 * (√(j.val+1:ℝ))⁻¹ := by
      refine sum_le_sum fun j _ => ?_
      have hj : n - (t j).val = j.val := by dsimp [t]; omega
      have hs : √((n-R:ℕ)+1:ℝ) ≤ √((t j).val+1:ℝ) := by
        exact sqrt_le_sqrt (add_le_add_left (Nat.cast_le.mpr (by dsimp [t]; omega)) _)
      have hp : 0 ≤ p.avg n (f j) := by
        rw [← p.avg_const n 0]
        exact p.avg_mono (hf j)
      refine (mul_le_mul_of_nonneg_left hs hp).trans ?_
      have hb : 0 ≤ p.survive j.val h := by
        rw [← p.avg_const j.val 0]
        exact p.avg_mono fun x => by unfold alive; split <;> norm_num
      have ht := mul_le_mul (hleft (t j).val h hh) (hright j.val h hh)
        (mul_nonneg hb (sqrt_nonneg _)) (by positivity)
      unfold f
      rw [peakGap_survival, hj, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      linarith only [ht]
    _ ≤ _ := by
      rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun j => (√(j+1:ℝ))⁻¹) (R+1)]
      refine (mul_le_mul_of_nonneg_left (inverse_root_sum R) (by positivity)).trans_eq ?_
      ring

end Walk
end
end CriticalOverlap
