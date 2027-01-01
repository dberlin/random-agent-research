module

public import FacePositiveExchange
public import FaceNonobtuseQuadratic

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open FacetWeights
variable {n q : ℕ} (T : FacetSimplex n)

/-- No nonobtuse hypothesis is needed here. The signed row sums are bounded
from below only on the final selected block, via uniform-size exchanges. -/
theorem positive_row_minimum (hq : 4 ≤ q) (hqn : q ≤ n) (hp : T.weights.PositiveRows q) :
    T.minimumAngle hqn ≤ benchmark hqn ∧ (T.minimumAngle hqn = benchmark hqn ↔ T.Regular) := by
  by_cases h : T.Regular
  · exact ⟨(T.minimum_regular hqn h).le,⟨fun _ => h,T.minimum_regular hqn⟩⟩
  have hw := T.weights.positive_rows_area hq hqn hp
  have hq' : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  let m := 0.001/(q:ℝ)
  have hm (i) : T.weights.w i ≤ m := (le_div_iff₀ hq').mpr (by rw [mul_comm]; exact hw i)
  have hε : (q:ℝ)*m ≤ 0.001 := le_of_eq (mul_div_cancel₀ _ hq'.ne')
  obtain ⟨I,Z,hi,hz,hS,hy,hv,hmax⟩ := T.weights.terminal_maximum hm hq hε (T.nonflat h)
  have ht := T.weights.local_small_trial hm hq hqn hε hi hz hS hy hv
    (T.weights.positive_exchange_abs hp hq hi hmax hw)
  have hs : T.minimumAngle hqn < benchmark hqn := by
    rw [benchmark_eq hqn hi]
    exact (T.minimum_le hqn hi).trans_lt (T.angle_of_trial (by omega) (by omega)
      (fun _ => zero_lt_one) ht)
  exact ⟨hs.le,⟨fun e => (hs.ne e).elim,T.minimum_regular hqn⟩⟩

end PachSelection.FacetSimplex
