module

public import StripRate
import all StripVolume

@[expose] public section
noncomputable section
namespace PachSelection.LiftBound
open MeasureTheory Real Metric Finset WithLp
variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {y : ι → Fin d → ℝ} {p : ι → ℝ} {M c : ℝ} {s : Finset ι}

private lemma reserve {D c : ℝ} (hd : 2 ≤ D) (hc : 0 < c) (big : 4 < c*D) :
    c/(2*D) + 2/D^3 < c/D ∧ 1/D ≤ √(c/(2*D)) := by
  have hp : 0 < D := by linarith
  constructor
  · have h : 4 < c*D*D := big.trans_le (le_mul_of_one_le_right (by positivity) (by linarith))
    field_simp
    linarith only [h]
  · rw [← sq_le_sq₀ (by positivity) (sqrt_nonneg _),sq_sqrt (by positivity)]
    field_simp
    linarith only [big]

/-- A lower directional moment of `c/d` permits the fixed inverse-square
    mesh independently of `M`. In particular `M` need not be polynomial. -/
theorem moment_deletion (hd : 2 ≤ d) (hc : 0 < c) (big : 4 < c*d)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (hy : ∀ i, ‖toLp 2 (y i)‖ ≤ 1)
    (hm : SecondMoment p y (c/d)) (hM : 0 < M) (couple : Coupling p y M (1/(d:ℝ)^2))
    (del : ∑ i ∈ sᶜ, p i ≤ 2/(d:ℝ)^3) :
    closedBall (0:PachPoint d) (√(c/(2*d))) ⊆ capHull y s ∧
      ballKappa d / (2*M*exp 1) ≤ volume.real (capHull y s) := by
  have hpos : 0 < d := by omega
  obtain ⟨gap,lower⟩ := reserve (by exact_mod_cast hd : (2:ℝ) ≤ d) hc big
  have ball := deleted_inradius hp hs hy hm (s:=s) (r:=√(c/(2*d))) (by
    rw [sq_sqrt (by positivity)]
    exact lt_of_le_of_lt (add_le_add le_rfl del) gap)
  refine ⟨ball,?_⟩
  have h := (mul_le_mul_of_nonneg_right (half_mass hd hs del) (ballKappa_pos hpos).le).trans
    (closed_dilation hpos hp hM.le (by positivity) (by positivity) couple ball)
  have t : 1/(d:ℝ)^2 / √(c/(2*d)) ≤ 1/d := by
    rw [div_le_iff₀ (by positivity),show (1:ℝ)/(d:ℝ)^2 = (1/d)*(1/d) by rw [← sq,div_pow,one_pow]]
    exact mul_le_mul_of_nonneg_left lower (by positivity)
  have cost : (1+1/(d:ℝ)^2 / √(c/(2*d)))^d ≤ exp 1 := by
    refine (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl t) d).trans ?_
    have a := pow_le_pow_left₀ (by positivity) (add_one_le_exp (1/(d:ℝ))) d
    rwa [add_comm,← exp_nat_mul,mul_div_cancel₀ _ (by positivity : (d:ℝ) ≠ 0)] at a
  have final := h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left cost hM.le) measureReal_nonneg)
  rw [div_le_iff₀ (by positivity)]
  linarith only [final]

end PachSelection.LiftBound
