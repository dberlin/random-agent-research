module

public import PachCorollaryFive

@[expose] public section
noncomputable section
namespace PachSelection
open MeasureTheory Metric Real WithLp

/-- Discarding the coupling between the first coordinate and the rest
puts the unit ball in a cylinder of length two. -/
lemma ballKappa_succ_le (k : ℕ) : ballKappa (k+1) ≤ 2*ballKappa k := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0).symm
  let g (p : ℝ × PachPoint k) : PachPoint (k+1) := toLp 2 (e (p.1,p.2.ofLp))
  have hg : MeasurePreserving g (volume.prod volume) volume :=
    (PiLp.volume_preserving_toLp _).comp
      ((volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0).symm.comp
        ((MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_ofLp (Fin k))))
  let B := closedBall (0 : PachPoint k) 1
  let A := closedBall (0 : PachPoint (k+1)) 1
  have hsub : g ⁻¹' A ⊆ Set.Icc (-1:ℝ) 1 ×ˢ B := by
    rintro ⟨x,y⟩ hx
    have h : ‖g (x,y)‖ ≤ 1 := by simpa only [A,Set.mem_preimage,mem_closedBall,dist_zero_right] using hx
    have he : ‖g (x,y)‖^2 = x^2+‖y‖^2 := by
      simp [g,e,EuclideanSpace.norm_sq_eq,MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv,Fin.sum_univ_succ]
    have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [he] at hs
    refine ⟨⟨?_,?_⟩,?_⟩
    · nlinarith [sq_nonneg ‖y‖]
    · nlinarith [sq_nonneg ‖y‖]
    · rw [show B = closedBall (0:PachPoint k) 1 from rfl,mem_closedBall,dist_zero_right]
      nlinarith [sq_nonneg x]
  have h := measureReal_mono (μ := volume.prod volume) hsub (by
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top isCompact_Icc.measure_lt_top.ne (isCompact_closedBall _ _).measure_lt_top.ne)
  rw [measureReal_prod_prod,Real.volume_real_Icc_of_le (by norm_num),show (1:ℝ)- -1 = 2 by norm_num,
    Measure.real,hg.measure_preimage (isClosed_closedBall.measurableSet.nullMeasurableSet)] at h
  exact h

lemma color_power (d : ℕ) : √(d:ℝ)*d ≤ (2:ℝ)^d := by
  have h (n : ℕ) : ((n:ℝ)+2)^3 ≤ (4:ℝ)^(n+2) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Nat.cast_succ,show n+1+2 = n+2+1 by omega,pow_succ (4:ℝ) (n+2)]
      linarith only [ih,pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 3,
        sq_nonneg (n:ℝ),Nat.cast_nonneg (α := ℝ) n]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity),← pow_succ',pow_right_comm,show (2:ℝ)^2 = 4 by norm_num]
  match d with
  | 0 => norm_num
  | 1 => norm_num
  | n+2 => simpa using h n

/-- The finite obstruction after Proposition 4. The stronger unit-ball
estimate subsumes the empirical hemisphere transfer and avoids assuming
general position of a particular sample. Here `d=k+1`. -/
theorem finite_obstruction {k : ℕ} (hk : 0 < k) :
    selectionConstant k ≤ 2^(k+1+1)/(symmetryFactor (k+1)*(k+1).factorial*ballKappa (k+1)) := by
  have hf := symmetryFactor_pos (k+1)
  have hp := ballKappa_pos hk
  have hp' := ballKappa_pos (Nat.succ_pos k)
  have hx : ((k:ℝ)/(k+1))^((k:ℝ)/2) ≤ 1 := by
    apply rpow_le_one (by positivity) _ (by positivity)
    rw [div_le_one (by positivity)]; linarith
  refine (selectionConstant_upper hk).trans (le_trans (mul_le_of_le_one_right (by positivity) hx) ?_)
  rw [div_le_div_iff₀ (by positivity) (by positivity),Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  have h := color_power (k+1)
  rw [Nat.cast_succ] at h
  calc
    _ = (√((k:ℝ)+1)*(k+1)) * symmetryFactor (k+1) * ballKappa (k+1) * k.factorial := by ring
    _ ≤ ((2:ℝ)^(k+1)*1)*(2*ballKappa k)*k.factorial := by
      gcongr
      · exact symmetryFactor_le_one _
      · exact ballKappa_succ_le _
    _ = _ := by rw [pow_succ _ (k+1)]; ring

end PachSelection
