module

public import PachNarrowDimension
public import PachLiftSharp

@[expose] public section
noncomputable section
namespace PachSelection.LiftBound.Cap
open MeasureTheory Metric WithLp Finset Real
variable {k : ℕ}
local notation "E" => PachPoint k
local notation "F" => PachPoint (k+1)

/-- The thin equatorial cylinder, with height coordinate first. -/
def belt (k : ℕ) := {x : PachPoint (k+1) | ‖x‖ ≤ 1 ∧ |x 0| ≤ 1/((k:ℝ)+1)}

def join (p : ℝ × E) : F := toLp 2 (Fin.cons p.1 (fun i : Fin k => p.2 i))

lemma join_volume : MeasurePreserving (join (k:=k)) (volume.prod volume) volume := by
  have h := (PiLp.volume_preserving_toLp _).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0).symm.comp
      ((MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_ofLp (Fin k))))
  convert h using 1
  ext p i
  cases i using Fin.cases <;> simp [join,MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv]

lemma join_sq (p : ℝ × E) : ‖join p‖^2 = p.1^2+‖p.2‖^2 := by
  simp [join,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ]

lemma belt_closed (k : ℕ) : IsClosed (belt k) :=
  (isClosed_le continuous_norm continuous_const).inter
    (isClosed_le (show Continuous (fun x : PachPoint (k+1) => |x 0|) by fun_prop) continuous_const)

lemma belt_upper (k : ℕ) : volume.real (belt k) ≤ 2/((k:ℝ)+1)*ballKappa k := by
  let r := 1/((k:ℝ)+1)
  have hs : join ⁻¹' (belt k) ⊆ Set.Icc (-r) r ×ˢ closedBall (0:PachPoint k) 1 := by
    intro p h
    have ha : |p.1| ≤ r := h.2
    refine ⟨abs_le.mp ha,?_⟩
    rw [mem_closedBall,dist_zero_right]
    have ht := pow_le_pow_left₀ (norm_nonneg _) h.1 2
    rw [join_sq] at ht
    nlinarith [sq_nonneg p.1]
  have h := measureReal_mono (μ := volume.prod volume) hs (by
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top isCompact_Icc.measure_lt_top.ne (isCompact_closedBall _ _).measure_lt_top.ne)
  rw [measureReal_prod_prod,Real.volume_real_Icc_of_le (by unfold r; linarith [show 0 < 1/((k:ℝ)+1) by positivity]),
    show r - -r = 2/((k:ℝ)+1) by unfold r; ring,Measure.real,
    join_volume.measure_preimage (belt_closed k).measurableSet.nullMeasurableSet] at h
  exact h

private lemma transverse (hd : 64 ≤ (k:ℝ)+1) :
    3/4 ≤ (1-(4/((k:ℝ)+1))^2)^k := by
  let d := (k:ℝ)+1
  have hp : 0 < d := by unfold d; positivity
  have hr : 4/d ≤ 1 := (div_le_one hp).mpr (by unfold d; linarith)
  have hr' : 0 ≤ 4/d := by positivity
  have hh : (k:ℝ)*(4/d)^2 ≤ 1/4 := by
    have hd' : 64 ≤ d := hd
    have he : (k:ℝ) ≤ d := by unfold d; linarith
    field_simp
    nlinarith only [hd',he]
  rw [sub_eq_add_neg]
  exact (show (3:ℝ)/4 ≤ 1+k*(-(4/d)^2) by linarith only [hh]).trans
    (one_add_mul_le_pow (by nlinarith) k)

lemma belt_small (hk : 63 ≤ k) : volume.real (belt k) ≤ ballKappa (k+1)/3 := by
  let d := (k:ℝ)+1
  let t := 4/d
  have hd : 64 ≤ d := by unfold d; exact_mod_cast (show 64 ≤ k+1 by omega)
  have hp : 0 < d := by linarith
  have ht : 0 ≤ t := by unfold t; positivity
  have h₁ : t ≤ 1 := (div_le_one hp).mpr (by linarith)
  have hs : 0 ≤ 1-t^2 := by nlinarith
  have hb := ballKappa_prod_le k 1 hs ht zero_le_one (by nlinarith [mul_nonneg hs (sq_nonneg t)])
  have he : ballKappa 1 = 2 := by
    rw [ballKappa_eq (by decide : 0 < 1),pow_one,Nat.cast_one,
      Gamma_add_one (by norm_num : (1:ℝ)/2 ≠ 0),Gamma_one_half_eq]
    field_simp
  rw [he,pow_one,one_pow,mul_one] at hb
  have hl := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (transverse hd)
    (ballKappa_pos (by omega : 0 < k)).le) (show 0 ≤ 2*t by positivity)).trans hb
  refine (belt_upper k).trans ?_
  change 2/d*ballKappa k ≤ _
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 3)).mpr
  refine le_trans (le_of_eq ?_) hl
  unfold t
  ring

end PachSelection.LiftBound.Cap
