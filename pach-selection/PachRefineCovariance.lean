module

public import PachFiber
import all PachShiftBody

/-! Covariance on the symmetric, translated truncation of the simplex.
The row-sum identity comes from swapping a physical coordinate and the
slack, not from invariance of a box with an untruncated slack. -/

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open MeasureTheory Finset Metric WithLp
variable {ι : Type*} [Fintype ι] {a c : ℝ}
local notation "E" => EuclideanSpace ℝ ι

def slice (ι : Type*) [Fintype ι] (a c : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {z | (∀ j, z j ∈ Set.Icc (a-c) a) ∧ -(∑ j, z j) ∈ Set.Icc (a-c) a}

lemma slice_compact : IsCompact (slice ι a c) := shiftSlice_compact

lemma slice_centered : ∫ z in slice ι a c, z ∂volume = 0 := by
  classical
  exact shiftSlice_centered

def covariance (a c : ℝ) (i j : ι) := ∫ z in slice ι a c, z i * z j ∂volume

lemma cov_integrable (i j : ι) : IntegrableOn (fun z : E => z i*z j) (slice ι a c) volume :=
  (show Continuous (fun z : E => z i*z j) by fun_prop).continuousOn.integrableOn_compact slice_compact

lemma off_diagonal {i j : ι} (ne : j ≠ i) : covariance a c i j = -(∑ l, covariance a c i l) := by
  classical
  have hp := (slackSwap_preserving j).restrict_preimage
    (show IsCompact (shiftSlice ι a c) from shiftSlice_compact).measurableSet
  rw [slackSwap_slice] at hp
  let e : E ≃ᵐ E := ⟨⟨slackSwap j,slackSwap j,slackSwap_involutive j,slackSwap_involutive j⟩,
    hp.measurable,hp.measurable⟩
  have h := hp.integral_comp e.measurableEmbedding (fun z => z i * z j)
  change (∫ z in slice ι a c, slackSwap j z i * slackSwap j z j) = covariance a c i j at h
  rw [← h]
  simp only [slackSwap_apply,ite_eq_right ne.symm,ite_true,mul_neg,mul_sum,integral_neg]
  rw [integral_finsetSum _ (fun l _ => cov_integrable i l)]
  rfl

lemma row_identity (a c : ℝ) (i : ι) :
    (Fintype.card ι:ℝ)*(∑ j, covariance a c i j) = covariance a c i i := by
  classical
  let M := ∑ j, covariance a c i j
  have up : ∑ j, (covariance a c i j+M) = covariance a c i i + M := by
    refine sum_eq_single_of_mem i (mem_univ _) fun j _ ne => ?_
    rw [off_diagonal ne]
    exact neg_add_cancel _
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at up
  change M + (Fintype.card ι:ℝ)*M = _ at up
  change (Fintype.card ι:ℝ)*M = covariance a c i i
  linarith only [up]

lemma row_bound (ha : 0 ≤ a) (hac : a ≤ c) (i : ι) :
    ∑ j, |covariance a c i j| ≤ 2*c^2*volume.real (slice ι a c) := by
  classical
  let M := ∑ j, covariance a c i j
  have nn : 0 ≤ covariance a c i i := integral_nonneg fun z => mul_self_nonneg _
  have diag : covariance a c i i ≤ c^2*volume.real (slice ι a c) := by
    have h := setIntegral_mono_on (cov_integrable (a:=a) (c:=c) i i)
      (integrableOn_const (slice_compact.measure_lt_top.ne)) slice_compact.measurableSet
      (g := fun _ => c^2) (by
        intro z hz
        obtain ⟨lo,hi⟩ := hz.1 i
        rw [← sq]
        exact sq_le_sq.mpr ((abs_le.mpr ⟨by linarith,hi.trans hac⟩).trans (le_abs_self _)))
    rwa [setIntegral_const,smul_eq_mul,mul_comm] at h
  have nonempty : Nonempty ι := ⟨i⟩
  have pos : 0 < (Fintype.card ι:ℝ) := by positivity
  have mn : 0 ≤ M := nonneg_of_mul_nonneg_right (show 0 ≤ (Fintype.card ι:ℝ)*M from
    nn.trans_eq (row_identity a c i).symm) pos
  calc
    _ ≤ ∑ j, ((if j = i then covariance a c i i else 0)+M) := by
      refine sum_le_sum fun j _ => ?_
      by_cases ne : j = i
      · subst j; rw [ite_eq_left rfl,abs_of_nonneg nn]; exact le_add_of_nonneg_right mn
      rw [ite_eq_right ne,zero_add,off_diagonal ne,abs_neg,abs_of_nonneg mn]
    _ = 2*covariance a c i i := by
      rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_ite_eq',ite_eq_left (mem_univ i),two_mul]
      exact congrArg (covariance a c i i + ·) (row_identity a c i)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left diag (by norm_num)

end PachSelection.Refine
