module

public import PachOrthant

@[expose] public section
noncomputable section
namespace PachSelection.Orthant

open Finset Real

variable {ι : Type} [DecidableEq ι]

def residual (A : ArrayOn ι) : ArrayOn ι := fun i j => A i j - if i = j then 1 else 0

def cost (I : Finset ι) (A : ArrayOn ι) := ∑ i ∈ I, ∑ j ∈ I, |residual A i j|

def pairDet (A : ArrayOn ι) (i j : ι) : ℝ := A i i * A j j - A i j ^ 2

/-- The segment is parametrized on `[0,1]`, with both endpoints available to
apply the ordinary mean value theorem. -/
def segment (A B : ArrayOn ι) (t : ℝ) : ArrayOn ι := fun i j => (1-t)*A i j + t*B i j

variable {I : Finset ι} {A B : ArrayOn ι} {d : ℝ} {i j : ι}

lemma cost_nonneg (I : Finset ι) (A : ArrayOn ι) : 0 ≤ cost I A :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

lemma entry_le (hi : i ∈ I) (hj : j ∈ I) : |residual A i j| ≤ cost I A :=
  (single_le_sum (f := fun k => |residual A i k|) (fun _ _ => abs_nonneg _) hj).trans
    (single_le_sum (f := fun k => ∑ l ∈ I, |residual A k l|)
      (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) hi)

lemma diagonal_bounds (ha : cost I A ≤ d) (hi : i ∈ I) :
    1-d ≤ A i i ∧ A i i ≤ 1+d := by
  have hh := (entry_le hi hi).trans ha
  simp only [residual, ite_true, abs_le] at hh
  constructor <;> linarith

lemma offdiag_le (ha : cost I A ≤ d) (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j) :
    |A i j| ≤ d := by
  simpa [residual, hne] using (entry_le hi hj).trans ha

lemma cost_diag (I : Finset ι) (A : ArrayOn ι) : cost I (diag A) ≤ cost I A := by
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  by_cases h : i = j
  · subst j
    simp [residual, diag]
  · simp [residual, diag, h]

lemma cost_segment (ha : cost I A ≤ d) (hb : cost I B ≤ d) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    cost I (segment A B t) ≤ d := by
  have h₀ := ht.1
  have h₁ := sub_nonneg.mpr ht.2
  calc
    _ ≤ (1-t)*cost I A + t*cost I B := by
      unfold cost
      simp only [mul_sum, ← sum_add_distrib]
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      have he : residual (segment A B t) i j = (1-t)*residual A i j + t*residual B i j := by
        unfold residual segment
        ring
      rw [he]
      simpa only [abs_mul, abs_of_nonneg h₁, abs_of_nonneg h₀] using
        abs_add_le ((1-t)*residual A i j) (t*residual B i j)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left ha h₁, mul_le_mul_of_nonneg_left hb h₀]

lemma positive_of_cost (hs : ∀ i ∈ I, ∀ j ∈ I, A i j = A j i) (ha : cost I A < 1) :
    Positive I A := by
  refine ⟨hs, fun v hv => ?_⟩
  let z := ∑ i ∈ I, v i ^ 2
  obtain ⟨k, hk, hk'⟩ := hv
  have hz : 0 < z := sum_pos' (fun _ _ => sq_nonneg _) ⟨k, hk, sq_pos_of_ne_zero hk'⟩
  have hu (i : ι) (hi : i ∈ I) : v i ^ 2 ≤ z := single_le_sum (f := fun j => v j ^ 2)
    (fun _ _ => sq_nonneg _) hi
  have he (i : ι) (hi : i ∈ I) (j : ι) (hj : j ∈ I) :
      (if i = j then v i ^ 2 else 0) - |residual A i j| * z ≤ v i * A i j * v j := by
    have hab : |v i * v j| ≤ z := by
      rw [abs_le]
      constructor <;> nlinarith [hu i hi, hu j hj, sq_nonneg (v i - v j), sq_nonneg (v i + v j)]
    have hr : -(|residual A i j| * z) ≤ residual A i j * (v i * v j) := by
      have hh := mul_le_mul_of_nonneg_left hab (abs_nonneg (residual A i j))
      rw [← abs_mul] at hh
      exact (abs_le.mp hh).1
    by_cases hij : i = j
    · subst j
      simp only [residual, ite_true] at hr ⊢
      linarith only [hr]
    · simp only [residual, ite_eq_right hij, sub_zero] at hr ⊢
      linarith only [hr]
  have h := sum_le_sum (s := I) fun i hi => sum_le_sum (s := I) (he i hi)
  simp only [sum_sub_distrib, ← sum_mul] at h
  have hs₀ : (∑ i ∈ I, ∑ j ∈ I, if i = j then v i ^ 2 else 0) = z := by
    apply sum_congr rfl
    intro i hi
    simp [hi]
  rw [hs₀] at h
  exact lt_of_lt_of_le (sub_pos.mpr (mul_lt_of_lt_one_left hz ha)) h

lemma pair_bounds (hd : d ≤ 1/100) (ha : cost I A ≤ d)
    (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j) :
    0.9 ≤ pairDet A i j ∧ 1 - 2*d ≤ √(pairDet A i j) ∧ √(pairDet A i j) ≤ 1+d := by
  have hd₀ := (cost_nonneg I A).trans ha
  obtain ⟨hi₁, hi₂⟩ := diagonal_bounds ha hi
  obtain ⟨hj₁, hj₂⟩ := diagonal_bounds ha hj
  have hij := offdiag_le ha hi hj hne
  have hl : 1 - 2*d ≤ pairDet A i j := by
    unfold pairDet
    nlinarith only [mul_le_mul hi₁ hj₁ (by linarith) (by linarith),
      sq_le_sq.mpr (hij.trans (le_abs_self _))]
  have hu : pairDet A i j ≤ (1+d)^2 := by
    unfold pairDet
    nlinarith only [sq_nonneg (A i j), mul_le_mul hi₂ hj₂ (by linarith) (by linarith)]
  refine ⟨by linarith, ?_, Real.sqrt_le_iff.mpr ⟨by linarith, hu⟩⟩
  apply (Real.le_sqrt (by linarith) (by linarith)).mpr
  nlinarith [mul_nonneg hd₀ (show 0 ≤ 1-2*d by linarith)]

end PachSelection.Orthant
