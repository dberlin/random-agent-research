module

public import LawCoordinates

@[expose] public section
noncomputable section
namespace PartialComposition.ProductLaw.Finite
open Finset
open scoped Classical
variable {I : Type} [Fintype I] {b : I → ℝ} (w : I → ℝ)

/-- Centered double cost, in the original units. -/
def offset (w b : I → ℝ) (J : Finset I) : ℝ := 2 * (∑ i ∈ J, w i) - totalS w b

lemma expand (b : I → ℝ) (J : Finset I) :
    offset w b J = ∑ i, w i * jump b i J := by
  have eq (i) : w i * jump b i J = (if i ∈ J then 2*w i else 0) - (w i-w i*coordS b i) := by
    unfold jump
    split <;> ring
  simp_rw [eq]
  rw [sum_sub_distrib,sum_sub_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,← mul_sum]
  rfl

lemma mean (hb : ∀ i, |b i| ≤ 1) : ∑ J, spectralMass b J * offset w b J = 0 := by
  simp_rw [expand,mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun i _ => ?_
  simp_rw [mul_left_comm (spectralMass b _) (w i)]
  rw [← mul_sum,centered hb,mul_zero]

lemma covariance (hb : ∀ i, |b i| ≤ 1) (i : I) :
    ∑ J, spectralMass b J * (jump b i J * offset w b J) = w i * b i ^ 2 := by
  simp_rw [expand,mul_sum]
  rw [sum_comm]
  have row (j : I) : (∑ J, spectralMass b J * (jump b i J * (w j * jump b j J))) =
      w j * ∑ J, spectralMass b J * (jump b i J * jump b j J) := by
    rw [mul_sum]
    exact sum_congr rfl fun J _ => by ring
  simp_rw [row]
  rw [sum_eq_single i]
  · rw [diagonal hb]
  · intro j _ ne
    rw [off_diagonal hb ne.symm,mul_zero]
  · simp

theorem variance (hb : ∀ i, |b i| ≤ 1) :
    ∑ J, spectralMass b J * offset w b J ^ 2 = totalT w b ^ 2 := by
  have eq (J) : offset w b J ^ 2 = (∑ i, w i * jump b i J) * offset w b J := by
    rw [← expand,sq]
  simp_rw [eq,sum_mul,mul_sum]
  rw [sum_comm,totalT,Real.sq_sqrt (sum_nonneg fun _ _ => by positivity)]
  refine sum_congr rfl fun i _ => ?_
  rw [sq,mul_assoc,← covariance w hb i,mul_sum]
  exact sum_congr rfl fun J _ => by ring

theorem translate (hb : ∀ i, |b i| ≤ 1) (c : ℝ) :
    ∑ J, spectralMass b J * (offset w b J + c)^2 = totalT w b ^ 2 + c^2 := by
  have eq (J) : spectralMass b J * (offset w b J + c)^2 =
      spectralMass b J * offset w b J ^ 2 + 2*c*(spectralMass b J * offset w b J) +
      c^2*spectralMass b J := by ring
  simp_rw [eq]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,variance w hb,mean w hb,
    spectralMass_sum hb,mul_zero,add_zero,mul_one]

end PartialComposition.ProductLaw.Finite
