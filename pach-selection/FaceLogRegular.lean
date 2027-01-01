module

public import FaceLogTransport
public import FaceSignedRatio

@[expose] public section
noncomputable section
namespace PachSelection.GramLift
open Matrix Real Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def referenceGram (ι : Type) [DecidableEq ι] (s : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => (if i = j then 1+s else 0) - s

def referenceInv (ι : Type) [DecidableEq ι] (s r : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => (if i = j then 1/(1+s) else 0) + s/(r*(1+s))

lemma reference_mul (s r : ℝ) (hr : r = 1+s-Fintype.card ι*s) (hr' : 0 < r) (hs : 0 ≤ s) :
    referenceInv ι s r * referenceGram ι s = 1 := by
  ext i j
  let e (i j : ι) := if i = j then (1:ℝ) else 0
  have h (k : ι) : referenceInv ι s r i k * referenceGram ι s k j =
      e i k * e k j - (s/(1+s))*e i k + (s/r)*e k j - s^2/(r*(1+s)) := by
    simp only [referenceInv,referenceGram,Matrix.of_apply,e]
    split_ifs <;> field_simp <;> ring
  have h₁ : ∑ k, e i k*e k j = e i j := by simp [e]
  have h₂ : ∑ k, e i k = 1 := by simp [e]
  have h₃ : ∑ k, e k j = 1 := by simp [e]
  rw [Matrix.mul_apply]
  simp only [h,sum_sub_distrib,sum_add_distrib,← mul_sum,h₁,h₂,h₃,sum_const,card_univ,nsmul_eq_mul,
    mul_one,Matrix.one_apply]
  change e i j-s/(1+s)+s/r-Fintype.card ι*(s^2/(r*(1+s))) = e i j
  field_simp
  linarith only [congrArg (fun z => s*z) hr]

lemma reference_form (s : ℝ) (v : ι → ℝ) :
    v ⬝ᵥ referenceGram ι s *ᵥ v = (1+s)*(v ⬝ᵥ v) - s*(∑ i, v i)^2 := by
  have h (i : ι) : (referenceGram ι s *ᵥ v) i = (1+s)*v i - s*(∑ j, v j) := by
    simp [Matrix.mulVec,dotProduct,referenceGram,sub_mul,sum_sub_distrib,ite_mul,← mul_sum]
  simp only [dotProduct,h,mul_sub,sum_sub_distrib,← sum_mul]
  rw [show (∑ i, v i*((1+s)*v i)) = (1+s)*(∑ i, v i*v i) by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring]
  ring

lemma reference_rayleigh (s : ℝ) (hs : 0 ≤ s) (v : ι → ℝ) :
    (1+s-Fintype.card ι*s)*(v ⬝ᵥ v) ≤ v ⬝ᵥ referenceGram ι s *ᵥ v := by
  rw [reference_form]
  have hh : (∑ i, v i)^2 ≤ (Fintype.card ι:ℝ)*(v ⬝ᵥ v) := by
    simpa only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,sq,dotProduct] using
      sum_mul_sq_le_sq_mul_sq (s := univ) (fun _ : ι => (1:ℝ)) v
  linarith only [mul_le_mul_of_nonneg_left hh hs]

lemma reference_energy (s : ℝ) :
    (1 : ι → ℝ) ⬝ᵥ referenceGram ι s *ᵥ (1 : ι → ℝ) =
      (Fintype.card ι : ℝ)*(1+s-Fintype.card ι*s) := by
  rw [reference_form]; simp [dotProduct]; ring

lemma reference_trace (s r : ℝ) (H : Matrix ι ι ℝ) (hd : ∀ i, H i i = 0) :
    (H*(referenceInv ι s r)ᵀ).trace = s/(r*(1+s))*((1:ι → ℝ) ⬝ᵥ H *ᵥ (1:ι → ℝ)) := by
  have h (i j : ι) : H i j * referenceInv ι s r i j = s/(r*(1+s))*H i j := by
    by_cases hij : i = j
    · subst j; rw [hd,zero_mul,mul_zero]
    simp only [referenceInv,Matrix.of_apply,ite_eq_right hij,zero_add,mul_comm]
  simp only [trace,diag_apply,Matrix.mul_apply,transpose_apply,h,dotProduct,Matrix.mulVec,
    Pi.one_apply,one_mul,mul_one,← mul_sum]

variable [Nonempty ι]

theorem unit_trial_support {A : Matrix ι ι ℝ} {s r a : ℝ} (hA : A.PosDef) (hd : ∀ i, A i i = 1)
    (hB : (referenceGram ι s).PosDef) (hs : 0 ≤ s) (ha : 0 < a) (har : a ≤ r)
    (hr : r = 1+s-Fintype.card ι*s) (hl : ∀ v : ι → ℝ, a*(v ⬝ᵥ v) ≤ v ⬝ᵥ A *ᵥ v) :
    ((Fintype.card ι:ℝ)*r - (1:ι → ℝ) ⬝ᵥ A *ᵥ (1:ι → ℝ))/(r*(1+s)) -
      (∑ i, ∑ j, (A i j-referenceGram ι s i j)^2)/(2*a^2) ≤ log (trial A 1 / trial (referenceGram ι s) 1) := by
  have hp := ha.trans_le har
  have hq : (0:ℝ) < Fintype.card ι := by positivity
  have ho (i : ι) : 1 ≤ (1:ι → ℝ) i := le_rfl
  have he := reference_energy (ι := ι) s
  rw [← hr] at he
  have hlow (v : ι → ℝ) : a*(v ⬝ᵥ v) ≤ v ⬝ᵥ referenceGram ι s *ᵥ v := by
    rw [hr] at har
    exact (mul_le_mul_of_nonneg_right har (sum_nonneg fun i _ => mul_self_nonneg (v i))).trans
      (reference_rayleigh s hs v)
  have ht := log_det_support hA.isHermitian hB.isHermitian ha hl hlow (reference_mul s r hr hp hs)
  have hz (i : ι) : (A-referenceGram ι s) i i = 0 := by
    simp [referenceGram,hd]
  rw [reference_trace _ _ _ hz,sub_mulVec,dotProduct_sub,he] at ht
  have h₁ := tangent hq (energy_pos hA ho) hp
  rw [Real.log_div (trial_pos hA ho).ne' (trial_pos hB ho).ne',trial_log hA ho,trial_log hB ho,
    he,mul_div_cancel_left₀ _ hq.ne']
  have eq (x : ℝ) : ((Fintype.card ι:ℝ)*r-x)/(r*(1+s)) =
      s/(r*(1+s))*(x-(Fintype.card ι:ℝ)*r) + ((Fintype.card ι:ℝ)*r-x)/r := by field_simp; ring
  rw [eq]
  linarith only [ht,h₁]

end PachSelection.GramLift
