module

public import ChartProjection
public import ChartIdent

@[expose] public section

/-! # Upper projected energy identity for the chart radius

The centered projection kills both the constant part of the regular
Gram matrix and the scalar reference value. On integrating, only the
diagonal corrections in the two conditional identities survive. -/
noncomputable section
namespace SphericalCovering.ChartUpper
open Module MeasureTheory Finset ChartGaussian ChartGaussian.Graph ChartProjection
  ChartIdent ChartConcentration
open scoped RealInnerProductSpace

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {B : Basis (Fin n) ℝ E}

def mu (B : Basis (Fin n) ℝ E) := 1-(parameter B-1)/((n:ℝ)-1)

def T (B : Basis (Fin n) ℝ E) (v : Vec n) (i : Fin n) :=
  exitH n (c B i v) - mu B * exitL n (c B i v)

def j (B : Basis (Fin n) ℝ E) (i : Fin n) :=
  ∫ v, kappaTwo n (c B i v) - mu B * kappaOne n (c B i v) ∂law B

private def residual (B : Basis (Fin n) ℝ E) (i : Fin n) (v : Vec n) :=
  (G B (a B v) i - exitH n (c B i v)) - mu B * (a B v i - exitL n (c B i v))

variable (hn : 3 < n) (hs : AngularLoss.Signed (SignedSurvival.matrix B) 1)
  (hu : ∀ i, ‖B i‖ = 1) (he : 0 < epsilon B (parameter B))

include hn hs in
lemma good_mv (M : Fin n → Fin n → ℝ) (i : Fin n) :
    Good (fun v => mv M (a B v) i) := by
  let F := fun w : Vec n => ∑ k, M i k*(w k/Real.sqrt n)
  exact good_W hn hs (show Continuous F by unfold F; fun_prop)

include hn hs hu in
lemma good_T (i : Fin n) : Good (fun v => T B v i) :=
  (good_H hn hs hu i).sub ((Good.const _).mul (good_L hn hs hu i))

include hn hs hu in
private lemma good_residual (i : Fin n) : Good (residual B i) :=
  ((good_Ga hn hs i).sub (good_H hn hs hu i)).sub
    ((Good.const _).mul ((good_a hn hs i).sub (good_L hn hs hu i)))

include hn hs hu in
private lemma residual_entry (i k : Fin n) :
    (∫ v, residual B i v * a B v k ∂law B) = if i = k then j B i else 0 := by
  have h₁ := (((good_a hn hs i).sub (good_L hn hs hu i)).mul (good_a hn hs k)).integrable hn hs
  have h₂ := (((good_Ga hn hs i).sub (good_H hn hs hu i)).mul (good_a hn hs k)).integrable hn hs
  have hl := (good_kappaOne hn hs hu i).integrable hn hs
  have hh := (good_kappaTwo hn hs hu i).integrable hn hs
  have eq (v : Vec n) : residual B i v * a B v k =
      (G B (a B v) i - exitH n (c B i v))*a B v k -
        mu B*((a B v i - exitL n (c B i v))*a B v k) := by rw [residual,sub_mul,mul_assoc]
  simp only [eq]
  rw [integral_sub h₂ (h₁.const_mul _),integral_const_mul,ident_one hn hs hu,ident_two hn hs hu]
  by_cases h : i = k
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h,j,integral_sub hh (hl.const_mul _),
      integral_const_mul]
  simp [h]

include hn hs hu in
private lemma residual_row (M : Fin n → Fin n → ℝ) (i : Fin n) :
    (∫ v, residual B i v * mv M (a B v) i ∂law B) = M i i*j B i := by
  have hi (k : Fin n) := ((good_residual hn hs hu i).mul (good_a hn hs k)).integrable hn hs
  simp only [mv,mul_sum,mul_left_comm (residual B i _) (M i _)]
  rw [integral_finsetSum _ (fun k _ => (hi k).const_mul (M i k))]
  simp only [integral_const_mul,residual_entry hn hs hu,mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true]

include he in
lemma mv_graph (x : Vec n) (i : Fin n) :
    epsilon B (parameter B) * mv (Z B (parameter B)) x i =
      mu B*x i + (1-mu B)*(∑ k, x k) - G B x i := by
  have hg : G B x i = ∑ k, ⟪B i,B k⟫*x k := by
    unfold G ChartIdent.D
    rw [AngularLoss.chamber_gram,Basis.equivFun_symm_apply,inner_sum]
    exact sum_congr rfl fun k _ => by rw [real_inner_smul_right,mul_comm]
  have h (k : Fin n) : epsilon B (parameter B)*(Z B (parameter B) i k*x k) =
      (if i = k then mu B*x k else 0) + (1-mu B)*x k - ⟪B i,B k⟫*x k := by
    rw [Z,← mul_assoc,mul_div_cancel₀ _ he.ne',Y]
    by_cases hik : i = k <;> simp only [hik,ite_true,ite_false,mu] <;> ring
  rw [mv,mul_sum,hg]
  simp only [h,sum_sub_distrib,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,← mul_sum]

include hu he in
private lemma energy_point (T₀ : ℝ) (v : Vec n) :
    let A := Z B (parameter B)
    let y := mv (P A) (a B v)
    epsilon B (parameter B) * (∑ i, y i^2) + (∑ i, (T B v i-T₀)*y i) +
      (∑ i, residual B i v*y i) = 0 := by
  intro A y
  have hA : Normalized A := Z_normalized B hu he
  let d := (1-mu B)*(∑ k, a B v k) - epsilon B (parameter B)*((∑ k, mv A (a B v) k)/n) - T₀
  have h (i : Fin n) : epsilon B (parameter B)*y i + (T B v i-T₀) + residual B i v = d := by
    rw [show y i = _ from mv_center hA (a B v) i,mul_sub]
    unfold d residual T A
    rw [mv_graph he]
    ring
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
  calc
    _ = ∑ i, d*y i := sum_congr rfl fun i _ => by rw [← h i]; ring
    _ = 0 := by rw [← mul_sum,show ∑ i, y i = 0 from sum_mv hA _,mul_zero]

include hn hs hu he in
/-- Exact upper identity, before applying Cauchy to the two correction terms. -/
theorem upper (T₀ : ℝ) :
    epsilon B (parameter B) *
      (∑ i, ∫ v, mv (P (Z B (parameter B))) (a B v) i ^ 2 ∂law B) =
    -(∑ i, ∫ v, (T B v i-T₀)*mv (P (Z B (parameter B))) (a B v) i ∂law B) +
      (∑ i, r (Z B (parameter B)) i*j B i)/n := by
  let A := Z B (parameter B)
  let y := fun v => mv (P A) (a B v)
  have hA : Normalized A := Z_normalized B hu he
  have hy (i : Fin n) : Good (fun v => y v i) := good_mv hn hs (P A) i
  have h₁ (i : Fin n) (_ : i ∈ univ) : Integrable (fun v => y v i^2) (law B) := by
    simpa only [sq] using ((hy i).mul (hy i)).integrable hn hs
  have h₂ (i : Fin n) (_ : i ∈ univ) : Integrable (fun v => (T B v i-T₀)*y v i) (law B) :=
    (((good_T hn hs hu i).sub (Good.const _)).mul (hy i)).integrable hn hs
  have h₃ (i : Fin n) (_ : i ∈ univ) : Integrable (fun v => residual B i v*y v i) (law B) :=
    ((good_residual hn hs hu i).mul (hy i)).integrable hn hs
  have h₄ : (∑ i, ∫ v, residual B i v*y v i ∂law B) = -(∑ i, r A i*j B i)/n := by
    simp only [y,residual_row hn hs hu,diag hA,div_mul_eq_mul_div,← sum_div,neg_mul,sum_neg_distrib]
  have h := congrArg (fun f : Vec n → ℝ => ∫ v, f v ∂law B) (funext (energy_point hu he T₀))
  change (∫ v, epsilon B (parameter B)*(∑ i, y v i^2) + (∑ i, (T B v i-T₀)*y v i) +
      (∑ i, residual B i v*y v i) ∂law B) = ∫ _v, (0:ℝ) ∂law B at h
  have h₅ : Integrable (fun v => epsilon B (parameter B)*(∑ i, y v i^2) +
      (∑ i, (T B v i-T₀)*y v i)) (law B) :=
    ((integrable_finsetSum _ h₁).const_mul _).add (integrable_finsetSum _ h₂)
  rw [integral_add h₅ (integrable_finsetSum _ h₃),
    integral_add ((integrable_finsetSum _ h₁).const_mul _) (integrable_finsetSum _ h₂),
    integral_const_mul,integral_finsetSum _ h₁,integral_finsetSum _ h₂,integral_finsetSum _ h₃,
    h₄,integral_zero] at h
  change epsilon B (parameter B)*(∑ i, ∫ v, y v i^2 ∂law B) =
    -(∑ i, ∫ v, (T B v i-T₀)*y v i ∂law B) + (∑ i, r A i*j B i)/n
  rw [neg_div] at h
  rw [← sub_eq_zero,sub_add_eq_sub_sub,sub_neg_eq_add,sub_eq_add_neg]
  exact h

end SphericalCovering.ChartUpper
end
