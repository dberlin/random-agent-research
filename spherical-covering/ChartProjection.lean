module

public import ChartGraphs

@[expose] public section

/-! # Centered graph projection for the chart radius

We pair the graph with the symmetric part of a rank-one matrix. Omitting
its diagonal saves at least `4 ⟨x,y⟩²/n` in the squared Frobenius norm of
the doubled symmetric part. This gives the sharp trace-zero bound without
choosing an eigenbasis. -/
noncomputable section
namespace SphericalCovering.ChartProjection
open ChartGaussian ChartGaussian.Graph Finset Real

variable {n : ℕ} {A : Fin n → Fin n → ℝ}

def P (A : Fin n → Fin n → ℝ) (i j : Fin n) := A i j - r A j/n
def mv (M : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (i : Fin n) := ∑ j, M i j*x j
def w (A : Fin n → Fin n → ℝ) (j : Fin n) := ∑ i, P A i j ^ 2
def nu (n : ℕ) := √(2*(1-1/(n:ℝ)))

lemma nu_nonneg (n : ℕ) : 0 ≤ nu n := sqrt_nonneg _

lemma nu_sq (hn : 2 ≤ n) : nu n ^ 2 = 2*(1-1/(n:ℝ)) := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  exact sq_sqrt (mul_nonneg (by norm_num) (sub_nonneg.mpr ((div_le_one (by linarith)).mpr
    (by linarith))))

lemma row_sum (h0 : ∑ i, r A i = 0) (i : Fin n) : ∑ j, P A i j = r A i := by
  simp only [P,sum_sub_distrib,← sum_div,h0,zero_div,sub_zero]
  rfl

lemma mv_one (h0 : ∑ i, r A i = 0) (i : Fin n) : mv (P A) 1 i = r A i := by
  simpa only [mv,Pi.one_apply,mul_one] using row_sum h0 i

lemma col_sum (h : Normalized A) (j : Fin n) : ∑ i, P A i j = 0 := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
  simp only [show ∀ i, P A i j = A j i - r A j/n by intro i; rw [P,h.symm]]
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ hn.ne']
  exact sub_self _

lemma diag (h : Normalized A) (i : Fin n) : P A i i = -r A i/n := by
  rw [P,h.diag,zero_sub,neg_div]

lemma trace (h : Normalized A) (h0 : ∑ i, r A i = 0) : ∑ i, P A i i = 0 := by
  simp only [diag h,← sum_div,sum_neg_distrib,h0,neg_zero,zero_div]

lemma sum_mv (h : Normalized A) (x : Fin n → ℝ) : ∑ i, mv (P A) x i = 0 := by
  unfold mv
  rw [sum_comm]
  simp only [← sum_mul,col_sum h,zero_mul,sum_const_zero]

lemma w_nonneg (A : Fin n → Fin n → ℝ) (j : Fin n) : 0 ≤ w A j :=
  sum_nonneg fun _ _ => sq_nonneg _

private lemma center (x : Fin n → ℝ) :
    (∑ i, (x i - (∑ j, x j)/n)^2) = (∑ i, x i^2) - (∑ i, x i)^2/n := by
  by_cases hn : n = 0
  · subst n; simp
  have hp : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  field_simp
  ring

lemma w_eq (h : Normalized A) (j : Fin n) : w A j = d A j - r A j^2/n := by
  unfold w
  simp only [P,show ∀ i, A i j = A j i from fun _ => h.symm _ _,r,d]
  exact center (A j)

lemma w_le (h : Normalized A) (j : Fin n) : w A j ≤ 1 := by
  rw [w_eq h]
  exact (sub_le_self _ (by positivity)).trans (h.d_le_one j)

lemma sum_w (h : Normalized A) : (∑ j, w A j) = 2-rho A^2/n := by
  simp only [w_eq h,sum_sub_distrib,← sum_div,h.sum_d,rho_sq]

lemma mv_center (h : Normalized A) (x : Fin n → ℝ) (i : Fin n) :
    mv (P A) x i = mv A x i - (∑ j, mv A x j)/n := by
  have he : (∑ j, mv A x j) = ∑ j, r A j*x j := by
    unfold mv
    rw [sum_comm]
    exact sum_congr rfl fun j _ => by
      rw [← sum_mul]
      exact congrArg (· * x j) (sum_congr rfl fun i _ => h.symm i j)
  rw [he]
  simp only [mv,P,sub_mul,div_mul_eq_mul_div,sum_sub_distrib,← sum_div]

lemma mv_sq (h : Normalized A) (x : Fin n → ℝ) :
    (∑ i, mv (P A) x i ^ 2) = (∑ i, mv A x i ^ 2) - (∑ i, mv A x i)^2/n := by
  simp only [mv_center h]
  exact center _

private def pair (x y : Fin n → ℝ) (i j : Fin n) :=
  if i = j then 0 else y i*x j + x i*y j

private lemma pair_sq (x y : Fin n → ℝ) :
    (∑ i, ∑ j, pair x y i j^2) = 2*((∑ i, x i^2)*(∑ j, y j^2)) +
      2*(∑ i, x i*y i)^2 - 4*∑ i, (x i*y i)^2 := by
  have he (i j : Fin n) : pair x y i j^2 =
      y i^2*x j^2 + x i^2*y j^2 + 2*(x i*y i)*(x j*y j) -
        (if i = j then 4*(x i*y i)^2 else 0) := by
    by_cases h : i = j
    · subst j; simp [pair]; ring
    simp [pair,h]; ring
  simp only [he,sum_sub_distrib,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,← mul_sum,← sum_mul]
  ring

private lemma pairing (h : Normalized A) (x y : Fin n → ℝ) :
    (∑ i, ∑ j, A i j * pair x y i j) = 2 * ∑ i, y i * mv A x i := by
  have he (i j : Fin n) : A i j * pair x y i j = y i*(A i j*x j) + y j*(A j i*x i) := by
    by_cases hij : i = j
    · subst j; simp [h.diag]
    rw [pair,ite_eq_right hij,h.symm j i]
    ring
  simp only [he,sum_add_distrib]
  rw [sum_comm (f := fun i j => y j*(A j i*x i))]
  simp only [← mul_sum,mv,two_mul]

private lemma pair_bound (hn : 2 ≤ n) (x y : Fin n → ℝ) :
    (∑ i, ∑ j, pair x y i j ^ 2) ≤ 2*(nu n ^ 2 * ((∑ i, x i^2)*(∑ i, y i^2))) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have h₁ := sum_mul_sq_le_sq_mul_sq univ x y
  have h₂ := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin n => (1:ℝ)) (fun i => x i*y i)
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,mul_pow] at h₂
  rw [pair_sq,nu_sq hn]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hn'),h₂]

/-- Operator-norm estimate for a symmetric, zero-diagonal normalized graph. -/
theorem mv_A_bound (hn : 2 ≤ n) (h : Normalized A) (x : Fin n → ℝ) :
    (∑ i, mv A x i ^ 2) ≤ nu n ^ 2 * ∑ i, x i ^ 2 := by
  have hcs : (∑ i, ∑ j, A i j * pair x (mv A x) i j)^2 ≤
      (∑ i, ∑ j, A i j^2)*(∑ i, ∑ j, pair x (mv A x) i j^2) := by
    simpa only [sum_product] using sum_mul_sq_le_sq_mul_sq (univ ×ˢ univ)
      (fun p => A p.1 p.2) (fun p => pair x (mv A x) p.1 p.2)
  rw [pairing h,h.norm] at hcs
  simp only [← sq] at hcs
  rcases (sum_nonneg (s := univ) (fun i _ => sq_nonneg (mv A x i))).eq_or_lt with he|he
  · rw [← he]; positivity
  apply le_of_mul_le_mul_right _ he
  linarith only [hcs,pair_bound hn x (mv A x)]

/-- Removing the constant component is contractive. -/
theorem mv_bound (hn : 2 ≤ n) (h : Normalized A) (x : Fin n → ℝ) :
    (∑ i, mv (P A) x i ^ 2) ≤ nu n ^ 2 * ∑ i, x i ^ 2 := by
  rw [mv_sq h]
  exact (sub_le_self _ (by positivity)).trans (mv_A_bound hn h x)

/-- Either the total weight or the two-atom envelope can be used to price
an error in Euclidean norm. -/
theorem w_sq_le (h : Normalized A) : (∑ i, w A i ^ 2) ≤ 2-rho A^2/n := by
  rw [← sum_w h]
  refine sum_le_sum fun i _ => ?_
  simpa only [sq,mul_one] using mul_le_mul_of_nonneg_left (w_le h i) (w_nonneg A i)

theorem w_sq_sharp (h : Normalized A) :
    (∑ i, w A i ^ 2) ≤ 1+(2-rho A^2/n - 1)^2 := by
  by_cases hn : n = 0
  · subst n; simp; norm_num
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
  obtain ⟨i,hi,hmax⟩ := exists_max_image univ (w A) univ_nonempty
  let S := ∑ i, w A i
  have hS : S ≤ 2 := (sum_w h).le.trans (sub_le_self _ (by positivity))
  rw [← sum_w h]
  rcases le_total (w A i) (S-1) with ha|ha
  · have hs : (∑ j, w A j^2) ≤ (S-1)*S := by
      unfold S
      rw [mul_sum]
      refine sum_le_sum fun j hj => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right ((hmax j hj).trans ha) (w_nonneg A j)
    change _ ≤ 1+(S-1)^2
    linarith only [hs,hS]
  have he : (∑ j ∈ univ.erase i, w A j) = S-w A i :=
    eq_sub_of_add_eq (sum_erase_add _ _ hi)
  have hsq := sum_sq_le_sq_sum_of_nonneg (s := univ.erase i) (f := w A)
    (fun j _ => w_nonneg A j)
  rw [he] at hsq
  rw [← sum_erase_add _ (fun j => w A j^2) hi]
  change _ ≤ 1+(S-1)^2
  linarith only [hsq,mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr (w_le h i))]

end SphericalCovering.ChartProjection
end
