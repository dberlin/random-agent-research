module

public import AngularRetention
public import AngularAverage

@[expose] public section

namespace SphericalCovering.AngularLoss

open MeasureTheory Finset

noncomputable section

variable {n : ℕ} {K d a : ℝ} {D : Operator (Fin n)}

private def kernel (d a : ℝ) (P : (Fin n → ℝ) → Fin n → ℝ) (j k : Fin n) (x : Fin n → ℝ) :=
  ∑ i, P x i * (deleteCoord i x j * deleteCoord i x k / gramQuadratic 0 d a (deleteCoord i x))

private def majorant (d a : ℝ) (j : Fin n) (x : Fin n → ℝ) :=
  ∑ i, deleteCoord i x j ^ 2 / gramQuadratic 0 d a (deleteCoord i x)

private theorem normalized_trace (hd : 0 < d) (ha : 0 ≤ a) (x : Fin n → ℝ) :
    ∑ j, x j ^ 2 / gramQuadratic 0 d a x ≤ 1/d := by
  rw [← sum_div, regular_quadratic]
  have h : 0 ≤ ∑ j, x j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rcases h.eq_or_lt with he | he
  · rw [← he, zero_div]; positivity
  rw [div_le_div_iff₀ (by positivity) hd]
  linarith only [mul_nonneg ha (sq_nonneg (∑ j, x j))]

private theorem majorant_sum (hd : 0 < d) (ha : 0 ≤ a) (x : Fin n → ℝ) :
    ∑ j, majorant d a j x ≤ n*(1/d) := by
  unfold majorant
  rw [sum_comm]
  simpa using sum_le_sum (s := univ) fun i _ => normalized_trace hd ha (deleteCoord i x)

private theorem reg_nonneg (hd : 0 < d) (ha : 0 ≤ a) (x : Fin n → ℝ) :
    0 ≤ gramQuadratic 0 d a x := by rw [regular_quadratic]; positivity

private theorem majorant_nonneg (hd : 0 < d) (ha : 0 ≤ a) (j : Fin n) (x : Fin n → ℝ) :
    0 ≤ majorant d a j x :=
  sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (reg_nonneg hd ha _)

private theorem delete_perm (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) (i : Fin n) :
    deleteCoord i (fun j => x (σ j)) = fun j => deleteCoord (σ i) x (σ j) := by
  funext j
  simp only [deleteCoord_apply, EmbeddingLike.apply_eq_iff_eq]

private theorem quad_perm (d a : ℝ) (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    gramQuadratic 0 d a (fun j => x (σ j)) = gramQuadratic 0 d a x := by
  rw [regular_quadratic, regular_quadratic, Equiv.sum_comp σ x,
    Equiv.sum_comp σ (fun j => x j ^ 2)]

private theorem majorant_mean {τ : (Fin n → ℝ) → ℝ} {E : ℝ}
    (h : Law τ D E) (he : τ = density (gram (0 : Operator (Fin n)) d a) K)
    (hd : 0 < d) (ha : 0 ≤ a) (hn : 0 < (n : ℝ)) (j : Fin n) :
    Integrable (fun x => τ x * majorant d a j x) (orthant (Fin n)) ∧
    (∫ x, τ x * majorant d a j x ∂orthant (Fin n)) ≤ 1/d := by
  have hi (k : Fin n) : Integrable (fun x => τ x * majorant d a k x) (orthant (Fin n)) := by
    have hm : Measurable (majorant d a k) := by
      unfold majorant
      exact Finset.measurable_fun_sum _ fun i _ =>
        (((measurable_pi_apply k).comp (deleteCoord_measurable i)).pow_const 2).div
          ((gramQuadratic_continuous 0 d a).measurable.comp (deleteCoord_measurable i))
    refine (h.finite.mul_const (n*(1/d))).mono' (h.cont.measurable.mul hm).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h.pos x).le (majorant_nonneg hd ha _ _))]
    exact mul_le_mul_of_nonneg_left ((single_le_sum (fun i _ => majorant_nonneg hd ha i x)
      (mem_univ k)).trans (majorant_sum hd ha x)) (h.pos x).le
  have hc (k : Fin n) : (∫ x, τ x * majorant d a k x ∂orthant (Fin n)) =
      ∫ x, τ x * majorant d a j x ∂orthant (Fin n) := by
    let σ := Equiv.swap j k
    rw [he, ← regular_density_perm d a K σ (majorant d a j)]
    have e : σ j = k := Equiv.swap_apply_left _ _
    apply integral_congr_ae
    filter_upwards with x
    congr 1
    unfold majorant
    simp only [delete_perm σ, quad_perm d a σ, e]
    exact (Equiv.sum_comp σ (fun i => deleteCoord i x k ^ 2 /
      gramQuadratic 0 d a (deleteCoord i x))).symm
  have hsum : (∫ x, ∑ k, τ x * majorant d a k x ∂orthant (Fin n)) ≤
      ∫ x, τ x * (n*(1/d)) ∂orthant (Fin n) := by
    apply integral_mono (integrable_finsetSum _ fun k _ => hi k) (h.finite.mul_const _)
    intro x
    change (∑ k, τ x * majorant d a k x) ≤ τ x * (n*(1/d))
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (majorant_sum hd ha x) (h.pos x).le
  rw [integral_finsetSum _ (fun k _ => hi k), integral_mul_const, h.prob] at hsum
  simp only [hc, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, one_mul] at hsum
  exact ⟨hi j, le_of_mul_le_mul_left hsum hn⟩

private theorem kernel_bound {P : (Fin n → ℝ) → Fin n → ℝ}
    (hd : 0 < d) (ha : 0 ≤ a) {x : Fin n → ℝ} (hb : ∀ i, |P x i| ≤ eps) (j k : Fin n) :
    |kernel d a P j k x| ≤ (eps/2)*(majorant d a j x + majorant d a k x) := by
  unfold kernel majorant
  rw [← sum_add_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  let v := deleteCoord i x
  have hp : 0 ≤ eps := by norm_num [eps]
  have hq := reg_nonneg hd ha v
  change |P x i * (v j * v k / gramQuadratic 0 d a v)| ≤ _
  rw [abs_mul, abs_div, abs_of_nonneg hq, ← add_div, ← mul_div_assoc, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hq
  have he : |v j * v k| ≤ (v j^2 + v k^2)/2 := abs_le.mpr
    ⟨by linarith only [sq_nonneg (v j + v k)], by linarith only [sq_nonneg (v j - v k)]⟩
  change _ ≤ eps / 2 * (v j ^ 2 + v k ^ 2)
  linarith only [mul_le_mul (hb i) he (abs_nonneg _) hp]

/-- The coefficient of a symmetric deleted-coordinate Taylor correction
is controlled by its diagonal trace. In particular the bound has no
factor of the dimension. -/
theorem linear_exit_average (hM : Signed (gram (0 : Operator (Fin n)) d a) K)
    (hn : 1 < (n : ℝ)) (hK : 0 < K) (hd : 0 < d) (ha : 0 ≤ a)
    (hz : ZeroDiagonal D) (hU : 0 ≤ ∑ i, D 1 i)
    {P : (Fin n → ℝ) → Fin n → ℝ} (hm : ∀ i, Measurable (fun x => P x i))
    (hp : ∀ (σ : Equiv.Perm (Fin n)) x i, P (fun j => x (σ j)) i = P x (σ i))
    (hb : ∀ x, 0 ≤ x → ∀ i, |P x i| ≤ eps) :
    let τ := density (gram (0 : Operator (Fin n)) d a) K
    Integrable (fun x => (∑ i, P x i * exitH D d a i x)*τ x) (orthant (Fin n)) ∧
    |∫ x, (∑ i, P x i * exitH D d a i x)*τ x ∂orthant (Fin n)| ≤
      eps/d * ∑ i, D 1 i := by
  intro τ
  have hn' : 0 < (n : ℝ) := by linarith
  have h := density_law hM (gram_continuous 0 d a) hK (by simpa using hn') D
  have hmaj := majorant_mean h rfl hd ha hn'
  let M := fun j k => ∫ x, τ x * kernel d a P j k x ∂orthant (Fin n)
  have hpair (j k : Fin n) : Integrable (fun x => τ x * kernel d a P j k x) (orthant (Fin n)) ∧
      |M j k| ≤ eps/d := by
    have hmeas : Measurable (kernel d a P j k) := by
      unfold kernel
      exact Finset.measurable_fun_sum _ fun i _ => (hm i).mul
        ((((measurable_pi_apply j).comp (deleteCoord_measurable i)).mul
        ((measurable_pi_apply k).comp (deleteCoord_measurable i))).div
        ((gramQuadratic_continuous 0 d a).measurable.comp (deleteCoord_measurable i)))
    have hj : Integrable (fun x => τ x * majorant d a j x) (orthant (Fin n)) := (hmaj j).1
    have hk : Integrable (fun x => τ x * majorant d a k x) (orthant (Fin n)) := (hmaj k).1
    have hbound : ∀ᵐ x ∂orthant (Fin n), ‖τ x * kernel d a P j k x‖ ≤
        (eps/2)*(τ x * majorant d a j x + τ x * majorant d a k x) := by
      filter_upwards [ae_restrict_mem (measurableSet_Ici (a := (0 : Fin n → ℝ)))] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < τ x from h.pos x), ← mul_add,
        mul_left_comm (eps/2)]
      exact mul_le_mul_of_nonneg_left (kernel_bound hd ha (hb x hx) j k) (h.pos x).le
    refine ⟨((hj.add hk).const_mul _).mono' (h.cont.measurable.mul hmeas).aestronglyMeasurable hbound, ?_⟩
    unfold M
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((hj.add hk).const_mul (eps/2)) hbound).trans ?_
    simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add hj hk]
    have hs := add_le_add (hmaj j).2 (hmaj k).2
    unfold τ
    exact (mul_le_mul_of_nonneg_left hs (show 0 ≤ eps/2 by norm_num [eps])).trans_eq (by ring)
  have hn₂ : 1 < n := by exact_mod_cast hn
  let p : Fin n := ⟨0, by omega⟩
  let q : Fin n := ⟨1, hn₂⟩
  have hpq : p ≠ q := by simp [p, q]
  have horbit (j k : Fin n) (hjk : j ≠ k) : M j k = M p q := by
    obtain ⟨σ, hs⟩ := Equiv.Perm.exists_extending_pair ![p,q] ![j,k]
      (by intro r s; fin_cases r <;> fin_cases s <;> simp [hpq, hpq.symm])
      (by intro r s; fin_cases r <;> fin_cases s <;> simp [hjk, hjk.symm])
    have h₀ : σ p = j := hs 0
    have h₁ : σ q = k := hs 1
    refine Eq.trans ?_ (regular_density_perm d a K σ (kernel d a P p q))
    apply integral_congr_ae
    filter_upwards with x
    change τ x * kernel d a P j k x = τ x * kernel d a P p q (fun i => x (σ i))
    congr 1
    unfold kernel
    simp only [hp σ, delete_perm σ, quad_perm d a σ, h₀, h₁]
    exact (Equiv.sum_comp σ (fun i => P x i * (deleteCoord i x j * deleteCoord i x k /
      gramQuadratic 0 d a (deleteCoord i x)))).symm
  let A := fun j k => D (Pi.single k 1) j
  have expand (v : Fin n → ℝ) (j : Fin n) : D v j = ∑ k, A j k * v k := by
    have e : v = ∑ k, v k • (Pi.single k 1 : Fin n → ℝ) := by funext k; simp [Pi.single_apply]
    conv_lhs => rw [e, map_sum, Finset.sum_apply]
    exact sum_congr rfl fun k _ => by rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  let f := fun j k x => A j k * (τ x * kernel d a P j k x)
  have hf (j k) : Integrable (f j k) (orthant (Fin n)) := (hpair j k).1.const_mul _
  have hg (j) := integrable_finsetSum univ fun k _ => hf j k
  have ee (x) : (∑ i, P x i * exitH D d a i x)*τ x = ∑ j, ∑ k, f j k x := by
    simp only [exitH, deformationForm, expand, f, kernel, mul_sum, sum_div, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring
  simp only [ee]
  refine ⟨integrable_finsetSum _ (fun j _ => hg j), ?_⟩
  have em (j k : Fin n) : (∫ x, f j k x ∂orthant (Fin n)) = A j k * M p q := by
    unfold f
    rw [integral_const_mul]
    change A j k * M j k = A j k * M p q
    by_cases hne : j = k
    · subst k; simp [A, hz j]
    · rw [horbit j k hne]
  rw [integral_finsetSum _ (fun j _ => hg j)]
  simp_rw [integral_finsetSum _ (fun k _ => hf _ k), em, ← sum_mul]
  have er : (∑ j, ∑ k, A j k) = ∑ j, D 1 j := by simp [expand]
  rw [er, abs_mul, abs_of_nonneg hU, mul_comm]
  exact mul_le_mul_of_nonneg_right (hpair p q).2 hU

end

end SphericalCovering.AngularLoss
