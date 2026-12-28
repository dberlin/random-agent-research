module

public import PachFloor
public import PachCofactor

/-! # The determinant loss on uniformly sampled orthonormal frames

Expanding both determinants by rows makes independence a product of actual
color moments. If all but one color are isotropic, the two permutations must
agree even at the exceptional color. Its moment enters only through its trace.
-/

@[expose] public section
namespace PachSelection
open Finset Matrix Equiv

variable {d : ℕ}

/-- A uniform orthonormal list of rows has second moment `I/d`. -/
theorem frameMoment_orthonormal_uniform {p : Fin d → ℝ} {V : Fin d → Fin d → ℝ}
    (hp : ∀ j, p j = (d : ℝ)⁻¹) (hV : Matrix.of V * (Matrix.of V)ᵀ = 1) :
    frameMoment p V = (d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have hc : (Matrix.of V)ᵀ * Matrix.of V = 1 := mul_eq_one_comm.mp hV
  rw [← hc]
  ext a b
  simp only [frameMoment, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    vecMulVec_apply, hp, Matrix.mul_apply, transpose_apply, of_apply, Finset.mul_sum]

private theorem sum_perm_diagonal (A : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    (∑ σ : Perm (Fin d), (d : ℝ) * A (σ i) (σ i)) = (d.factorial : ℝ) * A.trace := by
  calc
    _ = ∑ _j : Fin d, ∑ σ : Perm (Fin d), A (σ i) (σ i) := by
      rw [← Finset.mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = ∑ j : Fin d, ∑ σ : Perm (Fin d), A (σ j) (σ j) := by
      refine sum_congr rfl fun j _ => ?_
      exact Fintype.sum_equiv (Equiv.mulRight (swap i j)) _ _ (fun σ => by simp)
    _ = ∑ _σ : Perm (Fin d), A.trace := by
      rw [Finset.sum_comm]
      exact sum_congr rfl fun σ _ => Equiv.sum_comp σ (fun j => A j j)
    _ = _ := by rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

private theorem perm_moment_sum (A : Fin d → Matrix (Fin d) (Fin d) ℝ) (i : Fin d)
    (h : ∀ l, l ≠ i → A l = (d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) :
    (∑ σ : Perm (Fin d), ∑ τ : Perm (Fin d),
      (((Perm.sign σ : ℤ) : ℝ) * ((Perm.sign τ : ℤ) : ℝ)) *
        ∏ l, A l (σ l) (τ l)) = determinantFloor d * (A i).trace := by
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_le i.val |>.trans_lt i.isLt))
  calc
    _ = ∑ σ : Perm (Fin d), (d : ℝ)⁻¹ ^ d * ((d : ℝ) * A i (σ i) (σ i)) := by
      refine sum_congr rfl fun σ _ => ?_
      rw [sum_eq_single_of_mem σ (mem_univ _)]
      · rw [← Int.cast_mul, Int.isUnit_mul_self (Perm.sign σ).isUnit, Int.cast_one, one_mul]
        calc
          _ = ∏ l : Fin d, (d : ℝ)⁻¹ * (if l = i then (d : ℝ) * A i (σ i) (σ i) else 1) := by
            refine prod_congr rfl fun l _ => ?_
            by_cases hl : l = i
            · subst l
              rw [ite_eq_left rfl, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
            · simp [h l hl, hl]
          _ = _ := by rw [prod_mul_distrib]; simp
      · intro τ _ hτ
        obtain ⟨l, hl, hne⟩ : ∃ l, l ≠ i ∧ σ l ≠ τ l := by
          by_contra! he
          apply hτ
          apply Equiv.ext
          intro j
          by_cases hj : j = i
          · subst j
            obtain ⟨k, hk⟩ := τ.surjective (σ i)
            have hki : k = i := by
              by_contra hn
              exact hn (σ.injective ((he k hn).trans hk))
            rwa [hki] at hk
          exact (he j hj).symm
        rw [prod_eq_zero (mem_univ l) (by simp [h l hl, hne]), mul_zero]
    _ = _ := by
      rw [← Finset.mul_sum, sum_perm_diagonal, determinantFloor, inv_pow, div_eq_mul_inv]
      ring

section Independent
variable {κ : Fin d → Type*} [∀ l, Fintype (κ l)]
  {q : ∀ l, κ l → ℝ} {X : ∀ l, κ l → Fin d → ℝ}

/-- Isotropy of the other colors makes the determinant expectation linear in
just the trace of the remaining second moment. No support condition is needed. -/
theorem frameWeight_of_isotropic_others (i : Fin d)
    (h : ∀ l, l ≠ i → frameMoment (q l) (X l) = (d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) :
    (∑ J, frameWeight q X J) = determinantFloor d * (frameMoment (q i) (X i)).trace := by
  classical
  have he (J : ∀ l, κ l) : (Matrix.of fun l => X l (J l)).det =
      ∑ σ : Perm (Fin d), ((Perm.sign σ : ℤ) : ℝ) * ∏ l, X l (J l) (σ l) := by
    simpa only [det_transpose, transpose_apply, of_apply] using
      (det_apply' (Matrix.of fun l => X l (J l))ᵀ)
  rw [← perm_moment_sum (fun l => frameMoment (q l) (X l)) i h]
  simp only [frameWeight, he, sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun τ _ => ?_
  simp only [frameMoment, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply,
    prod_univ_sum, Fintype.piFinset_univ, prod_mul_distrib, Finset.mul_sum]
  exact sum_congr rfl fun J _ => by ring

/-- The conditional expectation at any proposed row, using an auxiliary
full draw and overwriting its `i`th row as in `frameCofactor_secondMoment`. -/
theorem replacementMoment_vector_of_isotropic (i : Fin d) (hs : ∑ j, q i j = 1)
    (h : ∀ l, l ≠ i → frameMoment (q l) (X l) = (d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))
    (x : Fin d → ℝ) :
    (∑ J : ∀ l, κ l, (∏ l, q l (J l)) *
      ((Matrix.of fun l => X l (J l)).updateRow i x).det ^ 2) =
        determinantFloor d * ‖WithLp.toLp 2 x‖ ^ 2 := by
  let Y : ∀ l, κ l → Fin d → ℝ := fun l j => if l = i then x else X l j
  have hY (l) (hl : l ≠ i) : Y l = X l := by funext j; simp [Y, hl]
  have he (J : ∀ l, κ l) : (Matrix.of fun l => X l (J l)).updateRow i x =
      Matrix.of (fun l => Y l (J l)) := by
    ext l k
    by_cases hl : l = i
    · subst l; simp [Y]
    · simp [hl, hY l hl]
  have hm : frameMoment (q i) (Y i) = vecMulVec x x := by
    simp only [frameMoment, Y, ↓reduceIte, ← Finset.sum_smul, hs, one_smul]
  simp_rw [he]
  change (∑ J, frameWeight q Y J) = _
  rw [frameWeight_of_isotropic_others (q := q) (X := Y) i (fun l hl => by rw [hY l hl, h l hl]),
    hm, trace_vecMulVec, EuclideanSpace.real_norm_sq_eq]
  simp only [dotProduct, sq]

end Independent

/-- The determinant-loss example of §4.1, for any orthonormal frame in each
color. In particular no general-position assumption is needed for these
identities. The final fiber sum is the marginal of the normalized tilted law. -/
theorem orthonormal_frame_moments (hd : 0 < d) {p : Fin d → Fin d → ℝ}
    {X : Fin d → Fin d → Fin d → ℝ} (hp : ∀ i j, p i j = (d : ℝ)⁻¹)
    (hX : ∀ i, Matrix.of (X i) * (Matrix.of (X i))ᵀ = 1) :
    (∀ i, frameMoment (p i) (X i) = (d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) ∧
    (∑ J, frameWeight p X J) = determinantFloor d ∧
    (∀ (i : Fin d) (x : Fin d → ℝ), (∑ J : Fin d → Fin d, (∏ l, p l (J l)) *
      ((Matrix.of fun l => X l (J l)).updateRow i x).det ^ 2) =
        determinantFloor d * ‖WithLp.toLp 2 x‖ ^ 2) ∧
    (∀ i j, replacementMoment p X i j = determinantFloor d) ∧
    ∀ i j, (∑ J ∈ univ.filter (fun J : Fin d → Fin d => J i = j),
      frameWeight p X J / (∑ K, frameWeight p X K)) = p i j := by
  have hs (i) : ∑ j, p i j = 1 := by
    simp only [hp, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)
  have hu (i j) : X i j ⬝ᵥ X i j = 1 := by
    have hh := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M j j) (hX i)
    simpa only [Matrix.mul_apply, transpose_apply, of_apply, Matrix.one_apply_eq, dotProduct] using hh
  have hA (i) := frameMoment_orthonormal_uniform (hp i) (hX i)
  have hZ : (∑ J, frameWeight p X J) = determinantFloor d := by
    let i : Fin d := ⟨0, hd⟩
    rw [frameWeight_of_isotropic_others i (fun l _ => hA l), frameMoment_trace (hs i) (hu i), mul_one]
  have hR (i) := replacementMoment_vector_of_isotropic (X := X) i (hs i) (fun l _ => hA l)
  have hlisted (i j) : replacementMoment p X i j = determinantFloor d := by
    rw [← frameCofactor_secondMoment X i (hs i) j]
    simp_rw [dotProduct_frameCofactor]
    have hn : ‖WithLp.toLp 2 (X i j)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simpa only [dotProduct, sq, WithLp.ofLp_toLp] using hu i j
    rw [hR, hn, mul_one]
  refine ⟨hA, hZ, hR, hlisted, fun i j => ?_⟩
  rw [← Finset.sum_div, frameWeight_fiber p X i j, hlisted, hZ, mul_div_cancel_right₀ _
    (determinantFloor_pos hd).ne']

#check frameMoment_orthonormal_uniform
#check frameWeight_of_isotropic_others
#check replacementMoment_vector_of_isotropic
#check orthonormal_frame_moments
#print axioms frameMoment_orthonormal_uniform
#print axioms frameWeight_of_isotropic_others
#print axioms replacementMoment_vector_of_isotropic
#print axioms orthonormal_frame_moments

end PachSelection
