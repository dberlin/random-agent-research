module

public import PachKernelSigns

@[expose] public section
noncomputable section
namespace PachSelection.Spherical.Tetra
open Real Finset Orthant
variable {u : Frame} {a b : Index → ℝ}

lemma kernel_multiple (h : Essential u) (ha : ∑ i, a i • u i = 0) (hn : a ≠ 0)
    (hb : ∑ i, b i • u i = 0) (hn' : b ≠ 0) : ∃ c : ℝ, c ≠ 0 ∧ b = c • a := by
  let c := b 0/a 0
  have h₀ := (h.two_two ha hn).2.2 0
  have h₁ := (h.two_two hb hn').2.2 0
  have hz : ∑ i, (b-c • a) i • u i = 0 := by
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_smul,mul_smul,sum_sub_distrib,
      ← smul_sum,hb,ha,smul_zero,sub_zero]
  refine ⟨c,div_ne_zero h₁ h₀,sub_eq_zero.mp ?_⟩
  by_contra he
  exact (h.two_two hz he).2.2 0 (by simp [c,div_mul_cancel₀ _ h₀])

lemma split_quad_pos (hu : IsUnitFrame u) (h : Essential u) (hn : ∀ i, a i ≠ 0) :
    0 < quad (velocity (gram u) (splitSpeed a)) a := by
  have he (i j : Index) (hij : i ≠ j) : 0 < a i * velocity (gram u) (splitSpeed a) i j * a j := by
    have hp := sqrt_pos.mpr (pair_positive h hij)
    rw [velocity,splitSpeed]
    rcases (mul_ne_zero (hn i) (hn j)).lt_or_gt with hs|hs
    · rw [ite_eq_right hs.le.not_gt]; linarith only [mul_neg_of_pos_of_neg hp hs]
    · rw [ite_eq_left hs]; linarith only [mul_pos hp hs]
  apply sum_pos _ univ_nonempty
  intro i _
  obtain ⟨j,hj⟩ := exists_ne i
  refine sum_pos' (fun j _ => ?_) ⟨j,mem_univ _,he i j hj.symm⟩
  by_cases hij : i = j
  · subst j; rw [velocity_diag hu,mul_zero,zero_mul]
  exact (he i j hij).le

lemma split_score_pos (h : Essential u) (ha : ∑ i, a i • u i = 0) (hn : a ≠ 0) :
    0 < score (gram u) (splitSpeed a) := by
  obtain ⟨i,hi⟩ := h.positive_coefficient ha hn
  obtain ⟨j,hj⟩ := h.positive_coefficient (relation_neg ha) (neg_ne_zero.mpr hn)
  have he : a i*a j < 0 := mul_neg_of_pos_of_neg hi (neg_pos.mp hj)
  have h₀ (k l : Index) : 0 ≤ splitSpeed a k l * theta (gram u) k l := by
    rw [splitSpeed,kernel_theta h ha hn]
    split <;> simp [pi_pos.le]
  refine sum_pos' (fun k _ => sum_nonneg fun l _ => h₀ k l) ⟨i,mem_univ _,?_⟩
  refine sum_pos' (fun l _ => h₀ i l) ⟨j,mem_univ _,?_⟩
  rw [splitSpeed,kernel_theta h ha hn,ite_eq_right he.le.not_gt,ite_eq_right he.le.not_gt,one_mul]
  exact pi_pos

/-- The rank-three case is ruled out without any differentiability at
singular covariances. The speeds `-3,+1` make every perimeter derivative
strictly negative while retaining the strict sign-pattern gain. -/
theorem interior_of_essential (hP : Plackett Index) {t : ℝ} (hm : Minimizes t u)
    (h : Essential u) : LinearIndependent ℝ u := by
  by_contra hn
  rw [Fintype.linearIndependent_iff] at hn
  push Not at hn
  obtain ⟨a,ha,i,hi⟩ := hn
  have hne : a ≠ 0 := fun he => hi (congrFun he i)
  apply (split_score_pos h ha hne).not_ge
  refine stationary_strict hP hm h (fun x y => by rw [splitSpeed,splitSpeed,mul_comm (a x)])
    (fun j _ => splitSpeed_strict (h.two_two ha hne).2.2 j) ?_
  intro b hb he
  obtain ⟨c,hc,rfl⟩ := kernel_multiple h ha hne he hb
  rw [quad_smul]
  exact mul_pos (sq_pos_of_ne_zero hc) (split_quad_pos hm.1.1 h (h.two_two ha hne).2.2)

/-- Interior reduction for Theorem 14 at every positive minimum. -/
theorem positive_minimizer_independent (hP : Plackett Index) {r : ℝ} (hr : r ∈ Set.Ioo (-(1:ℝ)/3) 1)
    (hm : Minimizes (arccos r) u) (hp : 0 < chance univ u) : LinearIndependent ℝ u :=
  interior_of_essential hP hm (essential_minimizer hP hr hm hp)

end PachSelection.Spherical.Tetra
