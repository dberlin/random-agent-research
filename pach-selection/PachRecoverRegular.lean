module

public import PachTetraExchange

@[expose] public section
noncomputable section
namespace PachSelection.Spherical.Tetra
open Matrix Real Finset Orthant
variable {u : Frame} {t : ℝ} {i j k l : Index}

lemma theta_equal (hP : Plackett Index) (hm : Minimizes t u) (hu : LinearIndependent ℝ u)
    (hij : i ≠ j) (hkl : k ≠ l) : theta (gram u) i j = theta (gram u) k l := by
  by_cases hik : i=k
  · subst k; exact theta_row hP hm hu hij hkl
  rw [theta_row hP hm hu hij hik,theta_symm hu i k,theta_row hP hm hu (Ne.symm hik) hkl]

lemma dual_equal (hP : Plackett Index) (hm : Minimizes t u) (hu : LinearIndependent ℝ u)
    (hij : i ≠ j) (hkl : k ≠ l) :
    gram (unitRows (dual u)) i j = gram (unitRows (dual u)) k l := by
  obtain ⟨a,b,h₁⟩ := complete_pair hij
  obtain ⟨c,d,h₂⟩ := complete_pair hkl
  have h := theta_equal hP hm hu h₁.kl h₂.kl
  rw [theta_dual hu h₁.swap,theta_dual hu h₂.swap] at h
  have hb := gram_bounds (u := unitRows (dual u)) (unitRows_diag (dual_independent hu))
  have he := congrArg cos h
  rwa [edge,edge,cos_arccos (hb i j).1 (hb i j).2,cos_arccos (hb k l).1 (hb k l).2] at he

lemma dual_scale (hu : LinearIndependent ℝ u) (i : Index) : 0 < √(gram (dual u) i i) :=
  sqrt_pos.mpr (gram_pos (dual_independent hu) i)

/-- Subtract a scaled off-diagonal entry of `A D = I` from a diagonal
entry. All common column terms cancel, leaving a two-entry identity. -/
lemma recover_entry (hu : LinearIndependent ℝ u) (hunit : IsUnitFrame u) {r : ℝ}
    (hr : ∀ i j, i ≠ j → gram (unitRows (dual u)) i j = r) (hij : i ≠ j) :
    let s (a : Index) := √(gram (dual u) a a)
    (1-r)*(s i^2-gram u i j*s i*s j) = 1 := by
  let s (a : Index) := √(gram (dual u) a a)
  have hd (a b : Index) : gram (dual u) a b = s a*s b*r + if a=b then s b^2*(1-r) else 0 := by
    by_cases hab : a=b
    · subst a; rw [ite_eq_left rfl,← sq,← show s b^2 = gram (dual u) b b from
        sq_sqrt (gram_pos (dual_independent hu) b).le]; ring
    have he := hr a b hab
    rw [unitRows_gram (dual_independent hu),corr,sqrt_mul (gram_pos (dual_independent hu) a).le,
      div_eq_iff (mul_pos (dual_scale hu a) (dual_scale hu b)).ne'] at he
    rw [he,ite_eq_right hab,add_zero,mul_comm r]
  have hAD : Matrix.of (gram u) * Matrix.of (gram (dual u)) = 1 := by
    rw [dual_matrix,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (gram_isUnit hu))]
  let b := ∑ k, gram u i k*s k
  have col (a : Index) : b*s a*r + gram u i a*(s a^2*(1-r)) = if i=a then 1 else 0 := by
    have hc := congrArg (fun M : Matrix Index Index ℝ => M i a) hAD
    change (∑ k, gram u i k * gram (dual u) k a) = (1 : Matrix Index Index ℝ) i a at hc
    simp only [hd,mul_add,mul_ite,mul_zero,sum_add_distrib,sum_ite_eq',mem_univ,ite_true] at hc
    refine Eq.trans ?_ hc
    unfold b
    rw [sum_mul,sum_mul]
    exact congrArg (fun z => z+gram u i a*(s a^2*(1-r))) (sum_congr rfl fun k _ => by ring)
  have h₁ := col i
  have h₂ := col j
  rw [hunit,ite_eq_left rfl] at h₁
  rw [ite_eq_right hij] at h₂
  have h₃ : b*r + gram u i j*s j*(1-r) = 0 := by
    apply (mul_eq_zero.mp (show (b*r + gram u i j*s j*(1-r))*s j = 0 by
      linarith only [h₂])).resolve_right (dual_scale hu j).ne'
  change (1-r)*(s i^2-gram u i j*s i*s j) = 1
  linarith only [h₁,congrArg (fun z => z*s i) h₃]

lemma recover_equal (hu : LinearIndependent ℝ u) (hunit : IsUnitFrame u) {r : ℝ}
    (hr : ∀ i j, i ≠ j → gram (unitRows (dual u)) i j = r) (hij : i ≠ j) (hkl : k ≠ l) :
    gram u i j = gram u k l := by
  let s (a : Index) := √(gram (dual u) a a)
  have he (a b : Index) (hab : a ≠ b) : (1-r)*(s a^2-gram u a b*s a*s b) = 1 :=
    recover_entry hu hunit hr hab
  have hn : 1-r ≠ 0 := by intro h; have hx := he i j hij; rw [h,zero_mul] at hx; exact zero_ne_one hx
  have hs (a b : Index) : s a = s b := by
    by_cases hab : a=b
    · subst a; rfl
    have hh := mul_left_cancel₀ hn ((he a b hab).trans (he b a (Ne.symm hab)).symm)
    rw [gram_symmetric u b a] at hh
    exact (sq_eq_sq₀ (dual_scale hu a).le (dual_scale hu b).le).mp (by linarith only [hh])
  have hh := mul_left_cancel₀ hn ((he i j hij).trans (he k l hkl).symm)
  rw [hs i j,hs k j,hs l j] at hh
  apply mul_right_cancel₀ (show s j ≠ 0 from (dual_scale hu _).ne')
  apply mul_right_cancel₀ (show s j ≠ 0 from (dual_scale hu _).ne')
  linarith only [hh]

end PachSelection.Spherical.Tetra
