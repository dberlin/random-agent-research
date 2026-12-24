module
public import WeightedHinge

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted.Rotation
open scoped InnerProductSpace

def radius (t : ℝ) := Real.sqrt (hinge (1/3-t)^2 + hinge (1/3+t)^2)
def entry (t : ℝ) (b : Bool) := hinge (if b then 1/3+t else 1/3-t) / radius t

theorem radius_lower (t : ℝ) : 1/9 ≤ radius t := by
  have aux (s : ℝ) (h : 1/3 ≤ s) : 1/9 ≤ hinge s := by
    unfold hinge; nlinarith [le_max_left s 0]
  unfold radius
  rcases le_total t 0 with h|h
  · exact (aux _ (show 1/3 ≤ 1/3-t by linarith)).trans
      (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _)))
  · exact (aux _ (show 1/3 ≤ 1/3+t by linarith)).trans
      (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _)))

theorem norm (t : ℝ) : entry t false ^ 2 + entry t true ^ 2 = 1 := by
  have hr : radius t ≠ 0 := by linarith [radius_lower t]
  simp only [entry, Bool.false_eq_true, ite_false, ite_true, div_pow, ← add_div]
  apply (div_eq_iff (pow_ne_zero 2 hr)).mpr
  rw [one_mul, radius, Real.sq_sqrt (by positivity)]

theorem forced {t : ℝ} {b z : Bool} (h : 1/3 ≤ sgn b * t) (ne : z ≠ b) : entry t z = 0 := by
  cases b <;> cases z <;> try contradiction
  · simp [sgn] at h
    simp [entry, hinge]; exact Or.inl (by linarith)
  · simp [sgn] at h
    simp [entry, hinge]; exact Or.inl (by linarith)

def row (t : ℝ) (a b : Bool) := if b then sgn a * entry t (!a) else entry t a

def overlap (t u : ℝ) (a b : Bool) := ∑ k, row t a k * row u b k

theorem orthogonal (t : ℝ) (a b : Bool) : overlap t t a b = if a = b then 1 else 0 := by
  cases a <;> cases b <;> simp [overlap, row, sgn] <;> nlinarith [norm t]

theorem first_column (t u : ℝ) (a : Bool) :
    ∑ b, overlap t u a b * entry u b = entry t a := by
  cases a <;> simp [overlap, row, sgn]
  · linear_combination (entry t false)*norm u
  · linear_combination (entry t true)*norm u

/-- A finite set of evaluation points suffices. No differentiability or Fourier
inversion hypothesis on the supplied inner approximants is needed. -/
theorem factors {I : Type} [Fintype I] (a : I → ℝ) (unit : ∀ i, |a i| ≤ 1) :
    ∃ H : Room, ∃ P Q : I → H.E,
      (∀ i, ‖P i‖^2 ≤ 1134) ∧ (∀ i, ‖Q i‖^2 ≤ 1134) ∧
      ∀ i j b, overlap (a i) (a j) b (!b) = (a i-a j) * (-sgn b) * ⟪P i, Q j⟫_ℝ := by
  obtain ⟨H,P,Q,hP,hQ,diff⟩ := hinge_factors (fun i => 1/3-a i)
    (fun i => abs_le.mpr (by constructor <;> linarith [(abs_le.mp (unit i)).1, (abs_le.mp (unit i)).2]))
  obtain ⟨G,U,V,hU,hV,step⟩ := hinge_factors (fun i => 1/3+a i)
    (fun i => abs_le.mpr (by constructor <;> linarith [(abs_le.mp (unit i)).1, (abs_le.mp (unit i)).2]))
  let L (i : I) := (-(radius (a i))⁻¹) • WithLp.toLp 2 (P i,U i)
  let R (i : I) := WithLp.toLp 2 (entry (a i) true • Q i, entry (a i) false • V i)
  refine ⟨{ E := WithLp 2 (H.E × G.E) }, L,R, ?_,?_,?_⟩
  · intro i
    have hp : 0 < radius (a i) := by linarith [radius_lower (a i)]
    have inv : (radius (a i))⁻¹ ≤ 9 := by rw [inv_le_iff_one_le_mul₀ hp]; linarith [radius_lower (a i)]
    have size : ‖WithLp.toLp 2 (P i,U i)‖^2 ≤ 14 := by
      rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq]
      change ‖P i‖^2 + ‖U i‖^2 ≤ 14
      linarith [hP i,hU i]
    unfold L
    rw [norm_smul, norm_neg, Real.norm_of_nonneg (by positivity), mul_pow]
    exact (mul_le_mul (pow_le_pow_left₀ (by positivity) inv 2) size (sq_nonneg _) (by norm_num)).trans (by norm_num)
  · intro i
    unfold R
    rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
    change ‖entry (a i) true • Q i‖^2 + ‖entry (a i) false • V i‖^2 ≤ _
    rw [norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    linarith [mul_le_mul_of_nonneg_left (hQ i) (sq_nonneg (entry (a i) true)),
      mul_le_mul_of_nonneg_left (hV i) (sq_nonneg (entry (a i) false)), norm (a i)]
  · intro i j b
    have ri : radius (a i) ≠ 0 := by linarith [radius_lower (a i)]
    have rj : radius (a j) ≠ 0 := by linarith [radius_lower (a j)]
    have eq : entry (a i) false * entry (a j) true - entry (a i) true * entry (a j) false =
        (a i - a j) * ⟪L i, R j⟫_ℝ := by
      unfold L R
      rw [real_inner_smul_left, WithLp.prod_inner_apply]
      simp only [real_inner_smul_right, entry, Bool.false_eq_true, ite_false, ite_true]
      have d := diff i j
      have s := step i j
      generalize (1:ℝ)/3 = c at d s ⊢
      field_simp
      linear_combination hinge (c+a j) * d - hinge (c-a j) * s
    cases b <;> simp [overlap, row, sgn, -WithLp.prod_inner_apply] <;> linarith

#check factors
#print axioms factors
#check forced
#print axioms forced
#check orthogonal
#print axioms orthogonal
#check first_column
#print axioms first_column
end PartialComposition.Weighted.Rotation
