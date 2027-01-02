module

public import ChartHighRowsSamples

@[expose] public section
namespace SphericalCovering.ChartHighWindowRows
open ChartGaussian ChartGaussian.Dirichlet ChartMiddle Polynomial Finset
open ChartGaussian.TestData (Enclosure)

/-- The same five samples serve every leaf of the panel. Only the two
inverse powers require guard bits beyond the 96-bit sample precision. -/
structure Samples where
  ticks : Five Witness
  p : ℚ
  q : ℚ

def Samples.valid (s : Samples) (n : ℕ) (U : ℚ) : Bool :=
  let v := values s.ticks
  decide (|(1/24:ℚ)-v.a| ≤ 24*unit) &&
    ChartHighRows.test n U (81/100) s.p v.b v.c &&
    ChartHighRows.test n U (133/100) s.q v.d v.e

noncomputable section
variable {n : ℕ} {U : ℚ} {s : Samples}

def ordinates (n : ℕ) (U : ℚ) : Five ℝ :=
  let f := fun t => kernel n (shape n U*t)
  ⟨1/24,f (81/100),deriv f (81/100),f (133/100),deriv f (133/100)⟩

def quartic (n : ℕ) (U : ℚ) := (raw (solve (ordinates n U))).comp (X+1)

lemma Samples.close (h : s.valid n U = true) (i : ℕ) (hi : i ∈ range 5) :
    |(ordinates n U).get i - (realValues s.ticks).get i| ≤ 24*(unit:ℝ) := by
  simp only [Samples.valid,Bool.and_eq_true,decide_eq_true_eq] at h
  have h₀ := Rat.cast_le (K := ℝ) |>.mpr h.1.1
  have h₁ := ChartHighRows.test_sound h.1.2
  have h₂ := ChartHighRows.test_sound h.2
  push_cast at h₀ h₁ h₂
  replace hi := mem_range.mp hi
  interval_cases i
  · exact h₀
  · exact h₁.1
  · exact h₁.2
  · exact h₂.1
  · exact h₂.2

private lemma degree (x : Five ℝ) : (raw x).natDegree ≤ 4 := by
  unfold raw
  repeat' apply natDegree_add_le_of_degree_le
  all_goals compute_degree!

set_option maxHeartbeats 800000 in
private lemma fit (x : Five ℝ) :
    let p := (raw (solve x)).comp (X+1)
    x.a = p.eval 0 ∧ x.b = p.eval (81/100) ∧ x.c = p.derivative.eval (81/100) ∧
    x.d = p.eval (133/100) ∧ x.e = p.derivative.eval (133/100) := by
  simp only [raw, derivative_comp, derivative_add, derivative_mul, derivative_C,
    derivative_X, derivative_one, zero_mul, zero_add, add_zero, mul_one, derivative_pow,
    eval_comp, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_one, solve]
  exact ⟨by norm_num; ring,by norm_num; ring,by norm_num; ring,by norm_num; ring,by norm_num; ring⟩

theorem interpolation (hn : 100 < n) (d : TestData n) (hs : d.nodes = nodes)
    (hu : d.U = U) (hp : d.poly = quartic n U) : d.Interpolates := by
  have hc : nodes.card = 2 := by norm_num [nodes]
  refine ⟨?_,?_,fun _ h => by omega,?_⟩
  · rw [hs]; simp only [nodes, mem_insert, mem_singleton]
    rintro t (rfl|rfl) <;> norm_num
  · rw [hs,hc,hp,quartic,natDegree_comp]
    exact (Nat.mul_le_mul (degree _) (show (X+1 : ℝ[X]).natDegree ≤ 1 by compute_degree!)).trans
      (by decide)
  · intro _ _
    rw [hp,hs,hu]
    obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := fit (ordinates n U)
    refine ⟨h₀.symm,?_,?_⟩
    · simp only [nodes, mem_insert, mem_singleton]
      rintro t (rfl|rfl)
      · exact h₁
      · exact h₃
    · simp only [nodes, mem_insert, mem_singleton]
      rintro t (rfl|rfl)
      · exact h₂
      · exact h₄

lemma shift : (quartic n U).comp (X-1) = raw (solve (ordinates n U)) := by
  simp [quartic,comp_assoc]

theorem support : ((quartic n U).comp (X-1)).support ⊆ range 5 := by
  rw [ChartHighWindowRows.shift]
  intro j hj
  exact mem_range.mpr (Nat.lt_succ_of_le (le_trans (le_natDegree_of_ne_zero (mem_support_iff.mp hj))
    (degree _)))

theorem Samples.coefficients (h : s.valid n U = true) (j : ℕ) (hj : j ∈ range 5) :
    (bounds s.ticks j).Contains (((quartic n U).comp (X-1)).coeff j) := by
  have e : ((solve (values s.ticks)).get j:ℝ) = (solve (realValues s.ticks)).get j := by
    have hj' := mem_range.mp hj
    interval_cases j <;> simp only [Five.get,solve,realValues] <;> push_cast <;> rfl
  have eq : (((quartic n U).comp (X-1)).coeff j) = (solve (ordinates n U)).get j := by
    rw [ChartHighWindowRows.shift]
    have hj' := mem_range.mp hj
    interval_cases j <;> simp [raw, Five.get, coeff_C_mul, coeff_X_pow, coeff_X]
  have hs := abs_le.mp (stability _ _ (Samples.close h) hj)
  rw [eq]
  unfold bounds Enclosure.Contains
  dsimp only
  push_cast
  rw [e]
  constructor <;> linarith only [hs.1,hs.2]

end
end SphericalCovering.ChartHighWindowRows
