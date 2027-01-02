module

public import ChartHighRowsSamples

@[expose] public section
namespace SphericalCovering.ChartHighRows
open ChartGaussian ChartGaussian.Dirichlet ChartMiddle Polynomial Finset
open ChartGaussian.TestData (Enclosure)
open scoped Classical

/-- A single tick per sample; the low-dimensional hat rule is not used. -/
def ticks : Five Witness :=
  ⟨[(3301173438094347399730997931,0)],[(736133733862255752974684455,0)],
   [(1290085282809031353775296487,0)],[(306467252988447486554163996,0)],
   [(495533046413428198218280284,0)]⟩

def top : ℚ := 923/50

noncomputable section

def samples : Five ℝ :=
  let g := shape 101 ChartHighRows.top
  let f := fun t => kernel 101 (g*t)
  ⟨1/24,f (81/100),deriv f (81/100),f (133/100),deriv f (133/100)⟩

def quartic := (raw (solve ChartHighRows.samples)).comp (X+1)

set_option maxRecDepth 8000 in
theorem close (i : ℕ) (hi : i ∈ range 5) :
    |ChartHighRows.samples.get i - (realValues ticks).get i| ≤ 24*(unit:ℝ) := by
  have h₀ : |(1/24:ℚ)-(values ticks).a| ≤ 24*unit := by decide +kernel
  have h₁ : test 101 ChartHighRows.top (81/100)
      (242397938730626755868026843950264300656394342108/2^160)
      (values ticks).b (values ticks).c = true := by decide +kernel
  have h₂ : test 101 ChartHighRows.top (133/100)
      (79042403899532338922504874852888247889616102492/2^160)
      (values ticks).d (values ticks).e = true := by decide +kernel
  replace h₀ := Rat.cast_le (K := ℝ) |>.mpr h₀
  replace h₁ := test_sound h₁
  replace h₂ := test_sound h₂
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

theorem interpolation (d : TestData 101) (hs : d.nodes = nodes)
    (hu : d.U = ChartHighRows.top) (hp : d.poly = quartic) : d.Interpolates := by
  have hc : nodes.card = 2 := by norm_num [nodes]
  refine ⟨?_,?_,fun _ h => by omega,?_⟩
  · rw [hs]; simp only [nodes, mem_insert, mem_singleton]
    rintro t (rfl|rfl) <;> norm_num
  · rw [hs,hc,hp,quartic,natDegree_comp]
    exact (Nat.mul_le_mul (degree _) (show (X+1 : ℝ[X]).natDegree ≤ 1 by compute_degree!)).trans
      (by decide)
  · intro _ _
    rw [hp,hs,hu]
    obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := fit ChartHighRows.samples
    refine ⟨h₀.symm,?_,?_⟩
    · simp only [nodes, mem_insert, mem_singleton]
      rintro t (rfl|rfl)
      · exact h₁
      · exact h₃
    · simp only [nodes, mem_insert, mem_singleton]
      rintro t (rfl|rfl)
      · exact h₂
      · exact h₄

lemma shift : quartic.comp (X-1) = raw (solve ChartHighRows.samples) := by
  simp [quartic,comp_assoc]

theorem support : (quartic.comp (X-1)).support ⊆ range 5 := by
  rw [ChartHighRows.shift]
  intro j hj
  exact mem_range.mpr (Nat.lt_succ_of_le (le_trans (le_natDegree_of_ne_zero (mem_support_iff.mp hj))
    (degree _)))

theorem coefficients (j : ℕ) (hj : j ∈ range 5) :
    (bounds ticks j).Contains ((quartic.comp (X-1)).coeff j) := by
  have e : ((solve (values ticks)).get j:ℝ) = (solve (realValues ticks)).get j := by
    have hj' := mem_range.mp hj
    interval_cases j <;> simp only [Five.get,solve,realValues] <;> push_cast <;> rfl
  have eq : ((quartic.comp (X-1)).coeff j) = (solve ChartHighRows.samples).get j := by
    rw [ChartHighRows.shift]
    have hj' := mem_range.mp hj
    interval_cases j <;> simp [raw, Five.get, coeff_C_mul, coeff_X_pow, coeff_X]
  have hs := abs_le.mp (stability _ _ ChartHighRows.close hj)
  rw [eq]
  unfold bounds Enclosure.Contains
  dsimp only
  push_cast
  rw [e]
  constructor <;> linarith only [hs.1,hs.2]

end
end SphericalCovering.ChartHighRows
