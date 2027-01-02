module

public import ChartEnvelope

@[expose] public section
namespace SphericalCovering.ChartMiddle
open ChartGaussian ChartGaussian.Dirichlet ChartGaussian.TestData Polynomial Finset
open scoped Classical

/-- Either the five Hermite ordinates or the five monomial coefficients. -/
structure Five (α : Type) where
  a : α
  b : α
  c : α
  d : α
  e : α

def Five.get {α : Type} [Zero α] (x : Five α) : ℕ → α
  | 0 => x.a | 1 => x.b | 2 => x.c | 3 => x.d | 4 => x.e | _ => 0

/-- Inverse of the confluent Vandermonde matrix at `1, 181/100, 233/100`,
with derivative rows at the latter two nodes. The shift is already included. -/
def solve {α : Type} [Field α] (x : Five α) : Five α :=
  ⟨(62520008928208*x.a + 376876846586450*x.b + 183029911635753*x.c -
    435317201255250*x.d + 86592066039297*x.e)/4079654259408,
   (-80702252800*x.a - 634098467450*x.b - 290110867893*x.c +
    714800720250*x.d - 144272112957*x.e)/2682218448,
   (22474606960000*x.a + 220922984476250*x.b + 94685570854875*x.c -
    243397591436250*x.d + 50085608329575*x.e)/1019913564852,
   (-202124000000*x.a - 2394095593750*x.b - 966250569375*x.c +
    2596219593750*x.d - 547504059375*x.e)/28330932357,
   (219700000000*x.a + 3040296875000*x.b + 1164157312500*x.c -
    3259996875000*x.d + 708998062500*x.e)/254978391213⟩

noncomputable section

variable {n j : ℕ} {U : ℝ}

def nodes : Finset ℝ := {81/100, 133/100}

def samples (n : ℕ) (U : ℝ) : Five ℝ :=
  let f := hatJet n (shape n U)
  ⟨f 0 0, f 0 (81/100), f 1 (81/100), f 0 (133/100), f 1 (133/100)⟩

def raw (x : Five ℝ) : ℝ[X] :=
  C x.a + C x.b*X + C x.c*X^2 + C x.d*X^3 + C x.e*X^4

def polynomial (n : ℕ) (U : ℝ) := (raw (solve (samples n U))).comp (X+1)

lemma shift : (polynomial n U).comp (X-1) = raw (solve (samples n U)) := by
  simp [polynomial, comp_assoc]

private lemma degree (x : Five ℝ) : (raw x).natDegree ≤ 4 := by
  unfold raw
  repeat' apply natDegree_add_le_of_degree_le
  all_goals compute_degree!

lemma support : ((polynomial n U).comp (X-1)).support ⊆ range 5 := by
  rw [shift]
  intro j hj
  exact mem_range.mpr (Nat.lt_succ_of_le (le_trans (le_natDegree_of_ne_zero (mem_support_iff.mp hj))
    (degree _)))

lemma coeff (hj : j ∈ range 5) : ((polynomial n U).comp (X-1)).coeff j =
    (solve (samples n U)).get j := by
  rw [shift]
  replace hj := mem_range.mp hj
  interval_cases j <;> simp [raw, Five.get, coeff_C_mul, coeff_X_pow, coeff_X]

set_option maxHeartbeats 800000 in
private lemma fit (x : Five ℝ) :
    let p := (raw (solve x)).comp (X+1)
    x.a = p.eval 0 ∧ x.b = p.eval (81/100) ∧ x.c = p.derivative.eval (81/100) ∧
    x.d = p.eval (133/100) ∧ x.e = p.derivative.eval (133/100) := by
  simp only [raw, derivative_comp, derivative_add, derivative_mul, derivative_C,
    derivative_X, derivative_one, zero_mul, zero_add, add_zero, mul_one, derivative_pow,
    eval_comp, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_one, solve]
  exact ⟨by norm_num; ring,by norm_num; ring,by norm_num; ring,by norm_num; ring,by norm_num; ring⟩

lemma interpolates (hn : n ≤ 100) (d : TestData n) (hs : d.nodes = nodes)
    (hp : d.poly = polynomial n d.U) : d.Interpolates := by
  have hc : nodes.card = 2 := by norm_num [nodes]
  refine ⟨?_,?_,?_,fun h _ => by omega⟩
  · rw [hs]; simp only [nodes, mem_insert, mem_singleton]
    rintro t (rfl|rfl) <;> norm_num
  · rw [hs,hc,hp,polynomial,natDegree_comp]
    exact (Nat.mul_le_mul (degree _) (show (X+1 : ℝ[X]).natDegree ≤ 1 by compute_degree!)).trans
      (by decide)
  · intro _ _
    rw [hp,hs]
    obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := fit (samples n d.U)
    refine ⟨h₀,?_,?_⟩
    · simp only [nodes, mem_insert, mem_singleton]
      rintro t (rfl|rfl)
      · exact h₁
      · exact h₃
    · simp only [nodes, mem_insert, mem_singleton]
      rintro t (rfl|rfl)
      · exact h₂
      · exact h₄

set_option maxHeartbeats 800000 in
/-- Infinity norm of the shifted interpolation matrix is less than 695. -/
lemma stability (x y : Five ℝ) {e : ℝ} (h : ∀ i ∈ range 5, |x.get i - y.get i| ≤ e)
    (hj : j ∈ range 5) : |(solve x).get j - (solve y).get j| ≤ 695*e := by
  have ha := abs_le.mp (h 0 (by decide))
  have hb := abs_le.mp (h 1 (by decide))
  have hc := abs_le.mp (h 2 (by decide))
  have hd := abs_le.mp (h 3 (by decide))
  have he := abs_le.mp (h 4 (by decide))
  simp only [Five.get] at ha hb hc hd he
  replace hj := mem_range.mp hj
  interval_cases j <;> simp only [Five.get,solve,abs_le] <;>
    constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,hc.1,hc.2,hd.1,hd.2,he.1,he.2]

end
end SphericalCovering.ChartMiddle
