module

public import ChartHighTemplateBudget

@[expose] public section
namespace SphericalCovering.ChartHighTemplate.Card
open ChartGaussian.TestData ChartGaussian.Moments.Mass.Taylor.JetBall ChartFixed ChartHighTree
open ChartMesh ChartProjection Real
variable (s : Card)

def affine : Bool :=
  decide (0 ≤ s.center ∧ s.center ≤ 34/100 ∧ |s.half| ≤ 2/1000 ∧ 3 < s.n ∧
    0 < s.c-|s.v| ∧ s.c+|s.v| < 3/4 ∧
    (|-2*s.c*s.v/(1-s.c^2)| + |-s.v^2/(1-s.c^2)|)*(1+((s.n:ℚ)/2)/22) < 45/100)

def error (i : ℤ) : ℚ := i/(FixedBox.S:ℚ)

def priced (q : Costs) (m : Mesh s.start) : Bool :=
  let k := s.frame.ref.k₁
  let l := s.frame.ref.line
  let e := s.frame.ell
  decide (0 < low k ∧ 0 ≤ low l ∧ 0 ≤ low e ∧ q.second < 0 ∧
    error m.kappa.err/low k ≤ q.first ∧ -(low l*low e)/high k ≤ q.second ∧
    0 ≤ q.op ∧ 2*(1-1/(s.n:ℚ)) ≤ q.op^2 ∧ 0 ≤ high l ∧ 0 ≤ s.e ∧
    q.op*high l*s.e/low k ≤ q.third ∧ 0 < q.kappa ∧ q.kappa^2 ≤ low k ∧
    0 ≤ error m.line.err ∧ 0 ≤ error m.transverse.err ∧
    q.op*error m.line.err/(2*q.kappa) ≤ q.fourth ∧ error m.transverse.err/q.kappa ≤ q.fifth ∧
    error m.correction.err/((s.n:ℚ)*low k) ≤ q.sixth)

noncomputable section
variable {s} {q : Costs} {m : Mesh s.start} {order : ℕ}

def data (h : s.affine = true) (path : PricePath s.n order s.center) : CellData s.n := by
  simp only [affine,decide_eq_true_eq] at h
  obtain ⟨h₀,h₁,h₂,hn,hl,hr,hb⟩ := h
  simp only [← Rat.cast_lt (K := ℝ)] at hl hr hb
  push_cast at hl hr hb
  exact ⟨s.center,s.half,order,path,s.c,s.v,h₀,h₁,h₂,hn,hl,hr,hb⟩

lemma left_eq (h : s.affine = true) (path : PricePath s.n order s.center) :
    (data h path).input.k - |(data h path).input.w| = (s.left:ℝ) := by
  unfold left mid width
  push_cast
  rfl

lemma right_eq (h : s.affine = true) (path : PricePath s.n order s.center) :
    (data h path).input.k + |(data h path).input.w| = (s.right:ℝ) := by
  unfold right mid width
  push_cast
  rfl

theorem components (psi : Enclosure) (h : s.priced q m = true) :
    Components s.n (s.hull psi) q.real s.budget.e m.kappa.error m.line.error
      m.transverse.error m.correction.error := by
  simp only [priced,decide_eq_true_eq,← Rat.cast_le (K := ℝ),← Rat.cast_lt (K := ℝ)] at h
  unfold error at h
  push_cast at h
  simp only [low_cast,high_cast] at h
  obtain ⟨hk,hl,he,hs,h₁,h₂,hp,hp',hl',he',h₃,hq,hq',hL,hT,h₄,h₅,h₆⟩ := h
  have hn : nu s.n ≤ (q.op:ℝ) := Real.sqrt_le_iff.mpr ⟨hp,hp'⟩
  have hu := Real.le_sqrt_of_sq_le hq'
  refine ⟨hk,hl,he,hs,h₁,h₂,?_,?_,?_,h₆⟩
  · exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hn hl') he') hk.le).trans h₃
  · exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hn hL)
      (by positivity) (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2))).trans h₄
  · exact (div_le_div_of_nonneg_left hT hq hu).trans h₅

end
end SphericalCovering.ChartHighTemplate.Card
