module

public import ApexGapJacobian

@[expose] public section
noncomputable section
namespace PachSelection.ApexGap
open MeasureTheory Real Finset ApexSlope.Bary ApexProfile

variable {m : ℕ}

def exponent (x : Chart (m+1)) : Chart (m+1) := fun i => exp (x i)

def intervals (i j : Fin (m+1)) := Finset.univ.filter fun r : Fin m =>
  i ≤ r.castSucc ∧ r.castSucc < j

def simplexCost (X Y : ℝ) (x : Chart (m+1)) :=
  (∑ i : Fin m, ((i.val:ℝ)+1)*exp (x i.castSucc-(X-Y)/(m:ℝ))) + exp (x (Fin.last m)-Y)

def radialCost (x : Chart (m+1)) :=
  (∑ i, ∑ j : Fin (m+1), ∑ r ∈ intervals i j, ∑ s ∈ intervals i j,
    exp (x r.castSucc + x s.castSucc - x (Fin.last m))) / ((m:ℝ)+2) + exp (x (Fin.last m))

def logs (m : ℕ) (X Y : ℝ) := {x : Chart (m+1) | simplexCost X Y x ≤ 1 ∧ radialCost x ≤ 2}

theorem simplex_eq (X Y : ℝ) (x : Chart (m+1)) :
    simplexCost X Y x = moment (exponent x)/dilation m X Y + exponent x (Fin.last m)/exp Y := by
  rw [moment_eq,Finset.sum_div]
  simp only [simplexCost,exponent,dilation,exp_sub,mul_div_assoc]

theorem radial_eq (x : Chart (m+1)) : radialCost x =
    (quadratic (exponent x) + (exponent x (Fin.last m))^2) / exponent x (Fin.last m) := by
  have e (i j : Fin (m+1)) : (∑ r ∈ intervals i j, ∑ s ∈ intervals i j,
      exp (x r.castSucc + x s.castSucc - x (Fin.last m))) =
      path (exponent x) i j ^ 2 / exponent x (Fin.last m) := by
    have he : path (exponent x) i j = ∑ r ∈ intervals i j, exp (x r.castSucc) := by
      rw [intervals,Finset.sum_filter]; rfl
    rw [he,sq,Finset.sum_mul]
    simp only [Finset.mul_sum,Finset.sum_div,exponent,exp_sub,exp_add]
  simp only [radialCost,e,← Finset.sum_div,quadratic]
  rw [div_right_comm,add_div,sq,mul_div_cancel_right₀ _
    (show exponent x (Fin.last m) ≠ 0 from (exp_pos _).ne')]
  rfl

theorem log_iff (X Y : ℝ) (x : Chart (m+1)) :
    x ∈ logs m X Y ↔ exponent x ∈ region m X Y := by
  have hp (i) : 0 < exponent x i := exp_pos _
  rw [logs,Set.mem_ofPred_eq,region,Set.mem_ofPred_eq,and_iff_right (fun i => (hp i).le),
    simplex_eq,radial_eq,div_le_iff₀ (hp _)]

private theorem exp_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) (x y : ℝ) :
    exp (a*x + b*y) ≤ a*exp x + b*exp y :=
  convexOn_exp.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab

private theorem simplex_mix {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (X Y U V : ℝ) (x y : Chart (m+1)) :
    simplexCost (a*X+b*U) (a*Y+b*V) (a • x + b • y) ≤ a*simplexCost X Y x + b*simplexCost U V y := by
  unfold simplexCost
  rw [mul_add a,mul_add b,add_add_add_comm (a * _) (a * _) (b * _),
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply add_le_add
  · apply sum_le_sum
    intro i _
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [show a*x i.castSucc + b*y i.castSucc - (a*X+b*U-(a*Y+b*V))/(m:ℝ) =
        a*(x i.castSucc-(X-Y)/(m:ℝ))+b*(y i.castSucc-(U-V)/(m:ℝ)) by ring,
      mul_left_comm a,mul_left_comm b,← mul_add]
    exact mul_le_mul_of_nonneg_left (exp_le ha hb hab _ _) (by positivity)
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [show a*x (Fin.last m) + b*y (Fin.last m) - (a*Y+b*V) =
      a*(x (Fin.last m)-Y)+b*(y (Fin.last m)-V) by ring]
    exact exp_le ha hb hab _ _

private theorem radial_mix {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (x y : Chart (m+1)) :
    radialCost (a • x + b • y) ≤ a*radialCost x + b*radialCost y := by
  unfold radialCost
  rw [mul_add a,mul_add b,add_add_add_comm (a * _) (a * _) (b * _),
    ← mul_div_assoc,← mul_div_assoc,← add_div]
  apply add_le_add
  · apply div_le_div_of_nonneg_right _ (by positivity)
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun r _ => sum_le_sum fun s _ => ?_
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    convert exp_le ha hb hab (x r.castSucc + x s.castSucc - x (Fin.last m))
      (y r.castSucc + y s.castSucc - y (Fin.last m)) using 2
    ring
  · exact exp_le ha hb hab _ _

theorem log_mix {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) {X Y U V : ℝ}
    {x y : Chart (m+1)} (hx : x ∈ logs m X Y) (hy : y ∈ logs m U V) :
    a • x + b • y ∈ logs m (a*X+b*U) (a*Y+b*V) := by
  refine ⟨(simplex_mix ha hb hab X Y U V x y).trans ?_,(radial_mix ha hb hab x y).trans ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hx.1 ha,mul_le_mul_of_nonneg_left hy.1 hb]
  · nlinarith [mul_le_mul_of_nonneg_left hx.2 ha,mul_le_mul_of_nonneg_left hy.2 hb]

theorem logs_closed (m : ℕ) (X Y : ℝ) : IsClosed (logs m X Y) := by
  have c : Continuous (simplexCost (m := m) X Y) := by unfold simplexCost; fun_prop
  have d : Continuous (radialCost (m := m)) := by unfold radialCost; fun_prop
  exact (isClosed_le c (continuous_const (y := (1:ℝ)))).inter (isClosed_le d (continuous_const (y := (2:ℝ))))

theorem logs_convex (m : ℕ) (X Y : ℝ) : Convex ℝ (logs m X Y) := by
  intro x hx y hy a b ha hb hab
  have e (r : ℝ) : a*r + b*r = r := by rw [← add_mul,hab,one_mul]
  simpa only [e] using log_mix ha hb hab hx hy

#check log_iff
#check log_mix
#print axioms log_iff
#print axioms log_mix

end PachSelection.ApexGap
