module

public import FaceCutLocalization

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Localization
open Real Set MeasureTheory
open scoped RealInnerProductSpace

/-- Coordinates along a nontrivial gnomonic segment. -/
structure Chart (p q : Plane) where
  center : ℝ
  scale : ℝ
  base : ℝ
  scale_pos : 0 < scale
  base_pos : 0 < base
  norm_eq : ∀ t : ℝ, 1+‖line p q t‖^2 = base^2*(1+((t-center)/scale)^2)

lemma has_chart {p q : Plane} (hne : p ≠ q) : Nonempty (Chart p q) := by
  let d := q-p
  let m := -⟪p,d⟫/‖d‖^2
  let w := p+m • d
  let b := radius w
  have hd : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hb : 0 < b := radius_pos w
  have he : ⟪w,d⟫ = 0 := by
    rw [show w = p+m • d from rfl,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    unfold m; rw [div_mul_cancel₀ _ (by positivity),add_neg_cancel]
  refine ⟨⟨m,b/‖d‖,b,div_pos hb hd,hb,?_⟩⟩
  intro t
  have e : line p q t = w + (t-m) • d := by
    unfold line w d
    module
  have hs : b^2 = 1+‖w‖^2 := Real.sq_sqrt (by positivity)
  rw [e,norm_add_sq_real,real_inner_smul_right,he,mul_zero,mul_zero,add_zero,norm_smul,
    mul_pow,Real.norm_eq_abs,sq_abs]
  have ht : b^2*(1+((t-m)/(b/‖d‖))^2) = b^2+(t-m)^2*‖d‖^2 := by field_simp
  rw [ht,hs]; ring

def trig (a b θ : ℝ) := a*cos θ+b*sin θ

namespace Chart
variable {p q : Plane} (C : Chart p q)

def z (t : ℝ) := (t-C.center)/C.scale
def turn (t : ℝ) := arctan (C.z t)
def speed (t : ℝ) := (1/C.scale)/(1+C.z t^2)

lemma turn_lt : C.turn 0 < C.turn 1 := by
  apply Real.arctan_strictMono
  exact div_lt_div_of_pos_right (by linarith) C.scale_pos

lemma speed_pos (t : ℝ) : 0 < C.speed t := by
  have hp := C.scale_pos
  unfold speed; positivity

lemma turn_deriv (t : ℝ) : HasDerivAt C.turn (C.speed t) t := by
  have h := (Real.hasDerivAt_arctan (C.z t)).comp t (((hasDerivAt_id' t).sub_const C.center).div_const C.scale)
  convert h using 1
  · rfl
  unfold speed; ring

lemma turn_cont : Continuous C.turn := continuous_iff_continuousAt.mpr fun t => (C.turn_deriv t).continuousAt

lemma turn_surj {θ : ℝ} (h : θ ∈ Icc (C.turn 0) (C.turn 1)) : ∃ t ∈ Icc (0:ℝ) 1, C.turn t = θ :=
  intermediate_value_Icc zero_le_one C.turn_cont.continuousOn h

lemma radius_eq (t : ℝ) : radius (line p q t) = C.base*√(1+C.z t^2) := by
  rw [radius,C.norm_eq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq C.base_pos.le]; rfl

lemma trig_eq (a b t : ℝ) : trig a b (C.turn t) = (a+b*C.z t)/√(1+C.z t^2) := by
  rw [trig,turn,Real.cos_arctan,Real.sin_arctan]
  ring

/-- Both the linear constraint and the objective use the same sine/cosine
coordinate, with coefficients determined by the ambient covector. -/
lemma coord_trig (L : Plane →L[ℝ] ℝ) (c : ℝ) : ∃ a b : ℝ, ∀ t,
    coordinate L c (line p q t) = trig a b (C.turn t) := by
  refine ⟨(L p+c+C.center*(L q-L p))/C.base,C.scale*(L q-L p)/C.base,fun t => ?_⟩
  have hb := C.base_pos
  have hs := C.scale_pos
  rw [coordinate,C.radius_eq,C.trig_eq,line,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  unfold z
  field_simp; ring

lemma density_trig (a b : ℝ) : ∃ A B : ℝ, ∀ t,
    density a b t*weight (line p q t) = trig A B (C.turn t)*C.speed t := by
  refine ⟨C.scale*(a+C.center*(b-a))/C.base^3,C.scale^2*(b-a)/C.base^3,fun t => ?_⟩
  have he : (√(1+C.z t^2))^2 = 1+C.z t^2 := Real.sq_sqrt (by positivity)
  have hb := C.base_pos
  have hs := C.scale_pos
  have hc : 0 < √(1+C.z t^2) := by positivity
  rw [weight,C.radius_eq,C.trig_eq,speed,← he]
  rw [show √((√(1+C.z t^2))^2) = √(1+C.z t^2) from Real.sqrt_sq hc.le]
  unfold density z at *
  field_simp; ring

lemma transported (g : ℝ → ℝ) :
    (∫ t in (0:ℝ)..1, g (C.turn t)*C.speed t) = ∫ θ in C.turn 0..C.turn 1, g θ :=
  intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg C.turn_cont.continuousOn
    (fun t _ => C.turn_deriv t) (fun t _ => (C.speed_pos t).le)

end Chart
end PachSelection.Orthant.Localization
