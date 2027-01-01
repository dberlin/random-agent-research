module

public import PromiseSuffixRealSplit

@[expose] public section
noncomputable section
namespace PartialComposition.Suffix
open Finset
open scoped Classical
variable {u t δ : ℝ} {x : Bool → ℝ}

def coeff (δ : ℝ) (active : Prop) := if active then 1+δ else 0

def gain (u δ : ℝ) (active : Prop) (z : ℂ) :=
  1 + (coeff δ active:ℂ)*(u:ℂ)^2 / (z^2 - (u:ℂ)^2)

def inherited (x : Bool → ℝ) (δ t : ℝ) (active : Prop) (b : Bool) :=
  weight x b * fee δ t (x b) active

lemma fee_linear (δ t s : ℝ) (active : Prop) : fee δ t s active = 1 + coeff δ active * (s/t-1) := by
  by_cases yes : active <;> simp [yes,fee,coeff]
  ring

lemma RealSplit.inherited_total (h : RealSplit u t x) (ne : t ≠ 0) (δ : ℝ) (active : Prop) :
    ∑ b, inherited x δ t active b = 1 := by
  have a := h.sep.ne'
  rw [Fintype.sum_bool]
  simp only [inherited,weight,fee_linear,Bool.not_true,Bool.not_false]
  rw [← neg_sub (x true) (x false),div_neg]
  field_simp
  linear_combination (coeff δ active * (x true - x false)) * h.sum

lemma RealSplit.inherited_center (h : RealSplit u t x) (δ : ℝ) (active : Prop) :
    ∑ b, inherited x δ t active b / x b = coeff δ active / t := by
  have eq (b : Bool) : inherited x δ t active b / x b = fee δ t (x b) active / (x b - x (!b)) := by
    unfold inherited weight
    rw [div_mul_eq_mul_div,mul_comm (x b),div_right_comm,mul_div_cancel_right₀ _ (h.nonzero b)]
  simp only [eq,Fintype.sum_bool,Bool.not_true,Bool.not_false,fee_linear]
  rw [← neg_sub (x true) (x false),div_neg,← sub_eq_add_neg,← sub_div]
  apply (div_eq_iff h.sep.ne').mpr
  ring

lemma real_avoid {z : ℂ} (hz : 0 < z.im) (s : ℝ) : z - (s:ℂ) ≠ 0 := by
  intro eq
  rw [sub_eq_zero.mp eq,Complex.ofReal_im] at hz
  exact lt_irrefl _ hz

lemma avoids_square {z : ℂ} (hz : 0 < z.im) (u : ℝ) : z^2 - (u:ℂ)^2 ≠ 0 := by
  rw [sq_sub_sq]
  exact mul_ne_zero (by simpa using real_avoid hz (-u)) (real_avoid hz u)

lemma shoot_ne {z : ℂ} (hz : 0 < z.im) : z ≠ 0 := by rintro rfl; simp at hz

lemma split_ratio (δ : ℝ) (active : Prop) (u : ℝ) {t : ℝ} (ne : t ≠ 0) {z : ℂ} (hz : 0 < z.im) :
    gain u δ active z / (shoot u z - t) + (gain u δ active z-1)/t =
      (z + (u:ℂ)^2*((coeff δ active:ℂ) / t)) / (z^2 - z*t - (u:ℂ)^2) := by
  have ze := shoot_ne hz
  have sq := avoids_square hz u
  have nt : (t:ℂ) ≠ 0 := by exact_mod_cast ne
  have d : shoot u z - t ≠ 0 := real_avoid ((shoots_up u ze).mpr hz) t
  have de : z^2 - z*t - (u:ℂ)^2 = z*(shoot u z-t) := by unfold shoot; field_simp; ring
  rw [de,gain]
  field_simp
  unfold shoot
  field_simp
  ring

lemma RealSplit.kernel (h : RealSplit u t x) (δ : ℝ) (active : Prop) (ne : t ≠ 0)
    {z : ℂ} (hz : 0 < z.im) :
    (∑ b, (inherited x δ t active b:ℂ)/(z-x b)) =
      gain u δ active z / (shoot u z - t) + (gain u δ active z-1)/t := by
  let A := inherited x δ t active
  have total : (A true:ℂ) + A false = 1 := by
    have e := h.inherited_total ne δ active; rw [Fintype.sum_bool] at e; exact_mod_cast e
  have center : (A true:ℂ)/x true + (A false:ℂ)/x false = (coeff δ active:ℂ)/t := by
    have e := h.inherited_center δ active; rw [Fintype.sum_bool] at e; exact_mod_cast e
  have prod : (x true:ℂ)*x false = -(u:ℂ)^2 := by exact_mod_cast h.prod
  have sum : (x true:ℂ)+x false = t := by exact_mod_cast h.sum
  have den : z^2 - z*t - (u:ℂ)^2 = (z-x true)*(z-x false) := by
    linear_combination z * sum - prod
  have nt : (x true:ℂ) ≠ 0 := by exact_mod_cast h.nonzero true
  have nf : (x false:ℂ) ≠ 0 := by exact_mod_cast h.nonzero false
  rw [Fintype.sum_bool,split_ratio δ active u ne hz,den,← center,← neg_eq_iff_eq_neg.mpr prod]
  change (A true:ℂ)/(z-x true) + (A false:ℂ)/(z-x false) = _
  have num : ((A true:ℂ)*(z-x false)+A false*(z-x true)) =
      z + -((x true:ℂ)*x false)*(A true/x true + (A false:ℂ)/x false) := by
    have e : (A true:ℂ) / x true * x true = A true := div_mul_cancel₀ _ nt
    have f : (A false:ℂ) / x false * x false = A false := div_mul_cancel₀ _ nf
    linear_combination z * total + (x false:ℂ) * e + (x true:ℂ) * f
  rw [← num]
  rw [div_add_div _ _ (real_avoid hz (x true)) (real_avoid hz (x false)),
    mul_comm (z - (x true:ℂ)) (A false:ℂ)]

end PartialComposition.Suffix
