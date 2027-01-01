module

public import PromiseSuffixFractions

@[expose] public section
noncomputable section
namespace PartialComposition.Suffix
open Finset
open scoped Classical

variable {α : Type} [Fintype α] {u : ℝ}

def root (u : ℝ) (b : Bool) := if b then u else -u

def rootA (u δ c : ℝ) (active : Prop) (b : Bool) := root u b * (coeff δ active * c / 2)

lemma root_formula (u δ c : ℝ) (active : Prop) {z : ℂ} (hz : 0 < z.im) :
    ∑ b, (rootA u δ c active b:ℂ)/(z-root u b) = (gain u δ active z-1)*c := by
  rw [Fintype.sum_bool]
  simp only [rootA,root,ite_true,Bool.false_eq_true,ite_false,Complex.ofReal_neg,
    Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_ofNat,sub_neg_eq_add,gain,add_sub_cancel_left]
  rw [sq_sub_sq]
  have ne := real_avoid hz u
  have plus : z+(u:ℂ) ≠ 0 := by simpa using real_avoid hz (-u)
  field_simp
  ring

lemma root_center (up : 0 < u) (δ c : ℝ) (active : Prop) :
    ∑ b, rootA u δ c active b / root u b = coeff δ active * c := by
  have eq (b) : rootA u δ c active b/root u b = coeff δ active*c/2 := by
    have nz : root u b ≠ 0 := by cases b <;> simp [root,up.ne']
    exact mul_div_cancel_left₀ _ nz
  rw [Fintype.sum_bool,eq,eq]; ring

def children (u : ℝ) (x : α → Bool → ℝ) : Option α × Bool → ℝ
  | (none,b) => root u b
  | (some j,b) => x j b

def pullA (u δ : ℝ) (t A : α → ℝ) (x : α → Bool → ℝ) (active : Prop) : Option α × Bool → ℝ
  | (none,b) => rootA u δ (1 - ∑ j, A j/t j) active b
  | (some j,b) => A j * inherited (x j) δ (t j) active b

def series (t A : α → ℝ) (z : ℂ) := 1 + ∑ j, (A j:ℂ)/(z-t j)

variable {t : α → ℝ} {x : α → Bool → ℝ}

lemma pull_formula (δ : ℝ) (A : α → ℝ) (active : Prop)
    (ne : ∀ i, t i ≠ 0) (roots : ∀ i, RealSplit u (t i) (x i)) {z : ℂ} (hz : 0 < z.im) :
    series (children u x) (pullA u δ t A x active) z =
      gain u δ active z * series t A (shoot u z) := by
  let R := gain u δ active z
  let y := shoot u z
  have old (j) : (∑ b, ((A j*inherited (x j) δ (t j) active b:ℝ):ℂ)/(z-x j b)) =
      R*((A j:ℂ)/(y-t j))+(R-1)*((A j:ℂ)/t j) := by
    simp only [Complex.ofReal_mul,mul_div_assoc,← mul_sum]
    rw [(roots j).kernel δ active (ne j) hz]
    unfold R y; ring
  rw [series,Fintype.sum_prod_type,Fintype.sum_option,series]
  simp only [pullA,children,root_formula u δ _ active hz,old,sum_add_distrib,← mul_sum,
    Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_sum,Complex.ofReal_div]
  unfold R y
  ring

lemma pull_center (up : 0 < u) (δ : ℝ) (A : α → ℝ) (active : Prop)
    (roots : ∀ i, RealSplit u (t i) (x i)) :
    1 - ∑ j, pullA u δ t A x active j / children u x j = if active then -δ else 1 := by
  have old (i) : (∑ b, A i*inherited (x i) δ (t i) active b / x i b) =
      coeff δ active*(A i/t i) := by
    simp only [mul_div_assoc,← mul_sum]
    rw [(roots i).inherited_center]; ring
  rw [Fintype.sum_prod_type,Fintype.sum_option]
  simp only [children,pullA,root_center up,old,← mul_sum]
  by_cases yes : active <;> simp [coeff,yes]
  ring

end PartialComposition.Suffix
