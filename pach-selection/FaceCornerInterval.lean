module

public import FaceCornerRange

@[expose] public section
namespace PachSelection.Orthant.Disphenoid

structure Band where
  lo : ℚ
  hi : ℚ

namespace Band

def Holds (a : Band) (x : ℝ) := (a.lo:ℝ) ≤ x ∧ x ≤ (a.hi:ℝ)
def pt (x : ℚ) : Band := ⟨x,x⟩
instance : Add Band := ⟨fun x y => ⟨x.lo+y.lo,x.hi+y.hi⟩⟩
instance : Neg Band := ⟨fun x => ⟨-x.hi,-x.lo⟩⟩
instance : Sub Band := ⟨fun x y => x + -y⟩
instance : Mul Band := ⟨fun x y =>
  ⟨min (min (x.lo*y.lo) (x.lo*y.hi)) (min (x.hi*y.lo) (x.hi*y.hi)),
    max (max (x.lo*y.lo) (x.lo*y.hi)) (max (x.hi*y.lo) (x.hi*y.hi))⟩⟩
instance : Inv Band := ⟨fun x => ⟨x.hi⁻¹,x.lo⁻¹⟩⟩
instance : Div Band := ⟨fun x y => x*y⁻¹⟩

def sqr (x : Band) : Band := ⟨max 0 (x*x).lo,(x*x).hi⟩

lemma holds_pt (x : ℚ) : (pt x).Holds (x:ℝ) := ⟨le_rfl,le_rfl⟩

variable {a b : Band} {x y : ℝ}

lemma Holds.add (h : a.Holds x) (h' : b.Holds y) : (a+b).Holds (x+y) := by
  change ((a.lo+b.lo:ℚ):ℝ) ≤ x+y ∧ x+y ≤ ((a.hi+b.hi:ℚ):ℝ)
  push_cast
  exact ⟨add_le_add h.1 h'.1,add_le_add h.2 h'.2⟩

lemma Holds.neg (h : a.Holds x) : (-a).Holds (-x) := by
  change ((-a.hi:ℚ):ℝ) ≤ -x ∧ -x ≤ ((-a.lo:ℚ):ℝ)
  push_cast
  exact ⟨neg_le_neg h.2,neg_le_neg h.1⟩

lemma Holds.sub (h : a.Holds x) (h' : b.Holds y) : (a-b).Holds (x-y) := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

lemma linear_range (h : a.Holds x) (z : ℝ) :
    min ((a.lo:ℝ)*z) ((a.hi:ℝ)*z) ≤ x*z ∧ x*z ≤ max ((a.lo:ℝ)*z) ((a.hi:ℝ)*z) := by
  rcases le_total 0 z with hz|hz
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_right h.1 hz),
      le_max_of_le_right (mul_le_mul_of_nonneg_right h.2 hz)⟩
  exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_right h.2 hz),
    le_max_of_le_left (mul_le_mul_of_nonpos_right h.1 hz)⟩

lemma Holds.mul (h : a.Holds x) (h' : b.Holds y) : (a*b).Holds (x*y) := by
  change ((min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)):ℚ):ℝ) ≤ x*y ∧
    x*y ≤ ((max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi)):ℚ):ℝ)
  push_cast
  have h₁ := linear_range h' a.lo
  have h₂ := linear_range h' a.hi
  simp only [mul_comm (a := (b.lo:ℝ)),mul_comm (a := (b.hi:ℝ)),mul_comm (a := y)] at h₁ h₂
  have h₃ := linear_range h y
  exact ⟨(min_le_min h₁.1 h₂.1).trans h₃.1,h₃.2.trans (max_le_max h₁.2 h₂.2)⟩

lemma Holds.inv (h : a.Holds x) (ha : 0 < a.lo) : (a⁻¹).Holds x⁻¹ := by
  change ((a.hi⁻¹:ℚ):ℝ) ≤ x⁻¹ ∧ x⁻¹ ≤ ((a.lo⁻¹:ℚ):ℝ)
  push_cast
  have hp : (0:ℝ) < a.lo := by exact_mod_cast ha
  simp only [← one_div]
  exact ⟨one_div_le_one_div_of_le (hp.trans_le h.1) h.2,one_div_le_one_div_of_le hp h.1⟩

lemma Holds.div (h : a.Holds x) (h' : b.Holds y) (hb : 0 < b.lo) : (a/b).Holds (x/y) := by
  rw [div_eq_mul_inv]; exact h.mul (h'.inv hb)

lemma Holds.sq (h : a.Holds x) : a.sqr.Holds (x^2) := by
  have hm := h.mul h
  rw [pow_two]
  refine ⟨?_,hm.2⟩
  change ((max 0 (a*a).lo:ℚ):ℝ) ≤ x*x
  push_cast
  exact max_le (mul_self_nonneg x) hm.1

end Band
end PachSelection.Orthant.Disphenoid
