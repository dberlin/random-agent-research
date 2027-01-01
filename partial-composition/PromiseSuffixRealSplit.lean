module

public import PromiseSuffixBranch

@[expose] public section
noncomputable section
namespace PartialComposition.Suffix
open Finset
open scoped Classical

structure RealSplit (u t : ℝ) (x : Bool → ℝ) : Prop where
  sum : x true + x false = t
  prod : x true * x false = -u^2
  band : ∀ b, u/2 ≤ |x b| ∧ |x b| ≤ 2*u
  pos : 0 < x true
  neg : x false < 0

variable {u t δ : ℝ} {x : Bool → ℝ}

lemma split_real (up : 0 < u) (small : |t| ≤ u/2) : ∃ x, RealSplit u t x := by
  let r := Real.sqrt (t^2+4*u^2)
  have square : r^2 = t^2+4*u^2 := Real.sq_sqrt (by positivity)
  have high : 2*u ≤ r := by nlinarith only [square,sq_nonneg t,show 0 ≤ r by unfold r; positivity]
  obtain ⟨ht,th⟩ := abs_le.mp small
  have low : r ≤ 3*u := by nlinarith only [square,up,mul_nonneg (sub_nonneg.mpr th) (sub_nonneg.mpr ht)]
  let x := fun b : Bool => if b then (t+r)/2 else (t-r)/2
  have pos : 0 < x true := by simp only [x,ite_true]; linarith
  have neg : x false < 0 := by simp only [x,Bool.false_eq_true,ite_false]; linarith
  refine ⟨x,by simp [x]; ring,?_,?_,pos,neg⟩
  · simp only [x,ite_true,Bool.false_eq_true,ite_false]
    nlinarith only [square]
  intro b
  cases b
  · rw [abs_of_neg neg]; change u/2 ≤ -((t-r)/2) ∧ -((t-r)/2) ≤ 2*u
    constructor <;> linarith
  rw [abs_of_pos pos]; change u/2 ≤ (t+r)/2 ∧ (t+r)/2 ≤ 2*u
  constructor <;> linarith

def weight (x : Bool → ℝ) (b : Bool) := x b / (x b - x (!b))

lemma RealSplit.nonzero (h : RealSplit u t x) (b : Bool) : x b ≠ 0 := by
  cases b; exact h.neg.ne; exact h.pos.ne'

lemma RealSplit.sep (h : RealSplit u t x) : 0 < x true-x false := sub_pos.mpr (h.neg.trans h.pos)

lemma RealSplit.positive (h : RealSplit u t x) (b : Bool) : 0 ≤ weight x b := by
  cases b
  · exact div_nonneg_of_nonpos h.neg.le (sub_nonpos.mpr (h.neg.trans h.pos).le)
  exact div_nonneg h.pos.le h.sep.le

lemma RealSplit.conserve (h : RealSplit u t x) : ∑ b, weight x b = 1 := by
  rw [Fintype.sum_bool]
  change x true/(x true-x false) + x false/(x false-x true) = 1
  rw [← neg_sub (x true) (x false),div_neg,← sub_eq_add_neg,← sub_div,div_self h.sep.ne']

/-- The multiplier on an inherited residue; the derivative weight is
separate so that its sum over the two children is one. -/
def fee (δ t s : ℝ) (active : Prop) := if active then (1+δ)*s/t-δ else 1

lemma RealSplit.fee_bound (h : RealSplit u t x) (b : Bool) (dp : 0 ≤ δ) (small : |t| ≤ u/2)
    (ne : t ≠ 0) (active : Prop) :
    |t| * |fee δ t (x b) active| ≤ (1+4*δ)*|x b| := by
  have le := small.trans (h.band b).1
  by_cases yes : active
  · rw [fee,ite_eq_left yes,← abs_mul,show t*((1+δ)*x b/t-δ) = (1+δ)*x b - t*δ by field_simp]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg dp,abs_of_nonneg (by linarith : 0 ≤ 1+δ)]
    nlinarith only [mul_le_mul_of_nonneg_right le dp,mul_nonneg dp (abs_nonneg (x b))]
  rw [fee,ite_eq_right yes,abs_one,mul_one]
  exact le.trans (le_mul_of_one_le_left (abs_nonneg _) (by linarith))

lemma RealSplit.price (h : RealSplit u t x) (b : Bool) (dp : 0 ≤ δ) (small : |t| ≤ u/2)
    (ne : t ≠ 0) {v W A : ℝ} (vp : 0 < v) (wn : 0 ≤ W) (ac : |A| ≤ 2*v*W)
    (atp : |A| ≤ W*|t|) :
    let W' := (1+4*δ)*W*weight x b
    let A' := A * weight x b * fee δ t (x b) (u ≤ v)
    |A'| ≤ 2*v*W' ∧ |A'| ≤ W'*|x b| := by
  intro W' A'
  have pw := h.positive b
  have second : |A'| ≤ W'*|x b| := by
    unfold A' W'
    rw [abs_mul,abs_mul,abs_of_nonneg pw]
    calc
      _ ≤ W*|t| *weight x b*|fee δ t (x b) (u ≤ v)| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right atp pw) (abs_nonneg _)
      _ = W*weight x b*(|t| *|fee δ t (x b) (u ≤ v)|) := by ring
      _ ≤ W*weight x b*((1+4*δ)*|x b|) := mul_le_mul_of_nonneg_left
        (h.fee_bound b dp small ne _) (mul_nonneg wn pw)
      _ = _ := by ring
  refine ⟨?_,second⟩
  by_cases ev : u ≤ v
  · have bound : |x b| ≤ 2*v := (h.band b).2.trans (by linarith)
    rw [mul_comm (2*v)]
    exact second.trans (mul_le_mul_of_nonneg_left bound (by unfold W'; positivity))
  unfold A' W'
  rw [fee,ite_eq_right ev,mul_one,abs_mul,abs_of_nonneg pw]
  have e := mul_le_mul_of_nonneg_right ac pw
  exact e.trans (by nlinarith only [show 0 ≤ v*δ*W*weight x b by positivity])

end PartialComposition.Suffix
