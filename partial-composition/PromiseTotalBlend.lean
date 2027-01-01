module

public import PromiseTotalValidity
public import UnboundedComposition

@[expose] public section
noncomputable section
namespace PartialComposition.ParityReset
open Finset
open scoped Classical
open Weighted

open Round Unbounded

lemma improve {I Ω : Type} {B : Bits I Ω} {f : Promise Ω} {d : ℕ} {p : Ω → ℝ}
    (h : Approx B f d p (1/3)) : Approx B f (81*d) (fun x => iter 4 (p x)) (2/3) := by
  refine ⟨iter_deg h.1 4,fun x => preserves (h.2.1 x) 4,?_⟩
  intro x b e
  have a := h.2.2 x b e
  have c : sgn b*p x ≤ 1 := (le_abs_self _).trans (by rw [abs_mul,abs_sgn,one_mul]; exact h.2.1 x)
  have t := boost_four (by linarith only [a] : 1/4 ≤ sgn b*p x) c
  cases b <;> simpa only [sgn,Bool.false_eq_true,ite_false,ite_true,neg_one_mul,one_mul,Round.odd] using t

def blend (u z : ℝ) := 1 + (1-z)/2*(u-1)

lemma blend_unit {u z : ℝ} (a : |u| ≤ 1) (b : |z| ≤ 1) : |blend u z| ≤ 1 := by
  obtain ⟨ul,ur⟩ := abs_le.mp a
  obtain ⟨zl,zr⟩ := abs_le.mp b
  unfold blend
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr zr) (sub_nonneg.mpr ur),
    mul_nonneg (sub_nonneg.mpr zr) (by linarith : 0 ≤ 1+u)]

lemma blend_invalid {u z : ℝ} (a : |u| ≤ 1) (trigger : 2/3 ≤ z) (cap : z ≤ 1) :
    1/3 ≤ blend u z := by
  unfold blend
  nlinarith [mul_nonneg (sub_nonneg.mpr cap) (by linarith [(abs_le.mp a).1] : 0 ≤ 1+u)]

lemma blend_valid {u z : ℝ} {b : Bool} (a : 2/3 ≤ sgn b*u) (floor : -1 ≤ z)
    (trigger : z ≤ -(2/3)) :
    1/3 ≤ sgn b*blend u z := by
  have k := mul_le_mul_of_nonneg_left a (show 0 ≤ 1-z by linarith)
  unfold blend
  cases b <;> norm_num [sgn] at a k ⊢ <;> nlinarith

variable {I : Type} [Fintype I]

def parallelCost (M : ℕ) (h : Promise (Cube I)) :=
  degree (blocks fun _ : Fin M => I) (parallel M h)

/-- No re-normalization: the output is a convex blend on the full cube. -/
theorem blend_degree (M : ℕ) (h : Promise (Cube I)) :
    bdeg (total M h) ≤ 81*gateCost M h + 81*parallelCost M h := by
  let B := blocks (fun _ : Fin M => I)
  obtain ⟨q,qh⟩ := optimal B (parallel M h)
  obtain ⟨r,rh⟩ := optimal B (failure M h)
  let u := fun x => iter 4 (q x)
  let z := fun x => iter 4 (r x)
  have hu : Approx B (parallel M h) (81*parallelCost M h) u (2/3) := improve qh
  have hz : Approx B (failure M h) (81*gateCost M h) z (2/3) := improve rh
  have d : Deg B.coord (81*gateCost M h + 81*parallelCost M h)
      (fun x => blend (u x) (z x)) :=
    (Deg.constant 1).add ((((Deg.constant 1).sub hz.1).div 2).mul (hu.1.sub (Deg.constant 1)))
  have lift := d.subst rows (y:=(ordinary (Fin M × I)).coord) (a:=1)
    (fun j => Deg.var (x:=(ordinary (Fin M × I)).coord) (j.1,j.2))
  rw [mul_one] at lift
  refine minimum (p:=fun x => blend (u (rows x)) (z (rows x)))
    ⟨lift,fun x => blend_unit (hu.2.1 _) (hz.2.1 _),?_⟩
  intro x b hb
  unfold total at hb
  cases e : parallel M h (rows x) with
  | none =>
    have eq : b = true := by rw [e] at hb; exact (Option.some.inj hb).symm
    have a := hz.2.2 _ _ ((failure_true h _).mpr e)
    rw [eq,show sgn true = 1 from rfl,one_mul]
    exact blend_invalid (hu.2.1 _) (by simpa [sgn] using a) (abs_le.mp (hz.2.1 _)).2
  | some c =>
    have eq : b = c := by rw [e] at hb; exact (Option.some.inj hb).symm
    have bad : parallel M h (rows x) ≠ none := by rw [e]; simp
    have a := hz.2.2 _ _ ((failure_false h _).mpr bad)
    rw [eq]
    apply blend_valid (hu.2.2 _ _ e) (abs_le.mp (hz.2.1 _)).1
    norm_num [sgn] at a
    linarith

end PartialComposition.ParityReset
