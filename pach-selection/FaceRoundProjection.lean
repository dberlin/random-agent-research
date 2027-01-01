module

public import FaceRoundCovariance

@[expose] public section
noncomputable section
namespace PachSelection.GramLift.Rounding
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ι → ℝ} {m : ℕ} {E : Expect ι}

def bilinear (X : ι → ι → ℝ) (v w : ι → ℝ) := ∑ i, ∑ j, v i*X i j*w j

def oneAt (i j : ι) : ℝ := if j = i then 1 else 0

def NegativeOn (X : ι → ι → ℝ) (R : Finset ι) : Prop :=
  ∀ v : ι → ℝ, (∀ i ∉ R, v i = 0) → (∑ i, v i) = 0 → bilinear X v v ≤ 0

variable {X : ι → ι → ℝ} {R : Finset ι}

omit [DecidableEq ι] in
lemma bilinear_symm (hs : ∀ i j, X i j = X j i) (v w : ι → ℝ) : bilinear X v w = bilinear X w v := by
  unfold bilinear; rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs]; ring

omit [DecidableEq ι] in
lemma bilinear_sub (X : ι → ι → ℝ) (x y z : ι → ℝ) :
    bilinear X (x-y) z = bilinear X x z-bilinear X y z := by
  simp only [bilinear,Pi.sub_apply,sub_mul,sum_sub_distrib]

omit [DecidableEq ι] in
lemma bilinear_add (X : ι → ι → ℝ) (x y z : ι → ℝ) :
    bilinear X (x+y) z = bilinear X x z+bilinear X y z := by
  simp only [bilinear,Pi.add_apply,add_mul,sum_add_distrib]

omit [DecidableEq ι] in
lemma bilinear_scale (X : ι → ι → ℝ) (c : ℝ) (x z : ι → ℝ) :
    bilinear X (c • x) z = c*bilinear X x z := by
  simp only [bilinear,Pi.smul_apply,smul_eq_mul,mul_sum,mul_assoc]

lemma one_pair (X : ι → ι → ℝ) (i j : ι) : bilinear X (oneAt i) (oneAt j) = X i j := by
  simp [bilinear,oneAt,ite_mul,mul_ite]

lemma proj_sum {i : ι} (hw : (∑ j, p j) = 1) : (∑ j, (oneAt i-p) j) = 0 := by
  simp [Pi.sub_apply,sum_sub_distrib,hw,oneAt]

omit [Fintype ι] in
lemma proj_support {i : ι} (hi : i ∈ R) (hp : ∀ j ∉ R, p j = 0) (j : ι) (hj : j ∉ R) :
    (oneAt i-p) j = 0 := by
  have hh : j ≠ i := by rintro rfl; contradiction
  simp [oneAt,hh,hp j hj]

def charge (X : ι → ι → ℝ) (w : ι → ℝ) (i : ι) := -bilinear X (oneAt i-w) (oneAt i-w)

lemma projected_pair (hn : NegativeOn X R) (hs : ∀ i j, X i j = X j i) (hd : ∀ i, X i i = 0)
    (hp : ∀ j ∉ R, p j = 0) (hw : (∑ j, p j) = 1) {i j : ι} (hi : i ∈ R) (hj : j ∈ R) :
    X i j ≤ charge X p i+charge X p j := by
  let a := oneAt i-p
  let b := oneAt j-p
  have hh := hn (a+b) (fun k hk => by
    rw [Pi.add_apply,show a k = 0 from proj_support hi hp k hk,show b k = 0 from proj_support hj hp k hk,add_zero])
    (by simp only [Pi.add_apply,sum_add_distrib,show (∑ k, a k) = 0 from proj_sum hw,
      show (∑ k, b k) = 0 from proj_sum hw,add_zero])
  have he : a-b = oneAt i-oneAt j := sub_sub_sub_cancel_right _ _ _
  have hv : bilinear X (a-b) (a-b) = -2*X i j := by
    rw [he,bilinear_sub,bilinear_symm hs (oneAt i),bilinear_symm hs (oneAt j),bilinear_sub,bilinear_sub,
      one_pair,one_pair,one_pair,one_pair,hd,hd,hs j i]; ring
  rw [bilinear_add,bilinear_symm hs a,bilinear_symm hs b,bilinear_add,bilinear_add,bilinear_symm hs b a] at hh
  rw [bilinear_sub X a b (a-b),bilinear_symm hs a (a-b),bilinear_symm hs b (a-b),
    bilinear_sub X a b a,bilinear_sub X a b b,bilinear_symm hs b a] at hv
  change _ ≤ -bilinear X a a + -bilinear X b b
  linarith only [hh,hv]

end PachSelection.GramLift.Rounding
