module

public import PromiseTotalMinimum

@[expose] public section
noncomputable section
namespace PartialComposition.BinExtraction
open Finset
open scoped Classical
open Weighted

variable {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
    {g : ∀ i, Promise (Cube (J i))} {D n r : ℕ}

open Spectral Polynomial

/-- Canonical real cutoff, rather than a separate choice for each value of
the unused blocks. This ensures that it acts linearly in their coefficients. -/
def slice (P : System g r) (k : ℕ) (p : Blocks J → ℝ) (z : Cube I) :=
  (Form.cut (lift P p) bit k z 0).re

theorem slice_degree (P : System g r) (k : ℕ) (p : Blocks J → ℝ) :
    Deg bit k (slice P k p) := by
  have a := (lift_form P p).truncate bit (m:=1) (fun i => Deg.var _) k
  obtain ⟨q,d,h⟩ := a.apply_real (m:=0) (fun _ _ => 0) (fun _ => Deg.const 0)
  have e : slice P k p = q := by
    funext z
    have v : Form.cut (lift P p) bit k z 0 = (q z:ℂ) := by simpa only [Complex.ofReal_zero] using! h z
    rw [slice,v,Complex.ofReal_re]
  rw [e]
  simpa using! d

def column (P : System g r) (k : ℕ) (x : Blocks J) : Cube I → ℝ :=
  slice P k (fun y => if x = y then 1 else 0)

lemma series_expand (P : System g r) (p : Blocks J → ℝ) (z : Cube I) :
    Disk.series (Form.line (lift P p) bit z 0) =
    ∑ x : Blocks J, C (p x:ℂ) * Disk.series
      (Form.line (lift P (fun y => if x = y then 1 else 0)) bit z 0) := by
  apply Disk.series_of
  intro t
  rw [eval_finsetSum]
  apply sum_congr rfl
  intro x _
  rw [eval_mul,eval_C,((lift_form P (fun y => if x = y then 1 else 0)).line_poly bit z 0).eval]
  simp only [Form.line,lift]
  rw [sum_eq_single_of_mem x (mem_univ _)]
  · simp
  intro y _ hy
  simp [Ne.symm hy]

theorem slice_expand (P : System g r) (k : ℕ) (p : Blocks J → ℝ) (z : Cube I) :
    slice P k p z = ∑ x, column P k x z * p x := by
  unfold column slice Form.cut Disk.partialSum
  rw [series_expand]
  simp only [finsetSum_coeff,coeff_C_mul]
  rw [sum_comm,Complex.re_sum]
  apply sum_congr rfl
  intro x _
  rw [← mul_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mul_comm]

lemma insert_scale (P : System g r) (k : ℕ) (p : Blocks J → ℝ) (z : Cube I) :
    slice P k (fun x => p x/2) z = slice P k p z / 2 := by
  rw [slice_expand,slice_expand,sum_div]
  apply sum_congr rfl
  intro x _
  rw [mul_div_assoc]

end PartialComposition.BinExtraction
