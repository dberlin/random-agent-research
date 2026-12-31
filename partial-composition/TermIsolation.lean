module

public import UpperComposition
public import Mathlib.Data.Nat.Log

@[expose] public section
noncomputable section
namespace PartialComposition.Isolation
open Finset Interpolate
open scoped Classical
variable {J : Type} [Fintype J]

def law (p : ℝ) := prob (fun _ : J => 2*p-1)

theorem mass (p : ℝ) : ∑ s : Cube J, law p s = 1 := total _

theorem positive {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (s : Cube J) : 0 ≤ law p s :=
  nonneg (fun _ => abs_le.mpr ⟨by linarith,by linarith⟩) s

lemma moment (p : ℝ) (i : J) : ∑ s : Cube J, law p s * bit i s = 2*p-1 := by
  simpa only [value,law,χ,prod_singleton] using char_value {i} (fun _ => 2*p-1)

lemma second (p : ℝ) {i j : J} (ne : i ≠ j) :
    ∑ s : Cube J, law p s * (bit i s * bit j s) = (2*p-1)^2 := by
  simpa [law,value,χ,ne,sq] using char_value {i,j} (fun _ => 2*p-1)

lemma orth (i j : J) : ∑ s : Cube J, law (1/2) s * (bit i s * bit j s) =
    if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    simp only [ite_true,← sq,bit,sgn_sq,mul_one,mass]
  · rw [ite_eq_right h,second _ h]
    norm_num

def mark (i : J) (s : Cube J) : ℝ := if s i then 1 else 0

omit [Fintype J] in
lemma affine (i : J) (s : Cube J) : mark i s = (1 + bit i s)/2 := by
  cases h : s i <;> norm_num [mark,bit,sgn,h]

lemma single (p : ℝ) (i : J) : ∑ s : Cube J, law p s * mark i s = p := by
  have eq (s : Cube J) : law p s * mark i s = (law p s + law p s * bit i s)/2 := by
    rw [affine]; ring
  simp only [eq,← sum_div,sum_add_distrib,mass,moment]
  ring

lemma pair (p : ℝ) {i j : J} (ne : i ≠ j) :
    ∑ s : Cube J, law p s * (mark i s * mark j s) = p^2 := by
  have eq (s : Cube J) : law p s * (mark i s * mark j s) =
      (law p s + law p s * bit i s + law p s * bit j s + law p s * (bit i s * bit j s))/4 := by
    rw [affine,affine]; ring
  simp only [eq,← sum_div,sum_add_distrib,mass,moment,second p ne]
  ring

def hits (T : Finset J) (s : Cube J) := T.filter fun i => s i = true

omit [Fintype J] in
lemma count (T : Finset J) (s : Cube J) : ((hits T s).card : ℝ) = ∑ i ∈ T, mark i s := by
  rw [hits,card_filter,Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  cases h : s i <;> simp [mark,h]

omit [Fintype J] in
lemma factorial (T : Finset J) (s : Cube J) :
    ((hits T s).card:ℝ) * ((hits T s).card-1 : ℝ) =
      ∑ i ∈ T, ∑ j ∈ T.erase i, mark i s * mark j s := by
  rw [count,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [← mul_sum,← sum_erase_add _ _ hi]
  by_cases h : s i = true <;> simp [mark,h]

lemma probability (T : Finset J) (p : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1)
    (lo : 1/4 ≤ T.card*p) (hi : T.card*p ≤ 1/2) :
    1/8 ≤ ∑ s : Cube J, if (hits T s).card = 1 then law p s else 0 := by
  refine isolate (law p) (fun s => (hits T s).card) _ (positive hp hq) lo hi ?_ ?_
  · simp only [count,mul_sum]
    rw [sum_comm]
    simp only [single,sum_const,nsmul_eq_mul]
  · simp only [factorial,mul_sum]
    rw [sum_comm,mul_pow]
    calc
      _ ≤ ∑ _i ∈ T, (T.card : ℝ)*p^2 := by
        apply sum_le_sum
        intro i _
        rw [sum_comm]
        refine le_trans (b:=∑ _j ∈ T.erase i, p^2) (sum_le_sum fun j hj =>
          (pair p (Ne.symm (mem_erase.mp hj).1)).le) ?_
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_erase_le) (sq_nonneg _)
      _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

end PartialComposition.Isolation
