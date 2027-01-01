module

public import PromiseExtractionKernel

@[expose] public section
noncomputable section
namespace PartialComposition.BinExtraction
open Finset
open scoped Classical
open Weighted

variable {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
    {g : ∀ i, Promise (Cube (J i))} {D n r : ℕ}

open Spectral

def toll (k : ℕ) := 2*(1/32:ℝ)^(k+1)

lemma spectral_tail (D : ℕ) (hn : 0 < n) :
    radius n^D*(2/128)^(D/n+1) ≤ (1/32:ℝ)^(D/n+1) := by
  have g : 1 ≤ radius n := by unfold radius; simp
  have e : radius n^n ≤ 2 := by
    calc
      _ ≤ (Real.exp (1/(2*n)))^n := by
        apply pow_le_pow_left₀ (by linarith)
        unfold radius
        rw [add_comm]
        exact Real.add_one_le_exp _
      _ = Real.exp (1/2) := by rw [← Real.exp_nat_mul]; congr 1; field_simp
      _ ≤ 2 := by
        have a := Real.add_one_le_exp (-(1/2))
        rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)] at a
        linarith
  have p : radius n^D ≤ 2^(D/n+1) := by
    apply (pow_le_pow_right₀ g (Nat.lt_mul_div_succ D hn).le).trans
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) e _
  apply (mul_le_mul_of_nonneg_right p (by positivity : 0≤(2/128:ℝ)^(D/n+1))).trans
  rw [← mul_pow,show (2:ℝ)*(2/128) = 1/32 by norm_num]

theorem deviation (P : System g r) (hn : 0 < n) (fit : 16384*n ≤ r)
    (p : Blocks J → ℝ) (d : Deg (blocks J).coord D p) (bound : ∀ x, |p x| ≤ 2) (z : Cube I) :
    |avg P p z - slice P (D/n) p z| ≤ toll (D/n) := by
  let q := fun x => p x/2
  have cap (x) : |q x| ≤ 1 := by unfold q; rw [abs_div]; norm_num; linarith only [bound x]
  have u := ((lift_form P q).line_poly bit z 0).eval
  have e := Disk.tail (p:=Disk.series (Form.line (lift P q) bit z 0)) (D/n+1)
    (show (1:ℝ)≤128 by norm_num) (by intro t h; rw [u]; exact lift_bound P q (d.div 2) cap hn fit z t h)
  rw [u,at_one] at e
  have real := (Complex.abs_re_le_norm _).trans (e.trans (spectral_tail D hn))
  rw [Complex.sub_re,Complex.ofReal_re] at real
  change |avg P q z - slice P (D/n) q z| ≤ _ at real
  have a : avg P q z = avg P p z/2 := by
    rw [avg,avg,sum_div]
    apply sum_congr rfl
    intro x _
    exact div_mul_eq_mul_div _ _ _
  rw [a,insert_scale P (D/n) p z,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at real
  unfold toll
  linarith only [real]

lemma avg_floor (P : System g r) (p : Blocks J → ℝ) (z : Cube I) (a t : ℝ)
    (lo : ∀ x, complete g x z → a ≤ t*p x) : a ≤ t*avg P p z := by
  let W (x : Blocks J) := ∏ i, (P i).selected (z i) (x i)
  have mass : ∑ x, W x = 1 := by
    unfold W
    rw [← Fintype.prod_sum (fun i y => (P i).selected (z i) y)]
    exact prod_eq_one fun i _ => (P i).selected_total _
  rw [avg,mul_sum]
  calc
    a = ∑ x, a*W x := by rw [← mul_sum,mass,mul_one]
    _ ≤ _ := by
      apply sum_le_sum
      intro x _
      change _ ≤ t*(p x * W x)
      rw [← mul_assoc]
      by_cases h : complete g x z
      · apply mul_le_mul_of_nonneg_right (lo _ h)
        apply prod_nonneg
        intro i _
        unfold Pair.selected
        split <;> exact sq_nonneg _
      unfold complete at h
      push Not at h
      obtain ⟨i,hi⟩ := h
      have zero : W x = 0 := prod_eq_zero (mem_univ i) ((P i).selected_support _ _ hi)
      rw [zero,mul_zero,mul_zero]

lemma avg_cap (P : System g r) (p : Blocks J → ℝ) (z : Cube I) (a : ℝ)
    (le : ∀ x, |p x| ≤ a) : |avg P p z| ≤ a := by
  have lo := avg_floor P p z (-a) 1 (fun x _ => by linarith only [(abs_le.mp (le x)).1])
  have hi := avg_floor P p z (-a) (-1) (fun x _ => by linarith only [(abs_le.mp (le x)).2])
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end PartialComposition.BinExtraction
