module
public import SlotModel

@[expose] public section
namespace PartialComposition.Secret.Linear.Slot
open Finset Interpolate Disk
open scoped Classical
noncomputable section

variable {S : Type} [Fintype S] {p : Cube S → ℝ}

private theorem at_origin (top : p (fun _ => false) = 1) :
    value p (fun _ => -1) = 1 := by
  rw [value,sum_eq_single (fun _ => false)]
  · simp [prob,sgn,top]
  · intro x _ hx
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    have t : x i = true := by simpa using hi
    have z : prob (fun _ => -1) x = 0 := by
      apply prod_eq_zero (mem_univ i)
      simp [t,sgn]
    rw [z,zero_mul]
  · simp

/-- The product law with bit probability `1/(2n)` puts at least a quarter
    of its mass on the singleton inputs. -/
private theorem singleton_drop [Nonempty S] (unit : ∀ x, |p x| ≤ 1)
    {δ : ℝ} (pos : 0 < δ) (drop : ∀ i : S, p (fun j => decide (j=i)) ≤ 1-δ) :
    δ/4 ≤ 1-value p (fun _ => -1+1/(Fintype.card S : ℝ)) := by
  let n : ℝ := Fintype.card S
  have hn : 1 ≤ n := by unfold n; exact_mod_cast Fintype.card_pos (α:=S)
  have hn' : 0 < n := by linarith
  let q := 1/(2*n)
  have hq : 0 < q := by unfold q; positivity
  have qn : n*q = 1/2 := by unfold q; field_simp
  have qs : q ≤ 1 := by unfold q; rw [div_le_one (by positivity)]; linarith
  let y := fun _ : S => -1+1/n
  have hy (i : S) : |y i| ≤ 1 := by
    unfold y; rw [abs_le]; constructor <;>
      linarith [one_div_le_one_div_of_le zero_lt_one hn,one_div_pos.mpr hn']
  have bern : 1/2 ≤ (1-q)^Fintype.card S := by
    rw [sub_eq_add_neg]
    apply le_trans _ (one_add_mul_le_pow _ _)
    · change 1/2 ≤ 1+n*(-q)
      linarith
    · linarith
  let e := fun i : S => (fun j => decide (j=i) : Cube S)
  have inj : Function.Injective e := by
    intro i j h
    simpa [e] using (congrFun h i).symm
  have mass (i : S) : 1/(4*n) ≤ prob y (e i) := by
    rw [prob,← mul_prod_erase _ _ (mem_univ i)]
    have rest : ∏ j ∈ univ.erase i, (1+y j*sgn (e i j))/2 =
        ∏ _j ∈ univ.erase i, (1-q) := by
      apply prod_congr rfl
      intro j hj
      simp [e,(mem_erase.mp hj).1,sgn,y,q]; ring
    rw [rest,prod_const,show (1+y i*sgn (e i i))/2=q by simp [y,e,sgn,q]; ring]
    rw [show 1/(4*n)=q*(1/2) by unfold q; ring]
    exact mul_le_mul_of_nonneg_left (bern.trans
      (pow_le_pow_of_le_one (by linarith) (by linarith) (by simp))) hq.le
  calc
    δ/4 = ∑ _i : S, 1/(4*n)*δ := by
      rw [sum_const,card_univ,nsmul_eq_mul]
      change δ/4 = n*(1/(4*n)*δ)
      field_simp
    _ ≤ ∑ x ∈ univ.image e, prob y x*(1-p x) := by
      rw [sum_image inj.injOn]
      apply sum_le_sum
      intro i _
      have h : p (e i) ≤ 1-δ := drop i
      exact mul_le_mul (mass i) (by linarith) pos.le (Interpolate.nonneg hy _)
    _ ≤ ∑ x, prob y x*(1-p x) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ =>
        mul_nonneg (Interpolate.nonneg hy x) (sub_nonneg.mpr (abs_le.mp (unit x)).2)
    _ = 1-value p y := by simp only [mul_sub,mul_one,sum_sub_distrib,total,value]

private theorem endpoint_change {k : ℕ} (hk : 0 < k)
    (d : Deg (ordinary S).coord (k-1) p) (unit : ∀ x, |p x| ≤ 1)
    {n : ℝ} (hn : 0 < n) (large : 1 ≤ n/(32*k^2)) :
    ‖((value p (fun _ => -1+1/n) : ℝ) : ℂ) - (value p (fun _ => -1) : ℂ)‖ ≤
      2*(2/(n/(32*k^2))) := by
  have kp : (1:ℝ) ≤ k := by exact_mod_cast hk
  let r := 1+1/(2*(k:ℝ))
  have hr : 1 < r := by unfold r; simp [hk]
  have reach : 1/(32*(k:ℝ)^2) ≤ (r-1)^2/(2*r) := by
    unfold r; field_simp; nlinarith
  have power : r^(k-1) ≤ 2 := by
    calc
      _ ≤ r^k := pow_le_pow_right₀ hr.le (Nat.sub_le _ _)
      _ ≤ (Real.exp (1/(2*k)))^k := by
        apply pow_le_pow_left₀ (by linarith)
        unfold r; rw [add_comm]; apply Real.add_one_le_exp
      _ = Real.exp (1/2) := by rw [← Real.exp_nat_mul]; congr 1; field_simp
      _ ≤ 2 := by
        have w := Real.add_one_le_exp (-(1/2))
        rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)] at w
        linarith
  obtain ⟨F,f,eval⟩ := Interpolate.polynomial d (fun (_ : Unit) (_ : Unit) => (0:ℝ))
  let w := fun _ : S => ((-1:ℝ):ℂ)
  let y := fun (_ : S) (_ : Unit) => 1/n
  have line := f.line_poly y () w
  have bound : ∀ z : ℂ, ‖z‖ ≤ n/(32*k^2) →
      ‖(series (Form.line F y () w)).eval z‖ ≤ 2 := by
    intro z hz
    rw [line.eval,Form.line]
    apply le_trans _ power
    apply Ellipse.growth f () _ r hr _ (fun _ => -1) (by simp)
    · intro i
      unfold w y
      rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
      apply le_trans _ reach
      rw [one_div,← div_eq_inv_mul,div_le_iff₀ hn]
      simpa only [one_div,div_eq_mul_inv,mul_comm,one_mul,mul_one] using hz
    · intro a ha
      rw [eval,Complex.norm_real,Real.norm_eq_abs]
      exact Interpolate.bounded ha unit
  have t := Disk.tail (0+1) large bound
  have e₁ : Form.line F y () w 1 = (value p (fun _ => -1+1/n) : ℂ) := by
    rw [Form.line,← eval ()]; simp [w,y]
  have e₀ : Form.line F y () w 0 = (value p (fun _ => -1) : ℂ) := by
    rw [Form.line,← eval ()]; simp [w]
  rw [partial_succ,line.eval,line.eval,e₁,e₀] at t
  simpa [partialSum] using t

/-- A bounded polynomial attaining one at the origin cannot lose `δ`
    on every singleton unless the degree is large. -/
theorem sensitivity {S : Type} [Fintype S] [Nonempty S] {k : ℕ} (hk : 0 < k)
    {p : Cube S → ℝ} (d : Deg (ordinary S).coord (k-1) p)
    (unit : ∀ x, |p x| ≤ 1) (top : p (fun _ => false) = 1) {δ : ℝ} (pos : 0 < δ)
    (drop : ∀ i : S, p (fun j => decide (j=i)) ≤ 1-δ) :
    (Fintype.card S:ℝ)*δ ≤ 1024*k^2 := by
  let n : ℝ := Fintype.card S
  have hn : 0 < n := by unfold n; exact_mod_cast Fintype.card_pos (α:=S)
  change n*δ ≤ 1024*(k:ℝ)^2
  by_cases large : 1 ≤ n/(32*k^2)
  · have up := endpoint_change hk d unit hn large
    rw [at_origin top,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm] at up
    have low : δ/4 ≤ 1-value p (fun _ => -1+1/n) := singleton_drop unit pos drop
    have h := (low.trans (le_abs_self _)).trans up
    rw [div_div_eq_mul_div] at h
    field_simp at h
    nlinarith
  · have small := (div_lt_iff₀ (by positivity : 0 < 32*(k:ℝ)^2)).mp (lt_of_not_ge large)
    obtain ⟨i⟩ := ‹Nonempty S›
    have h : δ ≤ 2 := by
      linarith [drop i,(abs_le.mp (unit (fun j => decide (j=i)))).1]
    nlinarith [mul_le_mul_of_nonneg_left h hn.le]

#check sensitivity
#print axioms sensitivity
end
end PartialComposition.Secret.Linear.Slot
