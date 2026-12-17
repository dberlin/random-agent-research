module
public import ShareLaw
@[expose] public section
namespace PartialComposition.Secret
open Finset
open scoped Classical
noncomputable section
variable {T A : Type} [Fintype T] [Fintype A] [AddCommGroup A]
variable {p : ℝ}

theorem cancellation (s : A) (a : T → A) (p : ℝ) :
    ∑ b : T → A,diff s b*(∏ j, (1+(if a j=b j then p⁻¹-1 else 0)))=
      diff s a*(p⁻¹-1)^Fintype.card T := by
  let f := fun (b : T → A) j => if a j=b j then p⁻¹-1 else 0
  simp only [prod_one_add,mul_sum]; rw [sum_comm,sum_eq_single univ]
  · rw [sum_eq_single a]
    · simp
    · intro b _ h; obtain ⟨j,l⟩ := Function.ne_iff.mp h
      rw [prod_eq_zero (mem_univ j) (by rw [ite_eq_right (Ne.symm l)]),mul_zero]
    · simp
  · intro S _ e
    obtain ⟨i,h⟩ := not_forall.mp (mt Finset.eq_univ_of_forall e)
    exact shift i s (fun b => ∏ j ∈ S,f b j) fun b c t => prod_congr rfl fun j l => by
      unfold f; rw [t j (by rintro rfl; contradiction)]
  · simp

def signal (s : A) (p : ℝ) (x : Row T A) := ∑ a : T → A,diff s a*ratio p a x

theorem variance (s : A) (l : 0<p) (h : p≤1) :
    ∑ x : Row T A,mask p x*signal s p x^2 ≤
    (Fintype.card (T → A):ℝ)*(Fintype.card A:ℝ)^2*(p⁻¹)^Fintype.card T := by
  let v := fun (a b : T → A) => ∑ x,mask p x*(ratio p a x*ratio p b x)
  have e (x : Row T A) : mask p x*signal s p x^2=
      ∑ a : T → A,diff s a*∑ b : T → A,diff s b*(mask p x*(ratio p a x*ratio p b x)) := by
    unfold signal; rw [sq,sum_mul,mul_sum]; apply sum_congr rfl; intro a _
    rw [mul_sum,mul_sum,mul_sum]; apply sum_congr rfl; intros; ring
  calc
    _ = ∑ a : T → A,diff s a*(∑ b : T → A,diff s b*v a b) := by
      simp only [e]; rw [sum_comm]; apply sum_congr rfl; intro a _
      rw [← mul_sum,sum_comm]; simp only [v,mul_sum]
    _ = ∑ a : T → A,diff s a^2*(p⁻¹-1)^Fintype.card T := by
      simp only [v,overlap l,cancellation,sq,mul_assoc]
    _ ≤ ∑ _ : T → A,(Fintype.card A:ℝ)^2*(p⁻¹)^Fintype.card T := by
      have k := sub_nonneg.mpr (one_le_inv₀ l |>.mpr h)
      apply sum_le_sum; intro a _
      exact mul_le_mul (diff_bound ..) (pow_le_pow_left₀ k (by linarith) _) (by positivity) (by positivity)
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,mul_assoc]

def gap (s : A) (p : ℝ) (f : Row T A → ℝ) :=
  ∑ a : T → A,uni (T → A)*diff s a*∑ x,spread p a x*f x

theorem mixing (s : A) (l : 0<p) (h : p≤1) (f : Row T A → ℝ) (u : ∀ x,|f x|≤1) :
    gap s p f ^2 ≤ (Fintype.card A:ℝ)^2*((Fintype.card A:ℝ)*p)⁻¹^Fintype.card T := by
  let F := fun x : Row T A => Real.sqrt (mask p x)*signal s p x
  let G := fun x : Row T A => Real.sqrt (mask p x)*f x
  have a : gap s p f=uni (T → A)*∑ x,F x*G x := by
    simp only [gap,mul_sum,← density l]; rw [sum_comm]; apply sum_congr rfl; intro x _
    unfold F G signal; rw [mul_sum,sum_mul,mul_sum]; apply sum_congr rfl; intro j _
    linear_combination -uni (T → A)*diff s j*ratio p j x*f x*Real.sq_sqrt (mask_pos l.le h x)
  have d : (∑ x,F x*G x)^2 ≤ ∑ x : Row T A,mask p x*signal s p x^2 := by
    apply (sum_mul_sq_le_sq_mul_sq univ F G).trans
    simp only [F,G,mul_pow,Real.sq_sqrt (mask_pos l.le h _)]
    apply mul_le_of_le_one_right (sum_nonneg fun x _ => mul_nonneg (mask_pos l.le h _) (sq_nonneg _))
    rw [← mask_total (T:=T) (A:=A) p]; apply sum_le_sum; intro x _
    exact mul_le_of_le_one_right (mask_pos l.le h _) (by nlinarith [abs_le.mp (u x)])
  rw [a,mul_pow]
  apply (mul_le_mul_of_nonneg_left (d.trans (variance s l h)) (sq_nonneg _)).trans
  apply le_of_eq; rw [uni,Fintype.card_fun,Nat.cast_pow,mul_inv,mul_pow,inv_pow]
  have m : (Fintype.card A:ℝ)≠0 := by positivity
  field_simp; rw [← mul_pow,mul_one_div,div_self m,one_pow]

#print axioms mixing
end
end PartialComposition.Secret
