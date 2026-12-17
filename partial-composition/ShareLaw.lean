module
public import LowerComposition
@[expose] public section
namespace PartialComposition.Secret
open Finset
open scoped Classical
noncomputable section
variable {T A : Type} [Fintype T] [Fintype A] [AddCommGroup A]

abbrev Row (T A : Type) := Cube (T × A)

def single (a : T → A) : Row T A := fun i => decide (i.2=a i.1)

def forces (s : A) (a : T → A) : ℝ := if ∑ i,a i=s then Fintype.card A else 0

def diff (s : A) (a : T → A) := forces s a-1

def uni (α : Type) [Fintype α] : ℝ := (Fintype.card α : ℝ)⁻¹

theorem uniform {α : Type} [Fintype α] [Nonempty α] : ∑ _ : α,uni α=1 := by
  simp [uni,Fintype.card_ne_zero]

theorem shift (i : T) (s : A) (f : (T → A) → ℝ)
    (h : ∀ a b,(∀ j,j≠i → a j=b j) → f a=f b) : ∑ a,diff s a*f a=0 := by
  let p := fun (u : A) => Equiv.addRight (Pi.single i u : T → A)
  have e (u : A) (a : T → A) : f (p u a)=f a := by
    apply h; intro j l; simp [p,l]
  have g (a : T → A) : ∑ u,diff s (p u a)=0 := by
    have q (u : A) : ∑ j,p u a j=(∑ j,a j)+u := by simp [p,sum_add_distrib,Pi.single_apply]
    have k (u : A) : forces s (p u a) = if u=s-∑ j,a j then (Fintype.card A:ℝ) else 0 := by
      rw [forces,q,add_comm,← eq_sub_iff_add_eq]
    simp [diff,k,sum_sub_distrib]
  have j : ∑ _ : A,∑ a,diff s a*f a=0 := by
    calc
      _ = ∑ u : A,∑ a,diff s (p u a)*f a := by
        apply sum_congr rfl; intro u _
        simpa only [e] using (Equiv.sum_comp (p u) (fun a => diff s a*f a)).symm
      _ = _ := by rw [sum_comm]; simp only [← sum_mul,g,zero_mul,sum_const_zero]
  simpa [Fintype.card_ne_zero] using j

theorem forces_total [Nonempty T] (s : A) : ∑ a : T → A,uni (T → A)*forces s a=1 := by
  obtain ⟨i⟩ := ‹Nonempty T›
  have b := shift i s (fun _ => 1) (by simp)
  simp only [diff,mul_one,sum_sub_distrib,sub_eq_zero] at b
  rw [← mul_sum,b,mul_sum]; simpa using (uniform (α:=T → A))

theorem diff_bound (s : A) (a : T → A) : diff s a ^2 ≤ (Fintype.card A:ℝ)^2 := by
  have h : (1:ℝ)≤Fintype.card A := by exact_mod_cast Fintype.card_pos (α:=A)
  unfold diff forces; split <;> nlinarith

def coin (p : ℝ) (b : Bool) := if b then p else 1-p

def mask (p : ℝ) (x : Row T A) := ∏ i,coin p (x i)

def seeded (p : ℝ) (a : T → A) (i : T × A) := if i.2=a i.1 then 1 else p

def spread (p : ℝ) (a : T → A) (x : Row T A) := ∏ i,coin (seeded p a i) (x i)

def ratio (p : ℝ) (a : T → A) (x : Row T A) := ∏ i,if i.2=a i.1 ∧ x i=true then p⁻¹ else if i.2=a i.1 then 0 else 1

omit [AddCommGroup A] in
theorem mask_total (p : ℝ) : ∑ x : Row T A,mask p x=1 := by
  unfold mask; rw [← Fintype.prod_sum (κ:=fun _ => Bool) (fun _ b => coin p b)]
  apply prod_eq_one; intro i _; simp [coin]

omit [AddCommGroup A] in
theorem mask_pos {p : ℝ} (l : 0≤p) (h : p≤1) (x : Row T A) : 0≤mask p x := by
  apply prod_nonneg; intro i _; unfold coin; split <;> linarith

omit [AddCommGroup A] in
theorem density {p : ℝ} (l : 0<p) (a : T → A) (x : Row T A) : mask p x*ratio p a x=spread p a x := by
  unfold mask ratio spread; rw [← prod_mul_distrib]; apply prod_congr rfl; intro i _
  by_cases h : i.2=a i.1 <;> cases x i <;> simp [coin,seeded,h,l.ne']

omit [AddCommGroup A] in
theorem overlap {p : ℝ} (l : 0<p) (a b : T → A) :
    ∑ x,mask p x*(ratio p a x*ratio p b x) =
      ∏ j, (1+(if a j=b j then p⁻¹-1 else 0)) := by
  let f := fun (a : T → A) (i : T × A) (z : Bool) =>
    if i.2=a i.1 ∧ z=true then p⁻¹ else if i.2=a i.1 then 0 else 1
  let W := fun i z => coin p z*(f a i z*f b i z)
  have h (i : T × A) : ∑ z,W i z=if i.2=a i.1 ∧ a i.1=b i.1 then p⁻¹ else 1 := by
    by_cases e : i.2=a i.1
    · by_cases t : a i.1=b i.1
      · simp [W,f,coin,e,t]; field_simp
      · simp [W,f,coin,e,t,l.ne']
    · by_cases q : i.2=b i.1
      · rw [q] at e; simp [W,f,coin,e,q,l.ne']
      · simp [W,f,coin,e,q]
  calc
    _ = ∑ x : Row T A, ∏ i,W i (x i) := by simp only [W,f,ratio,mask,prod_mul_distrib]
    _ = _ := by
      rw [← Fintype.prod_sum (κ:=fun _ => Bool) W,Fintype.prod_prod_type]
      apply prod_congr rfl; intro j _; simp only [h]
      by_cases t : a j=b j <;> simp [t]

omit [AddCommGroup A] in
theorem spread_zero (a : T → A) (x : Row T A) : spread 0 a x=if x=single a then 1 else 0 := by
  split
  · subst x; apply prod_eq_one; intro i _; by_cases q : i.2=a i.1 <;> simp [coin,seeded,single,q]
  · rename_i h; obtain ⟨i,e⟩ := Function.ne_iff.mp h
    apply prod_eq_zero (mem_univ i); unfold single at e
    by_cases q : i.2=a i.1 <;> cases t : x i <;> simp [q,t,coin,seeded] at e ⊢

#print axioms forces_total
#print axioms overlap
end
end PartialComposition.Secret
