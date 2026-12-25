module
public import SlotModel
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Eval.Defs

@[expose] public section
namespace PartialComposition.Secret.Linear.Slot
open Finset Polynomial
open scoped Classical
noncomputable section
variable {A : Type} [Fintype A] [Nonempty A]

/-- The signed mixture cancels one power of the bias on every nonconstant monomial. -/
def law (p : ℝ) (x : Cube A) : ℝ :=
  (1-1/((Fintype.card A:ℝ)*p))*(if x=(fun _ => false) then 1 else 0) +
  (1/((Fintype.card A:ℝ)*p))*(∏ i,coin p (x i))

omit [Nonempty A] in
private theorem law_sum (p : ℝ) (f : Cube A → ℝ) :
    ∑ x, law p x * f x = (1-1/((Fintype.card A:ℝ)*p))*f (fun _ => false) +
      (1/((Fintype.card A:ℝ)*p))*(∑ x, (∏ i,coin p (x i))*f x) := by
  simp only [law, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
  simp

omit [Nonempty A] in
theorem law_mass {p : ℝ} (_hp : 0 < p) : ∑ x : Cube A, law p x = 1 := by
  have total : ∑ x : Cube A, ∏ i,coin p (x i) = 1 := by
    rw [← Fintype.prod_sum (κ:=fun _ => Bool) (fun _ b => coin p b)]
    apply prod_eq_one; intro i _; simp [coin]
  simpa only [mul_one,total,sub_add_cancel] using law_sum p (fun _ : Cube A => 1)

private def ind (i : A) (x : Cube A) : ℝ := if x i then 1 else 0
private def mon (s : Finset A) (x : Cube A) := ∏ i ∈ s, ind i x

omit [Fintype A] [Nonempty A] in
private theorem mon_insert (s : Finset A) (i : A) (x : Cube A) :
    mon (insert i s) x = ind i x * mon s x := by
  by_cases h : i ∈ s
  · rw [insert_eq_of_mem h]
    by_cases e : x i = true
    · simp [ind,e]
    · have z : mon s x = 0 := prod_eq_zero h (by simp [ind,e])
      rw [z,mul_zero]
  · exact prod_insert h

omit [Nonempty A] in
private theorem coin_mon (s : Finset A) (p : ℝ) :
    ∑ x : Cube A, (∏ i, coin p (x i))*mon s x = p^s.card := by
  let W := fun (i : A) (b : Bool) => coin p b * (if i ∈ s then if b then 1 else 0 else 1)
  have e (i : A) : ∑ b, W i b = if i ∈ s then p else 1 := by
    by_cases h : i ∈ s <;> simp [W,coin,h]
  calc
    _ = ∑ x : Cube A, ∏ i, W i (x i) := by
      apply sum_congr rfl; intro x _
      simp only [W,prod_mul_distrib,← prod_filter,mon,ind]
      simp
    _ = _ := by
      rw [← Fintype.prod_sum (κ:=fun _ => Bool) W]
      simp only [e,← prod_filter]
      simp

private def Line (d : ℕ) (f : Cube A → ℝ) : Prop :=
  ∃ h : Polynomial ℝ, h.natDegree ≤ d ∧
    h.eval 0 = ∑ a : A, uni A * f (fun i => decide (i=a)) ∧
    ∀ p : ℝ, 0 < p → h.eval p = ∑ x, law p x * f x

private theorem mon_line (c : ℝ) (s : Finset A) :
    Line s.card (fun x => c * mon s x) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨C c, by simp, ?_, ?_⟩
    · simp only [mon,prod_empty,mul_one,← sum_mul,uniform,one_mul,eval_C]
    · intro p hp
      simp only [mon,prod_empty,mul_one,← sum_mul,law_mass hp,one_mul,eval_C]
  | @insert i t hi _ =>
    rw [card_insert_of_notMem hi]
    refine ⟨C (uni A*c)*X^t.card, ?_, ?_, ?_⟩
    · exact natDegree_mul_le.trans (by rw [natDegree_C,natDegree_X_pow]; omega)
    · rw [eval_mul,eval_C,eval_pow,eval_X,sum_eq_single i]
      · have e : mon t (fun j => decide (j=i)) = (0:ℝ)^t.card := by
          rw [← prod_const]; apply prod_congr rfl; intro j hj
          have h : j ≠ i := by rintro rfl; exact hi hj
          simp [ind,h]
        simp [mon_insert,ind,e,mul_assoc]
      · intro j _ h; simp [mon_insert,ind,Ne.symm h]
      · simp
    · intro p hp
      have z : mon (insert i t) (fun _ => false) = 0 := by simp [mon_insert,ind]
      rw [eval_mul,eval_C,eval_pow,eval_X,law_sum,z,mul_zero,mul_zero,zero_add]
      have e : ∀ x : Cube A, (∏ j,coin p (x j)) * (c * mon (insert i t) x) =
          c * ((∏ j,coin p (x j)) * mon (insert i t) x) := fun _ => mul_left_comm ..
      simp only [e,← mul_sum,coin_mon,card_insert_of_notMem hi,pow_succ,uni]
      field_simp

theorem law_line {d : ℕ} {f : Cube A → ℝ} (deg : Deg (ordinary A).coord d f) :
    ∃ h : Polynomial ℝ, h.natDegree ≤ d ∧
      h.eval 0 = ∑ a : A, uni A * f (fun i => decide (i=a)) ∧
      ∀ p : ℝ, 0 < p → h.eval p = ∑ x, law p x * f x := by
  have base (i : A) : Deg ind 1 (fun x => (ordinary A).coord i (id x)) := by
    convert ((Deg.var (x:=ind) i).smul 2).sub (Deg.constant 1) using 1
    funext x; change sgn (x i) = 2 * ind i x - 1
    cases h : x i <;> norm_num [ind,sgn,h]
  have b : Deg ind d f := by simpa using deg.subst id base
  let P := fun n (g : Cube A → ℝ) => ∀ s : Finset A, Line (n+s.card) (fun x => g x * mon s x)
  have k : P d f := by
    apply b.by_var P
    · intro c s; rw [zero_add]; exact mon_line c s
    · intro n u v hu hv s
      obtain ⟨a,da,za,ea⟩ := hu s
      obtain ⟨b,db,zb,eb⟩ := hv s
      refine ⟨a+b,(natDegree_add_le a b).trans (max_le da db),?_,?_⟩
      · simp only [eval_add,za,zb,add_mul,mul_add,sum_add_distrib]
      · intro p hp; simp only [eval_add,ea p hp,eb p hp,add_mul,mul_add,sum_add_distrib]
    · intro n u hu i s
      obtain ⟨a,da,za,ea⟩ := hu (insert i s)
      refine ⟨a,by have := card_insert_le i s; omega,?_,?_⟩
      · simpa only [mon_insert,mul_assoc] using za
      · intro p hp; simpa only [mon_insert,mul_assoc] using ea p hp
    · intro j n u hu le s
      obtain ⟨a,da,za,ea⟩ := hu s
      exact ⟨a,da.trans (Nat.add_le_add_right le _),za,ea⟩
  simpa [Line,mon] using k ∅

#check law_mass
#print axioms law_mass
#check law_line
#print axioms law_line
end
end PartialComposition.Secret.Linear.Slot
