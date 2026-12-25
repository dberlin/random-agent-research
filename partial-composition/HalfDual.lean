module
public import ParityStage
public import RailIteration

@[expose] public section
namespace PartialComposition.Secret.Linear.ParityPrice
open Finset Unbounded
open scoped Classical
noncomputable section

variable {I J B : Type}

private def toggle [DecidableEq I] (i : I) : Equiv.Perm (Cube I) :=
  let f (x : Cube I) : Cube I := fun j => if j = i then !(x j) else x j
  have inv : Function.Involutive f := by
    intro x; funext j; by_cases h : j = i <;> simp [f,h]
  ⟨f,f,inv,inv⟩

private def fullSign [Fintype I] (x : Cube I) : ℝ := ∏ i, sgn (x i)

private theorem fullSign_cancel [Fintype I] [DecidableEq I] {d : ℕ} {p : Cube I → ℝ}
    (deg : Deg (ordinary I).coord d p) (small : d < Fintype.card I) :
    ∑ x, fullSign x * p x = 0 := by
  let color (x : Cube I) := decide (fullSign x = 1)
  have sign (x : Cube I) : sgn (color x) = fullSign x := by
    have h : |fullSign x| = |(1 : ℝ)| := by simp [fullSign, abs_prod, abs_sgn]
    rcases eq_or_eq_neg_of_abs_eq h with e | e <;> norm_num [color, sgn, e]
  simp_rw [← sign]
  refine local_orthogonal color _ ?_ deg small
  intro S size
  rw [← card_univ] at size
  obtain ⟨i,hi,out⟩ := exists_mem_notMem_of_card_lt_card size
  refine ⟨toggle i,fun x => ⟨?_,?_⟩⟩
  · have rest : (∏ j ∈ univ.erase i, sgn (toggle i x j)) =
        ∏ j ∈ univ.erase i, sgn (x j) := by
      exact prod_congr rfl fun j hj => by simp [toggle,(mem_erase.mp hj).1]
    have neg : sgn (color (toggle i x)) = -sgn (color x) := by
      rw [sign, sign, fullSign, fullSign, ← mul_prod_erase _ _ hi, ← mul_prod_erase _
        (fun j => sgn (x j)) hi, rest]
      cases e : x i <;> simp [toggle, e, sgn]
    revert neg
    cases color (toggle i x) <;> cases color x <;> norm_num [sgn]
  · intro j hj
    have ne : j ≠ i := fun e => out (e ▸ hj)
    change sgn (toggle i x j) = sgn (x j)
    simp [toggle,ne]

private def rowGood (x : Cube B) : ℝ := if x = fun _ => true then 0 else 1

variable [Fintype J] [Fintype B]

/-- Deleting the all-true point leaves parity mass `-1` in each block. -/
private theorem row_mass [Nonempty B] :
    ∑ x : Cube B, fullSign x * rowGood x = -1 := by
  have zero := fullSign_cancel (I:=B) (Deg.const 1) Fintype.card_pos
  simp only [mul_one] at zero
  have split (x : Cube B) : fullSign x * rowGood x =
      fullSign x - if x = fun _ => true then 1 else 0 := by
    by_cases h : x = fun _ => true
    · subst x; simp [rowGood, fullSign, sgn]
    · simp [rowGood,h]
  simp_rw [split]
  rw [sum_sub_distrib,zero]
  simp

private def legal (x : Cube (J × B)) : ℝ := ∏ i, rowGood (fun b => x (i,b))

private theorem legal_mass [Nonempty B] :
    |∑ x : Cube (J × B), fullSign x * legal x| = 1 := by
  have factor : (∑ x : Cube (J × B), fullSign x * legal x) =
      ∏ _ : J, ∑ z : Cube B, fullSign z * rowGood z := by
    rw [Fintype.prod_sum (κ:=fun _ => Cube B)]
    apply Fintype.sum_equiv (Equiv.curry J B Bool)
    intro x
    rw [fullSign, Fintype.prod_prod_type, legal, ← prod_mul_distrib]
    rfl
  simp [factor,row_mass,abs_pow]

private theorem full_degree [Nonempty B] {d : ℕ} {q : Cube (J × B) → ℝ}
    (dq : Deg (ordinary (J × B)).coord d q) {ε : ℝ}
    (hi : ε * 2^(Fintype.card J * Fintype.card B) < 1)
    (approx : ∀ x, |q x - legal x| ≤ ε) : Fintype.card J * Fintype.card B ≤ d := by
  by_contra! small
  rw [← Fintype.card_prod] at small
  have cancel := fullSign_cancel dq small
  apply hi.not_ge
  calc
    1 = |∑ x : Cube (J × B), fullSign x * legal x| := legal_mass.symm
    _ = |(∑ x, fullSign x * q x) - ∑ x, fullSign x * legal x| := by
      rw [cancel,zero_sub,abs_neg]
    _ ≤ ∑ _ : Cube (J × B), ε := by
      rw [← sum_sub_distrib]
      apply (abs_sum_le_sum_abs ..).trans
      apply sum_le_sum
      intro x _
      rw [← mul_sub,abs_mul,show |fullSign x| = 1 by simp [fullSign,abs_prod,abs_sgn],one_mul]
      exact approx x
    _ = ε * 2^(Fintype.card J * Fintype.card B) := by
      simp [Cube,nsmul_eq_mul,mul_comm]

/-- A parity-weighted average over the labels vanishes whenever one block is
    full, and approximates `1` elsewhere. Its top coefficient cannot vanish. -/
theorem rail_dual [DecidableEq J] [Nonempty B] (c : Cube J → Bool)
    (flip : ∀ (y : Cube J) (i : J), c (fun j => if j = i then !(y j) else y j) = !(c y))
    {d : ℕ} (p : Cube J → Cube (J × B) → ℝ)
    (deg : ∀ y, Deg (ordinary (J × B)).coord d (p y))
    (blind : ∀ (x : Cube (J × B)) (i : J), (∀ b, x (i,b) = true) → ∀ y : Cube J,
      p (fun j => if j = i then !(y j) else y j) x = p y x)
    {ε : ℝ} (lo : 0 ≤ ε) (hi : ε * 2^(Fintype.card J * Fintype.card B) < 1)
    (err : ∀ x : Cube (J × B), (∀ i, ¬ ∀ b, x (i,b) = true) →
      ∀ y, |p y x - sgn (c y)| ≤ ε) : Fintype.card J * Fintype.card B ≤ d := by
  let f (y : Cube J) (x : Cube (J × B)) := sgn (c y) * p y x
  let n : ℝ := Fintype.card (Cube J)
  have pos : 0 < n := by unfold n; positivity
  let q (x : Cube (J × B)) := (∑ y, f y x) / n
  have dq : Deg (ordinary (J × B)).coord d q :=
    (Deg.sum univ f (fun y _ => (deg y).smul (sgn (c y)))).div n
  have approx (x : Cube (J × B)) : |q x - legal x| ≤ ε := by
    by_cases good : ∀ i, ¬ ∀ b, x (i,b) = true
    · have one : legal x = 1 := by
        apply prod_eq_one
        intro i _
        exact ite_eq_right (fun e => good i (congrFun e))
      unfold q
      rw [one, div_sub_one pos.ne', abs_div, abs_of_pos pos, div_le_iff₀ pos]
      calc
        _ = |∑ y, (f y x - 1)| := by simp [sum_sub_distrib,n]
        _ ≤ ∑ _ : Cube J, ε := by
          apply (abs_sum_le_sum_abs ..).trans
          apply sum_le_sum
          intro y _
          rw [show f y x - 1 = sgn (c y) * (p y x - sgn (c y)) by
            rw [mul_sub, ← sq, sgn_sq], abs_mul, abs_sgn, one_mul]
          exact err x good y
        _ = ε * n := by simp [n,nsmul_eq_mul,mul_comm]
    · obtain ⟨i,h⟩ := not_forall.mp good
      have full := not_not.mp h
      have zero : legal x = 0 := prod_eq_zero (mem_univ i) (ite_eq_left (funext full))
      have neg (y : Cube J) : f (toggle i y) x = -f y x := by
        have a : c (toggle i y) = !(c y) := flip y i
        have b : p (toggle i y) x = p y x := blind x i full y
        unfold f; rw [a,b]; cases c y <;> simp [sgn]
      have eq := Equiv.sum_comp (toggle i) (fun y => f y x)
      simp only [neg,sum_neg_distrib] at eq
      have z : ∑ y, f y x = 0 := by linarith only [eq]
      simpa only [q,z,zero,zero_div,sub_zero,abs_zero] using lo
  exact full_degree dq hi approx

#check rail_dual
#print axioms rail_dual
end
end PartialComposition.Secret.Linear.ParityPrice
