module

public import ExteriorConeCurvature

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Division
open Exterior.C16.Cone (diffAt)
open Finset

/-- Synthetic division by `x-b*T`, retaining powers of the normalized
abscissa `x/3.5` and of the unscaled projection `T`. -/
def quotient (b : ℝ) (p : ℕ → ℕ → ℝ) (a j : ℕ) : ℝ :=
  ∑ u ∈ range (a+1), (b/3.5)^u / 3.5 * p (a-u) (j+u+1)

lemma quotient_zero (b : ℝ) (p : ℕ → ℕ → ℝ) (j : ℕ) :
    quotient b p 0 j = p 0 (j+1)/3.5 := by
  simp [quotient,div_eq_mul_inv,mul_comm]

lemma quotient_succ (b : ℝ) (p : ℕ → ℕ → ℝ) (a j : ℕ) :
    quotient b p (a+1) j = p (a+1) (j+1)/3.5 + (b/3.5)*quotient b p a (j+1) := by
  unfold quotient
  rw [sum_range_succ',mul_sum,add_comm]
  congr 1
  · simp [div_eq_mul_inv,mul_comm]
  · refine sum_congr rfl fun u _ => ?_
    rw [Nat.add_sub_add_right,show j+(u+1)+1 = j+1+u+1 by omega,pow_succ]
    ring

/-- The spatial support allows a final shifted monomial at index 1122. -/
def table (n : ℕ) (p : ℕ → ℕ → ℝ) (T x : ℝ) : ℝ :=
  ∑ a ∈ range n, T^a * ∑ j ∈ range 1123, p a j * (x/3.5)^j

variable {n : ℕ} {p : ℕ → ℕ → ℝ} {b T x : ℝ}

lemma quotient_support (b : ℝ) (hp : ∀ a j, n ≤ a ∨ 1123 ≤ j → p a j = 0) :
    ∀ a j, n+1123 ≤ a ∨ 1123 ≤ j → quotient b p a j = 0 := by
  intro a j h
  exact sum_eq_zero fun u _ => by rw [hp _ _ (by omega),mul_zero]

/-- Shift a finite series one place, using one vanishing boundary term. -/
private lemma shift (v : ℕ → ℝ) (z : ℝ) (h : v n = 0) :
    ∑ i ∈ range n, z^i * v i = v 0 + z * ∑ i ∈ range n, z^i * v (i+1) := by
  have e := (sum_range_succ (fun i => z^i * v i) n).symm.trans
    (sum_range_succ' (fun i => z^i * v i) n)
  rw [h,mul_zero,add_zero,pow_zero,one_mul,add_comm] at e
  simpa only [pow_succ',mul_sum,mul_assoc] using e

private def column (n : ℕ) (p : ℕ → ℕ → ℝ) (T : ℝ) (j : ℕ) :=
  ∑ a ∈ range n, T^a * p a j

private lemma columns (n : ℕ) (p : ℕ → ℕ → ℝ) (T x : ℝ) :
    table n p T x = ∑ j ∈ range 1123, (x/3.5)^j * column n p T j := by
  simp only [table,column,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun a _ => by ring

/-- Summing the coefficient recurrence along a column disposes of the
shift in the time index. No sum is truncated at either exposed boundary. -/
private lemma column_step (b T : ℝ) (hp : ∀ a j, n ≤ a ∨ 1123 ≤ j → p a j = 0) (j : ℕ) :
    column n p T (j+1) = 3.5 * column (n+1123) (quotient b p) T j -
      b*T * column (n+1123) (quotient b p) T (j+1) := by
  have he : column n p T (j+1) = column (n+1123) p T (j+1) := by
    apply sum_subset (range_mono (by omega : n ≤ n+1123))
    intro a _ ha
    rw [hp _ _ (.inl (not_lt.mp (mt mem_range.mpr ha))),mul_zero]
  have hs : (∑ a ∈ range (n+1123), T^a * quotient b p (a+1) j) =
      (∑ a ∈ range (n+1123), T^a * p (a+1) (j+1)) / 3.5 +
      b/3.5 * column (n+1123) (quotient b p) T (j+1) := by
    rw [column,div_eq_mul_inv,sum_mul,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [quotient_succ]
    ring
  rw [he,column,column,
    shift (fun a => p a (j+1)) T (hp (n+1123) _ (.inl (by omega))),
    shift (fun a => quotient b p a j) T (quotient_support b hp _ _ (.inl le_rfl)),
    hs,quotient_zero]
  ring

private lemma factorization (b T : ℝ) (hp : ∀ a j, n ≤ a ∨ 1123 ≤ j → p a j = 0) :
    ∃ C : ℝ, ∀ x, table n p T x = C + (x-b*T)*table (n+1123) (quotient b p) T x := by
  let q := column (n+1123) (quotient b p) T
  have hp0 : column n p T 1123 = 0 := sum_eq_zero fun a _ => by rw [hp _ _ (.inr le_rfl),mul_zero]
  have hq0 : q 1123 = 0 := sum_eq_zero fun a _ => by
    rw [quotient_support b hp _ _ (.inr le_rfl),mul_zero]
  refine ⟨column n p T 0 + b*T*q 0,fun x => ?_⟩
  let y := x/3.5
  have hs : (∑ j ∈ range 1123, y^j * column n p T (j+1)) =
      3.5*(∑ j ∈ range 1123, y^j * q j) - b*T*(∑ j ∈ range 1123, y^j * q (j+1)) := by
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [column_step b T hp]
    dsimp only [q]
    ring
  rw [columns,columns,shift _ y hp0,hs]
  have h := shift q y hq0
  dsimp only [q,y] at h ⊢
  linear_combination b*T * h

/-- Equality of functions matters for the second division: at the root the
inner quotient is defined as a derivative, not a ratio with zero denominator. -/
theorem diffAt_table (b T : ℝ) (hp : ∀ a j, n ≤ a ∨ 1123 ≤ j → p a j = 0) :
    diffAt (b*T) (table n p T) = table (n+1123) (quotient b p) T := by
  obtain ⟨C,h⟩ := factorization b T hp
  funext x
  rw [diffAt]
  split
  · next hx =>
    subst x
    have hd : DifferentiableAt ℝ (table (n+1123) (quotient b p) T) (b*T) := by
      unfold table
      fun_prop
    rw [funext h]
    simpa using ((((hasDerivAt_id' (b*T)).sub_const (b*T)).mul hd.hasDerivAt).const_add C).deriv
  · next hx =>
    rw [h,h,sub_self,zero_mul,add_zero,add_sub_cancel_left,mul_div_cancel_left₀ _ (sub_ne_zero.mpr hx)]

private lemma table_sum (n : ℕ) (p : ℕ → ℕ → ℝ) (T x : ℝ) :
    table n p T x = ∑ a ∈ range n, ∑ j ∈ range 1123, p a j * T^a * (x/3.5)^j := by
  simp only [table,mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun j _ => by ring

theorem first_table (hp : ∀ a j, 32 ≤ a ∨ 1123 ≤ j → p a j = 0) (_hne : x ≠ b*T) :
    diffAt (b*T) (table 32 p T) x =
      ∑ a ∈ range 1155, ∑ j ∈ range 1123, quotient b p a j * T^a * (x/3.5)^j := by
  rw [diffAt_table b T hp,table_sum]

theorem second_table (hp : ∀ a j, 32 ≤ a ∨ 1123 ≤ j → p a j = 0) (_hne : x ≠ b*T) :
    diffAt (b*T) (diffAt (b*T) (table 32 p T)) x =
      ∑ a ∈ range 2278, ∑ j ∈ range 1123, quotient b (quotient b p) a j * T^a * (x/3.5)^j := by
  rw [diffAt_table b T hp,diffAt_table b T (quotient_support b hp),table_sum]

end SphericalCovering.AngularLoss.AngularRoot.Cell.Division
