module
public import LiftedDigits
public import TwoWindowsPhase

/-! Fourth trace powers indexed by a row and column for each rectangle corner. -/
@[expose] public section
noncomputable section
namespace GrowingBudget.FreqModel
open Finset
variable {m t h : ℕ} {Q : Finset ℕ}

private theorem pair_sum {X R : Type} [Fintype X] [AddCommMonoid R] (f : X → X → R) :
    (∑ x : Bool → X, f (x false) (x true)) = ∑ x, ∑ y, f x y := by
  let e : (Bool → X) ≃ X × X :=
    ⟨fun x => (x false,x true), fun p b => if b then p.2 else p.1,
      fun x => by funext b; cases b <;> rfl, fun p => rfl⟩
  rw [← Fintype.sum_prod_type' f]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

private theorem trace_eq {X Y : Type} [Fintype X] [Fintype Y] (M : X → Y → ℝ) :
    trace4 M = ∑ u : Bool → X, ∑ v : Bool → Y, ∏ i : Bool, ∏ j : Bool, M (u i) (v j) := by
  simp only [trace4, gram, Fintype.sum_prod_type, Fintype.prod_bool]
  rw [pair_sum (fun x y => ∑ v : Bool → Y, M y (v true) * M y (v false) * (M x (v true) * M x (v false)))]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [pair_sum (fun a b => M y b * M y a * (M x b * M x a)), sq, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun b _ => by ring

private theorem flatten {I J X R : Type} [Fintype I] [Fintype J] [Fintype X]
    [DecidableEq I] [DecidableEq J] [CommSemiring R] (f : I → (J → X) → R) :
    (∏ i, ∑ x, f i x) = ∑ u : I × J → X, ∏ i, f i (fun j => u (i,j)) := by
  rw [Fintype.prod_sum]
  exact (Fintype.sum_equiv (Equiv.curry I J X) _ _ fun _ => rfl).symm

def spot (A B : Finset (Fin m)) (z : Input m) (u : Row t h → Bits A) (v : Fin h × Bool → Bits B)
    (i : Loc t h) := value (box A B z (u i.1) (v (i.1.1,i.2)))

theorem trace_pow (A B : Finset (Fin m)) (z : Input m) (Q : Finset ℕ) (t h : ℕ) :
    (trace4 (lifted A B z Q t))^h =
      ∑ u : Row t h → Bits A, ∑ v : Fin h × Bool → Bits B, ∏ i, centered Q (spot A B z u v i) := by
  let F (u : Bool × Fin t → Bits A) (v : Bool → Bits B) :=
    ∏ r : Bool × Fin t, ∏ c, centered Q (value (box A B z (u r) (v c)))
  have he : trace4 (lifted A B z Q t) = ∑ u, ∑ v, F u v := by
    rw [trace_eq]
    symm
    refine Fintype.sum_equiv (Equiv.curry Bool (Fin t) (Bits A)) _ _ fun u => ?_
    refine sum_congr rfl fun v _ => ?_
    unfold F
    rw [Fintype.prod_prod_type]
    exact prod_congr rfl fun i _ => prod_comm
  have pow_const (r : ℝ) : r^h = ∏ _ : Fin h, r := by simp
  rw [he, pow_const]
  rw [flatten (fun _ : Fin h => fun u => ∑ v, F u v)]
  apply sum_congr rfl
  intro u _
  rw [flatten (fun i : Fin h => F (fun r => u (i,r)))]
  apply sum_congr rfl
  intro v _
  rw [Fintype.prod_prod_type (α₁ := Row t h) (α₂ := Bool),
    Fintype.prod_prod_type (α₁ := Fin h) (α₂ := Bool × Fin t)]
  rfl

theorem phase_sum {I : Type} (s : Finset I) (f : I → ℝ) :
    phase (∑ i ∈ s, f i) = ∏ i ∈ s, phase (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi, phase_add, ih]

theorem bitSum_norm (E : Finset (Fin m)) (v : ℚ) :
    ‖∑ u : Bits E, phase (bitSum E u * (v:ℝ))‖ = 2^E.card * digitCos E v := by
  let f (j : ↥E) (b : Bool) := phase ((if b then (2:ℝ)^j.val.val else 0) * (v:ℝ))
  have he (u : Bits E) : phase (bitSum E u * (v:ℝ)) = ∏ j, f j (u j) := by
    unfold bitSum f
    simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_zero, sum_mul, phase_sum]
  simp only [he]
  rw [← Fintype.prod_sum f, norm_prod]
  have e (j : ↥E) : ‖∑ b, f j b‖ = 2 * |Real.cos (Real.pi * 2^j.val.val * (v:ℝ))| := by
    simp only [Fintype.sum_bool, f, ite_true, Bool.false_eq_true, ite_false, zero_mul, phase_zero]
    rw [add_comm, phase_digit, mul_assoc]
  simp only [e, prod_mul_distrib, prod_const, card_univ, Fintype.card_coe]
  rw [digitCos, ← prod_attach E]; rfl

theorem ortho {q : ℕ} (hq : 0 < q) (n : ℕ) :
    ∑ k ∈ range q, phase (n * ((k:ℝ)/q)) = if q ∣ n then (q:ℂ) else 0 := by
  have hq' : (q:ℝ) ≠ 0 := by positivity
  let z := phase ((n:ℝ)/q)
  have hz : z = 1 ↔ q ∣ n := by
    unfold z phase
    convert Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (k := n) hq.ne' using 3
    push_cast
    ring
  have hz' : z^q = 1 := by
    unfold z
    rw [← phase_mul, mul_div_cancel₀ _ hq', phase_nat]
  have eq (k : ℕ) : phase ((n:ℝ) * ((k:ℝ)/q)) = z^k := by
    unfold z
    rw [← phase_mul]
    congr 1
    ring
  simp only [eq]
  split_ifs with h
  · simp [hz.mpr h]
  · exact (mul_eq_zero.mp ((geom_sum_mul z q).trans (sub_eq_zero.mpr hz'))).resolve_right
      (sub_ne_zero.mpr (mt hz.mp h))

private theorem center_eq (hp : ∀ q ∈ Q, Nat.Prime q) (hQ : 0 < Q.card) (n : ℕ) :
    (centered Q n : ℂ) = -(∑ x : Freq Q, phase (n * (freq x : ℝ))) / Q.card := by
  have H (q : ↥Q) : (∑ k : {k : ℕ // 0 < k ∧ k < q.val}, phase (n * (freq (Q := Q) ⟨q,k⟩ : ℝ))) =
      (if q.val ∣ n then (q.val:ℂ) else 0) - 1 := by
    have e := ortho (hp q.val q.property).pos n
    rw [← sum_range_add_sum_Ico _ (hp q.val q.property).pos] at e
    simp only [sum_range_one, Nat.cast_zero, zero_div, mul_zero, phase_zero] at e
    rw [← e, add_comm, add_sub_cancel_right]
    rw [sum_subtype (Ico 1 q.val) (p := fun k => 0 < k ∧ k < q.val) (F := numFintype q.val)
      (fun k => by simp [Nat.succ_le_iff])]
    simp [freq]
  rw [Fintype.sum_sigma]
  simp only [H, sum_sub_distrib, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]
  unfold centered
  push_cast
  rw [← sum_attach Q]
  have : (Q.card:ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  simp only [apply_ite (Complex.ofReal), Complex.ofReal_natCast, Complex.ofReal_zero]
  field_simp
  ring_nf
  rfl

theorem product_expand (hp : ∀ q ∈ Q, Nat.Prime q) (hQ : 0 < Q.card) (n : Loc t h → ℕ) :
    ((∏ i, centered Q (n i) : ℝ) : ℂ) =
      (∑ x : Loc t h → Freq Q, ∏ i, phase (n i * (freq (x i) : ℝ))) / (Q.card:ℂ)^(4*t*h) := by
  simp only [Complex.ofReal_prod, center_eq hp hQ, prod_div_distrib, prod_neg, prod_const,
    card_univ, card_loc, Fintype.prod_sum]
  rw [show (-1:ℂ)^(4*t*h) = 1 by rw [pow_mul, pow_mul]; norm_num, one_mul]

end GrowingBudget.FreqModel
