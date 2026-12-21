module

public import Model

@[expose] public section

namespace Probes
noncomputable section
open Finset
open scoped Classical BigOperators

variable {X R : Type} {d r : ℕ}

private theorem constant_degree (d : ℕ) (b : Bool) : Degree d (fun _ : Table X => b) := by
  induction d generalizing b with
  | zero => exact fun _ _ => rfl
  | succ d ih =>
    rw [Degree]
    exact fun _ => ih (b ^^ b)

private theorem xor_degree {P Q : Table X → Bool} (hp : Degree d P) (hq : Degree d Q) :
    Degree d (fun y => P y ^^ Q y) := by
  induction d generalizing P Q with
  | zero =>
    rw [Degree] at hp hq ⊢
    exact fun x y => congrArg₂ Bool.xor (hp x y) (hq x y)
  | succ d ih =>
    rw [Degree] at hp hq ⊢
    intro a
    have he : ∀ u v w z : Bool, ((u ^^ v) ^^ (w ^^ z)) = ((u ^^ w) ^^ (v ^^ z)) := by decide
    rw [show (fun y => (P (bx y a) ^^ Q (bx y a)) ^^ (P y ^^ Q y)) = _ from
      funext fun y => he (P (bx y a)) (Q (bx y a)) (P y) (Q y)]
    exact ih (hp a) (hq a)

private theorem shift_degree {P : Table X → Bool} (hp : Degree d P) (a : Table X) :
    Degree d (fun y => P (bx y a)) := by
  induction d generalizing P with
  | zero =>
    rw [Degree] at hp ⊢
    exact fun _ _ => hp _ _
  | succ d ih =>
    rw [Degree] at hp ⊢
    intro b
    have comm (y : Table X) : bx (bx y b) a = bx (bx y a) b := by
      funext i
      unfold bx
      cases y i <;> cases a i <;> cases b i <;> rfl
    simp only [comm]
    exact ih (hp b)

-- The two terms of the finite-difference product rule lose one degree each.
private theorem and_degree {m n : ℕ} {P Q : Table X → Bool} (hp : Degree m P) (hq : Degree n Q) :
    Degree (m + n) (fun y => P y && Q y) := by
  induction m generalizing n P Q with
  | zero =>
    rw [Degree] at hp
    have he : P = fun _ => P (fun _ => false) := funext fun y => hp y _
    rw [he, Nat.zero_add]
    cases P (fun _ => false) <;> simp [hq, constant_degree]
  | succ m ihm =>
    induction n generalizing P Q with
    | zero =>
      rw [Degree] at hq
      have he : Q = fun _ => Q (fun _ => false) := funext fun y => hq y _
      rw [he, Nat.add_zero]
      cases Q (fun _ => false) <;> simp [hp, constant_degree]
    | succ n ihn =>
      rw [Nat.add_succ, Degree]
      intro a
      have dp := (show ∀ b, Degree m (fun y => P (bx y b) ^^ P y) from by
        rwa [Degree] at hp) a
      have dq := (show ∀ b, Degree n (fun y => Q (bx y b) ^^ Q y) from by
        rwa [Degree] at hq) a
      have left := ihm dp hq
      rw [Nat.add_succ, ← Nat.succ_add] at left
      have rule : ∀ u v w z : Bool, ((u && v) ^^ (w && z)) =
          (((u ^^ w) && z) ^^ (u && (v ^^ z))) := by decide
      rw [show (fun y => (P (bx y a) && Q (bx y a)) ^^ (P y && Q y)) = _ from
        funext fun y => rule (P (bx y a)) (Q (bx y a)) (P y) (Q y)]
      exact xor_degree left (ihn (shift_degree hp a) dq)

private def bit (b : Bool) : ℝ := if b then 1 else 0

private theorem shift_mean [Fintype X] (a : Table X) (f : Table X → ℝ) :
    (𝔼 y, f (bx y a)) = 𝔼 y, f y := by
  have inv (y : Table X) : bx (bx y a) a = y := by
    funext i
    unfold bx
    cases y i <;> cases a i <;> rfl
  exact Fintype.expect_equiv ⟨fun y => bx y a, fun y => bx y a, inv, inv⟩ _ f (fun _ => rfl)

private theorem density [Fintype X] {P : Table X → Bool} (hp : Degree d P)
    (x : Table X) (hx : P x = true) : 1 / (2:ℝ)^d ≤ 𝔼 y, bit (P y) := by
  induction d generalizing P with
  | zero =>
    rw [Degree] at hp
    have h (y) : P y = true := (hp y x).trans hx
    simp [h, bit]
  | succ d ih =>
    by_cases hc : ∀ y, P y = true
    · simp only [hc, bit, ite_true, Fintype.expect_const]
      exact div_le_self zero_le_one (one_le_pow₀ (by norm_num))
    obtain ⟨z, hz⟩ := not_forall.mp hc
    let a := bx x z
    have ha : bx x a = z := by
      funext i
      simp [a, bx]
    rw [Degree] at hp
    have hdiff := ih (hp a) (by simp [ha, hx, Bool.eq_false_iff.mpr hz])
    -- The derivative support lies in the union of two translates of the support.
    have hu : (𝔼 y, bit (P (bx y a) ^^ P y)) ≤ 𝔼 y, (bit (P (bx y a)) + bit (P y)) := by
      apply expect_le_expect
      intro y _
      cases P (bx y a) <;> cases P y <;> norm_num [bit]
    rw [expect_add_distrib, shift_mean a (fun y => bit (P y))] at hu
    rw [pow_succ, div_mul_eq_div_div]
    linarith

private def agree (Q : Fin r → Table X → Bool) (s : Finset (Fin r)) (y : Table X) : Bool :=
  decide (∀ i ∈ s, Q i y = true)

private theorem agree_insert (Q : Fin r → Table X → Bool) (s : Finset (Fin r)) (i : Fin r)
    (y : Table X) : agree Q (insert i s) y = (agree Q s y && Q i y) := by
  simp [agree, Bool.and_comm]

private theorem agree_degree {Q : Fin r → Table X → Bool} (hq : ∀ i, Degree d (Q i))
    (s : Finset (Fin r)) : Degree (d * s.card) (agree Q s) := by
  induction s using Finset.induction_on with
  | empty => simp [show agree Q ∅ = fun _ => true by funext y; simp [agree], constant_degree]
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi, Nat.mul_succ, show agree Q (insert i s) = _ from
      funext (agree_insert Q s i)]
    exact and_degree ih (hq i)

private def test (Q : Fin r → Table X → Bool) (s : Finset (Fin r)) (F : Table X → Bool)
    (y : Table X) : ℝ := bit (agree Q s y) * sg (F y)

private theorem test_insert (Q : Fin r → Table X → Bool) (s : Finset (Fin r)) (i : Fin r)
    (F : Table X → Bool) (y : Table X) : test Q (insert i s) F y =
      (test Q s F y - test Q s (fun z => F z ^^ Q i z) y) / 2 := by
  simp only [test, agree_insert]
  cases agree Q s y <;> cases Q i y <;> cases F y <;> norm_num [bit, sg]

-- Peeling a constraint expresses the signed test as a half-difference of two shorter tests.
private theorem test_discrepancy [Fintype X] [Fintype R] {A : R → Table X} {δ : ℝ}
    (ha : Fools d A δ) {Q : Fin r → Table X → Bool} (hq : ∀ i, Degree d (Q i))
    (s : Finset (Fin r)) {F : Table X → Bool} (hf : Degree d F) :
    |(𝔼 z, test Q s F (A z)) - (𝔼 y, test Q s F y)| ≤ δ := by
  induction s using Finset.induction_on generalizing F with
  | empty => simpa [test, agree, bit] using ha F hf
  | @insert i s _ ih =>
    obtain ⟨lo, hi⟩ := abs_le.mp (ih hf)
    obtain ⟨lo', hi'⟩ := abs_le.mp (ih (xor_degree hf (hq i)))
    simp only [test_insert, ← expect_div, expect_sub_distrib]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem hit {X R : Type} [Fintype X] [Fintype R] {A : R → Table X} {d r : ℕ} {δ : ℝ}
    (ha : Fools d A δ) (hd : δ < 1 / (2:ℝ)^(d*r)) (P : Fin r → Table X → Bool)
    (hp : ∀ i, Degree d (P i)) (x : Table X) : ∃ z, ∀ i, P i (A z) = P i x := by
  let Q := fun i y => P i y ^^ !(P i x)
  have hq (i) : Degree d (Q i) := xor_degree (hp i) (constant_degree d _)
  have he (i) (y) : Q i y = true ↔ P i y = P i x := by
    unfold Q
    cases P i x <;> cases P i y <;> decide
  have hx : agree Q univ x = true := by simp [agree, he]
  have hl := density (agree_degree hq univ) x hx
  rw [card_univ, Fintype.card_fin] at hl
  have ht := test_discrepancy ha hq univ (constant_degree d false)
  simp only [test, sg, Bool.false_eq_true, ite_false, mul_one] at ht
  by_contra hn
  have hz (z : R) : bit (agree Q univ (A z)) = 0 := by
    have h : ¬ ∀ i, P i (A z) = P i x := fun h => hn ⟨z, h⟩
    simp [bit, agree, he, h]
  simp only [hz, expect_const_zero] at ht
  linarith [(abs_le.mp ht).1]

end
end Probes
