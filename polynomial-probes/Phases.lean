module

public import Model
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace Probes
noncomputable section
open Finset
open scoped Classical BigOperators

variable {X R S : Type}

private lemma sign_mul (a b : Bool) : sg (a ^^ b) = sg a * sg b := by
  cases a <;> cases b <;> simp [sg]

private lemma translate {d : ℕ} {P : Table X → Bool} (hp : Degree d P) (z : Table X) :
    Degree d (fun y => P (bx z y)) := by
  induction d generalizing P with
  | zero => exact fun x y => hp _ _
  | succ d ih =>
    intro a
    have e (x : Table X) : bx z (bx x a) = bx (bx z x) a := by
      funext i
      simp [bx]
    simp only [e]
    exact ih (hp a)

private lemma pair_degree {d : ℕ} {P : Table X → Bool} (hp : Degree (d+1) P)
    (x z : Table X) : Degree d (fun y => P (bx x y) ^^ P (bx z y)) := by
  have e (y : Table X) : bx (bx z y) (bx x z) = bx x y := by
    funext i
    unfold bx
    cases z i <;> cases x i <;> cases y i <;> rfl
  simpa only [e] using translate (hp (bx x z)) z

variable [Fintype X] [Fintype R] [Nonempty R] [Fintype S]

private lemma shift (f : Table X → ℝ) (x : Table X) :
    (𝔼 y, f (bx x y)) = 𝔼 y, f y := by
  have inv : Function.Involutive (bx x) := by
    intro y
    funext i
    simp [bx]
  exact Fintype.expect_equiv inv.toPerm _ _ (fun _ => rfl)

omit [Fintype X] in
private lemma walsh_mul (t : Finset X) (x y : Table X) :
    walsh t (bx x y) = walsh t x * walsh t y := by
  simp only [walsh, bx, sign_mul, prod_mul_distrib]

private lemma walsh_zero (t : Finset X) (ht : t.Nonempty) : (𝔼 x, walsh t x) = 0 := by
  obtain ⟨i, hi⟩ := ht
  let x : Table X := fun j => decide (j = i)
  have hx : walsh t x = -1 := by
    unfold walsh
    rw [prod_eq_single_of_mem i hi]
    · simp [x, sg]
    · intro j _ hj
      simp [x, hj, sg]
  have h := shift (walsh t) x
  simp only [walsh_mul, hx, ← mul_expect] at h
  linarith

private def coeff (f : Table X → ℝ) (t : Finset X) := 𝔼 x, f x * walsh t x

private lemma kernel (x y : Table X) :
    ∑ t ∈ (univ : Finset X).powerset, walsh t x * walsh t y =
      if y = x then (Fintype.card (Table X) : ℝ) else 0 := by
  simp only [walsh, ← prod_mul_distrib, ← prod_one_add]
  split
  · subst y
    have e (i : X) : 1 + sg (x i) * sg (x i) = 2 := by cases x i <;> norm_num [sg]
    simp [e, Table]
  · rename_i h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    apply prod_eq_zero (mem_univ i)
    cases hy : y i <;> cases hx : x i <;> simp_all [sg]

private lemma inversion (f : Table X → ℝ) (x : Table X) :
    ∑ t ∈ (univ : Finset X).powerset, coeff f t * walsh t x = f x := by
  simp only [coeff, expect_mul, ← expect_sum_comm, mul_assoc, ← mul_sum, kernel]
  rw [Fintype.expect_eq_sum_div_card]
  simp [mul_ite]

private lemma energy (f : Table X → ℝ) :
    ∑ t ∈ (univ : Finset X).powerset, coeff f t ^ 2 = 𝔼 x, f x ^ 2 := by
  calc
    _ = ∑ t ∈ (univ : Finset X).powerset, 𝔼 x, f x * (coeff f t * walsh t x) := by
      apply sum_congr rfl
      intro t _
      rw [sq, show coeff f t * coeff f t = coeff f t * (𝔼 x, f x * walsh t x) from rfl,
        mul_expect]
      apply expect_congr rfl
      intros
      ring
    _ = _ := by simp only [← expect_sum_comm, ← mul_sum, inversion, sq]

private def gap (A : R → Table X) (f : Table X → ℝ) (y : Table X) :=
  (𝔼 r, f (bx (A r) y)) - 𝔼 x, f (bx x y)

private lemma shift_coeff (f : Table X → ℝ) (t : Finset X) (x : Table X) :
    (𝔼 y, f (bx x y) * walsh t y) = walsh t x * coeff f t := by
  rw [← shift (fun y => f (bx x y) * walsh t y) x]
  have e (y : Table X) : bx x (bx x y) = y := by funext i; simp [bx]
  simp only [e, walsh_mul, coeff, mul_expect]
  apply expect_congr rfl
  intros
  ring

private lemma uniform_bound {A : R → Table X} {ε : ℝ} (ha : Biased A ε)
    (f : Table X → ℝ) (hf : ∀ x, f x ^ 2 = 1) : (𝔼 y, gap A f y ^ 2) ≤ ε^2 := by
  rw [← energy]
  calc
    _ ≤ ∑ t ∈ (univ : Finset X).powerset, ε^2 * coeff f t ^ 2 := by
      apply sum_le_sum
      intro t _
      have eq : coeff (gap A f) t = ((𝔼 r, walsh t (A r)) - (𝔼 x, walsh t x)) * coeff f t := by
        unfold coeff gap
        simp only [sub_mul, expect_sub_distrib, expect_mul]
        rw [expect_comm, expect_comm univ univ (fun y x => f (bx x y) * walsh t y)]
        simp only [shift_coeff, coeff, mul_expect]
      rw [eq, mul_pow]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      rcases t.eq_empty_or_nonempty with h|h
      · subst t
        simpa [walsh, Fintype.expect_const] using sq_nonneg ε
      rw [walsh_zero t h, sub_zero, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (ha t h) _
    _ = ε^2 := by rw [← mul_sum, energy]; simp [hf]

private lemma transfer {Y : S → Table X} {δ : ℝ} {d : ℕ} (hy : Fools d Y δ)
    {P : Table X → Bool} (hp : Degree (d+1) P) (A : R → Table X) :
    (𝔼 s, gap A (sg ∘ P) (Y s) ^ 2) ≤ (𝔼 y, gap A (sg ∘ P) y ^ 2) + 4*δ := by
  let g (x y : Table X) := sg (P (bx x y))
  let b (u : R × Table X) (y : Table X) := g (A u.1) y - g u.2 y
  have rep (y : Table X) : gap A (sg ∘ P) y = 𝔼 u, b u y := by
    rw [← univ_product_univ, expect_product]
    simp only [b, expect_sub_distrib, Fintype.expect_const]
    rfl
  have bound (x z : Table X) : |(𝔼 s, g x (Y s) * g z (Y s)) - (𝔼 y, g x y * g z y)| ≤ δ := by
    simpa only [g, sign_mul] using hy _ (pair_degree hp x z)
  have point (u v : R × Table X) : (𝔼 s, b u (Y s) * b v (Y s)) ≤
      (𝔼 y, b u y * b v y) + 4*δ := by
    simp only [b, sub_mul, mul_sub, expect_sub_distrib]
    linarith only [(abs_le.mp (bound (A u.1) (A v.1))).2, (abs_le.mp (bound u.2 v.2)).2,
      (abs_le.mp (bound (A u.1) v.2)).1, (abs_le.mp (bound u.2 (A v.1))).1]
  have h := expect_le_expect (s := univ) (fun u _ => expect_le_expect (s := univ) (fun v _ => point u v))
  simp only [expect_add_distrib, Fintype.expect_const] at h
  simp only [rep, sq, expect_mul_expect]
  rw [expect_comm, expect_comm univ univ (fun y u => 𝔼 v, b u y * b v y)]
  simpa only [expect_comm (univ : Finset S) (univ : Finset (R × Table X)),
    expect_comm (univ : Finset (Table X)) (univ : Finset (R × Table X))] using h

theorem phase_step {X R S : Type} [Fintype X] [Fintype R] [Nonempty R] [Fintype S] [Nonempty S]
    {A : R → Table X} {Y : S → Table X} {ε δ η : ℝ} {d : ℕ} (ha : Biased A ε)
    (hy : Fools d Y δ) (hη : 0 ≤ η) (hle : ε^2 + 4*δ ≤ η^2) :
    Fools (d+1) (fun z : R × S => bx (A z.1) (Y z.2)) η := by
  intro P hp
  let f := sg ∘ P
  have hf (x : Table X) : f x ^ 2 = 1 := by unfold f; simp only [Function.comp_apply]; cases P x <;> norm_num [sg]
  have hmean (y : Table X) : (𝔼 x, f (bx x y)) = 𝔼 x, f x := by
    have e (x : Table X) : bx x y = bx y x := by funext i; exact Bool.xor_comm _ _
    simp only [e, shift]
  have hm : (𝔼 s, gap A f (Y s)) = (𝔼 z : R × S, f (bx (A z.1) (Y z.2))) - 𝔼 x, f x := by
    simp only [gap, hmean, expect_sub_distrib, Fintype.expect_const]
    rw [← univ_product_univ, expect_product, expect_comm]
  have hj : (𝔼 s, gap A f (Y s))^2 ≤ 𝔼 s, gap A f (Y s)^2 := by
    simpa [Fintype.expect_const] using expect_mul_sq_le_sq_mul_sq univ (fun s => gap A f (Y s)) (fun _ => (1 : ℝ))
  have hsq := hj.trans ((transfer hy hp A).trans ((add_le_add_left (uniform_bound ha f hf) _).trans hle))
  rw [hm] at hsq
  apply (sq_le_sq₀ (abs_nonneg _) hη).mp
  rw [sq_abs]
  exact hsq

end
end Probes
