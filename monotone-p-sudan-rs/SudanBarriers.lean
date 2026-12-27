module
public import SudanCurve
public import SudanCeiling

@[expose] public section
noncomputable section
open Real Finset
open scoped Classical
namespace Sudan

/-- Theorem 4(1). The conclusion is the power form of the asserted bound,
so the constant is independent of field size, multiplicity and density. -/
theorem folded_barrier {K : Type} [Field K] [Fintype K] {s d ℓ m M r : ℕ}
    (sites : Fin m → Fin s → K) (hs : 1 ≤ s) (hl : 1 ≤ ℓ) (hr : 1 ≤ r)
    (len : 2*ℓ ≤ m) (blocks : m*s ≤ Fintype.card K) (pack : Fintype.card K ≤ (s+1)*m)
    (joint : ∀ z : Fin (2*ℓ) → Fin s → K,
      Law.uniform.pr (fun u : Msg K d => ∀ i : Fin (2*ℓ),
        (fun j => (poly u).eval (sites (i.castLE len) j)) = z i) ≤
        1 / ((Fintype.card K : ℝ)^s)^(2*ℓ))
    (count : M*(r+s).choose (s+1) < (Folded.indices s d r m).card)
    {ε p κ C c : ℝ} (ep : 0 < ε) (eh : ε ≤ 1) (hp : 0 < p) (ph : p ≤ 1)
    (hc : 1 ≤ C) (cp : 0 < c) (density : p*m*(Fintype.card K:ℝ)^s ≤ M)
    (cap : κ ≤ (Fintype.card K:ℝ)^s/2)
    (a : c*ℓ*log κ ≤ log (2*ℓ/ε)) (b : C*log (2*ℓ/ε)/p ≤ κ) :
    (ℓ:ℝ)^((s+1)^2) ≤ ((2/c+exp 2)*(s+1).factorial*2^s)^(s+1) *
      ((s:ℝ)+1)^s * ((m:ℝ)*(Fintype.card K)^s)^s :=
  Folded.barrier hs hl hr len blocks pack
    (Folded.symbols (fun u i j => (poly u).eval (sites i j)) len joint)
    count hp density cap (by positivity) (Folded.balance hl ep eh hp ph hc cp a b)

/-- Theorem 4(2), for every tuple of numerical invariants of a one-point
AG code. This stronger numerical formulation only needs its Hasse–Weil
point bound and the effective-divisor dimension estimate. -/
theorem curve_barrier {Q m g a ℓ R : ℝ} (f : Curve.Frame Q m g a ℓ R) :
    (m ≤ a → ℓ ≤ 2*R) ∧
    (a < m → 2*Q < m → ℓ^4*log (m*Q)^3 ≤ (108*R^3+23328*R^4)*(m*Q)) ∧
    (a < m → m ≤ 2*Q → ℓ^4*log (m*Q)^2 ≤ 18*R^2*(m*Q)) ∧
    ℓ^4 * log (m*Q)^2 ≤ (18*R^2+216*R^3+46720*R^4) * (m*Q) := by
  refine ⟨f.long_divisor,f.many_points,f.few_points,?_⟩
  have z := f.pos
  have l := f.width
  have m1 := f.length
  have q2 := f.field
  have two : 2 ≤ m*Q := by nlinarith
  have lp : 1/2 ≤ log (m*Q) := by linarith [log_le_log (by norm_num : (0:ℝ)<2) two, log_two_gt_d9]
  have mp : 0 < m*Q := by linarith
  rcases le_or_gt m a with huge | small
  · have e : log (m*Q)^2 ≤ 4*(m*Q) := by
      have y : log (m*Q) ≤ 2*exp (log (m*Q)/2) := by linarith [add_one_le_exp (log (m*Q)/2)]
      have w := pow_le_pow_left₀ (by linarith) y 2
      rw [mul_pow, ← exp_nat_mul,show ((2:ℕ):ℝ)*(log (m*Q)/2) = log (m*Q) by push_cast; ring,exp_log mp] at w
      exact w.trans_eq (by norm_num)
    refine (mul_le_mul (pow_le_pow_left₀ (by linarith) (f.long_divisor huge) 4)
      e (by positivity) (by positivity)).trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ mp.le
    nlinarith [show 0 ≤ R^3 by positivity]
  · rcases le_or_gt m (2*Q) with few | many
    · exact (f.few_points small few).trans (mul_le_mul_of_nonneg_right
        (by nlinarith [show 0 ≤ R^3 by positivity,show 0 ≤ R^4 by positivity]) mp.le)
    · calc
        _ ≤ 2*(ℓ^4*log (m*Q)^3) := by
          nlinarith [mul_le_mul_of_nonneg_left lp (by positivity : 0 ≤ ℓ^4*log (m*Q)^2)]
        _ ≤ 2*((108*R^3+23328*R^4)*(m*Q)) :=
          mul_le_mul_of_nonneg_left (f.many_points small many) (by norm_num)
        _ ≤ _ := by
          rw [← mul_assoc]
          apply mul_le_mul_of_nonneg_right _ mp.le
          nlinarith [show 0 ≤ R^4 by positivity]

/-- Theorem 4(3). Only the explicit small monotone DNFs need be excluded;
they are actual fan-in-two Boolean circuits by Ceiling.circuit. -/
theorem general_ceiling {V : Type} [Fintype V] {X Y : Law (Finset V)} {S q p κ ε C : ℝ}
    {P : Finset V → Prop} (large : 2 ≤ Fintype.card V)
    (mono : Monotone P) (yes : X.pr P = 1) (no : 3/4 ≤ Y.pr (fun x => ¬P x))
    (hq : ∀ v, X.pr (fun x => v ∈ x) ≤ q) (exclude : Ceiling.Excludes X Y S)
    (bias : 0 < p) (prob : p ≤ 1) (ep : 0 < ε) (c : 1 ≤ C)
    (decay : κ*q ≤ 1) (balance : C*log (1/ε)/p ≤ κ) (budget : S*ε ≤ 1) :
    S ≤ exp (√(8*Fintype.card V*log (Fintype.card V))) := by
  rcases le_or_gt 1 S with s | small
  · have h := Ceiling.ceiling mono yes no hq exclude s bias prob ep c decay balance budget
    have n : (2:ℝ) ≤ Fintype.card V := by exact_mod_cast large
    have e := log_le_log (by positivity : 0 < (Fintype.card V:ℝ)+1)
      (show (Fintype.card V:ℝ)+1 ≤ (Fintype.card V:ℝ)^2 by nlinarith)
    rw [log_pow,Nat.cast_ofNat] at e
    rw [← log_le_iff_le_exp (by linarith : 0 < S)]
    exact le_sqrt_of_sq_le (by nlinarith [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α := ℝ) (Fintype.card V))])
  · exact small.le.trans (one_le_exp (sqrt_nonneg _))

end Sudan
