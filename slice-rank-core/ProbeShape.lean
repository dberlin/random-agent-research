module

public import ProbeBasis
public import Mathlib.Tactic.Ring

@[expose] public section
namespace SliceCore.Block

/-- The arm perpendicular to the third axis, with one-based coordinates. -/
def inArm (q X Y Z : ℕ) : Prop :=
  27 * (X + Y + Z - (2*q+1))^2 ≤ 8 * (q+1-X-Y)^3

private theorem arm_product {H U W S : ℕ}
    (budget : 2*H + U^2 ≤ 2*S) (cost : W ≤ H*U) : 27*W^2 ≤ 8*S^3 := by
  have am (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 27*a^2*b ≤ (2*a+b)^3 := by
    have pos := mul_nonneg (sq_nonneg (a-b)) (show 0 ≤ 8*a+b by omega)
    nlinarith
  calc
    _ ≤ 27*(H*U)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cost _)
    _ = 27*H^2*U^2 := by ring
    _ ≤ (2*H+U^2)^3 := by
      exact_mod_cast am H (↑(U^2 : ℕ)) (by omega) (by omega)
    _ ≤ (2*S)^3 := Nat.pow_le_pow_left budget _
    _ = _ := by ring

/-- Count on the actual pivot fibre times the first z levels, not the
whole low square. This absorbs the error of the crossing generators. -/
theorem fibre_height {Q d h g z r j : ℕ} (budget : d+h+g ≤ Q) (high : Q < z)
    (pos : 0 < j) (rect : j*z ≤ d*z+h*j+g) (charge : z ≤ h*r+g) :
    j ≤ Q ∧ z ≤ j+r*(Q-j) := by
  have zp : 0 < z := by omega
  have rp : 1 ≤ r := by
    by_contra! e
    rw [show r = 0 by omega, Nat.mul_zero] at charge
    omega
  have cap : j ≤ Q := by
    by_contra! big
    have hz := Nat.mul_le_mul_right z budget
    have hg := Nat.le_mul_of_pos_right g zp
    have hh := Nat.mul_le_mul_left h high.le
    have gap := Nat.mul_le_mul_right (j-Q) (show h+1 ≤ z by omega)
    have hj := Nat.sub_add_cancel big.le
    have h1 := congrArg (· * z) hj
    have h2 := congrArg (h * ·) hj
    nlinarith
  refine ⟨cap,?_⟩
  let H := Q-j
  have sum : j+H = Q := Nat.add_sub_of_le cap
  let k := z-j
  have eq : j+k = z := Nat.add_sub_of_le (by omega)
  have pay : h*k+g*k ≤ H*z := by
    have hb := Nat.mul_le_mul_right z budget
    have h1 := Nat.le_mul_of_pos_right g pos
    have h2 := congrArg (· * z) sum
    have h3 := congrArg (h * ·) eq
    have h4 := congrArg (g * ·) eq
    nlinarith
  have hg : g*k ≤ r*(g*k) := Nat.le_mul_of_pos_left _ rp
  have kk : k ≤ r*H := by
    apply Nat.le_of_mul_le_mul_right _ zp
    calc
      _ ≤ (h*r+g)*k := by rw [Nat.mul_comm k]; exact Nat.mul_le_mul_right k charge
      _ ≤ r*(h*k+g*k) := by nlinarith
      _ ≤ r*(H*z) := Nat.mul_le_mul_left _ pay
      _ = _ := by ring
  change z ≤ j+r*H
  omega

/-- `a,b,c` pay for singleton quotients; `d,h,g` count the local pair,
crossing pairs and full terms, including the target. The quotient indices
are ordered with `z` largest. Restoring pivots can only lower raw indices. -/
theorem probe_shape {q a b c d h g x y z X Y Z r j : ℕ}
    (sum : a+b+c+d+h+g ≤ q) (lo : 2 ≤ x+y)
    (hx : X ≤ a+x) (hy : Y ≤ b+y) (hZ : Z ≤ c+z)
    (low : z ≤ q → x+y ≤ d+h+g+1)
    (rect : q < z → j*z ≤ d*z+h*j+g)
    (rank : q < z → 2*(x+y-1)+(r-2)^2 ≤ 2*j)
    (charge : q < z → z ≤ h*r+g) : inArm q X Y Z := by
  unfold inArm
  by_cases small : X+Y+Z ≤ 2*q+1
  · rw [Nat.sub_eq_zero_of_le small]; simp
  have high : q < z := by by_contra! he; have := low he; omega
  have rr := rank high
  have jp : 0 < j := by omega
  obtain ⟨cap,height⟩ := fibre_height (Q := d+h+g) (by omega) (by omega) jp (rect high) (charge high)
  apply arm_product (H := d+h+g-j) (U := r-2)
  · omega
  · have := Nat.mul_le_mul_right (d+h+g-j) (show r ≤ r-2+2 by omega)
    rw [Nat.add_mul,Nat.mul_comm (r-2)] at this
    omega

#check fibre_height
#print axioms fibre_height
#check probe_shape
#print axioms probe_shape
end SliceCore.Block
