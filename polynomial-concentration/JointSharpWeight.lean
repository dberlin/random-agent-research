module

public import JointSharpBinomial
public import JointSharpRadial

@[expose] public section
noncomputable section
namespace JointSharp
open Finset Layer JumpCharge TransportPin
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I] {N k : ℕ}

/-- The even Krawtchouk projection of the central slice, through `2⌊k/4⌋`. -/
def weight (N k : ℕ) (x : Cube I) : ℝ := ∑ r ∈ range (k/4+1),
  ((N.choose r:ℝ) / (2*N).choose (2*r)) * evenPart r x

theorem degree (N k : ℕ) : Poly univ k (weight (I := I) N k) := by
  unfold weight evenPart
  simp only [← mul_assoc]
  apply polySum
  intro r hr
  apply polyOfCoeff
  intro S hS
  have := mem_range.mp hr
  exact ((asDegree (sym_poly (univ : Finset I) (2*r))).scale
    ((N.choose r:ℝ) / (2*N).choose (2*r) * (-1:ℝ)^r)).vanish (by omega)

theorem parseval (hn : Fintype.card I = 2*N) (hk : k ≤ 2*N) :
    rmsSq (weight (I := I) N k) = mass N k := by
  let c (r : ℕ) := (N.choose r:ℝ) / (2*N).choose (2*r) * (-1:ℝ)^r
  have he (s r : ℕ) : (𝔼 x : Cube I, (c r * homogeneous I (2*r) x)*(c s * homogeneous I (2*s) x)) =
      if r = s then c r ^ 2 * (2*N).choose (2*r) else 0 := by
    simp only [mul_mul_mul_comm (c r) _ (c s),← mul_expect,orthog,hn]
    by_cases h : r = s
    · simp [h,sq]
    · simp [h,show 2*r ≠ 2*s by omega]
  have hw (x : Cube I) : weight N k x = ∑ r ∈ range (k/4+1), c r * homogeneous I (2*r) x := by
    simp only [weight,c,evenPart,mul_assoc]
  simp only [rmsSq,Real.norm_eq_abs,sq_abs,hw]
  conv_lhs => arg 2; ext x; rw [sq]
  simp only [sum_mul,mul_sum,expect_sum_comm,he]
  apply sum_congr rfl
  intro r hr
  rw [sum_eq_single_of_mem r hr,ite_eq_left rfl]
  · have := mem_range.mp hr
    have hp : (0:ℝ) < (2*N).choose (2*r) := by exact_mod_cast Nat.choose_pos (by omega : 2*r ≤ 2*N)
    unfold c
    rw [mul_pow,← pow_mul,mul_comm r 2,pow_mul,neg_sq,one_pow,one_pow,mul_one,term]
    field_simp
  intro s _ hne
  exact ite_eq_right hne

theorem mass_pos (hk : k ≤ 2*N) : 0 < mass N k := by
  linarith only [(mass_bounds hk).1,show 0 < Real.sqrt ((k:ℝ)+1) by positivity]

theorem nonzero (hn : Fintype.card I = 2*N) (hk : k ≤ 2*N) : weight (I := I) N k ≠ 0 := by
  intro h
  have hp := mass_pos hk
  rw [← parseval hn hk,h] at hp
  simp [rmsSq] at hp

theorem center (hn : Fintype.card I = 2*N) (hN : 0 < N) (hk : k ≤ 2*N)
    {x : Cube I} (hx : signs x = 0) : weight N k x = mass N k := by
  apply sum_congr rfl
  intro r hr
  have := mem_range.mp hr
  rw [(even_bounds hn hN x (by omega : 2*r ≤ N) (by simp [hx])).2.2 hx]
  unfold term; ring

theorem on_band (hn : Fintype.card I = 2*N) (hN : 0 < N) (hk : k ≤ 2*N)
    {x : Cube I} (hx : ((k:ℝ)+1)*signs x^2 ≤ N) : mass N k ≤ 2 * weight N k x := by
  rw [weight,mul_sum]
  apply sum_le_sum
  intro r hr
  have := mem_range.mp hr
  have h : 2*(r:ℝ) ≤ k+1 := by exact_mod_cast (by omega : 2*r ≤ k+1)
  have he := (even_bounds hn hN x (by omega : 2*r ≤ N)
    ((mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans hx)).1
  rw [mul_left_comm]
  exact le_trans (le_of_eq (by unfold term; ring)) (mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ (N.choose r:ℝ) / (2*N).choose (2*r)))

end JointSharp
#check JointSharp.degree
#check JointSharp.parseval
#check JointSharp.on_band
#print axioms JointSharp.degree
#print axioms JointSharp.parseval
#print axioms JointSharp.center
#print axioms JointSharp.on_band
