module

public import ExteriorPlaneWeighted
public import ExteriorConeContractNorm

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Contraction
open Finset Polynomial Ops
open Set (Icc)

/-- Evaluate the fast Laurent coordinate and remove its center. The slow
coordinate indexes ordinary, nonnegative Chebyshev modes. -/
def row (p : Plane) (u : ℂ) (center k : ℕ) : ℂ :=
  (∑ j ∈ range 53, ((p.coeff k).coeff j:ℂ)*u^j) / u^center

def spatial (p : Plane) (u : ℂ) (center : ℕ) (z : ℝ) : ℝ :=
  chebSum 36 (fun k => (row p u center k).re) z

variable {p q : Plane} {u : ℂ} {F a x : ℝ}

private lemma product_coeff (hp : Plane.Box p 23 1) (q : Plane) (k : ℕ) :
    (p*q).coeff k = p.coeff 0 * q.coeff k := by
  conv_lhs => rw [eq_C_of_natDegree_le_zero (Nat.le_of_lt_succ hp.hy),coeff_C_mul]

/-- The field is constant in the slow variable. Its 23 phase slots and the
moment's 31 slots therefore fit exactly in the 53-slot product stride. -/
lemma product_box (hp : Plane.Box p 23 1) (hq : Plane.Box q 31 36) : Plane.Box (p*q) 53 36 := by
  refine ⟨natDegree_mul_le.trans_lt ?_,fun k hk => ?_⟩
  · have := hp.hy
    have := hq.hy
    omega
  rw [product_coeff hp]
  apply natDegree_mul_le.trans_lt
  have := hp.hx 0 (by decide)
  have := hq.hx k hk
  omega

private lemma row_eval {m r : ℕ} (hp : Plane.Box p m r) (hm : m ≤ 53) (u : ℂ) (center k : ℕ) :
    row p u center k = eval₂RingHom (Int.castRingHom ℂ) u (p.coeff k) / u^center := by
  have hd : (p.coeff k).natDegree < 53 := by
    by_cases hk : k < r
    · exact (hp.hx k hk).trans_le hm
    rw [coeff_eq_zero_of_natDegree_lt (hp.hy.trans_le (le_of_not_gt hk)),natDegree_zero]
    decide
  unfold row
  change _ = (p.coeff k).eval₂ (Int.castRingHom ℂ) u / u^center
  rw [eval₂_eq_sum]
  exact congrArg (· / u^center) ((p.coeff k).sum_over_range'
    (f := fun j b => (b:ℂ)*u^j) (fun _ => by simp) 53 hd).symm

lemma row_mul (hp : Plane.Box p 23 1) (hq : Plane.Box q 31 36) (u : ℂ) (k : ℕ) :
    row (p*q) u 26 k = row p u 11 0 * row q u 15 k := by
  rw [row_eval (product_box hp hq) le_rfl,row_eval hp (by decide),row_eval hq (by decide),
    product_coeff hp,map_mul,div_mul_div_comm,← pow_add]

/-- Only the field factor must be real; the moment can have arbitrary phase. -/
lemma spatial_mul (hp : Plane.Box p 23 1) (hq : Plane.Box q 31 36)
    (hf : row p u 11 0 = (F:ℂ)) (z : ℝ) :
    spatial (p*q) u 26 z = F * spatial q u 15 z := by
  simp only [spatial,chebSum,row_mul hp hq,hf,Complex.re_ofReal_mul,mul_sum,mul_assoc]

lemma row_add (p q : Plane) (u : ℂ) (center k : ℕ) :
    row (p+q) u center k = row p u center k + row q u center k := by
  simp only [row,coeff_add,Int.cast_add,add_mul,sum_add_distrib,add_div]

lemma row_sub (p q : Plane) (u : ℂ) (center k : ℕ) :
    row (p-q) u center k = row p u center k - row q u center k := by
  simp only [row,coeff_sub,Int.cast_sub,sub_mul,sum_sub_distrib,sub_div]

lemma row_scale (b : ℤ) (p : Plane) (u : ℂ) (center k : ℕ) :
    row ((b:Plane)*p) u center k = (b:ℂ) * row p u center k := by
  simp only [row,coeff_intCast_mul,Int.cast_id,Int.cast_mul,mul_assoc,← mul_sum,mul_div_assoc]

lemma spatial_add (p q : Plane) (u : ℂ) (center : ℕ) (z : ℝ) :
    spatial (p+q) u center z = spatial p u center z + spatial q u center z := by
  simp only [spatial,chebSum,row_add,Complex.add_re,add_mul,sum_add_distrib]

lemma spatial_sub (p q : Plane) (u : ℂ) (center : ℕ) (z : ℝ) :
    spatial (p-q) u center z = spatial p u center z - spatial q u center z := by
  simp only [spatial,chebSum,row_sub,Complex.sub_re,sub_mul,sum_sub_distrib]

lemma spatial_scale (b : ℤ) (p : Plane) (u : ℂ) (center : ℕ) (z : ℝ) :
    spatial ((b:Plane)*p) u center z = (b:ℝ) * spatial p u center z := by
  simp only [spatial,chebSum,row_scale,← Complex.ofReal_intCast,Complex.re_ofReal_mul,mul_sum,mul_assoc]

lemma spatial_differentiable (p : Plane) (u : ℂ) (center : ℕ) :
    Differentiable ℝ (spatial p u center) := chebSum_differentiable _ _

lemma weight_le_last (order k : ℕ) (hk : k < 36) : weight order k ≤ weight order 35 := by
  have h := Nat.pow_le_pow_left (show k ≤ 35 by omega) 2
  match order with
  | 0 => exact le_rfl
  | 1 =>
    exact max_le_max le_rfl (Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left 4 h) _))
  | _+2 =>
    exact max_le_max le_rfl (Nat.div_le_div_right (Nat.add_le_add_right
      (Nat.mul_le_mul (Nat.mul_le_mul_left 8 h) (Nat.sub_le_sub_right h 1)) _))

/-- A single packed residual controls the value, first divided difference,
or second divided difference without expanding the Laurent phase. -/
theorem atOrder_spatial_le {w : ℕ} {d : Data 53 w} (hd : Models d p) (hb : Plane.Box p 53 36)
    (hu : ‖u‖ = 1) (center order : ℕ) (ha : a ∈ Icc (-2.25:ℝ) 3.25)
    (hx : x ∈ Icc (-2.25:ℝ) 3.25) (hne : x ≠ a) :
    |atOrder order a x (spatial p u center)| ≤ (d.weightedCharge 36 (weight order 35) (weight order):ℝ) :=
  (atOrder_chebSum_le (n := 36) (c := fun k => (row p u center k).re)
    (E := fun k => |(row p u center k).re|) order ha hx hne (fun _ _ => le_rfl)).trans
      (hd.weighted_bound hb (weight_le_last order) hu center)

end SphericalCovering.AngularLoss.Exterior.C16.Cone.Contraction
