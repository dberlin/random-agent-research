module

public import ExteriorCertified

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone
open Real SignedTangent ConeTransfer

/-- Lower bound for the scaled price, lower bound for the weight, and
upper bound for the squared auxiliary numerator. No division by the
transverse displacement is needed, even on the diagonal. -/
structure Factors (s : Strip) (M N R d P J p A W B : ℝ) : Prop where
  price : d^2*A ≤ M*P
  weight : W ≤ M*(1+s.b.ap*p)
  aux : (M*J)^2 ≤ d^2*B^2
  nonneg : 0 ≤ A
  positive : 0 ≤ W
  first : (R*N)^2 ≤ s.b.av*A*W
  second : B^2 ≤ s.b.aj*A*W

theorem Factors.transfer {s : Strip} {M N R d P J p A W B : ℝ}
    (h : Factors s M N R d P J p A W B) (hm : 0 < M) :
    0 ≤ P ∧ (R*d*(N/M))^2 ≤ s.b.av*(1+s.b.ap*p)*P ∧ J^2 ≤ s.b.aj*(1+s.b.ap*p)*P := by
  have hP := mul_nonneg (sq_nonneg d) h.nonneg
  have h₀ := le_trans hP h.price
  have main (c : ℝ) (hc : 0 ≤ c) :
      d^2*(c*A*W) ≤ c*(1+s.b.ap*p)*P*M^2 := by
    calc
      _ = c*((d^2*A)*W) := by ring
      _ ≤ c*(M*P*(M*(1+s.b.ap*p))) := mul_le_mul_of_nonneg_left
        (mul_le_mul h.price h.weight h.positive h₀) hc
      _ = _ := by ring
  refine ⟨nonneg_of_mul_nonneg_right h₀ hm,?_,?_⟩
  · apply le_of_mul_le_mul_right _ (pow_pos hm 2)
    calc
      _ = d^2*(R*N)^2 := by field_simp
      _ ≤ d^2*(s.b.av*A*W) := mul_le_mul_of_nonneg_left h.first (sq_nonneg d)
      _ ≤ _ := main _ (by cases s <;> norm_num [Strip.b])
  · apply le_of_mul_le_mul_right _ (pow_pos hm 2)
    calc
      _ = (M*J)^2 := by ring
      _ ≤ d^2*B^2 := h.aux
      _ ≤ d^2*(s.b.aj*A*W) := mul_le_mul_of_nonneg_left h.second (sq_nonneg d)
      _ ≤ _ := main _ (by cases s <;> norm_num [Strip.b])

/-- The reversed projection test used to discard infeasible boxes on the
second and third strips. Derived from the forward projection inequality. -/
theorem reversed {n K T x : ℝ} (hn : 0 < n) (hk : 0 < K) (hK : K ≤ n)
    (ht : 0 ≤ T) (hx : x^2 < n) (h : T ≤ √K*x/n + √((1-K/n)*(1-x^2/n)))
    (hlt : x < √K*T) : (√K*T-x)^2/n ≤ (1-K/n)*(1-T^2) := by
  have hr := Real.sq_sqrt hk.le
  have hc : √K*x ≤ n*T := by
    calc
      _ ≤ √K*(√K*T) := mul_le_mul_of_nonneg_left hlt.le (sqrt_nonneg _)
      _ = K*T := by rw [← mul_assoc,← sq,hr]
      _ ≤ _ := mul_le_mul_of_nonneg_right hK ht
  have ha : 0 ≤ T-√K*x/n := sub_nonneg.mpr ((div_le_iff₀ hn).mpr (by rwa [mul_comm T]))
  have hb : 0 ≤ (1-K/n)*(1-x^2/n) := mul_nonneg
    (sub_nonneg.mpr ((div_le_one hn).mpr hK)) (sub_nonneg.mpr ((div_le_one hn).mpr hx.le))
  have hh := pow_le_pow_left₀ ha (sub_le_iff_le_add'.mpr h) 2
  rw [Real.sq_sqrt hb] at hh
  have he : (√K*T-x)^2/n - (1-K/n)*(1-T^2) =
      (T-√K*x/n)^2 - (1-K/n)*(1-x^2/n) := by
    field_simp
    ring_nf
    rw [hr]
    ring
  exact sub_nonpos.mp (he.trans_le (sub_nonpos.mpr hh))

end SphericalCovering.AngularLoss.Exterior.C16.Cone
