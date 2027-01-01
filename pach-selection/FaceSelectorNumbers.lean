module

public import PachFacetAverage

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights.Four

/-- Coefficients for the two extension steps. The argument is the number of
facets, not the dimension. -/
def pair (v : ℝ) := 400 * v / (147 * v - 1388)
def triple (v : ℝ) := (253 * v - 212) * v / ((147 * v - 1388) * (v - 3))
def last (v : ℝ) := 0.265 * pair v

def cap (s : ℝ) := 8.7348 * s
def reserve (s : ℝ) := 1 - cap s - 1/36

theorem coeffs {v : ℝ} (hv : 26 ≤ v) :
    1 ≤ pair v ∧ 0 ≤ triple v ∧ 0 ≤ last v := by
  have h : 0 < 147 * v - 1388 := by linarith
  have hp : 1 ≤ pair v := (le_div_iff₀ h).mpr (by linarith)
  refine ⟨hp, div_nonneg (mul_nonneg (by linarith) (by linarith))
    (mul_pos h (show 0 < v - 3 by linarith)).le, ?_⟩
  unfold last
  linarith

theorem balance {v : ℝ} (hv : 26 ≤ v) :
    (pair v - triple v - 1) * (1 - 2 * (1/v)) =
      (2*(1+pair v) - triple v) * (1/v) ∧
    (triple v - last v - 1) * (1 - 3 * (1/v)) =
      (3+4*pair v-last v) * (1/v) := by
  have h : 0 < 147 * v - 1388 := by linarith
  have ht : 0 < v - 3 := by linarith
  have hp : 0 < v := by linarith
  unfold last pair triple
  generalize hd : 147*v-1388 = d at h ⊢
  generalize hw : v-3 = w at ht ⊢
  constructor <;> field_simp <;> subst w d <;> ring

/-- The discriminants are polynomials with positive coefficients after
clearing denominators and translating the origin to 26 facets. -/
theorem margins {v : ℝ} (hv : 26 ≤ v) :
    0.46 * (0.111 + 1)^2 < 4 * (2*pair v - triple v) * (1 + 1/(v-1)) *
      (0.111*(1 - 2*(1/v)) - 2*(1/v)) ∧
    0.46 * (0.355 + 2)^2 < 4 * (pair v + pair v/3 + triple v - last v) *
      (1 + 1/(v-1)) * (0.355*(1 - 3*(1/v)) - 6*(1/v)) := by
  obtain ⟨x,hx,rfl⟩ := exists_nonneg_add_of_le hv
  have h : 0 < 147 * (26+x) - 1388 := by linarith
  have ht : 0 < 26+x - 3 := by linarith
  have hs : 0 < 26+x - 1 := by linarith
  unfold last pair triple
  generalize hd : 147*(26+x)-1388 = d at h ⊢
  generalize hw : 26+x-3 = w at ht ⊢
  generalize hu : 26+x-1 = u at hs ⊢
  constructor <;> rw [← sub_pos] <;> field_simp <;> subst d w u <;> ring_nf <;> positivity

theorem budget_discriminant {v : ℝ} (hv : 26 ≤ v) :
    let s := 1/(v-1)
    let a := pair v
    let C := reserve s
    (1-s-2*a*s-3*C/8+3*a*(1+s)/8-0.46)^2 < 15*C*a*(1+s)/16 := by
  obtain ⟨x,hx,rfl⟩ := exists_nonneg_add_of_le hv
  have h : 0 < 147 * (26+x) - 1388 := by linarith
  have hs : 0 < 26+x - 1 := by linarith
  dsimp only [reserve, cap, pair]
  generalize hd : 147*(26+x)-1388 = d at h ⊢
  generalize hu : 26+x-1 = u at hs ⊢
  rw [← sub_pos]
  field_simp
  subst d u
  ring_nf
  positivity

/-- Apply the discriminant without introducing a square root. -/
theorem pair_budget {s a r x : ℝ} (hs : 0 < s) (hs' : s ≤ 0.04) (ha : 1 ≤ a)
    (hx : x ≤ 1/4) (hr : r ≤ 2/5)
    (h : x*(1-r) + 5/3*r*(1-x) ≤ (cap s+1/36)*(1-r))
    (hd : (1-s-2*a*s-3*reserve s/8+3*a*(1+s)/8-0.46)^2 <
      15*reserve s*a*(1+s)/16) :
    x - s + a*((1+s)*r-2*s) < 0.46 := by
  let u := 1-8*r/3
  let C := reserve s
  let A := 3*a*(1+s)/8
  let B := 1-s-2*a*s-3*C/8+A-0.46
  have hC : 0 < C := by unfold C reserve cap; linarith
  have h₁ : C*(1-r) ≤ (1-x)*u := by unfold C reserve u; linarith only [h]
  have hu : 0 < u := pos_of_mul_pos_right
    ((mul_pos hC (show 0 < 1-r by linarith)).trans_le h₁) (by linarith)
  have hA : 0 < A := by
    have : 0 < a := by linarith
    unfold A
    positivity
  have h₂ : B^2 < 4*A*(5*C/8) := by unfold B A C; linarith only [hd]
  have h₃ : 0 < A*u^2-B*u+5*C/8 := by
    apply pos_of_mul_pos_right _ (show 0 ≤ 4*A by positivity)
    linarith only [h₂, sq_nonneg (2*A*u-B)]
  apply lt_of_mul_lt_mul_right _ hu.le
  unfold B A u at h₃
  unfold u at h₁ ⊢
  linarith only [h₁,h₃]

/-- Clearance after multiplying the sampled-pair inequality by `(1-r)^2`. -/
theorem sampled_budget {s p q x : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hp' : p ≤ 1/5)
    (hq' : q ≤ 1/5) (hx : x ≤ 1/4)
    (h : x*(1-(p+q))^2 + 2*(p+q)*(1-x)*(1-(p+q)) - (p^2+q^2-2*p*q*x) ≤
      cap s*(1-(p+q))^2) :
    x*(1-(p+q)) + 5/3*(p+q)*(1-x) ≤ (cap s+1/36)*(1-(p+q)) := by
  have h₁ : p^2+q^2 ≤ (p+q)/5 := by nlinarith
  have h₂ : (p-q)^2 ≤ 1/25 := by
    linarith only [mul_nonneg (show 0 ≤ 1/5-(p-q) by linarith)
      (show 0 ≤ 1/5+(p-q) by linarith)]
  have h₃ : x*(p-q)^2 ≤ 1/100 :=
    (mul_le_mul_of_nonneg_right hx (sq_nonneg _)).trans (by linarith)
  have h₄ : p^2+q^2-2*p*q*x ≤ (p+q)*(1-x)*(1-(p+q))/3 + (1-(p+q))^2/36 := by
    have hden : 3/5 ≤ 1-(p+q) := by linarith
    have hx' : 0 ≤ 1-x := by linarith
    linarith only [h₃, mul_le_mul_of_nonneg_right h₁ hx',
      mul_le_mul_of_nonneg_left hden (mul_nonneg (add_nonneg hp hq) hx'),
      mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 3/5) hden]
  apply le_of_mul_le_mul_right _ (show 0 < 1-(p+q) by linarith)
  linarith only [h,h₄]

end PachSelection.FacetWeights.Four
