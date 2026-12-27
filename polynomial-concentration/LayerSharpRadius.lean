module

public import LayerLocalization
public import LayerSharpAtom

@[expose] public section
noncomputable section
namespace Layer
open Finset JumpCharge
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I] {m d j n : ℕ}

def radiusCost (d j : ℕ) : ℝ := 40000^d * 2^j * j.factorial * 128^(d-j)

theorem radius_rate (hj : j ≤ d) (hm : 0 < m) (hn : 2*d ≤ n) {z : ℝ}
    (hz : (m:ℝ)*n ≤ 128*z^2) :
    (m:ℝ)^(2*d-j) * (Real.sqrt (40000*n/(m:ℝ))^d)^2 ≤
      radiusCost d j * ((n.choose j:ℝ) * (z^2)^(d-j)) := by
  have he : (m:ℝ)^(2*d-j) * (Real.sqrt (40000*n/(m:ℝ))^d)^2 =
      40000^d * (n:ℝ)^j * ((m:ℝ)*n)^(d-j) := by
    rw [← pow_mul,Nat.mul_comm d 2,pow_mul,Real.sq_sqrt (by positivity),div_pow,
      show 2*d-j=d+(d-j) by omega,pow_add,mul_pow,mul_pow]
    rw [show (n:ℝ)^d=(n:ℝ)^j*(n:ℝ)^(d-j) by rw [← pow_add,Nat.add_sub_of_le hj]]
    field_simp
  rw [he]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (choose_lower (by omega : 2*j ≤ n)) (by positivity))
    (pow_le_pow_left₀ (by positivity) hz (d-j)) (by positivity) (by positivity)).trans_eq ?_
  rw [mul_pow 128]; unfold radiusCost; ring

private theorem prob_localized (hm : 0 < m) (hn : 0 < Fintype.card I) (d : ℕ) (y : Cube I)
    (hb : 0 < base (4*m) y) (hs : (m:ℝ) * spread (4*m) y ≤ 20000 * Fintype.card I * base (4*m) y) :
    1/2 ≤ prob (shiftedPower (signs y) d) (Real.sqrt (40000 * Fintype.card I / (m:ℝ))^d)
      (fun x => kernel (4*m) x y) := by
  let n : ℝ := Fintype.card I
  have hn' : 0 < n := by unfold n; positivity
  let a := Real.sqrt (40000 * n / (m:ℝ))
  let b := ball (shiftedPower (I := I) (signs y) d) (a^d)
  let w (x) := (kernel (4*m) x y)^2
  have he (x) : 40000*n*w x ≤ 40000*n*(w x*b x) + (m:ℝ)*((signs y-signs x)*kernel (4*m) x y)^2 := by
    by_cases hx : |signs y - signs x| ≤ a
    · have hh : b x = 1 := by
        apply ite_eq_left
        rw [shiftedPower,Real.norm_eq_abs,abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) hx _
      rw [hh,mul_one]; exact le_add_of_nonneg_right (by positivity)
    have h₁ : a ^ 2 ≤ |signs y - signs x| ^ 2 :=
      (sq_le_sq₀ (Real.sqrt_nonneg _) (abs_nonneg _)).mpr (lt_of_not_ge hx).le
    unfold a at h₁
    rw [Real.sq_sqrt (by positivity),sq_abs] at h₁
    have h₂ := (div_le_iff₀ (by positivity : 0 < (m:ℝ))).mp h₁
    refine le_add_of_nonneg_of_le (mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (ball_nn ..))) ?_
    unfold w
    rw [mul_pow]
    linarith only [mul_le_mul_of_nonneg_right h₂ (sq_nonneg (kernel (4*m) x y))]
  have ht := expect_le_expect (s := univ) fun x _ => he x
  simp only [expect_add_distrib,← mul_expect] at ht
  have hq : rmsSq (fun x => kernel (4*m) x y) = base (4*m) y := by simp [rmsSq,base]
  rw [prob,hq,le_div_iff₀ hb]
  simp only [numerator,Real.norm_eq_abs,sq_abs]
  change (1:ℝ)/2 * base (4*m) y ≤ 𝔼 x, w x * b x
  apply le_of_mul_le_mul_left _ hn'
  change (m:ℝ)*spread (4*m) y ≤ 20000*n*base (4*m) y at hs
  change 40000*n*base (4*m) y ≤ 40000*n*(𝔼 x, w x * b x) + m*spread (4*m) y at ht
  linarith only [ht,hs]

/-- Finite witnesses at arbitrarily large dimension. With degree `4m` the
    mass is at least one half, the influence term tends to zero with `n`, and
    `(h/R_j)^(1/d)` costs at most a constant times `m^(-1+j/(2d))`. -/
theorem sharp_radius (hj : j ≤ d) (hm : 0 < m) (hn : 8*m ≤ n) (hn' : 2*d ≤ n)
    [NeZero n] : ∃ (P W : Cube (Fin n) → ℝ) (h : ℝ),
    Poly univ d P ∧ Poly univ (4*m) W ∧ W ≠ 0 ∧ 0 < h ∧ 0 < tail P j d ∧ 1/2 ≤ prob P h W ∧
    (n:ℝ)*b P j ^ 2 ≤ d*tail P j d ^ 2 ∧
    (m:ℝ)^(2*d-j)*h^2 ≤ radiusCost d j * tail P j d ^ 2 := by
  have hn₀ : 0 < n := by omega
  have hc : 8*m ≤ Fintype.card (Fin n) := by simpa using hn
  obtain ⟨y,hz,hb,hs⟩ := localized hm hc
  let P := shiftedPower (I := Fin n) (signs y) d
  let W := fun x => kernel (4*m) x y
  let h := Real.sqrt (40000 * n / (m:ℝ))^d
  have h₁ : (n.choose j:ℝ) * ((signs y)^2)^(d-j) ≤ tail P j d ^ 2 := by
    simpa only [Fintype.card_fin] using power_lower (Fin n) (signs y) hj
  have h₂ : (n:ℝ)*b P j ^ 2 ≤ d*tail P j d ^ 2 := by
    simpa only [Fintype.card_fin] using power_influence (Fin n) (signs y) d j
  have h₃ : 1/2 ≤ prob P h W := by
    simpa only [Fintype.card_fin] using prob_localized hm (by omega : 0 < Fintype.card (Fin n)) d y hb hs
  rw [Fintype.card_fin] at hz
  have hp : 0 < (signs y)^2 := by nlinarith [show (0:ℝ) < m*n by positivity]
  have hp' : (0:ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos (by omega : j ≤ n)
  have hR : 0 < tail P j d := by
    have ht : 0 < tail P j d ^ 2 := lt_of_lt_of_le (by positivity) h₁
    nlinarith [show 0 ≤ tail P j d from Real.sqrt_nonneg _]
  refine ⟨P,W,h,power_poly ..,kernel_poly ..,?_,by unfold h; positivity,hR,h₃,h₂,
    (radius_rate hj hm hn' hz).trans (mul_le_mul_of_nonneg_left h₁ (by unfold radiusCost; positivity))⟩
  intro hw
  rw [hw] at h₃
  norm_num [prob,rmsSq] at h₃

end Layer
#check Layer.sharp_radius
#print axioms Layer.sharp_radius
