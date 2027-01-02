module

public import ExteriorIndices

@[expose] public section

/-! Two tilted inverse-power estimates for (L6) and (L9).
The upper bound is the quadratic interpolating at 0 and tangent at
`a = E[x²]/E[x]`. It uses the same third-derivative sign as the
Jensen bound on the secant slope and never divides by a moment mass. -/
noncomputable section
namespace SphericalCovering.ExteriorHigh.Weights.Jensen
open Real Finset ChartGaussian ChartGaussian.Dirichlet
open scoped Polynomial

variable {n : ℕ} {a c m p : ℝ}

def avg (hn : 0 < n) : Tensor n := law hn 1

theorem avg_eq (hn : 0 < n) (f : Fun n) : avg hn f = uniform f := by
  change uniform (fun z => (1:Fun n) z * f z) = _
  simp

theorem avg_mono (hn : 0 < n) {f g : Fun n}
    (h : ∀ z ∈ positiveCone n,total z = 1 → f z ≤ g z) : avg hn f ≤ avg hn g := by
  rw [avg_eq,avg_eq]
  exact mono hn h

theorem avg_congr (hn : 0 < n) {f g : Fun n}
    (h : ∀ z,total z = 1 → f z = g z) : avg hn f = avg hn g := by
  rw [avg_eq,avg_eq,uniform,uniform,angular_congr hn h]

@[simp] theorem avg_one (hn : 0 < n) : avg hn 1 = 1 := by
  rw [avg_eq];exact uniform_one hn

theorem tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hp : p ≤ 0) :
    x^p * (1+p*(y/x-1)) ≤ y^p := by
  rw [← le_div_iff₀' (Real.rpow_pos_of_pos hx p),← div_rpow hy.le hx.le,
    Real.rpow_def_of_pos (div_pos hy hx)]
  apply le_trans _ (Real.add_one_le_exp _)
  linarith only [mul_le_mul_of_nonpos_left (Real.log_le_sub_one_of_pos (div_pos hy hx)) hp]

private def jet (p c : ℝ) (j : ℕ) (x : ℝ) :=
  (∏ i ∈ range j, (p-(i:ℝ))*c)*(1+c*x)^(p-j)

private theorem jet_deriv (p : ℝ) (hc : 0 ≤ c) (j : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (jet p c j) (jet p c (j+1) x) x := by
  have hd : HasDerivAt (fun y : ℝ => 1+c*y) c x := by
    simpa using ((hasDerivAt_id' x).const_mul c).const_add 1
  have h : 0 < 1+c*x := by positivity
  unfold jet
  convert (hd.rpow_const (p := p-j) (.inl h.ne')).const_mul (∏ i ∈ range j,(p-i)*c) using 1
  rw [prod_range_succ,Nat.cast_succ,show p-((j:ℝ)+1) = p-j-1 by ring]
  ring

private lemma jet_sign (hp : p ≤ 0) (hc : 0 ≤ c) (x : ℝ) (hx : 0 ≤ x) : jet p c 3 x ≤ 0 := by
  have h₀ := mul_nonpos_of_nonpos_of_nonneg hp hc
  have h₁ := mul_nonpos_of_nonpos_of_nonneg (show p-1 ≤ 0 by linarith) hc
  have h₂ := mul_nonpos_of_nonpos_of_nonneg (show p-2 ≤ 0 by linarith) hc
  norm_num [jet,prod_range_succ]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg_of_nonpos_of_nonpos h₀ h₁) h₂) (by positivity)

/-- Jensen for the secant of the inverse power, with its affine
coefficient eliminated by the first two moments. -/
theorem secant_upper (hc : 0 ≤ c) (hp : p ≤ 0) (ha : 0 < a) :
    ∃ b d : ℝ, b+d*a = ((1+c*a)^p-1)/a ∧
      ∀ x : ℝ, 0 ≤ x → (1+c*x)^p ≤ 1+b*x+d*x^2 := by
  let q := ((1+c*a)^p-1)/a
  let d := (jet p c 1 a-q)/a
  let b := q-d*a
  let P : ℝ[X] := 1 + Polynomial.C b * Polynomial.X + Polynomial.C d * Polynomial.X^2
  have he : b+d*a = q := sub_add_cancel _ _
  refine ⟨b,d,he,fun x hx => ?_⟩
  have hdeg : P.natDegree ≤ 2 := by unfold P;compute_degree!
  have h₀ (z : ℝ) : jet p c 0 z = (1+c*z)^p := by simp [jet]
  have hP (z : ℝ) : P.eval z = 1+b*z+d*z^2 := by simp [P]
  rw [← h₀,← hP]
  apply hermite_upper ({a} : Finset ℝ) (by simpa) (jet p c)
    (fun j _ _ hy => jet_deriv p hc j hy) (by simpa using jet_sign hp hc) P (by simpa using hdeg)
    (by simp [hP,h₀]) _ _ hx
  · intro t ht
    obtain rfl := mem_singleton.mp ht
    rw [h₀,hP]
    have h : q*t = (1+c*t)^p-1 := div_mul_cancel₀ _ ha.ne'
    linarith only [congrArg (· * t) he,h]
  · intro t ht
    obtain rfl := mem_singleton.mp ht
    have hd : d*t = jet p c 1 t-q := div_mul_cancel₀ _ ha.ne'
    simp [P,Polynomial.derivative_mul,Polynomial.derivative_pow]
    linarith only [hd,he]

section Weighted
variable (hn : 0 < n) {w z y : Fun n}
    (hw : ∀ x ∈ positiveCone n,total x = 1 → 0 ≤ w x)
    (hz : ∀ x ∈ positiveCone n,total x = 1 → 0 ≤ z x)
    (hy : ∀ x ∈ positiveCone n,total x = 1 → y x = (1+c*z x)^p)
    (hc : 0 ≤ c) (hp : p ≤ 0)
include hw hz hy hc hp

theorem upper (ha : 0 < a) (hm : avg hn (w*z) = avg hn w*m)
    (hv : avg hn (w*z^2) = avg hn w*m*a) :
    avg hn (w*y) ≤ avg hn w * (1-(m/a)*(1-(1+c*a)^p)) := by
  obtain ⟨b,d,he,h⟩ := secant_upper hc hp ha
  have h₁ : avg hn (w*y) ≤ avg hn (w+b • (w*z)+d • (w*z^2)) := by
    apply avg_mono
    intro x hx ht
    simp only [ContinuousMap.add_apply,ContinuousMap.mul_apply,ContinuousMap.smul_apply,
      ContinuousMap.pow_apply,smul_eq_mul,hy x hx ht]
    linarith only [mul_le_mul_of_nonneg_left (h _ (hz x hx ht)) (hw x hx ht)]
  rw [map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hm,hv] at h₁
  refine h₁.trans_eq ?_
  rw [show b = ((1+c*a)^p-1)/a-d*a by linarith only [he]]
  ring

theorem lower (hm₀ : 0 ≤ m) (hm : avg hn (w*z) = avg hn w*m) :
    avg hn w * (1+c*m)^p ≤ avg hn (w*y) := by
  let b := (1+c*m)^p*p*c/(1+c*m)
  have h₀ : 0 < 1+c*m := by positivity
  have h₁ : avg hn (((1+c*m)^p-b*m) • w+b • (w*z)) ≤ avg hn (w*y) := by
    apply avg_mono
    intro x hx ht
    simp only [ContinuousMap.add_apply,ContinuousMap.mul_apply,ContinuousMap.smul_apply,
      smul_eq_mul,hy x hx ht]
    have h₂ : 0 < 1+c*z x := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hc (hz x hx ht))
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (tangent h₀ h₂ hp) (hw x hx ht))
    unfold b
    field_simp;ring
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hm] at h₁
  exact le_trans (by apply le_of_eq;ring) h₁

end Weighted
end SphericalCovering.ExteriorHigh.Weights.Jensen
