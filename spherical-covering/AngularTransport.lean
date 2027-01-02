module

public import AngularTaylor

@[expose] public section

namespace SphericalCovering.AngularLoss

open Module MeasureTheory

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {B : Basis (Fin n) ℝ E} {r K c : ℝ} {R : Band}

/-- The three scalar fields on the regular diagonal. `f` is shifted by
`-1 + eps` and `j` has its regular expectation subtracted. -/
structure DiagonalFields (n : ℕ) (K c : ℝ) where
  f : ℝ → ℝ
  f' : ℝ → ℝ
  g : ℝ → ℝ
  j : ℝ → ℝ
  mf : Measurable f
  mf' : Measurable f'
  mg : Measurable g
  mj : Measurable j
  bf : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f t ∧ f t ≤ 2*eps
  bf' : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f' t| ≤ eps
  bg : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g t| ≤ eps
  bj : ∀ t ∈ Set.Icc (0 : ℝ) 1, |j t + c| ≤ eps
  lf : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |f x - f y| ≤ eps * |x-y|
  lg : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |g x - g y| ≤ eps * |x-y|
  lj : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |j x - j y| ≤ eps * |x-y|
  lower : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
    f t + f' t * (s-t) - eps/2 * (s-t)^2 ≤ f s
  centered : let d := regularD n K
             let a := regularA n K
             let τ := density (gram (0 : Operator (Fin n)) d a) K
             ∀ i : Fin n, (∫ w, exitField 0 d a K j w i * τ w ∂orthant (Fin n)) = 0

namespace DiagonalFields

variable (φ : DiagonalFields n K c)

def jMean (B : Basis (Fin n) ℝ E) (i : Fin n) : ℝ :=
  let d := regularD n K
  let a := regularA n K
  let D := chamberDeformation B d a
  ∫ w, exitField D d a K φ.j w i * density (gram D d a) K w ∂orthant (Fin n)

def loss (B : Basis (Fin n) ℝ E) : ℝ :=
  let d := regularD n K
  let a := regularA n K
  let D := chamberDeformation B d a
  let ρ := density (gram D d a) K
  let τ := density (gram (0 : Operator (Fin n)) d a) K
  ((∫ w, (∑ i, exitField D d a K φ.f w i)*ρ w ∂orthant (Fin n)) -
    ∫ w, (∑ i, exitField 0 d a K φ.f w i)*τ w ∂orthant (Fin n)) +
    ∫ w, (∑ i, exitField D d a K φ.g w i * D (angularW D d a K w) i)*ρ w ∂orthant (Fin n)

/-- The small- and large-energy branches use the same fields and the same
orthant law. No inequality between their expectations is supplied. -/
theorem transport (hr : R.Covers n K) (hs : SignedCondition B r)
    (hK : K = n * Real.cos r ^ 2) (hu : ∀ i, ‖B i‖ = 1) (hc : |c| ≤ eps) :
    let d := regularD n K
    let a := regularA n K
    let D := chamberDeformation B d a
    let q := Real.sqrt (energy (gram D d a) K D)
    Transport n K d (radialScale n) q (∑ i, D 1 i) (φ.loss B)
      (∑ i, φ.jMean B i ^ 2) (if q ≤ 1/5 then etaMax else 0) := by
  intro d a D q
  have hj := chamber_j_mean hr hs hK hu φ.mj φ.lj φ.bj hc φ.centered
  have hg := chamber_g_mean hr hs hK hu φ.mg φ.lg φ.bg
  have hf := chamber_f_mean hr hs hK hu φ.mf φ.lf φ.bf φ.mf' φ.bf' φ.lower
  dsimp only at hj hg hf
  unfold Transport
  split_ifs with h
  · rw [ite_eq_left h] at hj hg hf
    refine ⟨rfl, ?_, hj⟩
    obtain ⟨hn, _, _, hd, _, _, he⟩ := hr.bounds
    have hd' : 0 < d := by unfold d; linarith
    have hn' : 0 < (n : ℝ) := by linarith
    have hU : 0 ≤ ∑ i, D 1 i := by
      simpa using signed_shift (chamber_signed hs hK d a) hd'.le
        (by rwa [Fintype.card_fin]) (by simpa using hn') 1 1
    have hsq : 1 ≤ Real.sqrt (1+2/(n:ℝ)) := by
      simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ 1+2/(n:ℝ) by
        exact le_add_of_nonneg_right (by positivity))
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (le_mul_of_one_le_right hn'.le hsq) hd'.le)
      (show 0 ≤ eps by norm_num [eps])) hU
    dsimp only [loss, q, D, d, a] at hh ⊢
    linarith only [hf, hg, hh]
  · rw [ite_eq_right h] at hj hg hf
    refine ⟨rfl, ?_, hj⟩
    exact (sub_eq_add_neg _ _).le.trans (add_le_add hf hg)

end DiagonalFields
end
end SphericalCovering.AngularLoss
