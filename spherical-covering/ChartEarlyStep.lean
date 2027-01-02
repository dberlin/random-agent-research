module

public import ChartEarly
public import ChartMesh

@[expose] public section
noncomputable section
namespace SphericalCovering.ChartEarly
open Real Set ChartConcentration ChartMesh ChartRadiusBox ChartQuotient.Input

variable {n : ℕ} {r u ρ x y w σ R lo cut M eκ eL eT eJ : ℝ}
  {q : Box} {h : Initial n r} {I : Hull}

/-- Root-free checks on one row interval. `w` is an upper bound on
the square root of the sharp column weight, `σ` a lower bound on the
scaled positive root. Neither needs to be represented exactly. -/
structure Row (q : Box) (n : ℕ) (x y w σ R : ℝ) : Prop where
  left : 0 ≤ x
  weight : 0 ≤ w
  square : (n:ℝ)^2+((n:ℝ)-x^2)^2 ≤ n^2*w^2
  positive : 0 < σ
  lower : n*(σ^2+2*q.a₄*σ) ≤ n*(2-w*q.a₁ +
    max (-q.a₂*x^2-q.a₃*y) (Box.tangent (-q.a₂) q.a₃ x y ((x+y)/2))) - y^2
  cost : q.a₅*σ+q.a₆*y ≤ R*σ^2

lemma Row.fine {κ L ℓ ν e : ℝ} (a : Row q n x y w σ R) (hy : 0 ≤ y)
    (c : q.Covers n κ L ℓ ν eκ e eL eT eJ) :
    q.Fine n κ L ℓ ν eκ e eL eT eJ x y (1+(2-x^2/n-1)^2) R := by
  have hn := c.dim
  have hk := c.kappa
  have h₁ : 0 ≤ q.a₁ := (div_nonneg c.deficit hk.le).trans c.h₁
  have h₄ : 0 ≤ q.a₄ := (div_nonneg (mul_nonneg c.op c.fluct) (by positivity)).trans c.h₄
  have h₅ : 0 ≤ q.a₅ := (div_nonneg c.errT (sqrt_nonneg _)).trans c.h₅
  have h₆ : 0 ≤ q.a₆ := (div_nonneg c.errJ (by positivity)).trans c.h₆
  let W := 1+(2-x^2/n-1)^2
  have hw : √W ≤ w := by
    rw [sqrt_le_iff]
    refine ⟨a.weight,?_⟩
    unfold W
    field_simp
    linarith only [a.square]
  let b := q.fineBeta n x y W
  have hlow : σ^2+2*q.a₄*σ ≤ b := by
    unfold b Box.fineBeta
    apply le_of_mul_le_mul_left _ hn
    linarith only [a.lower,mul_div_cancel₀ (y^2) hn.ne',
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw h₁) hn.le]
  have hs := a.positive
  have hb : 0 < b := lt_of_lt_of_le (by positivity) hlow
  have hroot : σ ≤ root b q.a₄ := by
    rw [root,le_sub_iff_add_le]
    apply le_sqrt_of_sq_le
    linarith only [hlow]
  refine ⟨c,a.left,hb,?_⟩
  change q.a₅/root b q.a₄ + q.a₆*y/(root b q.a₄)^2 ≤ R
  refine (add_le_add (div_le_div_of_nonneg_left h₅ hs hroot)
    (div_le_div_of_nonneg_left (mul_nonneg h₆ hy) (pow_pos hs 2)
      (pow_le_pow_left₀ hs.le hroot 2))).trans ?_
  field_simp
  linarith only [a.cost]

/-- Same mesh transfer for the first and every sharpened exit interval.
A fresh mesh proof is charged against the original concentration budget. -/
theorem step (c : Components n I q h.e eκ eL eT eJ)
    (hi : I.Contains n h.t (capParameter n r)) (hm : h.ref.fSq h.Δ ≤ M)
    (hl : lo ≤ cut) (m : Charges h u lo M eκ eL eT eJ) (hr : ρ ∈ Icc x y)
    (a : Row q n x y w σ R) : ChartAssembly.Step h u ρ cut R := by
  obtain ⟨κ,L,T,J,hb,hq⟩ := c.costsAt hi hm hl m
  exact ⟨κ,L,T,J,eκ,eL,eT,eJ,x,y,hr,hb,q,Or.inr (a.fine ((a.left.trans hr.1).trans hr.2) hq)⟩

end SphericalCovering.ChartEarly
