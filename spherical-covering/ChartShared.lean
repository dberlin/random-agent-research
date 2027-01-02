module

public import ChartAssembly

@[expose] public section
noncomputable section
namespace SphericalCovering.ChartShared
open Real Set ChartGaussian ChartGaussian.Envelope ChartAssembly ChartConcentration ChartProjection
open ChartIdent ChartBudget ChartQuotient ChartQuotient.Input

/-! ## Common certificates over a whole affine chart

The row partition is in `ρ`, not in `ρ²`. Each leaf may use a different
minorant, but the upper envelope of the six costs is shared by every
leaf and every admissible regular parameter. -/

variable {n N : ℕ} {l U δ r u x y z ρ : ℝ} {q : ChartRadiusBox.Box}
  {I : Hull} {d : Input n} {p : Budget}

/-- Rounded endpoints may extend beyond the exact row interval. -/
structure Leaf (n : ℕ) (l U δ : ℝ) (q : ChartRadiusBox.Box) (x y : ℝ) where
  b : Band n
  order : 0 ≤ x
  positive : 0 < q.beta n x y
  radius : q.radius (q.beta n x y) y ≤ b.R
  entry : min b.R (((n:ℝ)-l+n*δ)/(n-1:ℝ)) ≤ b.m
  row : y ≤ b.y
  left : b.a ≤ x^2/((n:ℝ)-2)
  right : y^2/((n:ℝ)-2) ≤ b.b
  lower : b.input.l ≤ l
  upper : U ≤ b.input.U
  loss : δ ≤ b.input.δ
  check : b.Scalar
  moments : ∀ u ∈ Icc l U, Moments.Certified (fun f => Moments.RegularChecks f b.input u)

inductive Rows (n : ℕ) (l U δ : ℝ) (q : ChartRadiusBox.Box) : ℝ → ℝ → Prop where
  | leaf {a b : ℝ} : Leaf n l U δ q a b → Rows n l U δ q a b
  | split {a b c : ℝ} : Rows n l U δ q a b → Rows n l U δ q b c → Rows n l U δ q a c

theorem Rows.locate (h : Rows n l U δ q x y) (hr : ρ ∈ Icc x y) :
    ∃ a b, ρ ∈ Icc a b ∧ Nonempty (Leaf n l U δ q a b) := by
  induction h with
  | leaf b => exact ⟨_,_,hr,⟨b⟩⟩
  | @split a b c _ _ h₁ h₂ =>
    rcases le_total ρ b with h|h
    · exact h₁ ⟨hr.1,h⟩
    · exact h₂ ⟨h,hr.2⟩

lemma entry (hn : 3 < n) (hl : l ≤ capParameter n r) (hu : capParameter n r ≤ u)
    (he : u ≤ capParameter n r+n*δ) :
    max (ChartRefine.mu n u) (2*(1-cos r^2)-ChartRefine.mu n u) ≤
      ((n:ℝ)-l+n*δ)/(n-1:ℝ) := by
  have hp : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have h₁ : 0 < (n:ℝ)-1 := by linarith
  have h₂ : 0 ≤ n*δ := by linarith only [he,hu]
  unfold ChartRefine.mu
  rw [max_le_iff,le_div_iff₀ h₁,le_div_iff₀ h₁]
  have hc : 0 ≤ 1-cos r^2 := sub_nonneg.mpr (Real.cos_sq_le_one r)
  unfold capParameter at hl hu he
  constructor <;> field_simp <;> linarith only [hl,hu,he,h₂,hc]

/-- The normalized error bounds are supplied by the mesh, on the same
reference and the whole admissible interval for the regular parameter. -/
def Costs (h : Initial n r) (u : ℝ) (q : ChartRadiusBox.Box) : Prop :=
  ∃ κ L T J eκ eL eT eJ : ℝ,
    ChartRadius.Bounds h (2*cos r^2-1) (ChartRefine.mu n u) κ L T J eκ eL eT eJ ∧
    q.Covers n κ L h.ref.l (nu n) eκ h.e eL eT eJ

theorem Leaf.sound {h : Initial n r} (a : Leaf n l U δ q x y)
    (hl : l ≤ capParameter n r) (hu : capParameter n r ≤ u) (hU : u ≤ U)
    (he : u ≤ capParameter n r+n*δ) (hc : Costs h u q) (hr : ρ ∈ Icc x y) :
    let χ := √(ρ^2/((n:ℝ)-2))
    Radius h u ρ χ a.b.R ∧ Shared n r u ρ χ a.b.R := by
  have hn := h.dim
  have hp : (2:ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  have hd := sub_pos.mpr hp
  refine ⟨.initial ?_,a.b,a.check,a.lower.trans hl,hU.trans a.upper,
    he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left a.loss (by positivity))),
    a.moments u ⟨hl.trans hu,hU⟩,le_rfl,(min_le_min le_rfl (ChartShared.entry hn hl hu he)).trans a.entry,
    hr.2.trans a.row,?_⟩
  · obtain ⟨κ,L,T,J,eκ,eL,eT,eJ,hb,hq⟩ := hc
    exact ⟨κ,L,T,J,eκ,eL,eT,eJ,x,y,hr,hb,q,Or.inl ⟨hq,a.order,a.positive,a.radius⟩⟩
  · rw [sq_sqrt (div_nonneg (sq_nonneg _) hd.le)]
    exact ⟨a.left.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ a.order hr.1 2) hd.le),
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (a.order.trans hr.1) hr.2 2) hd.le).trans a.right⟩

/-- Upper bound on the parameter drift using only the common endpoints. -/
def shift (n : ℕ) (p : Budget) (I : Hull) :=
  ((√(p.Δ/I.mult.lo)+√(n:ℝ)*p.e)/(n*I.ell.lo))^2

lemma shift_le {h : Initial n r} (a : p.Pass n I) (hx : I.Contains n h.t (capParameter n r))
    (hΔ : h.Δ = p.Δ) (he : h.e = p.e) (hl : 0 < I.ell.lo) : h.gap ≤ shift n p I := by
  have hn := h.dim
  have hp : 0 < (n:ℝ) := by positivity
  have hc : I.mult.lo ≤ h.ref.C := hx.mult.1
  have hℓ : I.ell.lo ≤ h.ref.l := hx.ell.1
  have h₀ := a.positive
  have hm := h.ref.lpos
  rw [Initial.gap,displacement,hΔ,he,add_zero,one_pow,sub_self,mul_zero,add_zero]
  exact pow_le_pow_left₀ (by positivity) (div_le_div₀ (by positivity)
    (add_le_add (sqrt_le_sqrt (div_le_div_of_nonneg_left a.delta a.mult hc)) le_rfl)
    (mul_pos hp hl) (mul_le_mul_of_nonneg_left hℓ hp.le)) 2

/-- The proof applies at both endpoints of every adaptive chart. -/
theorem inputs (hn : 46 ≤ n) (a : p.Pass n I) (c : d.Check N I)
    (hz : |z| ≤ 1) (hK : capParameter n r = d.k+d.w*z) (hl : 0 < I.ell.lo)
    (lower : l ≤ d.k-|d.w|) (upper : d.k+|d.w|+n*δ ≤ U) (loss : shift n p I ≤ δ)
    (costs : ∀ h : Initial n r, h.t = d.c+d.v*z → h.Δ = p.Δ → h.e = p.e →
      h.ref.fSq h.Δ ≤ p.mass I → ∀ u ∈ Icc l U, Costs h u q)
    (rows : Rows n l U δ q 0 (√((n:ℝ)-2))) : Inputs n r := by
  obtain ⟨h,ht,hΔ,he,hf⟩ := a.initial c hz hK
  have hx : I.Contains n h.t (capParameter n r) := by rw [ht,hK]; exact c.sound hz
  have hd := (shift_le a hx hΔ he hl).trans loss
  have hw : |d.w*z| ≤ |d.w| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hz
  have hl' : l ≤ capParameter n r := by linarith only [lower,hK,(abs_le.mp hw).1]
  refine ⟨h,?_⟩
  intro u hu _ ρ hρ hρ' χ _
  have hδ := hu.2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg n)))
  have hu' : u ≤ U := by linarith only [hδ,upper,hK,(abs_le.mp hw).2]
  obtain ⟨x,y,hi,⟨b⟩⟩ := rows.locate ⟨hρ,le_sqrt_of_sq_le hρ'⟩
  have hb := b.sound hl' hu.1 hu' hδ (costs h ht hΔ he hf u ⟨hl'.trans hu.1,hu'⟩) hi
  refine ⟨b.b.R,hb.1,?_⟩
  rw [RowCheck, ite_eq_right (by omega : ¬ n ≤ 45)]
  exact hb.2

end SphericalCovering.ChartShared
