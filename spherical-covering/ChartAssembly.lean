module

public import ChartRadius
public import ChartRadiusBox
public import ChartFallback
public import ChartRefine
public import ChartMoving
public import ChartBudget

@[expose] public section
noncomputable section
namespace SphericalCovering.ChartAssembly
open Module Real Finset ChartGaussian ChartGaussian.Graph ChartConcentration ChartProjection

variable {n : ℕ} {r u ρ χ R lo : ℝ} {h : Initial n r}

/-- A single radius estimate. Both the coarse and fine envelopes use
only scalar data, even when the two-atom weight is used. -/
def Step (h : Initial n r) (u ρ lo R : ℝ) : Prop :=
  ∃ κ L T J eκ eL eT eJ x y : ℝ, ρ ∈ Set.Icc x y ∧
    ChartRadius.Bounds h lo (ChartRefine.mu n u) κ L T J eκ eL eT eJ ∧
    ∃ q : ChartRadiusBox.Box,
      q.Test n κ L h.ref.l (nu n) eκ h.e eL eT eJ x y R ∨
      q.Fine n κ L h.ref.l (nu n) eκ h.e eL eT eJ x y (1+(2-x^2/n-1)^2) R

/-- A refined exit test must use a radius established at an earlier step. -/
inductive Radius (h : Initial n r) (u ρ χ : ℝ) : ℝ → Prop where
  | initial {R : ℝ} : Step h u ρ (2*cos r^2-1) R → Radius h u ρ χ R
  | improve {R t S : ℝ} : Radius h u ρ χ R → ChartRefine.Test n r u χ R t →
      Step h u ρ (-t) S → Radius h u ρ χ S

/-- Numerical input on one of the shared or unit bands. -/
def Shared (n : ℕ) (r u ρ χ R : ℝ) : Prop :=
  ∃ b : Envelope.Band n, b.Scalar ∧ b.input.l ≤ capParameter n r ∧ u ≤ b.input.U ∧
    u ≤ capParameter n r + n*b.input.δ ∧
    Moments.Certified (fun f => Moments.RegularChecks f b.input u) ∧ R ≤ b.R ∧
    min R (max (ChartRefine.mu n u) (2*(1-cos r^2)-ChartRefine.mu n u)) ≤ b.m ∧
    ρ ≤ b.y ∧ χ^2 ∈ Set.Icc b.a b.b

/-- A row in the first five dimensions may use the shared quartic directly
or split the displacement into raised cells. -/
def RowCheck (n : ℕ) (r u ρ χ R : ℝ) : Prop :=
  if n ≤ 45 then
    Shared n r u ρ χ R ∨ ∀ ε ∈ Set.Ioc (0:ℝ) R, Direct.Fallback.Cells n u r ε ρ χ
  else Shared n r u ρ χ R

/-- The scalar variables are the regular parameter, row norm and, only
on the raised charts, the displacement within a certified radius. -/
def Inputs (n : ℕ) (r : ℝ) : Prop :=
  ∃ h : Initial n r, ∀ u ∈ Set.Icc (capParameter n r) (capParameter n r+n*h.gap),
    u < n → ∀ ρ : ℝ, 0 ≤ ρ → ρ^2 ≤ (n:ℝ)-2 →
    let χ := √(ρ^2/((n:ℝ)-2))
    (∀ R, Radius h u ρ χ R → u ≤ capParameter n r+n*ChartRefine.gap h u R) →
    ∃ R, Radius h u ρ χ R ∧ RowCheck n r u ρ χ R

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {B : Basis (Fin n) ℝ E}
  (hb : ∀ i, ‖B i‖ = 1) (hc : SignedCondition B r) (hk : 1 < capParameter n r)
  (he : 0 < epsilon B (parameter B))

include hb hc hk he in
theorem Step.sound (hw : h.Window B) (hρ : rho (Z B (parameter B))^2 ≤ (n:ℝ)-2)
    (hl : ∀ i x, Realized B i x → lo ≤ x)
    (s : Step h (parameter B) (rho (Z B (parameter B))) lo R) : epsilon B (parameter B) ≤ R := by
  obtain ⟨κ,L,T,J,eκ,eL,eT,eJ,x,y,hi,b,q,hq⟩ := s
  have hA := Z_normalized B hb he
  have hW := w_sq_sharp hA
  have f := ChartRadius.from_errors hw hb hc hk he hl b (le_refl _)
  rcases hq with hq | hq
  · have z := hq.bounds hi ((w_sq_le hA).trans (sub_le_self _ (by positivity)))
    exact (f z.1).trans z.2.2
  · have z := hq.bounds hi (hW.trans (ChartRadiusBox.Box.sharp_le hq.left hi.1 (by linarith)))
    exact (f z.1).trans z.2.2

include hb hc hk he in
theorem Radius.sound (hw : h.Window B) (hρ : rho (Z B (parameter B))^2 ≤ (n:ℝ)-2)
    (s : Radius h (parameter B) (rho (Z B (parameter B))) (chi B (parameter B)) R) :
    epsilon B (parameter B) ≤ R := by
  induction s with
  | initial z => exact z.sound hb hc hk he hw hρ (fun _ _ w => w.lower hb hc)
  | improve _ p z ih => exact z.sound hb hc hk he hw hρ (fun _ _ w => p.lower h.dim hb hc hk he ih w)

include hb hc he in
theorem Shared.sound (hn : 4 ≤ n) (hR : epsilon B (parameter B) ≤ R)
    (s : Shared n r (parameter B) (rho (Z B (parameter B))) (chi B (parameter B)) R) :
    ∃ b : Envelope.Band n, b.Scalar ∧ b.Covers B r := by
  obtain ⟨b,hs,hl,hu,hg,hr,hR',hm,hy,hi⟩ := s
  refine ⟨b,hs,hl,hu,hg,hr,hR.trans hR',?_,hy,hi⟩
  have ax : Axis B (fun _ => 1) (1-(1-cos r^2)) := by
    rw [sub_sub_cancel]
    exact axis_signed hc
  intro i j
  apply le_trans _ hm
  apply le_min
  · have hz := (Exit.ge_bound B (by omega) hb he i j).trans (min_le_left _ _)
    exact (mul_le_of_le_one_right he.le hz).trans hR
  · have hY := Direct.Rect.signed_entry B hn hb (sub_le_self _ (sq_nonneg _)) ax rfl i j
    have e : epsilon B (parameter B) * Z B (parameter B) i j = Y B (parameter B) i j :=
      mul_div_cancel₀ _ he.ne'
    rw [← abs_of_pos he, ← abs_mul, e]
    exact abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans hY.1,hY.2.trans (le_max_right _ _)⟩

include hb hc hk in
theorem Inputs.sound (p : Inputs n r) (hbad : price (basisForm B) ≤ regularPrice n (capParameter n r)) :
    Direct.Fallback.CellTest B r ∨ EnvelopeTest B r := by
  obtain ⟨h,tests⟩ := p
  have hn := h.dim
  have hw := h.locate hb hc hk hbad
  have hu := (parameter_bounds B (by omega) hb hc).2
  let u := parameter B
  let ρ := rho (Z B u)
  let χ := chi B u
  by_cases he : 0 < epsilon B (parameter B)
  · have run : ∃ R, epsilon B u ≤ R ∧ RowCheck n r u ρ χ R := by
      have hz : (∑ i, ∑ j, Z B (parameter B) i j) = 0 := by
        simp only [Z, ← sum_div, Y_sum B (by omega) rfl, zero_div]
      have hρ := Envelope.rho_sq_le (Z_normalized B hb he) hz (by omega)
      have hχ : √(rho (Z B (parameter B))^2/((n:ℝ)-2)) = chi B (parameter B) := by
        rw [rho_sq]; rfl
      have htests := tests _ hw.parameter hu _ (rho_nonneg _) hρ
      dsimp only at htests
      rw [hχ] at htests
      obtain ⟨R,hR,hc'⟩ := htests fun _ s =>
        (ChartRefine.refine h hb hc hk hbad he (s.sound hb hc hk he hw hρ)).2
      exact ⟨R,hR.sound hb hc hk he hw hρ,hc'⟩
    obtain ⟨R,hR,s⟩ := run
    have shared (w : Shared n r u ρ χ R) : EnvelopeTest B r :=
      fun _ => w.sound hb hc he hn hR
    unfold RowCheck at s
    split at s
    · rcases s with w | cells
      · exact .inr (shared w)
      · exact .inl fun _ => cells _ ⟨he,hR⟩
    · exact .inr (shared s)
  · exact .inr fun hp => (he hp).elim

end SphericalCovering.ChartAssembly
