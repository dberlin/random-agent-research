module

public import ChartCells
public import ChartFallbackCubic
public import ChartFallbackTangent
import all ChartTest

@[expose] public section
noncomputable section
namespace SphericalCovering.ChartGaussian.Direct.Fallback
open Finset Module Real Graph Inversion TestData Envelope
open scoped Classical

variable {n : ℕ} {r u : ℝ}

/-- The tensor test uses the conditioned quartic on the very same cell.
The cubic is independent of its entry cuts. -/
def TensorPass (D : Box n) (u χ : ℝ) : Prop :=
  ∃ θ : Fin 4 → ℝ, Bounds D.data.data.sample (cubic n u D.data.data.q) θ ∧
    D.R * cost θ (√(1-χ^2)) χ + D.R^2 * max 0 (D.quartic.bound D.data.fourth D.q) <
      min (D.second D.left) (D.second D.right)

structure Scalar (D : Box n) (u r ε ρ χ : ℝ) : Prop where
  pair : Tangent D.data.data.p D.data.data.q
  comparison : D.loss < min (D.second D.left) (D.second D.right) ∨ TensorPass D u χ
  regular : Moments.Certified (fun f => Moments.RegularChecks f D.data.data u)
  nodes : ∀ j ≤ 24, ScalarNode D.data.grid n u r ε ρ j
  transverse : ∀ j ≤ 24, 0 ≤ D.data.grid.m j
  block : Moments.Certified (fun f => Moments.RaisedChecks f D.data u)
  radius : ε ≤ D.R
  interval : χ^2 ∈ Set.Icc D.left D.right

/-- A chart can keep the original cell proof, or allow different routes
and rounded minorants on different surviving rectangles. -/
def Cells (n : ℕ) (u r ε ρ χ : ℝ) : Prop :=
  Direct.Cells n u r ε ρ χ ∨
    ∃ a ≤ ε, let μ := 1 - (u - 1) / (n-1 : ℝ)
             let gNeg := Rect.cut n χ a μ
             let gPos := Rect.cut n χ a (2*(1-cos r^2)-μ)
             ∀ (j : Rect.Cell) δ p, Rect.InCell j δ p → Rect.Feasible n δ p ρ →
               p ≤ 2 * max gNeg gPos ^ 2 → ∃ D : Box n,
                 Scalar D u r ε ρ χ ∧ Rect.SignedFits D δ p ρ gNeg gPos

theorem Cells.of_graph {ε ρ χ : ℝ} (h : Direct.Cells n u r ε ρ χ) : Cells n u r ε ρ χ :=
  Or.inl h

/-- Singleton intervals need not be evaluated. They transport the analytic
estimate to the existing `Valid` interface, whose cubic field is an interval
contraction rather than the exact moment. -/
private def exactData (d : TestData n) (a u : ℝ) : TestData n :=
  {d with tangent := a, cubic := fun τ =>
    let v := d.q * blockMoment (mean u (singleCone n)) τ - blockMoment (mean u (positiveCone n)) τ / 6
    ⟨v,v⟩}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {b : Basis (Fin n) ℝ E}

private lemma exact_lower (d : TestData n) (a : ℝ) (hn : 1 < n) (hu : 1 ≤ u) (hun : u < n) :
    (exactData d a u).cubicLower b u = B b u d.q := by
  rw [cubicLower,B,single_moment_expansion b hn hu hun,positive_moment_expansion b hn hu hun,
    TestData.contract_sum,TestData.contract_sum]
  simp only [exactData,Enclosure.lower,ite_self,← mul_div_assoc,
    div_right_comm _ ((2:ℝ)^3) 6,← sub_div,mul_sum,sum_div,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

private lemma tensor_valid (D : Box n) (hn : 4 ≤ n) (hb : ∀ i, ‖b i‖ = 1)
    (he : 0 < epsilon b (parameter b)) (hu : 1 ≤ parameter b) (hun : parameter b < n)
    {a : ℝ} (hp : D.data.data.p ≤ tangentP a) (hq : D.data.data.q = tangentQ a)
    (hr : D.data.data.RegularInputs (parameter b))
    (hpos : Coercive D.data.grid n) (hmaj : Majorizes D.data.grid b (parameter b))
    (hblk : ∀ τ : Setoid (Slot 4), (D.data.fourth τ).Contains
      (gamma (blockMoment (raised (n := n) D.data.grid (parameter b))) τ))
    (hR : epsilon b (parameter b) ≤ D.R)
    (ht : chi b (parameter b)^2 ∈ Set.Icc D.left D.right)
    (hg : ∀ j, (D.q j).Contains (j.value (Z b (parameter b))))
    (htest : TensorPass D (parameter b) (chi b (parameter b))) :
    Valid b {D.data with data := exactData D.data.data a (parameter b)} (parameter b) := by
  refine ⟨hp,hq,⟨hr.e,hr.ell,fun _ => ⟨le_rfl,le_rfl⟩⟩,hpos,hmaj,hblk,?_⟩
  obtain ⟨θ,hθ,hcomp⟩ := htest
  have ha := Z_normalized b hb he
  have hz : (∑ i, ∑ j, Z b (parameter b) i j) = 0 := by
    simp only [Z,← sum_div,Y_sum b (by omega) rfl,zero_div]
  have ht1 : chi b (parameter b)^2 ≤ 1 := by
    have h₂ : 0 < (n:ℝ)-2 := sub_pos.mpr (by exact_mod_cast (show 2 < n by omega))
    have h := rho_sq_le ha hz (by omega)
    rw [rho_sq] at h
    rw [chi,Real.sq_sqrt (by positivity)]
    exact (div_le_one h₂).mpr h
  have h₃ := cubic_bound b hn hb rfl hu hun he hθ
  have h₄ := D.quartic.quartic ha hz D.data.fourth (fun τ => (hblk τ).1.trans (hblk τ).2) hg
  have h₃' := (mul_le_mul_of_nonneg_left ((neg_le_abs _).trans h₃) he.le).trans
    (mul_le_mul_of_nonneg_right hR ((abs_nonneg _).trans h₃))
  have h₄' := (mul_le_mul_of_nonneg_left (h₄.trans (le_max_right 0 _))
    (sq_nonneg (epsilon b (parameter b)))).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he.le hR 2) (le_max_left _ _))
  have hs := hcomp.trans_le (Envelope.Band.second_le b D.data.data ht ht1)
  change epsilon b (parameter b)^2 * upper b D.data (parameter b) <
    D.data.data.secondLower b (parameter b) + epsilon b (parameter b) *
      (exactData D.data.data a (parameter b)).cubicLower b (parameter b)
  rw [exact_lower _ _ (by omega) hu hun]
  unfold upper
  linarith only [hs,h₃',h₄']

theorem Cells.sound (hn : 4 ≤ n) (hk : 1 < capParameter n r) (hb : ∀ i, ‖b i‖ = 1)
    (hs : SignedCondition b r) (he : 0 < epsilon b (parameter b))
    (h : Cells n (parameter b) r (epsilon b (parameter b)) (rho (Z b (parameter b)))
      (chi b (parameter b))) : ∃ d, Valid b d (parameter b) := by
  rcases h with h|⟨a,ha,hc⟩
  · have h' : Direct.CellTest b r := fun _ => h
    exact ((h'.box hn hk hb hs).test hn hb hs) he
  have ax : ChartConcentration.Axis b (fun _ => 1) (1-(1-cos r^2)) := by
    rw [sub_sub_cancel]
    exact ChartConcentration.axis_signed hs
  obtain ⟨D,hD,h₃,h₄⟩ := Rect.cell_rows b hn hb he
    (fun D => Scalar D (parameter b) r (epsilon b (parameter b)) (rho (Z b (parameter b)))
      (chi b (parameter b))) ha (sub_le_self _ (sq_nonneg _)) ax rfl hc
  obtain ⟨hl,hun⟩ := parameter_bounds b (by omega) hb hs
  have hu := hk.le.trans hl
  have hr := Moments.regularInputs (by omega) (zero_lt_one.trans_le hu) hun hD.regular.sound
  obtain ⟨hpos,hmaj⟩ := of_scalarNodes D.data.grid b (by omega) hb hs he hD.nodes
  have hblk := Moments.raisedInputs (by omega) hpos hD.transverse hD.block.sound
  obtain ⟨t,hp,hq⟩ := hD.pair
  rcases hD.comparison with hg|ht
  · let D' : Box n := {D with data := {D.data with data := {D.data.data with tangent := t}}}
    exact ⟨D'.data,D'.valid b hn hb he hp hq ⟨hr.e,hr.ell,hr.cubic⟩ hpos hmaj hblk
      hD.radius hD.interval h₃ h₄ hg⟩
  exact ⟨_,tensor_valid D hn hb he hu hun hp hq hr hpos hmaj hblk hD.radius hD.interval h₄ ht⟩

def CellTest (b : Basis (Fin n) ℝ E) (r : ℝ) :=
  let u := parameter b
  0 < epsilon b u → Cells n u r (epsilon b u) (rho (Z b u)) (chi b u)

theorem CellTest.test (h : CellTest b r) (hn : 4 ≤ n) (hk : 1 < capParameter n r)
    (hb : ∀ i, ‖b i‖ = 1) (hs : SignedCondition b r) : Direct.Test b :=
  fun he => (h he).sound hn hk hb hs he

end SphericalCovering.ChartGaussian.Direct.Fallback
