module

public import AngularRootCorrection
public import AngularRootNegative
public import BernsteinCone

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell
open Real Set Exterior Exterior.C16.Cone BernsteinCone

/-- One chart of the middle interval. The weight is either the mass itself
or its linear minorant. No division by a polynomial approximation is used. -/
def minorant (x : ℝ) : ℝ :=
  if 0 ≤ x then angularM 46 x else
    2.67*((6-1)/(1-1/((46:ℕ):ℝ))-6*x*angularN 46 x)-angularM 46 x

variable {T x : ℝ}

private lemma minorant_le (hx : x ∈ Icc (-3.5:ℝ) 3.5) (hp : 0 ≤ minorant x) :
    minorant x ≤ proposal.weight 46 6.5 0.75 x := by
  have h : x ∈ SignedTangent.band 46 := abs_lt.mp (lt_of_le_of_lt (abs_le.mpr hx)
    ((lt_sqrt (by norm_num)).mpr (by norm_num)))
  unfold minorant at hp ⊢
  split_ifs at hp ⊢
  · exact proposal.mass_le_weight _ _ _ _
  have hr : 2.5 ≤ √6.5 := le_sqrt_of_sq_le (by norm_num)
  exact proposal.linear_le_weight (R := .initial) (by norm_num [Band.Covers,Band.row]) h
    (by norm_num [proposal,price,scale]) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by linarith only [hr]) hp

/-- The raw D and E enclosures exclude the diagonal corrections. They may
spend at most 0.99 of the total error on the polynomial approximation. -/
structure ControlAt (T x : ℝ) where
  count : ℕ
  w : Weights (Fin count)
  d : Fin count → ℝ
  e : Fin count → ℝ
  v : Fin count → ℝ
  z : Fin count → ℝ
  price : w.mean d - 9.9e-7 ≤ diffAt (axis 46 6.5 T)
    (diffAt (axis 46 6.5 T) (proposal.U 46 6.5 T)) x
  aux : |diffAt (axis 46 6.5 T) (proposal.V 46 6.5 T) x - w.mean e| ≤ 9.9e-7
  weight : w.mean v - 1e-6 ≤ minorant x
  mass : |angularN 46 x - w.mean z| ≤ 1e-6
  checked : ∀ i, Cone 7 500 18 (d i - 1e-6) (v i - 1e-6) (|z i| + 1e-6) (|e i| + 1e-6)

theorem ControlAt.sound (a : ControlAt T x) (hb : proposal.Budgets 46 6.5)
    (ht : T ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (-3.5:ℝ) 3.5) (hne : x ≠ axis 46 6.5 T) :
    Cone 6.5 500 18 (proposal.D 46 6.5 T x) (proposal.weight 46 6.5 0.75 x)
      (angularN 46 x) (proposal.E 46 6.5 T x) := by
  obtain ⟨hd,he⟩ := correction hb ht hx hne
  have hp := a.w.mean_pos fun i => (a.checked i).weight_pos
  rw [Weights.mean_sub,Weights.mean_const] at hp
  refine BernsteinCone.uniform a.w (by norm_num) (by norm_num : (6.5:ℝ) ≤ 7) a.checked ?_
    (a.weight.trans (minorant_le hx (hp.le.trans a.weight))) a.mass ?_
  · linarith only [a.price,(abs_le.mp hd).1]
  exact (abs_sub_le _ _ _).trans ((add_le_add he a.aux).trans (by norm_num))

/-- Tensor controls are needed only at feasible noncoincident points. -/
def Controls : Prop :=
  ∀ T ∈ Icc (0:ℝ) 1, ∀ x ∈ Ioo (-3.5:ℝ) 3.5,
    T ≤ √6.5*x/46 + √((1-6.5/46)*(1-x^2/46)) → T ≤ 1-(√6.5-x)^2/(2*46) →
    x ≠ axis 46 6.5 T → Nonempty (ControlAt T x)

theorem Controls.middle (h : Controls) (hb : proposal.Budgets 46 6.5) : Middle := by
  intro T ht x hx h₁ h₂ hne
  obtain ⟨a⟩ := h T ht x hx h₁ h₂ hne
  have hc := a.sound hb ht ⟨hx.1.le,hx.2.le⟩ hne
  exact ⟨hc.price_pos.le,by linarith only [hc.price],by linarith only [hc.auxiliary]⟩

end SphericalCovering.AngularLoss.AngularRoot.Cell
