module

public import ExteriorConeCleared

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Backward.Sweep
open Finset Set

/-- Common hypotheses for all sweeps at one evaluation point. -/
structure Point (R τ T x lower : ℝ) : Prop where
  hl : 0 < lower
  hd : lower ≤ Cleared.D R τ
  ha : (R-1/R)*T/(1-τ) ∈ Icc (-2.25:ℝ) 3.25
  hx : x ∈ Icc (-2.25:ℝ) 3.25
  hne : x ≠ (R-1/R)*T/(1-τ)

def firstCost (n : ℕ) (lower : ℝ) (err : ℕ → ℝ) :=
  (∑ k ∈ range n, err (k+1) * (((k+1:ℕ):ℝ)^2 / 2.75)) / lower

def secondCost (n : ℕ) (lower : ℝ) (err extra : ℕ → ℝ) :=
  ((∑ k ∈ range n, err (k+1) * (((k+1:ℕ):ℝ)^2 * (((k+1:ℕ):ℝ)^2-1) / (6*2.75^2))) +
    ∑ k ∈ range n, extra (k+1) * (((k+1:ℕ):ℝ)^2 / 2.75^2)) / lower

/-- Here `Column` represents `R*CQ`, without a minus sign. -/
def A (n : ℕ) (eU bColumn : ℕ → ℝ) (x : ℝ) :=
  reduced n eU x / 2.75^2 - reduced n bColumn x / 2.75

def J (n : ℕ) (bAux Column : ℕ → ℝ) (θ x : ℝ) :=
  reduced n bAux x / 2.75 + θ*series n Column x

def D (n : ℕ) (bM : ℕ → ℝ) (x : ℝ) := reduced n bM x / 2.75

private lemma sub_error {p q P Q ep eq : ℝ} (hp : |p-P| ≤ ep) (hq : |q-Q| ≤ eq) :
    |p-q-(P-Q)| ≤ ep+eq := by
  rw [show p-q-(P-Q) = (p-P)-(q-Q) by ring]
  exact (abs_sub _ _).trans (add_le_add hp hq)

private lemma transfer {result approx src target ε δ η : ℝ} (h : |approx-src| ≤ ε)
    (hs : |src-target| ≤ δ) (hf : |result-approx| ≤ η) :
    |result-target| ≤ η+ε+δ :=
  (abs_sub_le _ src _).trans (add_le_add ((abs_sub_le _ approx _).trans (add_le_add hf h)) hs)

namespace Point

variable {n : ℕ} {R τ T x lower : ℝ} (p : Point R τ T x lower)
    {U Column Aux M bU eU bColumn bAux bM : ℕ → ℝ}
    {errU extra errColumn errAux errM : ℕ → ℝ}

local notation "a₀" => (R-1/R)*T/(1-τ)
include p

theorem A_error (hU : Cleared.Bound n R τ T U bU errU)
    (heU : Cleared.Bound n R τ T (fun k => 2*bU (k+1)) eU extra)
    (hColumn : Cleared.Bound n R τ T Column bColumn errColumn) :
    |A n eU bColumn x - (diffAt a₀ (diffAt a₀ (series n U)) x - diffAt a₀ (series n Column) x)| ≤
      secondCost n lower errU extra + firstCost n lower errColumn := by
  rw [abs_sub_comm]
  exact sub_error (Cleared.second_error hU heU p.hl p.hd p.ha p.hx p.hne)
    (Cleared.first_error hColumn p.hl p.hd p.ha p.hx p.hne)

theorem J_error (hAux : Cleared.Bound n R τ T Aux bAux errAux) (Column : ℕ → ℝ) (θ : ℝ) :
    |J n bAux Column θ x - (diffAt a₀ (series n Aux) x + θ*series n Column x)| ≤
      firstCost n lower errAux := by
  rw [J, add_sub_add_right_eq_sub, abs_sub_comm]
  exact Cleared.first_error hAux p.hl p.hd p.ha p.hx p.hne

theorem D_error (hM : Cleared.Bound n R τ T M bM errM) :
    |D n bM x - diffAt a₀ (series n M) x| ≤ firstCost n lower errM := by
  rw [abs_sub_comm]
  exact Cleared.first_error hM p.hl p.hd p.ha p.hx p.hne

/-- The source errors are measured on the original divided differences;
the final error is measured after recombination and normalization. -/
theorem A_transfer (hU : Cleared.Bound n R τ T U bU errU)
    (heU : Cleared.Bound n R τ T (fun k => 2*bU (k+1)) eU extra)
    (hColumn : Cleared.Bound n R τ T Column bColumn errColumn)
    {U₂ Column₁ result δU δColumn η : ℝ}
    (hu : |diffAt a₀ (diffAt a₀ (series n U)) x - U₂| ≤ δU)
    (hc : |diffAt a₀ (series n Column) x - Column₁| ≤ δColumn)
    (hf : |result - A n eU bColumn x| ≤ η) :
    |result - (U₂ - Column₁)| ≤ η + (secondCost n lower errU extra + firstCost n lower errColumn) +
      (δU + δColumn) :=
  transfer (p.A_error hU heU hColumn) (sub_error hu hc) hf

theorem J_transfer (hAux : Cleared.Bound n R τ T Aux bAux errAux)
    {Aux₁ Column₀ θ result δAux δColumn η : ℝ}
    (ha : |diffAt a₀ (series n Aux) x - Aux₁| ≤ δAux)
    (hc : |series n Column x - Column₀| ≤ δColumn)
    (hf : |result - J n bAux Column θ x| ≤ η) :
    |result - (Aux₁ + θ*Column₀)| ≤ η + firstCost n lower errAux + (δAux + |θ| * δColumn) := by
  refine transfer (p.J_error hAux Column θ) ?_ hf
  rw [add_sub_add_comm, ← mul_sub]
  refine (abs_add_le _ _).trans (add_le_add ha ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left hc (abs_nonneg _)

theorem D_transfer (hM : Cleared.Bound n R τ T M bM errM) {M₁ result δM η : ℝ}
    (hm : |diffAt a₀ (series n M) x - M₁| ≤ δM) (hf : |result - D n bM x| ≤ η) :
    |result - M₁| ≤ η + firstCost n lower errM + δM :=
  transfer (p.D_error hM) hm hf

end Point
end SphericalCovering.AngularLoss.Exterior.C16.Cone.Backward.Sweep
