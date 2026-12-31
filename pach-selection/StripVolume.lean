module

public import StripRadius

@[expose] public section
noncomputable section
namespace PachSelection.LiftBound
open MeasureTheory Real Metric Filter Finset
open scoped Topology
variable {d : ℕ} {ι : Type*} [Fintype ι] {y : ι → Fin d → ℝ} {p : ι → ℝ}
  {M ξ r : ℝ} {s : Finset ι}
local notation "E" => PachPoint d

/-- Enlarge the error by arbitrarily little. This also proves the
    undilated estimate for an exact coupling. -/
lemma closed_dilation (hd : 0 < d) (hp : ∀ i, 0 ≤ p i) (hM : 0 ≤ M) (hξ : 0 ≤ ξ)
    (hr : 0 < r) (c : Coupling p y M ξ) (ball : closedBall (0:E) r ⊆ capHull y s) :
    (∑ i ∈ s, p i) * ballKappa d ≤ M * (1+ξ/r)^d * volume.real (capHull y s) := by
  have hc : Continuous (fun t : ℝ => M * (1+t)^d * volume.real (capHull y s)) := by fun_prop
  apply le_of_tendsto_of_tendsto tendsto_const_nhds
    (hc.continuousWithinAt (x:=ξ/r) (s:=Set.Ioi (ξ/r))).tendsto
  filter_upwards [self_mem_nhdsWithin] with t ht
  have lt : ξ/r < t := ht
  have bound := ((div_lt_iff₀ hr).mp lt).le
  have c' : Coupling p y M (t*r) := {
    law := c.law
    prob := c.prob
    close := fun i => (c.close i).mono fun _ h => h.imp (fun e => e.trans bound) (fun e => e.trans bound)
    density := c.density }
  exact coupled_volume hd hp hM ((div_nonneg hξ hr.le).trans_lt lt) c' ball

def stripRadius (d : ℕ) (M : ℝ) := 1/(32*M*√(d:ℝ))

def stripLoss (d : ℕ) (M ξ : ℝ) := 2*M*(1+32*M*√(d:ℝ)*ξ)^d

private lemma half_mass [DecidableEq ι] (hd : 2 ≤ d) (hs : ∑ i, p i = 1)
    (del : ∑ i ∈ sᶜ, p i ≤ 2/(d:ℝ)^3) : 1/2 ≤ ∑ i ∈ s, p i := by
  have h₂ : (2:ℝ) ≤ d := by exact_mod_cast hd
  have h₃ : (2:ℝ)^3 ≤ (d:ℝ)^3 := by gcongr
  have h₄ : 2/(d:ℝ)^3 ≤ 1/2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  rw [← sum_add_sum_compl s] at hs
  linarith only [hs,del.trans h₄]

/-- The deterministic deletion guarantee in the density consequences of
    Theorem 2‴. Signs in the coupling are unrestricted. -/
theorem density_deletion [DecidableEq ι] (hd : 2 ≤ d) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (hM : 0 < M) (hξ : 0 ≤ ξ) (c : Coupling p y M ξ)
    (small : M * √(d:ℝ) * ξ ≤ 1/32) (del : ∑ i ∈ sᶜ, p i ≤ 2/(d:ℝ)^3) :
    closedBall (0:E) (stripRadius d M) ⊆ capHull y s ∧
    ballKappa d / stripLoss d M ξ ≤ volume.real (capHull y s) := by
  have hpos : 0 < d := by omega
  have hr : 0 < stripRadius d M := by unfold stripRadius; positivity
  have half := half_mass hd hs del
  have gap : M * (4 * √(d:ℝ) * (stripRadius d M+ξ)) < ∑ i ∈ s, p i := by
    have he : M * (4 * √(d:ℝ) * stripRadius d M) = 1/8 := by unfold stripRadius; field_simp; norm_num
    apply lt_of_lt_of_le _ half
    linarith only [small,he]
  have ball := strip_inradius hpos hp hM.le hξ hr.le c gap
  refine ⟨ball,?_⟩
  have b := (mul_le_mul_of_nonneg_right half (ballKappa_pos hpos).le).trans
    (closed_dilation hpos hp hM.le hξ hr c ball)
  rw [show ξ / stripRadius d M = 32*M*√(d:ℝ)*ξ by
    rw [stripRadius,div_div_eq_mul_div,div_one,mul_comm]] at b
  rw [stripLoss,div_le_iff₀ (by positivity)]
  linarith only [b]

end PachSelection.LiftBound
