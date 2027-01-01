module

public import FaceBoostArithmetic

@[expose] public section
noncomputable section
namespace PachSelection.GramLift
open Matrix Finset Real
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X A₀ : Matrix ι ι ℝ}

def boostedGain (X : Matrix ι ι ℝ) (t : ι → ℝ) (r u : ℝ) (J : Finset ι) :=
  ((Fintype.card ι:ℝ)*r-t ⬝ᵥ (1-X) *ᵥ t)/r + u*(∑ i ∈ J, rowMass X i) -
    0.502*(∑ i, (rowSize X i)^2) + 0.10*(∑ i, (rowSize X i)^3)

lemma boosted_det (hs : X.PosSemidef) {L : Matrix ι ι ℝ} (hl : L*(1+X) = 1)
    {W : ℝ} {J : Finset ι} (hw : (∑ i ∈ J, (1-L i i)) ≤ 1000*W)
    {t : ι → ℝ} (ht : ∀ i, 1 ≤ t i) (hh : ∀ i ∈ J, t i = 1)
    {u : ℝ} (hu : 0 ≤ u) :
    let a := 2*u+u^2
    log (1+X).det+(a-a^2/2)*J.card-1000*a*W ≤
      log (diagonal (fun i => raise t J u i ^ 2)+X).det := by
  have ha : 0 ≤ 2*u+u^2 := by positivity
  have hd := diagonal_bonus hs hl J ha
  have he := discard_extra hs (raise_ge ht J hu) ha (J := J) (fun i hi => (raise_sq hh u i hi).le)
  dsimp only
  linarith only [hd,he,mul_le_mul_of_nonneg_left hw ha]

/-- The positive correction and its inverse are constructed by the spectral
proof, and the designated light coordinates are raised before lifting. -/
theorem boosted_trial [Nonempty ι] (hx : X.IsHermitian) (hp : (1-X).PosDef)
    (hn : ∀ i j, 0 ≤ X i j) (hz : ∀ i, X i i = 0)
    (ha₀ : A₀.PosDef) (hd₀ : ∀ i, A₀ i i = 1)
    {r u : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 0.0000003)
    (hc : 1/r ≤ 1+u) (he : (1:ι → ℝ) ⬝ᵥ A₀ *ᵥ (1:ι → ℝ) = (Fintype.card ι:ℝ)*r)
    {t : ι → ℝ} (ht : ∀ i, 1 ≤ t i) {J : Finset ι} (hl : ∀ i ∈ J, t i = 1)
    (hd : ∀ i ∈ J, 8*u ≤ rowMass X i) :
    ∃ v : ι → ℝ, (∀ i, 1 ≤ v i) ∧ boostedGain X t r u J ≤ log (trial (1-X) v / trial A₀ 1) := by
  have hs (i : ι) := abs_lt.mp (nonnegative_spectrum hx hp hn i)
  obtain ⟨S,L,hS,hL,hdef,hm⟩ := spectral_lift_with_defect hx hz (fun i => (hs i).1.le)
    (fun i => (hs i).2) (show 1/r ≤ 1.000001 by linarith only [hc,hu'])
  have hneg (i j : ι) (h : i ≠ j) : (1-X) i j ≤ 0 := by
    rw [Matrix.sub_apply,Matrix.one_apply_ne h,sub_nonpos]
    exact hn i j
  obtain ⟨v,hv,hlog⟩ := trial_lift hp ha₀ hd₀ hneg hS (raise_ge ht J hu) hr he
  have hmass : 8*u*J.card ≤ ∑ i ∈ J, rowMass X i := by
    simpa only [sum_const,nsmul_eq_mul,mul_comm (J.card:ℝ)] using sum_le_sum hd
  have hgain := bump_gain hu hu' hr hr' hc (Nat.cast_nonneg J.card)
    (show 0 ≤ ∑ i, (rowSize X i)^2 by positivity) hmass
  have hdet := boosted_det hS hL (hdef J) ht hl hu
  have henergy := div_le_div_of_nonneg_right (raise_energy hx hn ht hl hu) hr.le
  refine ⟨v,fun i => (raise_ge ht J hu i).trans (hv i),le_trans ?_ hlog⟩
  unfold boostedGain
  rw [one_div,inv_mul_eq_div] at hm
  simp only [sub_div,add_div] at hgain henergy ⊢
  linarith only [hm,hdet,henergy,hgain]

end PachSelection.GramLift
