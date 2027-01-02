module

public import ChartMiddleBlockLawBase
public import ChartMiddleBlockLawChecks

@[expose] public section
noncomputable section
namespace SphericalCovering.ChartMiddle.Block
open ChartGaussian.Moments ChartGaussian.Moments.Mass ChartGaussian.Moments.Mass.Taylor
open ChartHighQuotient ChartQuotient Coupled
open ChartHighRegular (coord)

variable {k : ℤ} {t : TapeTable} {g : Proposal} {z : ℝ}

def correlation (k : ℤ) (z : ℝ) := (offset k:ℝ)+1/200*z

def Ledger (k : ℤ) (t : TapeTable) := ∀ z : ℝ, |z| ≤ 1 →
  Certified fun F => ∃ c, Seed 46 (balls t) F z (correlation k z) c

private lemma radius_ne : (Grid.radius 364 Pilot.center:ℝ) ≠ 0 := by
  exact_mod_cast (show Grid.radius 364 Pilot.center ≠ 0 by decide +kernel)

/-- Local coordinates for an outer window use the same global Taylor
column as the opposite window. Translate only the compact residual tapes. -/
lemma ledger_of_shift (hk : |k| ≤ 1) (hs : ∀ j, translated k t j = true) : Ledger k t := by
  intro z hz
  let y := ((2*k:ℤ):ℝ)/4+1/4*z
  have hy : |y| ≤ 1 := by
    have hk' : |(k:ℝ)| ≤ 1 := by exact_mod_cast hk
    unfold y; push_cast
    rw [abs_le] at hk' hz ⊢
    constructor <;> linarith
  have he : coord Pilot.panel stretch y = correlation k z := by
    have hr := radius_ne
    simp only [coord,Pilot.panel,JetBall.panel,stretch,correlation,offset,y]
    push_cast
    field_simp
    ring
  refine broad_ledger hy (fun F c hf => ⟨c,?_⟩)
  intro m hm hl hp j
  have h := hf m hm hl hp j
  rw [he] at h
  have ht : m ∈ [40,42,44,46] := by simp; omega
  apply ChartHighRegular.accepts_sound hz ((broad m j).fits.translate (2*k)) (t m j []).fits
    (List.all_eq_true.mp (hs j) _ ht)
  simpa only [localBall,Ball.Has,Ball.localPoly,Polynomial.eval_comp,Polynomial.eval_add,
    Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_X,y] using h

lemma pilot_ledger : Ledger 0 Pilot.table := by
  intro z hz
  have he : coord Pilot.panel Pilot.width z = correlation 0 z := by
    have hr := radius_ne
    simp only [coord,Pilot.panel,JetBall.panel,Pilot.width,correlation,offset]
    push_cast
    field_simp
    ring
  refine Pilot.ledger hz (fun F c hf => ⟨c,?_⟩)
  rw [he] at hf
  exact hf

private lemma coordinates (hk : |k| ≤ 1) (hz : |z| ≤ 1) (t : TapeTable) (g : Proposal) :
    0 ≤ correlation k z ∧ correlation k z < 1 ∧
    (make k t g).value z = 1+((46:ℕ)-1:ℝ)*correlation k z := by
  have hc : (188:ℚ)/1000 < Pilot.center ∧ Pilot.center < (113:ℚ)/600 := by decide +kernel
  have h₁ := Rat.cast_lt (K := ℝ) |>.mpr hc.1
  have h₂ := Rat.cast_lt (K := ℝ) |>.mpr hc.2
  have hk' : |(k:ℝ)| ≤ 1 := by exact_mod_cast hk
  rw [abs_le] at hk' hz
  simp only [Panel.value,make,correlation,offset]
  push_cast at h₁ h₂ ⊢
  exact ⟨by linarith,by linarith,by ring⟩

/-- Use a common scaled mass for both price columns and every regular
moment, so that the multiplier cancels at the actual parameter. -/
theorem Verified.good (h : Verified k t g) (hk : |k| ≤ 1) (ledger : Ledger k t) :
    (make k t g).Good := by
  have pos := Compute.pos (fits t) h.positive
  constructor
  · intro z hz
    obtain ⟨c,hf⟩ := (ledger z hz).sound
    have he := (coordinates hk hz t g).2.2
    let a := correlation k z
    let D := c*rawMass 46 false a
    let P := c*rawMass 46 true a
    have hd : (balls t 46 false []).Has z D := hf 46 le_rfl (by decide) rfl false
    have hp : (balls t 46 true []).Has z P := hf 46 le_rfl (by decide) rfl true
    have hD : 0 < D := (pos false).trans_le (hd.bounds hz (by norm_num)).1
    have hn := left_ne_zero_of_mul hD.ne'
    refine ⟨D,P,hd,hp,?_⟩
    rw [he]
    change ((46:ℕ):ℝ)+rawMass 46 true ((1+((46:ℕ)-1:ℝ)*a-1)/((46:ℝ)-1)) /
      rawMass 46 false ((1+((46:ℕ)-1:ℝ)*a-1)/((46:ℝ)-1)) = _
    rw [show (1+((46:ℕ)-1:ℝ)*a-1)/((46:ℝ)-1) = a by push_cast; ring]
    norm_num [D,P,mul_div_mul_left _ _ hn]
  · intro z hz w
    obtain ⟨h₀,h₁,he⟩ := coordinates hk hz t g
    obtain ⟨entries,valid,checked⟩ := ledger z hz
    refine ⟨entries,valid,fun F hf => ?_⟩
    obtain ⟨c,seed⟩ := checked F hf
    have ha : (affine k).Fits (Ball.affine (offset k) (1/200)) :=
      Model.affine_at (rat_at _) (by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using rat_at (1/200))
    exact (Proposal.checked (fits t) h.quotients).regular
      ⟨Compute.checked (fits t) ha h.recurrence,by decide,hz,Ball.affine_has _ _ _,h₀,h₁,
        seed,he,pos⟩ 5 w 9 (2/1000)

theorem good_of_sides (hk : |k| ≤ 1) (pos : Compute.positive (models t) 46 = true)
    (hq : Side k t g false) (hn : Side k t g true) : (make k t g).Good := by
  have side (j : Bool) : Side k t g j := by cases j; exact hq; exact hn
  exact (verified_of_sides pos side).good hk (ledger_of_shift hk (fun j => (side j).shift))

end SphericalCovering.ChartMiddle.Block
end
