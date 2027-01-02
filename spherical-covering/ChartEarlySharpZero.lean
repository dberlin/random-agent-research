module

public import ChartEarlySharpZeroPower
import all ChartHighRegularMass

@[expose] public section
namespace SphericalCovering.ChartEarly.Sharp
open Real ChartGaussian ChartGaussian.Moments ChartGaussian.Moments.Mass.Taylor
open ChartMiddle ChartMiddle.Cost ChartQuotient ChartHighQuotient
open ChartEarly.Signed.Window (window chain width centerQ slopeQ normalized normalized_fits)
open ChartHighRegular (record coord unscale_iff)

namespace Ordinary

def within (p : Pattern) (I : Box) :=
  let d := bank 41 false p
  decide (0 < I.lo ∧ 0 < I.hi) && le (rat (I.lo*3712600000)) d.lower &&
    le d.upper (rat (I.hi*3595500000))

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private theorem covered : within [] den = true ∧
    ((Regular.patterns 8).all fun p => if p.sum = 8 ∧ p.SortedGE then within p (zero p) else true) = true := by
  decide +kernel

noncomputable section
variable {u x a c z : ℝ} {p : Pattern} {I : Box} {F : Base}

private lemma within_at (ht : within p I = true) (hz : |z| ≤ 1)
    (hc : c ∈ Set.Icc (3595500000:ℝ) 3712600000) (hx : (table 41 false p).Has z (c*x)) :
    Regular.At I x := by
  simp only [within,Bool.and_eq_true,decide_eq_true_eq] at ht
  have hh := hx.bounds hz (show z = (-1+1)/2+(1- -1)/2*z by ring)
  have hl := (le_at (rat_at (I.lo*3712600000)) (fits 41 false p).lower ht.1.2).trans hh.1
  have hu := (le_abs_self _).trans (hh.2.trans (le_at (fits 41 false p).upper (rat_at _) ht.2))
  push_cast at hl hu
  have hp : 0 < c := lt_of_lt_of_le (by norm_num) hc.1
  constructor
  · apply le_of_mul_le_mul_left _ hp
    rw [mul_comm c]
    exact (mul_le_mul_of_nonneg_left hc.2 (Rat.cast_nonneg.mpr ht.1.1.1.le)).trans hl
  · apply le_of_mul_le_mul_left _ hp
    rw [mul_comm c I.real.hi]
    exact hu.trans (mul_le_mul_of_nonneg_left hc.1 (Rat.cast_nonneg.mpr ht.1.1.2.le))

private lemma scaler (ha : a ∈ Set.Icc (0.12505:ℝ) 0.12645) :
    2^90*Mass.factor 41 a ∈ Set.Icc (3595500000:ℝ) 3712600000 := by
  have hp : 0 < 1-a := by linarith only [ha.2]
  have he : (2^90*Mass.factor 41 a)^2 = 2^180*(1-a)^40/(2*π)^41 := by
    rw [Mass.factor,mul_pow,div_pow,mul_pow,← pow_mul,show 90*2 = 180 by decide,
      pow_right_comm _ 41 2,pow_right_comm _ 41 2,sq_sqrt hp.le,sq_sqrt (by positivity)]
    rw [show (1-a)^41 = (1-a)^40*(1-a) by ring]
    field_simp
  have hq : 0 < 2^90*Mass.factor 41 a := by unfold Mass.factor; positivity
  obtain ⟨hl,hu⟩ := Regular.pi_mem
  have hπ : 0 < (Regular.piLo:ℝ) := by norm_num [Regular.piLo]
  constructor
  · apply le_of_sq_le_sq _ hq.le
    rw [he]
    refine le_trans (b := 2^180*(1-0.12645)^40/(2*(Regular.piHi:ℝ))^41) ?_ ?_
    · norm_num [Regular.piHi]
    · gcongr; exact ha.2
  · apply le_of_sq_le_sq _ (by norm_num)
    rw [he]
    refine le_trans (b := 2^180*(1-0.12505)^40/(2*(Regular.piLo:ℝ))^41) ?_ ?_
    · gcongr; exact ha.1
    · norm_num [Regular.piLo]

private lemma coord_eq (z : ℝ) : coord window width z = (centerQ:ℝ)+(slopeQ:ℝ)*z := by
  have hr : 0 < (Grid.radius 365 centerQ:ℝ) :=
    Rat.cast_pos.mpr (Grid.radius_pos ⟨by decide,by decide⟩ (by decide +kernel))
  simp only [coord,window,JetBall.panel,width,Rat.cast_div]
  rw [← mul_assoc,mul_div_cancel₀ _ hr.ne']

/-- Only five ordinary Taylor entries, without any exceptional-chamber
rows, are needed down through the boundary in dimension 33. -/
private lemma records (hz : |z| ≤ 1) :
    Certified (fun F => BaseRows F z (coord window width z)
      (2^90*Mass.factor 41 (coord window width z))) := by
  let a := coord window width z
  let c := 2^90*Mass.factor 41 a
  let build := fun m => record window 41 width z c (fun d j => table d j []) m false
  have ht : |(width:ℝ)| < 1 := by norm_num [width,Grid.radius,centerQ,slopeQ]
  have hu : |(width:ℝ)*z| < 1 := by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hz).trans_lt ht
  have ha : 0 < 1-a := (chain.valid (show Active 41 41 from ⟨le_rfl,rfl⟩) hu).1
  have hc : 0 < c := by unfold c Mass.factor; positivity
  refine ⟨[33,35,37,39,41].map build,?_,?_⟩
  · intro d hd
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hd
    have h₀ : Active 41 m := by simp at hm; unfold Active; omega
    apply ChartHighRegular.valid chain hz ht hc
      (fun _ => div_nonneg (Nat.cast_nonneg _) JetBall.pos.le) h₀ false
    intro x hx
    unfold c a
    rw [show 2^90*Mass.factor 41 (coord window width z)*(x/Mass.factor m (coord window width z)) =
      2^90*(Mass.factor 41 (coord window width z)/Mass.factor m (coord window width z))*x by ring]
    exact ChartHighRegular.accepts_sound hz (normalized_fits m false) (fits ..)
      (List.all_eq_true.mp seeds_ok m hm)
      (((Ball.scalar_has z _).mul (ChartHighRegular.ratio ha h₀ hz) hz).mul hx hz)
  · intro F hf m hm
    have hi : m ∈ [33,35,37,39,41] := by simp [active] at hm; simp; omega
    exact (unscale_iff hc).mp (hf _ (List.mem_map_of_mem (f := build) hi))

private theorem attain (hz : |z| ≤ 1) (hu : off 41 u = (centerQ:ℝ)+(slopeQ:ℝ)*z)
    (hf : BaseRows F z (off 41 u) (2^90*Mass.factor 41 (off 41 u))) :
    Regular.At den (F (1-off 41 u) (off 41 u) 41 false) ∧
    ∀ (v : Fin 41 → ℕ) (p : Pattern), Regular.Shape v p → p.SortedGE → p.sum = 8 →
      Regular.At (zero p) (Moments.positive F (1-off 41 u) (off 41 u) v) := by
  have ha : off 41 u ∈ Set.Icc (0.12505:ℝ) 0.12645 := by
    rw [hu]; norm_num [centerQ,slopeQ]; constructor <;> linarith only [(abs_le.mp hz).1,(abs_le.mp hz).2]
  have he := scaler ha
  refine ⟨within_at covered.1 hz he (hf 41 (by decide)),?_⟩
  intro v p hs hp hd
  have ht := List.all_eq_true.mp covered.2 p (Regular.patterns_mem hs.positive hd.le)
  rw [ite_eq_left ⟨hd,hp⟩] at ht
  have hb : Signed.Window.aBall.Has z (off 41 u) := by
    rw [hu]; exact Ball.affine_has _ _ _
  exact within_at ht hz he (octic hz hb (by linarith only [ha.1]) (by linarith only [ha.2]) hf hs hp hd)

end
end Ordinary

open Ordinary

theorem zero_at {u : ℝ} (hu : u ∈ Set.Icc (2401/400:ℝ) 6.057) :
    Certified (fun F => Regular.At den (F (1-off 41 u) (off 41 u) 41 false) ∧
      ∀ (v : Fin 41 → ℕ) (p : Pattern), Regular.Shape v p → p.SortedGE → p.sum = 8 →
        Regular.At (zero p) (Moments.positive F (1-off 41 u) (off 41 u) v)) := by
  let z := (u-6.03)/0.028
  have hz : |z| ≤ 1 := by
    unfold z
    rw [abs_le,le_div_iff₀ (by norm_num),div_le_iff₀ (by norm_num)]
    constructor <;> linarith only [hu.1,hu.2]
  have he : off 41 u = (centerQ:ℝ)+(slopeQ:ℝ)*z := by
    norm_num [off,centerQ,slopeQ,z]; ring
  obtain ⟨d,hv,hd⟩ := records hz
  refine ⟨d,hv,?_⟩
  intro F hf
  have h := hd F hf
  rw [coord_eq,← he] at h
  exact attain hz he h

end SphericalCovering.ChartEarly.Sharp
