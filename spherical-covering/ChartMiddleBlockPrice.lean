module

public import ChartMiddleBlockSite
public import ChartHighQuotientSeries

@[expose] public section
namespace SphericalCovering.ChartMiddle.Block
open ChartHighQuotient ChartQuotient ChartGaussian ChartGaussian.Moments
open ChartGaussian.Moments.Mass.Taylor ChartConcentration Real Set ChartQuotient.Input
open Polynomial (C X)

/-- A closed subinterval of the normalized mass panel. -/
structure Patch where
  panel : Panel
  mid : ℚ
  rad : ℚ

namespace Patch
variable (a : Patch)

def lo := a.panel.center+a.panel.radius*(a.mid-a.rad)
def hi := a.panel.center+a.panel.radius*(a.mid+a.rad)

/-- Shift the signed residual, not the two price columns separately. -/
def move : Tape → Tape
  | [] => []
  | i::l => let t := move l
            plus (i::times (rat a.rad) t) (times (rat a.mid) t)

def localModel (m : Model) : Model := ⟨a.move m.poly,m.err⟩

lemma move_tracks {t : Tape} {p : Polynomial ℝ} (h : Tracks t p) :
    Tracks (a.move t) (p.comp (C (a.mid:ℝ)+C ((a.rad:ℝ))*Polynomial.X)) := by
  open Polynomial in
    induction h with
    | nil => rw [zero_comp]; exact .nil
    | @cons d x l p ha _ ih =>
      have h₁ := ih.times (rat_at a.rad)
      have h₂ := ih.times (rat_at a.mid)
      rw [move,add_comp,C_comp,mul_comp,X_comp]
      have t := (Tracks.cons ha h₁).add h₂
      rw [add_assoc,add_comm (Polynomial.X * _),mul_left_comm Polynomial.X (C _),← mul_assoc,← add_mul] at t
      exact t

def positive (m : Model) := let d := (a.localModel m).lower; decide ((d.err:ℤ) < d.mid)

theorem positive_at {x z : ℝ} {m : Model} {A : Ball} (h : m.Fits A) (hp : a.positive m = true)
    (hr : 0 < (a.rad:ℝ)) (hz : z ∈ Icc ((a.mid:ℝ)-a.rad) ((a.mid:ℝ)+a.rad)) (hx : A.Has z x) : 0 < x := by
  let y := (z-a.mid)/((a.rad:ℝ))
  have hy : |y| ≤ 1 := by unfold y; rw [abs_le,le_div_iff₀ hr,div_le_iff₀ hr]; constructor <;> linarith [hz.1,hz.2]
  let B : Ball := ⟨A.localPoly (a.mid:ℝ) ((a.rad:ℝ)),A.err⟩
  have hf : (a.localModel m).Fits B := ⟨a.move_tracks h.poly,h.err⟩
  have hh : B.Has y x := by
    simp only [Ball.Has,B,Ball.localPoly,Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_C,
      Polynomial.eval_mul,Polynomial.eval_X,show (a.mid:ℝ)+(a.rad:ℝ)*y = z by unfold y; field_simp; ring]
    exact hx
  have he := of_decide_eq_true hp
  have hv : 0 < (a.localModel m).lower.span.lo := div_pos (sub_pos.mpr (by exact_mod_cast he)) JetBall.pos
  exact hv.trans_le ((JetBall.has_iff.mp hf.lower).1.trans (hh.bounds hy (by norm_num)).1)

def KModel := Model.affine (rat a.panel.center) (rat a.panel.radius)

def residualModel (s : Site) :=
  let D := a.panel.D.model
  let P := a.panel.P.model
  let X := Model.scalar (ChartHighQuotient.lift s.h)
  let E := Model.scalar (ChartHighQuotient.lift s.ell)
  let M := Model.scalar (ChartHighQuotient.lift s.mult)
  let V := Model.scalar (ChartHighQuotient.lift (s.cell.tail 46))
  let n := Model.scalar (rat 46)
  let w := ((Model.scalar (rat (46+225/1000))).mul D).sub (V.mul (P.add (n.mul D)))
  (w.mul a.KModel).sub ((((n.mul M).mul X).mul (X.sub (E.mul a.KModel))).mul D)

def check (s : Site) :=
  decide (0 < a.panel.radius ∧ 0 < a.rad ∧ -1 ≤ a.mid-a.rad ∧ a.mid+a.rad ≤ 1 ∧ 0 < a.lo) &&
  a.positive a.panel.D.model && a.positive (a.residualModel s)

set_option maxHeartbeats 1600000

theorem price {s : Site} (hs : s.Facts) (hp : a.panel.Good) (ha : a.check s = true)
    {K : ℝ} (hk : K ∈ Icc (a.lo:ℝ) (a.hi:ℝ)) : budget 46 s.t K ≤ 225/1000 := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ha
  obtain ⟨⟨⟨h₁,h₂,h₃,h₄,h₅⟩,h₆⟩,h₇⟩ := ha
  have hr : 0 < (a.panel.radius:ℝ) := by exact_mod_cast h₁
  have hw : 0 < (a.rad:ℝ) := by exact_mod_cast h₂
  have hk' : 0 < K := lt_of_lt_of_le (by exact_mod_cast h₅) hk.1
  let z := (K-a.panel.center)/a.panel.radius
  have he : a.panel.value z = K := by unfold Panel.value z; field_simp; ring
  have hz : z ∈ Icc ((a.mid:ℝ)-a.rad) ((a.mid:ℝ)+a.rad) := by
    unfold lo hi at hk
    push_cast at hk
    unfold z; constructor
    · rw [le_div_iff₀ hr]; linarith only [hk.1]
    · rw [div_le_iff₀ hr]; linarith only [hk.2]
  have hu : |z| ≤ 1 := abs_le.mpr ⟨le_trans (by exact_mod_cast h₃) hz.1,hz.2.trans (by exact_mod_cast h₄)⟩
  obtain ⟨D,P,hD,hP,hprice⟩ := hp.price z hu
  rw [he] at hprice
  have hd : 0 < D := a.positive_at a.panel.D.fits h₆ hw hz hD
  have hsite := hs.inside K
  have hV := ChartHighQuotient.lift_at (B := s.cell.tail 46) hs.tail
  have hX := ChartHighQuotient.lift_at (B := s.h) hsite.h
  have hE := ChartHighQuotient.lift_at (B := s.ell) hsite.ell
  have hM := ChartHighQuotient.lift_at (B := s.mult) hsite.mult
  have hr' := rat_at (46+225/1000)
  have hn := rat_at 46
  push_cast at hr' hn
  have hg := Model.affine_at (rat_at a.panel.center) (rat_at a.panel.radius)
  have hf := (Model.scalar_at hr').mul a.panel.D.fits
  have hN := Model.scalar_at hn
  have hA := Model.scalar_at hX
  have hB := hf.sub ((Model.scalar_at hV).mul (a.panel.P.fits.add (hN.mul a.panel.D.fits)))
  have hC := (((hN.mul (Model.scalar_at hM)).mul hA).mul
      (hA.sub ((Model.scalar_at hE).mul hg))).mul a.panel.D.fits
  have hK := Ball.affine_has z (a.panel.center:ℝ) (a.panel.radius:ℝ)
  unfold Panel.value at he
  rw [he] at hK
  have hp := (Ball.scalar_has z (46:ℝ))
  have hm := Ball.scalar_has z (exitH 45 s.t)
  have ht := a.positive_at ((hB.mul hg).sub hC) h₇ hw hz
    (((((Ball.scalar_has z _).mul hD hu).sub ((Ball.scalar_has z _).mul
      (hP.add (hp.mul hD hu)) hu)).mul hK hu).sub
     ((((hp.mul (Ball.scalar_has z _) hu).mul hm hu).mul
       (hm.sub ((Ball.scalar_has z _).mul hK hu)) hu).mul hD hu))
  change 0 < ((46+225/1000)*D - (exitPsi 46 s.t)⁻¹*(P+46*D))*K -
    46*multiplier 46 s.t*exitH 45 s.t*(exitH 45 s.t-exitEll 46 s.t*K)*D at ht
  unfold budget
  rw [hprice,div_eq_mul_inv]
  norm_num only [Nat.cast_ofNat,Nat.reduceSub]
  field_simp
  rw [div_eq_mul_inv]
  linarith only [ht]

end Patch
end SphericalCovering.ChartMiddle.Block
