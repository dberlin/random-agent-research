module

public import ChartEdge
public import ChartDerivBox

@[expose] public section
noncomputable section
namespace SphericalCovering.ChartEndpoint
open Real Set ChartConcentration ChartIdent ChartMesh ChartExitGrid ChartDerivBox ChartExitTail
open ChartGaussian.TestData ChartQuotient.Input ChartDerivBox.Bound

variable {n : ℕ} {r a b c z K u x D p : ℝ} {h : Initial n r} {I : Hull}

/-- Fixed endpoint data on the negative side need only the two cap
means and the transverse moment, not their derivatives. -/
structure Edge where
  h : Enclosure
  H : Enclosure
  ell : Enclosure

structure Edge.At (x : Edge) (n : ℕ) (c : ℝ) : Prop where
  mean : x.h.Contains (exitH (n-1) c)
  axial : x.H.Contains (exitH n c)
  transverse : x.ell.Contains (exitEll n c)

namespace Edge
variable (x y : Edge)

def southern (n : ℕ) (a b : ℝ) : Four Enclosure :=
  let d := 1-a^2
  let g := x.h.hi-a
  ⟨join x.H y.H,⟨0,g/√d⟩,
   ⟨1/(n:ℝ)-y.H.hi*g/d,1/(n:ℝ)-x.H.lo*(y.h.lo-b)⟩,⟨0,1/(n:ℝ)⟩⟩

variable {x y}
theorem south (hx : x.At n a) (hy : y.At n b) (hn : 3 < n)
    (ha : -1 < a) (hb : b ≤ 0) (hc : c ∈ Icc a b) (hH : 0 ≤ x.H.lo) (hh : b ≤ y.h.lo) :
    (x.southern y n a b).At (exitH n c) (exitL n c) (kappaOne n c) (kappaTwo n c) := by
  have hd : 0 < 1-a^2 := by nlinarith [hc.1,hc.2]
  have hg := sub_le_sub hx.mean.2 (le_refl a)
  have hp : 0 < exitH (n-1) a-a := sub_pos.mpr ((hc.1.trans (hc.2.trans hb)).trans_lt
    (Ray.H_pos (by omega : 2 < n-1) ⟨ha,(hc.1.trans (hc.2.trans hb)).trans_lt zero_lt_one⟩))
  have hpos := Ray.H_pos (by omega : 2 < n) (show b ∈ Ioo (-1:ℝ) 1 from
    ⟨ha.trans_le (hc.1.trans hc.2),hb.trans_lt zero_lt_one⟩)
  obtain ⟨axial,line,one,two⟩ := ChartEdge.south hn ha hb hc
  refine ⟨between hx.axial hy.axial axial,⟨line.1,line.2.trans (div_le_div_of_nonneg_right hg
    (sqrt_nonneg _))⟩,⟨?_,?_⟩,two⟩
  · exact le_trans (sub_le_sub_left (div_le_div_of_nonneg_right
      (mul_le_mul hy.axial.2 hg hp.le (hpos.le.trans hy.axial.2)) hd.le) _) one.1
  · exact one.2.trans (sub_le_sub_left (mul_le_mul hx.axial.1 (sub_le_sub hy.mean.1 le_rfl)
      (sub_nonneg.mpr hh) (hH.trans hx.axial.1)) _)

/-- The left test retains the better of the tangent and the gap floor. -/
def tangent (I : Hull) (y : Edge) :=
  (times I.mult (minus (times I.h y.ell) (times I.ell y.h))).lo-1

inductive Left (I : Hull) (y : Edge) (p : ℝ) : Prop where
  | first : p ≤ tangent I y → Left I y p
  | second : y.h.hi ≤ I.h.lo →
      p * (I.gap.hi*(2*I.gap.hi+(I.h.lo-y.h.hi))) ≤ (I.h.lo-y.h.hi)^2 → Left I y p

theorem Left.floor (s : Left I y p) (hi : I.Contains n h.t K) (hy : y.At n b)
    (hb : b ∈ Ioo (-1:ℝ) 1) (hc : c ∈ Ioo (-1:ℝ) 1) (hle : c ≤ b) : p ≤ exitP h.ref c := by
  cases s with
  | first hp =>
    have hm := mul hi.mult (sub (mul hi.h hy.transverse) (mul hi.ell hy.mean))
    exact hp.trans ((sub_le_sub hm.1 le_rfl).trans (ChartMoving.left h hc hb hle))
  | second h₁ h₂ =>
    have hn := h.dim
    have hgap : 0 < h.ref.h-h.t := sub_pos.mpr (exitH_bounds (by omega : 0 < n-1) h.ht).1
    have htop : h.ref.h-h.t ≤ I.gap.hi := hi.gap.2
    have hu := hgap.trans_le htop
    have hw := sub_nonneg.mpr h₁
    have he := (H_mono (by omega : 2 < n-1) hc hb hle).trans hy.mean.2
    have hm : I.h.lo-y.h.hi ≤ I.h.lo-exitH (n-1) c := sub_le_sub_left he _
    exact ((le_div_iff₀ (by positivity)).mpr h₂).trans
      (Price.quadratic hi (point _) hc hw hm)

end Edge

/-- Single scalar comparison for each of the four far-tail errors. -/
def cost : Channel → ℝ
  | .line | .kappa => 1
  | .transverse | .correction => 2

theorem tail (ch : Channel) (hi : I.Contains n h.t K) (hm : ChartRefine.mu n u ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Ioo (0:ℝ) 1) (hz : 0 ≤ z) (ht : z*I.gap.hi ≤ x-I.h.hi)
    (hs : cost ch ^ 2 ≤ D^2*(exp z-1-z)) : Block h.ref (ch.error n (ChartRefine.mu n u) h.t) D (Ico x 1) := by
  intro c hc
  have he : z*(h.ref.h-h.t) ≤ x-h.ref.h :=
    (mul_le_mul_of_nonneg_left hi.gap.2 hz).trans (ht.trans (sub_le_sub_left hi.h.2 _))
  have hp := ChartEdge.tail_floor hx hc hz he
  obtain ⟨hκ,hL,hT,hJ⟩ := ChartEdge.tail_error (h := h) hx hc hm
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) ?_ 2).trans (hs.trans (mul_le_mul_of_nonneg_left hp (sq_nonneg _)))
  cases ch with
  | kappa => exact (abs_of_nonneg (le_max_right _ _)).le.trans hκ
  | line => exact hL
  | transverse => exact hT
  | correction => exact hJ

end SphericalCovering.ChartEndpoint
