module

public import AngularRootBoxes
public import AngularRootTransform
public import AngularRootOffAxis

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell
open Set BernsteinCone Exterior Exterior.C16.Cone

/-- A single truncated power table per channel. Only the weight table
changes at the sign boundary. The degree bounds include zero coefficients. -/
structure Tables (dt dx : ℕ) where
  d : ℕ → ℕ → ℝ
  e : ℕ → ℕ → ℝ
  z : ℕ → ℕ → ℝ
  v : Box → ℕ → ℕ → ℝ

namespace Tables
variable {dt dx : ℕ} (a : Tables dt dx)

def Fits : Prop := ∀ T ∈ Icc (0:ℝ) 1, ∀ x ∈ Icc (-3.5:ℝ) 3.5, x ≠ axis 46 6.5 T →
  let r := axis 46 6.5 T
  let w := fun c => Transform.eval dt dx c T (x/3.5)
  |diffAt r (diffAt r (OffAxis.U T)) x - w a.d| ≤ 9.8e-7 ∧
  |diffAt r (OffAxis.V T) x - w a.e| ≤ 9.8e-7 ∧
  |angularN 46 x - w a.z| ≤ 1e-6 ∧ ∀ b : Box, w (a.v b)-1e-6 ≤ b.weight x

def Checked (b : Box) : Prop :=
  ∀ p : Fin (dt+1) × Fin (dx+1),
    let z := fun c => Transform.controls dt dx b.top b.lo b.hi c p
    Cone 7 500 18 (z a.d - 1e-6) (z (a.v b) - 1e-6) (|z a.z| + 1e-6) (|z a.e| + 1e-6)

private def flat {ι : Type} [Fintype ι] (w : Weights ι) (e : Fin (Fintype.card ι) ≃ ι) :
    Weights (Fin (Fintype.card ι)) where
  val i := w.val (e i)
  nonneg i := w.nonneg (e i)
  total := (e.sum_comp w.val).trans w.total

private lemma mean_flat {ι : Type} [Fintype ι] (w : Weights ι) (e : Fin (Fintype.card ι) ≃ ι)
    (f : ι → ℝ) : (flat w e).mean (fun i => f (e i)) = w.mean f :=
  e.sum_comp (fun i => w.val i*f i)

variable {a}

theorem control {b : Box} (hf : a.Fits) (hc : a.Checked b) : b.Control := by
  intro s hs t ht x T ex et hne ht' hx _ hw
  let w := (bernstein dt t ht.1 ht.2).tensor (bernstein dx s hs.1 hs.2)
  let f := (Fintype.equivFin (Fin (dt+1) × Fin (dx+1))).symm
  let C (p : ℕ → ℕ → ℝ) := Transform.controls dt dx b.top b.lo b.hi p
  have mean (p) : (flat w f).mean (fun i => C p (f i)) = Transform.eval dt dx p T (x/3.5) := by
    rw [mean_flat,Transform.mean_controls dt dx b.top b.lo b.hi p ht hs]
    rw [et,ex,Box.tAt,Box.xAt, mul_comm t]
    congr 1
    ring
  obtain ⟨hd,he,hz,hv⟩ := hf T ht' x hx hne
  obtain ⟨hd',he'⟩ := OffAxis.finite ht' hx hne
  refine ⟨⟨_,flat w f,fun i => C a.d (f i),fun i => C a.e (f i),fun i => C (a.v b) (f i),
    fun i => C a.z (f i),?_,?_,?_,?_,fun i => hc (f i)⟩⟩
  · rw [mean]
    linarith only [(abs_le.mp hd'.2.2.2.2).1,(abs_le.mp hd).1]
  · rw [mean]
    have h : (1:ℝ)/10^47 + 9.8e-7 ≤ 9.9e-7 := by norm_num
    exact (abs_sub_le _ _ _).trans ((add_le_add he'.2.2.2.1 he).trans h)
  · rw [mean,hw]; exact hv b
  rw [mean]; exact hz

theorem controls (hf : a.Fits) (hc : ∀ b, a.Checked b) : Controls :=
  controls_of_boxes (control hf (hc _)) (control hf (hc _)) (control hf (hc _))

end Tables
end SphericalCovering.AngularLoss.AngularRoot.Cell
