module

public import ChartEarlyMeanWindow

@[expose] public section
namespace SphericalCovering.ChartEarly.Wide
open ChartGaussian ChartGaussian.Moments ChartMiddle ChartMiddle.Cost ChartQuotient ChartHighQuotient
open ChartGaussian.Moments.Mass.Taylor

/-- The seven original numerical checks use the same moment semantics
as subsequent windows. No polynomial or mass data are recomputed here. -/
def window (i : ℕ) : MeanWindow.Window :=
  ⟨edge i,edge (i+1),E i,L i,cubes i,den i,zero i,scaleLimits i,cp i,data i⟩

variable {i : ℕ}

lemma Accepted.specialize (ok : Accepted i) : MeanWindow.Accepted (window i) :=
  ⟨ok.moved,ok.bases,ok.regular,ok.normal,ok.quotes,ok.raw⟩

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

noncomputable section
variable {u : ℝ}

private lemma bounds (hi : i < 7) : MeanWindow.InRange (window i) := by
  interval_cases i <;> decide +kernel

def table (i : ℕ) : Coupled.Table := MeanWindow.table (window i)
def affine (i : ℕ) := MeanWindow.affine (window i)
def panel (i : ℕ) := MeanWindow.panel (window i)

lemma fits (i : ℕ) : Coupled.Fits (bank i) (table i) := MeanWindow.fits (window i)
lemma aFits (i : ℕ) : (aModel i).Fits (affine i) := MeanWindow.aFits (window i)

def Seeds (i : ℕ) (z a : ℝ) (F : Base) := MeanWindow.Seeds (window i) z a F

structure Witness (i : ℕ) (u z : ℝ) (F : Base) : Prop where
  unit : |z| ≤ 1
  equation : off 41 u = (centerQ i:ℝ)+(slopeQ i:ℝ)*z
  range : off 41 u ∈ Set.Icc ((centerQ i:ℝ)-slopeQ i) ((centerQ i:ℝ)+slopeQ i)
  lower : 0 ≤ off 41 u
  upper : off 41 u < 1
  base : Seeds i z (off 41 u) F

lemma enclose {check : Base → Prop} (hi : i < 7) (ok : Accepted i)
    (hu : u ∈ Set.Icc (edge i:ℝ) (edge (i+1):ℝ))
    (f : ∀ z F, Witness i u z F → check F) : Certified check :=
  MeanWindow.enclose (bounds hi) ok.specialize hu fun z F h =>
    f z F ⟨h.unit,h.equation,h.range,h.lower,h.upper,h.base⟩

theorem Accepted.zero_at (ok : Accepted i) (hi : i < 7)
    (hu : u ∈ Set.Icc (edge i:ℝ) (edge (i+1):ℝ)) :
    Certified (fun F => Regular.At (den i) (F (1-off 41 u) (off 41 u) 41 false) ∧
      ∀ (v : Fin 41 → ℕ) (p : Pattern), Regular.Shape v p → p.SortedGE → p.sum = 8 →
        Regular.At (zero i p) (Moments.positive F (1-off 41 u) (off 41 u) v)) :=
  ok.specialize.zero_at (bounds hi) hu

theorem Accepted.ledger_checks (ok : Accepted i) (hi : i < 7)
    (hu : u ∈ Set.Icc (edge i:ℝ) (edge (i+1):ℝ)) (w : Fin 4 ↪ Fin 41) :
    Certified (fun F => RegularChecks F (((row i).choice w).input 6 (row i).δ) u) :=
  ok.specialize.ledger_checks (bounds hi) hu w

end
end SphericalCovering.ChartEarly.Wide
