module

public import LawReflection
public import TiltLaw
public import TiltGradient

@[expose] public section
noncomputable section
namespace PartialComposition.ProductLaw.Reflection
open Finset Real Tilt
open scoped Classical
variable {I : Type} [Fintype I] {w b : I → ℝ} {D : ℝ}

/-- A reflection also changes the sign of the parity test if it flips
    an odd number of coordinates. -/
def transport (a : Cube I) (f : Cube I → ℝ) (x : Cube I) := walsh univ a * f (turn a x)

lemma transport_twice (a : Cube I) (f : Cube I → ℝ) : transport a (transport a f) = f := by
  funext x
  rw [transport,transport,twice a x,← mul_assoc,← sq,walsh_sq,one_mul]

lemma admissible (a : Cube I) {f : Cube I → ℝ} (h : f ∈ tests w D) :
    transport a f ∈ tests w D := by
  constructor
  · intro x
    rw [transport,abs_mul,abs_walsh,one_mul]
    exact h.1 _
  intro J hJ
  unfold walshCoeff transport
  simp only [mul_assoc,unifAvg_mul_left]
  exact mul_eq_zero.mpr (.inr (degree a h.2 J hJ))

lemma correlate (b : I → ℝ) (f : Cube I → ℝ) :
    value (amplitude b) (transport (align b) f) = value b f := by
  unfold value
  rw [← average (align b) (fun x => prodDensity b x * walsh univ x * f x)]
  apply congrArg unifAvg
  funext x
  rw [density,character,transport]
  ring

theorem reflected_capacity (w b : I → ℝ) (D : ℝ) :
    capacity w b D = capacity w (amplitude b) D := by
  apply le_antisymm
  · obtain ⟨f,hf,e⟩ := (maximum w b D).1
    exact (maximum _ _ _).2 ⟨_,admissible (align b) hf,(correlate b f).trans e⟩
  obtain ⟨f,hf,e⟩ := (maximum w (amplitude b) D).1
  refine (maximum _ _ _).2 ⟨_,admissible (align b) hf,?_⟩
  rw [← correlate b,transport_twice,e]

/-- The absolute values enter only the parameters of the tilt. The
    optimization at each endpoint is under the original, signed law. -/
theorem signed_tilt {t A : ℝ} (hw : ∀ i, 0 < w i) (hb : ∀ i, |b i| ≤ 1)
    (ht : 0 ≤ t) (ha : 0 < A) (D : ℝ) :
    let G := scale w (amplitude b)
    let R := center w (amplitude b) t
    let V := spread w (amplitude b) t
    HasDerivAt (fun u => log (G u)) (-R) t ∧
      capacity w b D ≤ exp (t*D)*G t ∧
      exp (t*(R-A))*G t*(1-π^2*V/(2*A^2)) ≤ capacity w b (R+A) := by
  intro G R V
  refine ⟨Tilt.gradient (b:=amplitude b) w (fun i => ⟨abs_nonneg _,hb i⟩) t,?_⟩
  rw [reflected_capacity w b D,reflected_capacity w b (R+A)]
  exact lawtilt (b:=amplitude b) hw (fun i => abs_nonneg _) hb ht ha D

end PartialComposition.ProductLaw.Reflection
