module

public import ProductLawConverse

@[expose] public section
noncomputable section
namespace PartialComposition.ProductLaw.Reflection
open Finset
open scoped Classical
variable {I : Type}

def turn (a : Cube I) (x : Cube I) : Cube I := fun i => if a i then x i else !(x i)

lemma twice (a : Cube I) : Function.Involutive (turn a) := by
  intro x
  funext i
  cases h : a i <;> simp [turn,h]

lemma signed (a x : Cube I) (i : I) : bit i (turn a x) = bit i a * bit i x := by
  cases h : a i <;> cases e : x i <;> simp [turn,bit,sgn,h,e]

lemma character (a x : Cube I) (J : Finset I) :
    walsh J (turn a x) = walsh J a * walsh J x := by
  simp only [walsh,signed,prod_mul_distrib]

def align (b : I → ℝ) : Cube I := fun i => decide (0 ≤ b i)

def amplitude (b : I → ℝ) : I → ℝ := fun i => |b i|

lemma signed_bias (b : I → ℝ) (i : I) : b i * bit i (align b) = amplitude b i := by
  rcases le_or_gt 0 (b i) with h|h
  · simp [bit,sgn,align,amplitude,h,abs_of_nonneg h]
  simp [bit,sgn,align,amplitude,h.not_ge,abs_of_neg h]

variable [Fintype I]

lemma density (b : I → ℝ) (x : Cube I) :
    prodDensity b (turn (align b) x) = prodDensity (amplitude b) x := by
  unfold prodDensity
  apply prod_congr rfl
  intro i _
  rw [signed,← mul_assoc,signed_bias]

lemma average (a : Cube I) (f : Cube I → ℝ) : unifAvg (fun x => f (turn a x)) = unifAvg f := by
  let e : Equiv.Perm (Cube I) := ⟨turn a,turn a,twice a,twice a⟩
  exact congrArg ((Fintype.card (Cube I):ℝ)⁻¹ • ·) (Equiv.sum_comp e f)

lemma coefficient (a : Cube I) (f : Cube I → ℝ) (J : Finset I) :
    walshCoeff (fun x => f (turn a x)) J = walsh J a * walshCoeff f J := by
  unfold walshCoeff
  rw [← average a (fun x => f (turn a x)*walsh J x),← unifAvg_mul_left]
  simp only [twice a _,character,mul_left_comm]

lemma degree {w : I → ℝ} {d : ℝ} (a : Cube I) {f : Cube I → ℝ} (h : HasWeightedDeg w d f) :
    HasWeightedDeg w d (fun x => f (turn a x)) := by
  intro J hJ
  rw [coefficient,h J hJ,mul_zero]

lemma feasible {w : I → ℝ} {d : ℝ} (a : Cube I) {f : Cube I → ℝ} {c : Convention}
    (h : Feasible c w d f) : Feasible c w d (fun x => f (turn a x)) := by
  obtain ⟨deg,extra⟩ := h
  refine ⟨degree a deg,?_⟩
  cases c with
  | unconstrained => trivial
  | nonneg => exact fun x => extra (turn a x)
  | massOne => exact (average a f).trans extra
  | prob => exact ⟨fun x => extra.1 (turn a x),(average a f).trans extra.2⟩

lemma distance (b : I → ℝ) (f : Cube I → ℝ) :
    unifAvg (fun x => |f (turn (align b) x) - prodDensity (amplitude b) x|) =
      unifAvg (fun x => |f x - prodDensity b x|) := by
  rw [← average (align b) (fun x => |f x-prodDensity b x|)]
  simp only [density]

/-- Exact symmetry of the optimization problem, including mass-one and
    positivity, without any closedness or attainment assumption. -/
theorem error (c : Convention) (w b : I → ℝ) (d : ℝ) :
    approxError c w b d = approxError c w (amplitude b) d := by
  unfold approxError
  apply congrArg sInf
  ext e
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact ⟨_,feasible (align b) hf,(distance b f).symm⟩
  rintro ⟨f,hf,rfl⟩
  refine ⟨_,feasible (align b) hf,?_⟩
  simpa only [twice (align b) _] using distance b (fun x => f (turn (align b) x))

end PartialComposition.ProductLaw.Reflection
