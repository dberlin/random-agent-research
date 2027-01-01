module

public import PromiseEndpointGraded

@[expose] public section
noncomputable section
namespace PartialComposition.Endpoint
open Finset Real Spectral
open scoped Classical

/-- A finite real trigonometric polynomial, with an explicit cost on every
product. Natural unit frequencies are allowed with both signs. -/
inductive Trig : ℕ → (ℝ → ℝ) → Prop where
  | const {d} (c : ℝ) : Trig d (fun _ => c)
  | cos {d} (i : ℤ) (cost : i.natAbs ≤ d) : Trig d (fun t => Real.cos (i*t))
  | sin {d} (i : ℤ) (cost : i.natAbs ≤ d) : Trig d (fun t => Real.sin (i*t))
  | add {d f g} : Trig d f → Trig d g → Trig d (fun t => f t + g t)
  | mul {d i j f g} : Trig i f → Trig j g → i+j ≤ d → Trig d (fun t => f t * g t)

namespace Trig
variable {d : ℕ} {f g : ℝ → ℝ}

lemma scale (h : Trig d f) (a : ℝ) : Trig d (fun t => f t*a) :=
  .mul h (.const (d:=0) a) le_rfl

lemma sum {A : Type} (s : Finset A) (p : A → ℝ → ℝ) (h : ∀ i ∈ s, Trig d (p i)) :
    Trig d (fun t => ∑ i ∈ s, p i t) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact .const _
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

lemma zero_order (h : Trig d f) (zero : d = 0) (t : ℝ) : f t = f 0 := by
  induction h with
  | const => rfl
  | cos i h => simp [show i = 0 by omega]
  | sin i h => simp [show i = 0 by omega]
  | add _ _ a b => exact congrArg₂ (· + ·) (a zero) (b zero)
  | mul _ _ _ a b => exact congrArg₂ (· * ·) (a (by omega)) (b (by omega))

lemma cos_nat (n : ℕ) : Trig n (fun t => Real.cos (n*t)) := by
  simpa only [Int.cast_natCast] using Trig.cos (d:=n) (n:ℤ) (by simp)

lemma sin_nat (n : ℕ) : Trig n (fun t => Real.sin (n*t)) := by
  simpa only [Int.cast_natCast] using Trig.sin (d:=n) (n:ℤ) (by simp)

/-- For a high frequency sum the links are matched, so the sum angle
cancels exactly; for a low sum no cancellation hypothesis is needed. -/
lemma block (i j d : ℕ) (M N P Q : ℝ)
    (far : i+d < j ∨ j+d < i → M = 0 ∧ N = 0 ∧ P = 0 ∧ Q = 0)
    (link : d < i+j → M = Q ∧ P = -N) :
    Trig d (fun t => Real.cos (i*t)*Real.cos (j*t)*M + Real.cos (i*t)*Real.sin (j*t)*N +
      Real.sin (i*t)*Real.cos (j*t)*P + Real.sin (i*t)*Real.sin (j*t)*Q) := by
  by_cases small : i+j ≤ d
  · exact (((((cos_nat i).mul (cos_nat j) small).scale M).add
      (((cos_nat i).mul (sin_nat j) small).scale N)).add
      (((sin_nat i).mul (cos_nat j) small).scale P)).add
      (((sin_nat i).mul (sin_nat j) small).scale Q)
  by_cases apart : i+d < j ∨ j+d < i
  · obtain ⟨a,b,c,e⟩ := far apart
    simp only [a,b,c,e,mul_zero,add_zero]; exact .const _
  obtain ⟨e,f⟩ := link (not_le.mp small)
  have v : ((i:ℤ)-j).natAbs ≤ d := by omega
  convert ((Trig.cos _ v).scale Q).add ((Trig.sin _ v).scale (-N)) using 1
  funext t
  rw [e,f,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,sub_mul,cos_sub,sin_sub]
  ring

end Trig
end PartialComposition.Endpoint
