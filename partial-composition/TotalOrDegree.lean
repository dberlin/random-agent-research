module

public import SliceComposition

@[expose] public section
noncomputable section
namespace PartialComposition.Unbounded.TotalOr
open Real
open scoped Classical

/-- Positive iff at least one bit is true. -/
def output {k : ℕ} (x : Cube (Fin k)) := decide (∃ i, x i = true)

def problem (k : ℕ) : Promise (Cube (Fin k)) := fun x => some (output x)

def unitDegree (k : ℕ) (η : ℝ) : ℕ :=
  sInf {d | ∃ p, Deg (ordinary (Fin k)).coord d p ∧
    ∀ x, |p x - (if output x then 1 else 0)| ≤ η}

/-- Supplied small-error theorem of de Wolf, in the zero-one convention.
    No estimate outside the cited accuracy range is included. -/
def DeWolf (a b : ℝ) := ∀ (k : ℕ), 2 ≤ k → ∀ η : ℝ, 1/(2:ℝ)^k ≤ η → η ≤ 1/3 →
  a * √((k:ℝ)*log (1/η)) ≤ (unitDegree k η:ℝ) ∧
    (unitDegree k η:ℝ) ≤ b * √((k:ℝ)*log (1/η))

lemma recode (k : ℕ) (η : ℝ) :
    unitDegree k η = udeg (ordinary (Fin k)) (problem k) (2*η) := by
  have eq (d : ℕ) : (∃ p, Deg (ordinary (Fin k)).coord d p ∧
      ∀ x, |p x - (if output x then 1 else 0)| ≤ η) ↔
      ∃ p, Close (ordinary (Fin k)) (problem k) (2*η) d p := by
    constructor
    · rintro ⟨p,hp,e⟩
      refine ⟨_,(hp.smul 2).sub (Deg.constant 1),fun x c h => ?_⟩
      change some (output x) = some c at h
      obtain rfl := Option.some.inj h
      have z := abs_le.mp (e x)
      cases h : output x <;> simp [h,sgn,abs_le] at z ⊢ <;> constructor <;> linarith
    · rintro ⟨p,hp,e⟩
      refine ⟨_,(hp.add (Deg.constant 1)).div 2,fun x => ?_⟩
      have z := abs_le.mp (e x (output x) rfl)
      cases h : output x <;> simp [h,sgn,abs_le] at z ⊢ <;> constructor <;> linarith
  exact congrArg sInf (Set.ext eq)

lemma nonconstant {k : ℕ} (hk : 1 ≤ k) : Nonconstant (problem k) := by
  intro b
  cases b with
  | false => exact ⟨fun _ => false,by simp [problem,output]⟩
  | true =>
    have : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
    exact ⟨fun _ => true,by simp [problem,output]⟩

lemma monotone (k : ℕ) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    udeg (ordinary (Fin k)) (problem k) y ≤ udeg (ordinary (Fin k)) (problem k) x := by
  obtain ⟨p,d,e⟩ := udeg_spec (ordinary (Fin k)) (problem k) hx
  exact udeg_le ⟨d,fun z b l => (e z b l).trans h⟩

end PartialComposition.Unbounded.TotalOr
