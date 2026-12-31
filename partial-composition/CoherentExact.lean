module

public import CoherentTapes
public import EntangledMessages
import all EntangledMessages

@[expose] public section
noncomputable section
namespace PartialComposition.Pattern.Entangled.Coherent
variable {I : Type} {f : Promise (Cube I)} {c : ℕ} {d : ℝ}
local notation "L" => Alice I (Fin 2)
local notation "R" => Bob I (Fin 2)

/-- A single specified acceptance matrix: correct with certainty on the
    promise, and output false on every unspecified pair. -/
def report (f : Promise (Cube I)) (x : L) (y : R) : ℝ :=
  if (f (gadget x y)).getD false then 1 else 0

lemma report_correct (f : Promise (Cube I)) : Correct f (report f) := by
  intro x y b legal
  cases b <;> norm_num [report,legal]

/-- The lower quantifier includes all mixtures, with correctness required
    only after taking the mean. The upper bound implements the full matrix. -/
def Communication (f : Promise (Cube I)) (d : ℝ) (n : ℕ) : Prop :=
  (∀ (c : ℕ) (p : L → R → ℝ), Mixed c p → Correct f p → d ≤ c) ∧
    Mixed n (report f) ∧ Correct f (report f)

lemma Mixed.gamma {q : L → R → ℝ} (h : Mixed c q) : gamma₂ (bias q) ≤ (4:ℝ)^c :=
  gamma_bias (mixed_iff.mp h)

variable [Fintype I]

/-- Use the actual qubit transmission protocol with the decoder for the
    false-completed function. No cost is charged for either local output. -/
theorem exact_upper (f : Promise (Cube I)) : Mixed (2 * Fintype.card I) (report f) := by
  let g : Promise (Cube I) := fun z => some ((f z).getD false)
  obtain ⟨send,decode,ok⟩ := (one_way g).2
  have e (x : L) (y : R) : decode (send x) y = (f (gadget x y)).getD false := ok x y _ rfl
  obtain ⟨B,inst,enc,dec,recover,h⟩ := transmit (Bob I (Fin 2)) _ send
  apply mixed_iff.mpr
  refine ⟨_,_,_,_,_,_,_,_,_,_,h,Or.inr ⟨fun y j => decode (dec j) y,?_⟩⟩
  intro x y
  simp only [report,answer,recover,e]

lemma of_cost (h : Cost f d) : Communication f d (2 * Fintype.card I) :=
  ⟨fun c p protocol => h c p (mixed_iff.mp protocol),exact_upper f,report_correct f⟩

/-- Finite, including the empty promise, degree zero and cost zero.
    No assumed estimate for general communication protocols is used. -/
theorem finite_bounds (f : Promise (Cube I)) :
    Communication f (((bdeg f:ℝ)/26-3)/2) (2 * Fintype.card I) := by
  apply of_cost
  rcases Nat.eq_zero_or_pos (bdeg f) with h|h
  · intro c _ _ _
    rw [h,Nat.cast_zero]
    linarith only [Nat.cast_nonneg (α:=ℝ) c]
  exact communication (lower_of_pos h)

lemma of_calibrated (h : Calibrated f 2 (d/(52*2))) :
    Communication f (d/104) (2 * Fintype.card I) := by
  rw [show (52:ℝ)*2 = 104 by norm_num] at h
  exact of_cost (cost h)

end PartialComposition.Pattern.Entangled.Coherent
