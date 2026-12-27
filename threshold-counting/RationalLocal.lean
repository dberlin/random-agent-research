module

public import IntegerCounting
public import RationalTurn

@[expose] public section

namespace ThresholdCounting
open Finset

/-- Signed odd frequencies as rationals, including the zero block. -/
def rationalFreq {b : ℕ} : Block b → ℕ → ℚ
  | none, _ => 0
  | some p, j =>
    (if p.1 then 1 else -1) * ((2 * (start p.2.val + (j : ℚ)) + 1) / (2 * half b))

@[simp] lemma rationalFreq_cast {b : ℕ} (p : Block b) (j : ℕ) :
    (rationalFreq p j : ℝ) = freq p j := by
  cases p with
  | none => simp [rationalFreq, freq]
  | some p => cases h : p.1 <;> simp [rationalFreq, freq, sign, oddTurn, h]

/-- The precision schedule needs just the number of boxes and summands. -/
def localAccuracy (ε : ℚ) (boxes summands : ℕ) : ℚ :=
  ε / (8 * boxes * (summands + 1))

variable {K I : Type} [DecidableEq K] {A : I → Type} {J : K → Type}
    {b : K → ℕ} {d : ℕ}

/-- The caller supplies the mixed-radix order as a list; the computation
does not use a classical enumeration of a finite set. -/
def rationalLocalPhase (order : List K) (precision : ℕ) (f : ∀ i, J i → LocalScore A d)
    (p : Box b) (t : ℕ) (r : Σ i, J i) (x : Word A) : ℚ × ℚ :=
  rationalTurn precision (rationalFreq (p r.1) (slot p order t r.1) * (f r.1 r.2).value x)

noncomputable def orderedLocalPhase (order : List K) (f : ∀ i, J i → LocalScore A d)
    (p : Box b) (t : ℕ) (r : Σ i, J i) (x : Word A) :=
  turn (freq (p r.1) (slot p order t r.1) * (f r.1 r.2).value x)

theorem rationalLocalPhase_ordered (order : List K) {δ : ℚ} (hδ : 0 < δ)
    (f : ∀ i, J i → LocalScore A d) (p : Box b) (t : ℕ) (r : Σ i, J i) (x : Word A) :
    ‖phaseValue (rationalLocalPhase order (phasePrecision δ) f p t r x)‖ ≤ 1 ∧
    ‖orderedLocalPhase order f p t r x -
      phaseValue (rationalLocalPhase order (phasePrecision δ) f p t r x)‖ ≤ δ := by
  unfold rationalLocalPhase orderedLocalPhase
  simpa only [Rat.cast_mul, rationalFreq_cast, Rat.cast_intCast] using
    rationalTurn_precision hδ (rationalFreq (p r.1) (slot p order t r.1) * (f r.1 r.2).value x)

theorem rationalLocalPhase_factors (order : List K) (precision : ℕ)
    (f : ∀ i, J i → LocalScore A d) (p : Box b) (t : ℕ) (r : Σ i, J i) :
    Factors A d (fun x => phaseValue (rationalLocalPhase order precision f p t r x)) := by
  refine Factors.table (f r.1 r.2).scope _ (f r.1 r.2).size (fun _ => (rationalTurn_spec _ _).1) ?_
  intro x y hy
  unfold rationalLocalPhase
  rw [(f r.1 r.2).localValue x y hy]

variable [Fintype K]

/-- Drop-in estimate for the panel used in `IntegerCounting`. -/
theorem rationalLocalPhase_spec {δ : ℚ} (hδ : 0 < δ) (f : ∀ i, J i → LocalScore A d)
    (p : Box b) (t : Fin (volume p)) (r : Σ i, J i) (x : Word A) :
    ‖phaseValue (rationalLocalPhase univ.toList (phasePrecision δ) f p t.val r x)‖ ≤ 1 ∧
    ‖localPhase f p t r x -
      phaseValue (rationalLocalPhase univ.toList (phasePrecision δ) f p t.val r x)‖ ≤ δ :=
  rationalLocalPhase_ordered _ hδ f p t.val r x

/-- The full budget used by `packed_counting`, now for an arbitrary order. -/
theorem rationalLocalPhase_counting [∀ i, Fintype (J i)] (order : List K) {ε : ℚ}
    (he : 0 < ε) (f : ∀ i, J i → LocalScore A d) (p : Box b) (t : ℕ) (r : Σ i, J i)
    (x : Word A) :
    let δ := localAccuracy ε (Fintype.card (Box b)) (Fintype.card (Σ i, J i))
    ‖orderedLocalPhase order f p t r x -
      phaseValue (rationalLocalPhase order (phasePrecision δ) f p t r x)‖ ≤
        (ε : ℝ) / (8 * Fintype.card (Box b) * (Fintype.card (Σ i, J i) + 1)) := by
  let δ := localAccuracy ε (Fintype.card (Box b)) (Fintype.card (Σ i, J i))
  have hd : 0 < δ := by unfold δ localAccuracy; positivity
  exact (rationalLocalPhase_ordered order hd f p t r x).2.trans_eq (by
    unfold δ localAccuracy; push_cast; rfl)
end ThresholdCounting
