module

public import RationalExecute

@[expose] public section

namespace ThresholdCounting.ProductPanel
open Finset

variable {K I : Type} {A : I → Type} {J : K → Type} {d : ℕ} {ε : ℚ}

/-- Use the same order for summands as in the input; put the threshold first. -/
def termOrder (ko : Order K) (js : ∀ i, Order (J i)) : Order (Σ i, Option (J i)) where
  items := ko.items.sigma fun i => none :: (js i).items.map some
  unique := ko.unique.sigma fun i => List.nodup_cons.mpr
    ⟨by simp, (js i).unique.map (Option.some_injective _)⟩
  all := by
    rintro ⟨i,_|j⟩
    · exact List.mem_sigma.mpr ⟨ko.all i,by simp⟩
    · exact List.mem_sigma.mpr ⟨ko.all i,by simp [(js i).all j]⟩

variable [Fintype K] [DecidableEq K] [∀ i, Fintype (J i)]
    [DecidableEq I] [∀ i, DecidableEq (A i)]

def solve (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (io : Order I)
    (ko : Order K) (js : ∀ i, Order (J i)) (he : 0 < ε)
    (f : ∀ i, J i → LocalFraction A d) (a : K → ℚ) :=
  let g := withThreshold f a
  execute w letters io ko (termOrder ko js) (inputBits g) he (clearFractions g)

variable [Fintype I] [∀ i, Fintype (A i)]

/-- A certificate for a particular run. The error, support, exact length and
invocation upper bound all refer to the same output, not separate witnesses. -/
def Accurate {n : ℕ} (w : ∀ i, A i → ℚ) (out : Word A → K → Bool) (b : K → ℕ)
    (d : ℕ) (ε : ℚ) (run : (Fin n → Word A) × ℕ) : Prop :=
  n = trials I (Tests b ε) (tolerance b ε) ∧
  (∀ j, 0 < wordMass w (run.1 j)) ∧
  (∀ event : (K → Bool) → Bool,
    eventFrequency run.1 (event ∘ out) ∈ Set.Icc (0 : ℚ) 1 ∧
    |eventFrequency run.1 (event ∘ out) - eventMass w (event ∘ out)| ≤ 3 * ε / 4) ∧
  (∀ M : ℝ, 1 ≤ M → (∀ i, (Fintype.card (A i) : ℝ) ≤ M) →
    (run.2 : ℝ) ≤ (64 * Fintype.card (Tests b ε) * (max 1 (Fintype.card I : ℝ)) ^ 2 * M *
      Fintype.card (Box b) / ε) ^ (9 * (2 ^ d - 1)))

theorem solve_spec (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (io : Order I)
    (ko : Order K) (js : ∀ i, Order (J i)) (he : 0 < ε) (hr : ε ≤ 1)
    (f : ∀ i, J i → LocalFraction A d) (a : K → ℚ)
    (hw : ∀ i u, 0 ≤ w i u) (total : ∀ i, ∑ u, w i u = 1) :
    Accurate w (comparisons LocalFraction.value f a) (inputBits (withThreshold f a)) d ε
      (solve w letters io ko js he f a) := by
  let g := withThreshold f a
  let b := inputBits g
  have hs (x : Word A) (i : K) : |scores (clearFractions g) x i| < half (b i) := by
    rw [← Int.natCast_natAbs,Nat.cast_lt]
    exact lt_of_le_of_lt (scoreBound_valid g x i) (extraBits_half _)
  obtain ⟨support,events⟩ := execute_spec w letters io ko (termOrder ko js) b he
    (clearFractions g) hw total hs
  have e : (fun x => answers (scores (clearFractions g) x)) = comparisons LocalFraction.value f a :=
    funext (threshold_answers f a)
  rw [e] at events
  refine ⟨?_,support,events,fun M hm ha => execute_cost w letters io ko (termOrder ko js) b he hr
    (clearFractions g) hm ha⟩
  exact (count_eq io (panelRoster ko b he) (precision b ε)).trans (by rw [precision_cast])

/-- Literal rational input, without any precomputed common denominators or caps. -/
def tables (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (io : Order I)
    (ko : Order K) (js : ∀ i, Order (J i)) (he : 0 < ε)
    (f : ∀ i, J i → RationalTable A d) (a : K → ℚ) :=
  solve w letters io ko js he (fun i j => (f i j).fraction) a

theorem tables_spec (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (io : Order I)
    (ko : Order K) (js : ∀ i, Order (J i)) (he : 0 < ε) (hr : ε ≤ 1)
    (f : ∀ i, J i → RationalTable A d) (a : K → ℚ)
    (hw : ∀ i u, 0 ≤ w i u) (total : ∀ i, ∑ u, w i u = 1) :
    Accurate w (comparisons RationalTable.value f a)
      (inputBits (withThreshold (J := J) (fun i j => (f i j).fraction) a)) d ε
      (tables w letters io ko js he f a) := by
  have h := solve_spec w letters io ko js he hr (fun i j => (f i j).fraction) a hw total
  have e : comparisons LocalFraction.value (J := J) (fun i j => (f i j).fraction) a =
      comparisons RationalTable.value f a := by
    funext x i; simp only [comparisons,RationalTable.fraction_value]
  rw [e] at h
  exact h

end ThresholdCounting.ProductPanel
