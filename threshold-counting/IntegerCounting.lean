module

public import Panel
public import Rounding

@[expose] public section

namespace ThresholdCounting
noncomputable section
open Finset
open scoped Classical

variable {K I : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]
    {A : I → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {J : K → Type} [∀ i, Fintype (J i)] {b : K → ℕ} {d : ℕ}

/-- Each summand reads just the indicated coordinates. -/
structure LocalScore (A : I → Type) (d : ℕ) where
  scope : Finset I
  size : scope.card ≤ d
  value : Word A → ℤ
  localValue : ∀ x y, (∀ i ∈ scope, x i = y i) → value x = value y

def scores (f : ∀ i, J i → LocalScore A d) (x : Word A) (i : K) := ∑ j, (f i j).value x

def localPhase (f : ∀ i, J i → LocalScore A d) (p : Box b) (t : Fin (volume p))
    (r : Σ i, J i) (x : Word A) := turn (frequency p t.val r.1 * (f r.1 r.2).value x)

lemma turn_sum {T : Type} [Fintype T] (g : T → ℝ) : turn (∑ i, g i) = ∏ i, turn (g i) := by
  suffices ∀ s : Finset T, turn (∑ i ∈ s, g i) = ∏ i ∈ s, turn (g i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi, turn_add, ih]

omit [Fintype I] [DecidableEq I] [∀ i, Nonempty (A i)] [∀ i, Fintype (A i)] in
lemma local_factorization (f : ∀ i, J i → LocalScore A d) (p : Box b) (o : K → Bool)
    (t : Fin (volume p)) (x : Word A) :
    packed (digits p o (scores f x)) t.val = weight p o t.val * ∏ r, localPhase f p t r x := by
  rw [packed_phases, Fintype.prod_sigma]
  simp only [scores, Int.cast_sum, mul_sum, turn_sum, localPhase]

/-- Bias needed on each packed interval, independently of the accepted patterns. -/
def accuracy (b : K → ℕ) (ε : ℝ) :=
  ε / (8 * Fintype.card (K → Bool) * Fintype.card (Box b) * allowance b)

lemma accuracy_pos {ε : ℝ} (he : 0 < ε) (b : K → ℕ) : 0 < accuracy b ε := by
  have := allowance_pos b; unfold accuracy; positivity

/-- With cyclic sampling specified, all other input to `packed_counting` is
constructed here, including the rational local approximants. -/
theorem integer_counting_of_bias {μ : ∀ i, A i → ℝ} (hμ : ∀ i a, 0 ≤ μ i a)
    (mass : ∀ i, ∑ a, μ i a = 1) (f : ∀ i, J i → LocalScore A d)
    (hs : ∀ x i, |scores f x i| < half (b i)) {ε : ℝ} (he : 0 < ε)
    (w : ∀ p : Box b, Fin (volume p) → ℝ) (hw : ∀ p j, 0 ≤ w p j) (h : ∀ p, ∑ j, w p j = 1)
    (bias : ∀ p, Bias (w p) (accuracy b ε)) :
    (∃ D : Fin (trials I (Samples w) (ε / (4 * Fintype.card (Box b)))) → Word A,
      ∀ event : (K → Bool) → Bool,
      ‖mix (uniform _) (fun j => if event (answers (scores f (D j))) then 1 else 0) -
        mix (law μ) (fun x => if event (answers (scores f x)) then 1 else 0)‖ ≤ 3 * ε / 4) ∧
    (ε ≤ 1 → ∀ M : ℝ, 1 ≤ M → (∀ i, (Fintype.card (A i) : ℝ) ≤ M) →
      (calls A (Samples w) (ε / (4 * Fintype.card (Box b))) d : ℝ) ≤
        (64 * Fintype.card (Samples w) * (max 1 (Fintype.card I : ℝ)) ^ 2 * M *
          Fintype.card (Box b) / ε) ^ (9 * (2 ^ d - 1))) := by
  let δ := ε / (8 * Fintype.card (Box b) * (Fintype.card (Σ i, J i) + 1))
  have hδ : 0 < δ := by unfold δ; positivity
  refine packed_counting hμ mass (fun x => answers (scores f x)) he (allowance_pos b) w hw h bias
    (localPhase f) (fun p t r x => rounded ⌈2 / δ⌉₊ (localPhase f p t r x))
    (by intros; simp [localPhase]) ?_ (fun p o x => digits p o (scores f x))
    (fun _ _ _ => digit_period _ _ _) (fun _ _ _ => (digit_budget _ _ _).le)
    (fun o x => by rw [← joint_identity o _ (hs x)]; congr 1)
    (fun p o t => weight p o t.val)
    (fun p o t => weight_bound p o t.val) (local_factorization f)
    (fun _ _ _ _ _ => (rounding_precision hδ _).2)
  intro p t _ r
  refine Factors.table (f r.1 r.2).scope _ (f r.1 r.2).size (fun x => ?_) ?_
  · exact (rounding_precision hδ _).1.trans (by simp [localPhase])
  · intro x y hy; unfold localPhase; rw [(f r.1 r.2).localValue x y hy]

end
end ThresholdCounting
