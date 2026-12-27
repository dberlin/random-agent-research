module

public import IntegerCounting
public import Progressions

@[expose] public section

namespace ThresholdCounting
noncomputable section
open Finset
open scoped Classical

variable {K I : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]
    {A : I → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {J : K → Type} [∀ i, Fintype (J i)] {b : K → ℕ} {d : ℕ} {ε : ℝ}

def panelSampler (b : K → ℕ) (ε : ℝ) (p : Box b) :=
  cyclic (volume_pos p) (∑ i, b i) (accuracy b ε)

abbrev Tests (b : K → ℕ) (ε : ℝ) := Samples (panelSampler b ε)

def tolerance (b : K → ℕ) (ε : ℝ) := ε / (4 * Fintype.card (Box b))

lemma panel_size (b : K → ℕ) (he : 0 < ε) :
    Fintype.card (Tests b ε) ≤ Fintype.card (Box b) * sampleCount (∑ i, b i) (accuracy b ε) := by
  rw [Fintype.card_sigma]
  refine (sum_le_sum fun p _ => (cyclic_valid (volume_pos p) (volume_bound p)
    (accuracy_pos he b)).2.2.2).trans_eq ?_
  simp

lemma panel_nonempty (b : K → ℕ) (he : 0 < ε) : Nonempty (Tests b ε) := by
  let p : Box b := fun _ => none
  have h : ∑ j, panelSampler b ε p j = 1 :=
    (cyclic_valid (volume_pos p) (volume_bound p) (accuracy_pos he b)).2.1
  by_contra hn
  have e (j) : panelSampler b ε p j = 0 := by by_contra hz; exact hn ⟨⟨p,j,hz⟩⟩
  simp [e] at h

omit [∀ i, Nonempty (A i)] in
/-- Repair letters outside the product support *before* running any fixed
panel construction. The solver sees the repaired local tables, so the same
argument covers exact phase rounding and the rational evaluator. -/
theorem supported_list {μ : ∀ i, A i → ℝ} (hμ : ∀ i a, 0 ≤ μ i a)
    (mass : ∀ i, ∑ a, μ i a = 1) (f : ∀ i, J i → LocalScore A d)
    (hs : ∀ x i, |scores f x i| < half (b i))
    (make : ∀ g : ∀ i, J i → LocalScore A d, (∀ x i, |scores g x i| < half (b i)) →
      ∃ D : Fin (trials I (Tests b ε) (tolerance b ε)) → Word A, ∀ event : (K → Bool) → Bool,
        ‖mix (uniform _) (fun j => if event (answers (scores g (D j))) then 1 else 0) -
          mix (law μ) (fun x => if event (answers (scores g x)) then 1 else 0)‖ ≤ 3 * ε / 4) :
    ∃ D : Fin (trials I (Tests b ε) (tolerance b ε)) → Word A,
      (∀ j, 0 < law μ (D j)) ∧ ∀ event : (K → Bool) → Bool,
      ‖mix (uniform _) (fun j => if event (answers (scores f (D j))) then 1 else 0) -
        mix (law μ) (fun x => if event (answers (scores f x)) then 1 else 0)‖ ≤ 3 * ε / 4 := by
  have somePos (i : I) : ∃ a, 0 < μ i a := by
    by_contra! h
    have t := sum_nonpos (s := univ) (fun a _ => h a)
    rw [mass] at t; norm_num at t
  choose a ha using somePos
  let fix := fun (i : I) (u : A i) => if 0 < μ i u then u else a i
  let repair := fun x : Word A => fun i => fix i (x i)
  have support (x : Word A) : 0 < law μ (repair x) := by
    refine prod_pos fun i _ => ?_
    unfold repair fix; split; assumption; exact ha _
  let g : ∀ i, J i → LocalScore A d := fun i j =>
    ⟨(f i j).scope, (f i j).size, fun x => (f i j).value (repair x), fun x y h =>
      (f i j).localValue _ _ fun k hk => congrArg (fix k) (h k hk)⟩
  have hg (x : Word A) : scores g x = scores f (repair x) := rfl
  obtain ⟨D,hD⟩ := make g (fun x i => hs (repair x) i)
  refine ⟨fun j => repair (D j), fun j => support _, fun event => ?_⟩
  have law_eq : mix (law μ) (fun x => if event (answers (scores g x)) then 1 else 0) =
      mix (law μ) (fun x => if event (answers (scores f x)) then 1 else 0) := by
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : ∀ i, 0 < μ i (x i)
    · have e : repair x = x := funext fun i => ite_eq_left (hx i)
      simp only [hg, e]
    · push Not at hx
      obtain ⟨i, hi⟩ := hx
      have e : law μ x = 0 := prod_eq_zero (mem_univ i) (le_antisymm hi (hμ i _))
      rw [e, zero_smul, zero_smul]
  rw [← law_eq]
  exact hD event

omit [DecidableEq I] in
lemma panel_calls (d : ℕ) (b : K → ℕ) (he : 0 < ε) (he1 : ε ≤ 1) :
    ∀ M : ℝ, 1 ≤ M → (∀ i, (Fintype.card (A i) : ℝ) ≤ M) →
      (calls A (Tests b ε) (tolerance b ε) d : ℝ) ≤
        (64 * Fintype.card (Tests b ε) * (max 1 (Fintype.card I : ℝ)) ^ 2 * M *
          Fintype.card (Box b) / ε) ^ (9 * (2 ^ d - 1)) := by
  have hn := panel_nonempty b he
  intro M hm ha
  have p : 1 ≤ (Fintype.card (Box b) : ℝ) := by exact_mod_cast Fintype.card_pos (α := Box b)
  have hr : tolerance b ε ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  refine (calls_bound (U := Tests b ε) d (by unfold tolerance; positivity) hr hm ha).trans ?_
  unfold tolerance
  apply le_of_eq
  congr 1
  field_simp
  ring

/-- The supported-list accuracy and recursion bounds of Theorem 1. `b i` is
the number of *extra* bits beyond the mandatory two, so the hypothesis is
exactly `2 |Sᵢ| < 2^(bᵢ+2)`. No digit, phase, or sampler assumptions remain. -/
theorem integer_counting {μ : ∀ i, A i → ℝ} (hμ : ∀ i a, 0 ≤ μ i a)
    (mass : ∀ i, ∑ a, μ i a = 1) (f : ∀ i, J i → LocalScore A d)
    (hs : ∀ x i, |scores f x i| < half (b i)) (he : 0 < ε) (he1 : ε ≤ 1) :
    Fintype.card (Tests b ε) ≤ Fintype.card (Box b) * sampleCount (∑ i, b i) (accuracy b ε) ∧
    0 < trials I (Tests b ε) (tolerance b ε) ∧
    (∃ D : Fin (trials I (Tests b ε) (tolerance b ε)) → Word A,
      (∀ j, 0 < law μ (D j)) ∧ ∀ event : (K → Bool) → Bool,
      ‖mix (uniform _) (fun j => if event (answers (scores f (D j))) then 1 else 0) -
        mix (law μ) (fun x => if event (answers (scores f x)) then 1 else 0)‖ ≤ 3 * ε / 4) ∧
    (∀ M : ℝ, 1 ≤ M → (∀ i, (Fintype.card (A i) : ℝ) ≤ M) →
      (calls A (Tests b ε) (tolerance b ε) d : ℝ) ≤
        (64 * Fintype.card (Tests b ε) * (max 1 (Fintype.card I : ℝ)) ^ 2 * M *
          Fintype.card (Box b) / ε) ^ (9 * (2 ^ d - 1))) := by
  have hn := panel_nonempty b he
  refine ⟨panel_size b he, trials_pos (by unfold tolerance; positivity),
    supported_list hμ mass f hs ?_, panel_calls d b he he1⟩
  intro g h
  have valid (p : Box b) := cyclic_valid (volume_pos p) (volume_bound p) (accuracy_pos he b)
  exact (integer_counting_of_bias hμ mass g h he (panelSampler b ε) (fun p => (valid p).1)
    (fun p => (valid p).2.1) (fun p => (valid p).2.2.1)).1

end
end ThresholdCounting
