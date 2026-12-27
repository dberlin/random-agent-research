module
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! A probability measure on infinite sequences from history-dependent
one-step laws on a finite alphabet (Ionescu-Tulcea, as in Mathlib). The only
output used later is the product formula for the cylinder probabilities. -/

@[expose] public section
namespace QuantumSpaceGap
open MeasureTheory ProbabilityTheory Finset ENNReal Preorder
noncomputable section

namespace Process
variable {A : Type}

/-- The first `t` symbols, latest first. -/
def hist (ω : ℕ → A) : ℕ → List A
  | 0 => []
  | t+1 => ω t :: hist ω t

theorem hist_congr {ω ω' : ℕ → A} {t : ℕ} (h : ∀ i < t, ω i = ω' i) :
    hist ω t = hist ω' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [hist, hist, h t (Nat.lt_succ_self t), ih fun i hi => h i (Nat.lt_succ_of_lt hi)]

/-- Probability of a finite history, latest symbol first. -/
def pathProb (step : List A → PMF A) : List A → ℝ≥0∞
  | [] => 1
  | a :: l => pathProb step l * step l a

/-- Coordinate zero of the Ionescu-Tulcea trajectory is a dummy initial value. -/
def extend {n : ℕ} (y : (i : Iic n) → (fun _ : ℕ => A) i) (i : ℕ) : A :=
  if h : i + 1 ≤ n then y ⟨i+1, mem_Iic.2 h⟩ else y ⟨0, mem_Iic.2 (Nat.zero_le n)⟩

theorem hist_extend (n : ℕ) (x : ℕ → A) :
    hist (extend (frestrictLe (π := fun _ : ℕ => A) n x)) n = hist (fun i => x (i+1)) n := by
  apply hist_congr
  intro i hi
  simp [extend, Nat.succ_le_of_lt hi, frestrictLe_apply]

variable [MeasurableSpace A] [MeasurableSingletonClass A]

theorem measurableSet_hist (t : ℕ) (l : List A) :
    MeasurableSet {ω : ℕ → A | hist ω t = l} := by
  induction t generalizing l with
  | zero => exact MeasurableSet.const ([] = l)
  | succ t ih =>
    cases l with
    | nil =>
      have : {ω : ℕ → A | hist ω (t+1) = []} = ∅ := by
        ext ω
        simp [hist]
      rw [this]
      exact MeasurableSet.empty
    | cons a l =>
      have : {ω : ℕ → A | hist ω (t+1) = a :: l} =
          (fun ω => ω t) ⁻¹' {a} ∩ {ω | hist ω t = l} := by
        ext ω
        simp [hist]
      rw [this]
      exact ((measurableSet_singleton a).preimage (measurable_pi_apply t)).inter (ih l)

variable [Finite A]

def kernel (step : List A → PMF A) (n : ℕ) :
    Kernel ((i : Iic n) → (fun _ : ℕ => A) i) ((fun _ : ℕ => A) (n+1)) :=
  Kernel.ofFunOfCountable fun y => (step (hist (extend y) n)).toMeasure

instance (step : List A → PMF A) (n : ℕ) : IsMarkovKernel (kernel step n) :=
  ⟨fun y => by
    change IsProbabilityMeasure (step (hist (extend y) n)).toMeasure
    infer_instance⟩

/-- The law of the whole sequence, started from an arbitrary dummy symbol. -/
def law (step : List A → PMF A) (a₀ : A) : Measure (ℕ → A) :=
  (Kernel.traj (X := fun _ : ℕ => A) (kernel step) 0 (fun _ => a₀)).map fun x i => x (i+1)

omit [MeasurableSingletonClass A] [Finite A] in
private theorem measurable_shift : Measurable fun (x : ℕ → A) (i : ℕ) => x (i+1) :=
  Measurable.of_eval fun i => measurable_pi_apply (i+1)

instance (step : List A → PMF A) (a₀ : A) : IsProbabilityMeasure (law step a₀) :=
  (Measure.isProbabilityMeasure_map_iff measurable_shift.aemeasurable).mpr inferInstance

private theorem traj_hist (step : List A → PMF A) (a₀ : A) (t : ℕ) (l : List A)
    (len : l.length = t) :
    Kernel.traj (X := fun _ : ℕ => A) (kernel step) 0 (fun _ => a₀)
      {x | hist (fun i => x (i+1)) t = l} = pathProb step l := by
  induction t generalizing l with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp len
    simp [hist, pathProb]
  | succ t ih =>
    cases l with
    | nil => simp at len
    | cons a l =>
      have len' : l.length = t := by simpa using len
      let T := Kernel.traj (X := fun _ : ℕ => A) (kernel step) 0 (fun _ => a₀)
      let B : Set ((i : Iic t) → (fun _ : ℕ => A) i) := {y | hist (extend y) t = l}
      have mB : MeasurableSet B := .of_discrete
      have set_eq : {x : ℕ → A | hist (fun i => x (i+1)) (t+1) = a :: l} =
          (fun x => (frestrictLe (π := fun _ : ℕ => A) t x, x (t+1))) ⁻¹' (B ×ˢ {a}) := by
        ext x
        simp only [hist, List.cons.injEq, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod,
          Set.mem_singleton_iff, B, hist_extend]
        exact and_comm
      have prev : T (frestrictLe (π := fun _ : ℕ => A) t ⁻¹' B) = pathProb step l := by
        have : frestrictLe (π := fun _ : ℕ => A) t ⁻¹' B =
            {x : ℕ → A | hist (fun i => x (i+1)) t = l} := by
          ext x
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, B, hist_extend]
        rw [this]
        exact ih l len'
      change T _ = _
      rw [set_eq, ← Measure.map_apply (by fun_prop) (mB.prod (measurableSet_singleton a)),
        ← Kernel.partialTraj_compProd_eq_map_traj (Nat.zero_le t),
        Measure.compProd_apply_prod mB (measurableSet_singleton a)]
      have const : ∀ y ∈ B, kernel step t y {a} = step l a := by
        intro y hy
        change (step (hist (extend y) t)).toMeasure {a} = _
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a), hy]
      rw [setLIntegral_congr_fun mB const, setLIntegral_const,
        ← Kernel.traj_map_frestrictLe_apply, Measure.map_apply (measurable_frestrictLe t) mB,
        prev, pathProb, mul_comm]

/-- Cylinder probabilities multiply the one-step laws along the history. -/
theorem law_hist (step : List A → PMF A) (a₀ : A) (t : ℕ) (l : List A) (len : l.length = t) :
    law step a₀ {ω | hist ω t = l} = pathProb step l := by
  rw [law, Measure.map_apply measurable_shift (measurableSet_hist t l)]
  exact traj_hist step a₀ t l len

end Process
end
end QuantumSpaceGap
