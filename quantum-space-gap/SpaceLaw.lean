module
public import RunSupport
public import PathMeasure
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.Topology.Instances.ENat

/-! The probability law of the measured outcomes of a machine on a word, as
a measure on infinite outcome sequences, and worst-case space as the
essential supremum of the number of scanned work cells.

Sample paths are sequences of `Option`: `some a` records a measured outcome
of a step that was performed, and `none` that the machine had already
halted. The law is first built on Kraus-refined paths (measuring the
environment as well) and then pushed forward by forgetting the Kraus index;
`outcomeLaw_cylinder` is the Born rule for the measured outcomes. -/

@[expose] public section
namespace QuantumSpaceGap

/-- Finite sample alphabets carry the discrete measurable structure. -/
instance optionMeasurableSpace (X : Type) : MeasurableSpace (Option X) := ⊤

instance (X : Type) : DiscreteMeasurableSpace (Option X) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

namespace WorkMachine
open MeasureTheory Process ENNReal Finset CappedInstrument
noncomputable section
variable {α : Type} [Fintype α] (M : WorkMachine α) (w : List α)

/-! ## Masses of finite histories -/

theorem initial_mass : (M.initialFrame w).mass = 1 := by
  have h := M.overflow_zero w 0
  simpa [overflow, run, initialFrame] using h

namespace Frame
variable {M w} (z : M.Frame w)

theorem weight_le_mass (e : M.Choice) : z.weight e ≤ z.mass := by
  rw [← z.conservation]
  exact (single_le_sum (fun e _ => z.weight_nonneg e) (mem_univ e)).trans
    (le_add_of_nonneg_right z.haltMass_nonneg)

/-- Everything except the quantum state. -/
def shape : Control M.states × Fin M.outcomes × Position w × ℕ × ℕ × (ℕ → Fin M.alphabet) × ℕ :=
  (z.control, z.last, z.input, z.work, z.quantum, z.tape, z.peak)

/-- The classical part of a step is determined by the measured outcome. -/
theorem tick_shape {z z' : M.Frame w} (hz : z.shape = z'.shape) {e e' : M.Choice}
    (he : e.1 = e'.1) : (z.tick e).shape = (z'.tick e').shape := by
  obtain ⟨c, l, i, wk, q, tp, wv, pk, h1, h2⟩ := z
  obtain ⟨c', l', i', wk', q', tp', wv', pk', h1', h2'⟩ := z'
  simp only [shape, Prod.mk.injEq] at hz
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hz
  obtain ⟨a, k⟩ := e
  obtain ⟨a', k'⟩ := e'
  obtain rfl : a = a' := he
  cases c <;> rfl

end Frame

theorem run_shape_congr (t : ℕ) (h h' : Fin t → M.Choice) (same : ∀ i, (h i).1 = (h' i).1) :
    (M.run w t h).shape = (M.run w t h').shape := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run, run]
    exact Frame.tick_shape (ih _ _ fun i => same i.succ) (same 0)

theorem run_peak_congr (t : ℕ) (h h' : Fin t → M.Choice) (same : ∀ i, (h i).1 = (h' i).1) :
    (M.run w t h).peak = (M.run w t h').peak :=
  congrArg (fun s => s.2.2.2.2.2.2) (M.run_shape_congr w t h h' same)

theorem run_mass_pos (t : ℕ) (h : Fin t → M.Choice) :
    0 < (M.run w t h).mass ↔ (M.run w t h).wave ≠ 0 := by
  cases t with
  | zero =>
    have nz : (M.run w 0 h).wave ≠ 0 := by
      intro eq
      have hz := congrFun (congrFun eq (fun _ => false)) (fun _ => false)
      simp [run, initialFrame, Wave.start] at hz
    simp [run, initial_mass]
    exact nz
  | succ t =>
    rw [run, Frame.tick_mass _ (M.run_supported w t _), Frame.weight_pos _ _ (M.run_supported w t _)]

/-! ## The Kraus-refined path law -/

/-- The frame after a finite refined history, latest step first. A `none`
ends the history. -/
def listRun : List (Option M.Choice) → Option (M.Frame w)
  | [] => some (M.initialFrame w)
  | none :: _ => none
  | some e :: l => (listRun l).map fun z => z.tick e

theorem listRun_ofFn (t : ℕ) (h : Fin t → M.Choice) :
    M.listRun w (List.ofFn fun i => some (h i)) = some (M.run w t h) := by
  induction t with
  | zero => simp [listRun, run]
  | succ t ih => rw [List.ofFn_succ, listRun, ih, run]; rfl

/-- Conditional probabilities of the next symbol. After a halt, or on an
impossible history, the next symbol is `none`. -/
def stepWeight (l : List (Option M.Choice)) (x : Option M.Choice) : ℝ :=
  match M.listRun w l, x with
  | some z, some e => if z.mass = 0 then 0 else z.weight e / z.mass
  | some z, none => if z.mass = 0 then 1 else z.haltMass / z.mass
  | none, some _ => 0
  | none, none => 1

theorem stepWeight_nonneg (l : List (Option M.Choice)) (x : Option M.Choice) :
    0 ≤ M.stepWeight w l x := by
  unfold stepWeight
  split
  · split
    · exact le_rfl
    · exact div_nonneg (Frame.weight_nonneg _ _) (Frame.mass_nonneg _)
  · split
    · exact zero_le_one
    · exact div_nonneg (Frame.haltMass_nonneg _) (Frame.mass_nonneg _)
  · exact le_rfl
  · exact zero_le_one

theorem stepWeight_sum (l : List (Option M.Choice)) :
    ∑ x, ENNReal.ofReal (M.stepWeight w l x) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => M.stepWeight_nonneg w l x, Fintype.sum_option]
  have total : M.stepWeight w l none + ∑ e, M.stepWeight w l (some e) = 1 := by
    cases hc : M.listRun w l with
    | none => simp [stepWeight, hc]
    | some z =>
      by_cases hm : z.mass = 0
      · simp [stepWeight, hc, hm]
      · simp only [stepWeight, hc, hm, ite_false]
        rw [← Finset.sum_div, ← add_div, add_comm, z.conservation, div_self hm]
  rw [total, ENNReal.ofReal_one]

def stepLaw (l : List (Option M.Choice)) : PMF (Option M.Choice) :=
  PMF.ofFintype (fun x => ENNReal.ofReal (M.stepWeight w l x)) (M.stepWeight_sum w l)

/-- Law of the infinite Kraus-refined history. -/
def pathLaw : Measure (ℕ → Option M.Choice) := Process.law (M.stepLaw w) none

instance : IsProbabilityMeasure (M.pathLaw w) := by
  unfold pathLaw
  infer_instance

theorem pathProb_run (t : ℕ) (h : Fin t → M.Choice) :
    pathProb (M.stepLaw w) (List.ofFn fun i => some (h i)) =
      ENNReal.ofReal (M.run w t h).mass := by
  induction t with
  | zero => simp [pathProb, run, initial_mass]
  | succ t ih =>
    rw [List.ofFn_succ, pathProb, ih, run]
    let z := M.run w t fun i => h i.succ
    change ENNReal.ofReal z.mass * ENNReal.ofReal (M.stepWeight w _ (some (h 0))) =
      ENNReal.ofReal (z.tick (h 0)).mass
    have hw : M.stepWeight w (List.ofFn fun i => some (h i.succ)) (some (h 0)) =
        if z.mass = 0 then 0 else z.weight (h 0) / z.mass := by
      simp only [stepWeight, listRun_ofFn]
      rfl
    rw [hw, z.tick_mass (M.run_supported w t _)]
    by_cases hm : z.mass = 0
    · have zero : z.weight (h 0) = 0 :=
        le_antisymm ((z.weight_le_mass _).trans_eq hm) (z.weight_nonneg _)
      simp [hm, zero]
    · simp only [hm, ↓reduceIte]
      rw [← ENNReal.ofReal_mul z.mass_nonneg, mul_div_cancel₀ _ hm]

/-- A refined finite history has probability equal to the squared norm of
its unnormalized vector. Histories are listed latest step first, as in `run`. -/
theorem pathLaw_cylinder (t : ℕ) (h : Fin t → M.Choice) :
    M.pathLaw w {ω | hist ω t = List.ofFn fun i => some (h i)} =
      ENNReal.ofReal (M.run w t h).mass := by
  rw [pathLaw, law_hist _ _ t _ (by simp), pathProb_run]

/-! ## Measured outcomes -/

/-- Forget the Kraus index, which the classical control never sees. -/
def forget (ω : ℕ → Option M.Choice) : ℕ → Option (Fin M.outcomes) :=
  fun i => (ω i).map Prod.fst

theorem measurable_forget : Measurable M.forget :=
  Measurable.of_eval fun i => Measurable.of_discrete.comp (measurable_pi_apply i)

/-- Law of the infinite sequence of measured outcomes on input `w`. -/
def outcomeLaw : Measure (ℕ → Option (Fin M.outcomes)) := (M.pathLaw w).map M.forget

instance : IsProbabilityMeasure (M.outcomeLaw w) :=
  (Measure.isProbabilityMeasure_map_iff M.measurable_forget.aemeasurable).mpr inferInstance

theorem hist_forget (ω : ℕ → Option M.Choice) (t : ℕ) :
    hist (M.forget ω) t = (hist ω t).map (Option.map Prod.fst) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [hist, hist, List.map_cons, ih]; rfl

theorem forget_cylinder {ω : ℕ → Option M.Choice} {t : ℕ} {h : Fin t → M.Choice}
    (eq : hist ω t = List.ofFn fun i => some (h i)) :
    hist (M.forget ω) t = List.ofFn fun i => some (h i).1 := by
  rw [hist_forget, eq, List.map_ofFn]
  rfl

theorem lift_cylinder (ω : ℕ → Option M.Choice) (t : ℕ) (a : Fin t → Fin M.outcomes)
    (eq : hist (M.forget ω) t = List.ofFn fun i => some (a i)) :
    ∃ h : Fin t → M.Choice, (hist ω t = List.ofFn fun i => some (h i)) ∧ ∀ i, (h i).1 = a i := by
  induction t with
  | zero => exact ⟨Fin.elim0, by simp [hist], fun i => i.elim0⟩
  | succ t ih =>
    rw [hist, List.ofFn_succ, List.cons.injEq] at eq
    obtain ⟨h', eq', same⟩ := ih (fun i => a i.succ) eq.2
    have head : (ω t).map Prod.fst = some (a 0) := eq.1
    obtain ⟨e, he, fst⟩ := Option.map_eq_some_iff.mp head
    refine ⟨Fin.cons e h', ?_, ?_⟩
    · rw [hist, List.ofFn_succ, he, eq']
      simp
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using fst
      · simpa using same j

/-- Born rule for the measured outcomes: sum the refined history masses over
all Kraus indices. -/
theorem outcomeLaw_cylinder (t : ℕ) (a : Fin t → Fin M.outcomes) :
    M.outcomeLaw w {ω | hist ω t = List.ofFn fun i => some (a i)} =
      ENNReal.ofReal (∑ k : Fin t → Fin M.rank, (M.run w t fun i => (a i, k i)).mass) := by
  have pre : M.forget ⁻¹' {ω | hist ω t = List.ofFn fun i => some (a i)} =
      ⋃ k : Fin t → Fin M.rank, {ω | hist ω t = List.ofFn fun i => some (a i, k i)} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro eq
      obtain ⟨h, eq', same⟩ := M.lift_cylinder ω t a eq
      refine ⟨fun i => (h i).2, ?_⟩
      rw [eq']
      congr 1
      funext i
      rw [← same i]
    · rintro ⟨k, eq⟩
      exact M.forget_cylinder eq
  rw [outcomeLaw, Measure.map_apply M.measurable_forget (measurableSet_hist t _), pre,
    measure_iUnion _ fun k => measurableSet_hist t _, tsum_fintype,
    ENNReal.ofReal_sum_of_nonneg fun k _ => Frame.mass_nonneg _]
  · exact sum_congr rfl fun k _ => M.pathLaw_cylinder w t _
  · intro k k' ne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    apply ne
    have eq := List.ofFn_injective (h1.symm.trans h2)
    funext i
    simpa using congrFun eq i

/-! ## Work space of a run -/

/-- The number of work cells used along an outcome sequence, on either tape:
the supremum of the peaks of its finite prefixes. Prefixes are compared with
histories listed latest step first; the peak does not depend on the Kraus
indices (`run_peak_congr`). The value is `⊤` when the heads go arbitrarily far. -/
def space (ω : ℕ → Option (Fin M.outcomes)) : ℕ∞ :=
  ⨆ t, ⨆ h : Fin t → M.Choice, ⨆ _ : hist ω t = List.ofFn (fun i => some (h i).1),
    ((M.run w t h).peak : ℕ∞)

theorem not_space_le (c : ℕ∞) :
    {ω | ¬M.space w ω ≤ c} = ⋃ t, ⋃ h : Fin t → M.Choice, ⋃ _ : ¬((M.run w t h).peak : ℕ∞) ≤ c,
      {ω | hist ω t = List.ofFn (fun i => some (h i).1)} := by
  ext ω
  simp only [space, iSup_le_iff, not_forall, Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨t, h, eq, big⟩
    exact ⟨t, h, big, eq⟩
  · rintro ⟨t, h, big, eq⟩
    exact ⟨t, h, eq, big⟩

/-- Sublevel sets of the space function are measurable. -/
theorem measurableSet_space_le (c : ℕ∞) : MeasurableSet {ω | M.space w ω ≤ c} := by
  have : {ω | M.space w ω ≤ c} = {ω | ¬M.space w ω ≤ c}ᶜ := by
    ext ω
    simp
  rw [this, not_space_le]
  exact (MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun h =>
    MeasurableSet.iUnion fun _ => measurableSet_hist t _).compl

/-- Outcome histories whose refinements all have zero vector are null. -/
theorem outcomeLaw_null (t : ℕ) (h : Fin t → M.Choice)
    (zero : ∀ h' : Fin t → M.Choice, (∀ i, (h' i).1 = (h i).1) → (M.run w t h').wave = 0) :
    M.outcomeLaw w {ω | hist ω t = List.ofFn (fun i => some (h i).1)} = 0 := by
  rw [outcomeLaw, Measure.map_apply M.measurable_forget (measurableSet_hist t _)]
  apply measure_mono_null (t := ⋃ h' : Fin t → M.Choice, ⋃ _ : ∀ i, (h' i).1 = (h i).1,
    {ω | hist ω t = List.ofFn fun i => some (h' i)})
  · intro ω hω
    obtain ⟨h', eq, same⟩ := M.lift_cylinder ω t _ hω
    exact Set.mem_iUnion.mpr ⟨h', Set.mem_iUnion.mpr ⟨same, eq⟩⟩
  · refine measure_iUnion_null fun h' => measure_iUnion_null fun same => ?_
    rw [pathLaw_cylinder, ENNReal.ofReal_eq_zero]
    by_contra pos
    exact ((M.run_mass_pos w t h').mp (lt_of_not_ge pos)) (zero h' same)

/-- The essential supremum of the space used on `w` is the largest peak of
a finite history of nonzero amplitude, or `⊤` if there is none. -/
theorem essSup_space :
    essSup (M.space w) (M.outcomeLaw w) = ⨆ n ∈ M.historyPeaks w, (n : ℕ∞) := by
  apply le_antisymm
  · refine essSup_le_of_ae_le _ ?_
    rw [Filter.EventuallyLE, ae_iff, not_space_le]
    refine measure_iUnion_null fun t => measure_iUnion_null fun h => measure_iUnion_null fun big =>
      M.outcomeLaw_null w t h fun h' same => ?_
    by_contra nz
    apply big
    rw [← M.run_peak_congr w t h' h same]
    exact le_iSup₂_of_le (M.run w t h').peak ⟨t, h', nz, rfl⟩ le_rfl
  · refine iSup₂_le fun n hn => ?_
    obtain ⟨t, h, nz, rfl⟩ := hn
    by_contra small
    have null : M.outcomeLaw w {ω | ¬M.space w ω ≤ essSup (M.space w) (M.outcomeLaw w)} = 0 :=
      ae_iff.mp ae_le_essSup
    have sub : {ω | hist ω t = List.ofFn fun i => some (h i)} ⊆
        M.forget ⁻¹' {ω | ¬M.space w ω ≤ essSup (M.space w) (M.outcomeLaw w)} := by
      intro ω hω le
      apply small
      refine le_trans ?_ le
      exact le_iSup_of_le t (le_iSup_of_le h (le_iSup_of_le (M.forget_cylinder hω) le_rfl))
    have pos := (M.run_mass_pos w t h).mpr nz
    have e := Measure.map_apply (μ := M.pathLaw w) M.measurable_forget
      (M.measurableSet_space_le w (essSup (M.space w) (M.outcomeLaw w))).compl
    have zero := measure_mono_null sub (e.symm.trans null)
    rw [pathLaw_cylinder, ENNReal.ofReal_eq_zero] at zero
    exact zero.not_gt pos

/-- Worst-case space at length `n`: the supremum over the words of that
length of the essential supremum of the space used. -/
def worstCaseSpace (n : ℕ) : ℕ∞ :=
  ⨆ w : List α, ⨆ _ : w.length = n, essSup (M.space w) (M.outcomeLaw w)

end
end WorkMachine
end QuantumSpaceGap
