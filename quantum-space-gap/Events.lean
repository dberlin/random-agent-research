module
public import SpaceLaw
public import Fooling
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Acceptance, acceptance within a space bound, and the running time as
events and random variables under the outcome law of `SpaceLaw.lean`, and
their identification with the history masses used in `Fooling.lean`. -/

@[expose] public section
namespace QuantumSpaceGap
namespace WorkMachine
open MeasureTheory Process ENNReal Finset CappedInstrument
noncomputable section
variable {α : Type} [Fintype α] (M : WorkMachine α) (w : List α)

/-- The Kraus-refined paths whose first `t` steps were performed and lead to
a frame with property `P`. -/
def kEvent (P : M.Frame w → Prop) (t : ℕ) : Set (ℕ → Option M.Choice) :=
  {ω | ∃ h : Fin t → M.Choice, hist ω t = List.ofFn (fun i => some (h i)) ∧ P (M.run w t h)}

/-- The outcome sequences whose first `t` steps were performed and lead to a
frame with property `P`. -/
def oEvent (P : M.Frame w → Prop) (t : ℕ) : Set (ℕ → Option (Fin M.outcomes)) :=
  {ω | ∃ h : Fin t → M.Choice, hist ω t = List.ofFn (fun i => some (h i).1) ∧ P (M.run w t h)}

/-- Properties of the classical part of a frame. -/
def ShapeInvariant (P : M.Frame w → Prop) : Prop :=
  ∀ z z' : M.Frame w, z.shape = z'.shape → (P z ↔ P z')

variable {M w} in
theorem preimage_oEvent {P : M.Frame w → Prop} (inv : M.ShapeInvariant w P) (t : ℕ) :
    M.forget ⁻¹' M.oEvent w P t = M.kEvent w P t := by
  ext ω
  constructor
  · rintro ⟨h, eq, hP⟩
    obtain ⟨h', eq', same⟩ := M.lift_cylinder ω t _ eq
    exact ⟨h', eq', (inv _ _ (M.run_shape_congr w t h' h same)).mpr hP⟩
  · rintro ⟨h, eq, hP⟩
    exact ⟨h, M.forget_cylinder eq, hP⟩

theorem measurableSet_oEvent (P : M.Frame w → Prop) (t : ℕ) : MeasurableSet (M.oEvent w P t) := by
  have eq : M.oEvent w P t = ⋃ h : Fin t → M.Choice, ⋃ _ : P (M.run w t h),
      {ω | hist ω t = List.ofFn (fun i => some (h i).1)} := by
    ext ω
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨h, e, p⟩ => ⟨h, p, e⟩, fun ⟨h, p, e⟩ => ⟨h, e, p⟩⟩
  rw [eq]
  exact MeasurableSet.iUnion fun h => MeasurableSet.iUnion fun _ => measurableSet_hist t _

theorem measurableSet_kEvent (P : M.Frame w → Prop) (t : ℕ) : MeasurableSet (M.kEvent w P t) := by
  have eq : M.kEvent w P t = ⋃ h : Fin t → M.Choice, ⋃ _ : P (M.run w t h),
      {ω | hist ω t = List.ofFn (fun i => some (h i))} := by
    ext ω
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨h, e, p⟩ => ⟨h, p, e⟩, fun ⟨h, p, e⟩ => ⟨h, e, p⟩⟩
  rw [eq]
  exact MeasurableSet.iUnion fun h => MeasurableSet.iUnion fun _ => measurableSet_hist t _

open Classical in
theorem pathLaw_kEvent (P : M.Frame w → Prop) (t : ℕ) :
    M.pathLaw w (M.kEvent w P t) =
      ENNReal.ofReal (∑ h : Fin t → M.Choice, if P (M.run w t h) then (M.run w t h).mass else 0) := by
  have eq : M.kEvent w P t = ⋃ h ∈ (univ.filter fun h : Fin t → M.Choice => P (M.run w t h)),
      {ω | hist ω t = List.ofFn fun i => some (h i)} := by
    ext ω
    simp only [Set.mem_iUnion, mem_filter, mem_univ, true_and, exists_prop]
    exact ⟨fun ⟨h, e, p⟩ => ⟨h, p, e⟩, fun ⟨h, p, e⟩ => ⟨h, e, p⟩⟩
  rw [eq, measure_biUnion_finset ?_ (fun h _ => measurableSet_hist t _), ← sum_filter,
    ENNReal.ofReal_sum_of_nonneg fun h _ => Frame.mass_nonneg _]
  · exact sum_congr rfl fun h _ => M.pathLaw_cylinder w t h
  · intro h _ h' _ ne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    apply ne
    have e := List.ofFn_injective (h1.symm.trans h2)
    funext i
    simpa using congrFun e i

open Classical in
variable {M w} in
theorem outcomeLaw_oEvent {P : M.Frame w → Prop} (inv : M.ShapeInvariant w P) (t : ℕ) :
    M.outcomeLaw w (M.oEvent w P t) =
      ENNReal.ofReal (∑ h : Fin t → M.Choice, if P (M.run w t h) then (M.run w t h).mass else 0) := by
  rw [outcomeLaw, Measure.map_apply M.measurable_forget (M.measurableSet_oEvent w P t),
    preimage_oEvent inv, pathLaw_kEvent]

/-! ## Halting is final -/

variable {M w} in
theorem Frame.tick_halted (z : M.Frame w) (e : M.Choice) (h : z.control.running = false) :
    (z.tick e).wave = 0 ∧ (z.tick e).control.running = false := by
  cases hc : z.control with
  | active c => simp [Control.running, hc] at h
  | accept => simp [Frame.tick, hc, Control.running]
  | reject => simp [Frame.tick, hc, Control.running]

theorem wave_zero_of_halted (ω : ℕ → Option M.Choice) {s : ℕ} (hs : Fin s → M.Choice)
    (es : hist ω s = List.ofFn fun i => some (hs i))
    (halt : (M.run w s hs).control.running = false) (n : ℕ) (z' : M.Frame w)
    (e' : M.listRun w (hist ω (s + n + 1)) = some z') :
    z'.wave = 0 ∧ z'.control.running = false := by
  induction n generalizing z' with
  | zero =>
    rw [Nat.add_zero, hist] at e'
    cases hω : ω s with
    | none => simp [hω, listRun] at e'
    | some e =>
      rw [hω, listRun, es, listRun_ofFn, Option.map_some, Option.some.injEq] at e'
      rw [← e']
      exact Frame.tick_halted _ e halt
  | succ n ih =>
    rw [show s + (n + 1) + 1 = (s + n + 1) + 1 from rfl, hist] at e'
    cases hω : ω (s + n + 1) with
    | none => simp [hω, listRun] at e'
    | some e =>
      rw [hω, listRun] at e'
      obtain ⟨z0, e0, rfl⟩ := Option.map_eq_some_iff.mp e'
      exact Frame.tick_halted _ e (ih z0 e0).2

/-! ## Acceptance -/

/-- Accepted (at some step), with the frame at acceptance satisfying `Q`. -/
def acceptedWith (Q : M.Frame w → Prop) : Set (ℕ → Option (Fin M.outcomes)) :=
  ⋃ t, M.oEvent w (fun z => z.control.accepting = true ∧ Q z) t

/-- The machine accepts. -/
def accepted : Set (ℕ → Option (Fin M.outcomes)) := M.acceptedWith w fun _ => True

/-- The machine accepts having used at most `S` work cells up to acceptance. -/
def acceptedWithin (S : ℕ) : Set (ℕ → Option (Fin M.outcomes)) :=
  M.acceptedWith w fun z => z.peak ≤ S

theorem measurableSet_acceptedWith (Q : M.Frame w → Prop) : MeasurableSet (M.acceptedWith w Q) :=
  MeasurableSet.iUnion fun t => M.measurableSet_oEvent w _ t

variable {M w} in
theorem accept_invariant {Q : M.Frame w → Prop} (inv : M.ShapeInvariant w Q) :
    M.ShapeInvariant w fun z => z.control.accepting = true ∧ Q z := by
  intro z z' hz
  have c : z.control = z'.control := congrArg Prod.fst hz
  change (z.control.accepting = true ∧ Q z) ↔ (z'.control.accepting = true ∧ Q z')
  rw [c, inv z z' hz]

theorem peak_invariant (S : ℕ) : M.ShapeInvariant w fun z => z.peak ≤ S := by
  intro z z' hz
  have c : z.peak = z'.peak := congrArg (fun s => s.2.2.2.2.2.2) hz
  change z.peak ≤ S ↔ z'.peak ≤ S
  rw [c]

theorem true_invariant : M.ShapeInvariant w fun _ => True := fun _ _ _ => Iff.rfl

theorem running_invariant : M.ShapeInvariant w fun z => z.control.running = true := by
  intro z z' hz
  have c : z.control = z'.control := congrArg Prod.fst hz
  change z.control.running = true ↔ z'.control.running = true
  rw [c]

open Classical in
/-- Mass accepted at step `t` with property `Q`. -/
def acceptMassWith (Q : M.Frame w → Prop) (t : ℕ) : ℝ :=
  ∑ h : Fin t → M.Choice,
    if (M.run w t h).control.accepting = true ∧ Q (M.run w t h) then (M.run w t h).mass else 0

theorem acceptMassWith_nonneg (Q : M.Frame w → Prop) (t : ℕ) : 0 ≤ M.acceptMassWith w Q t :=
  sum_nonneg fun h _ => by split <;> [exact Frame.mass_nonneg _; exact le_rfl]

theorem acceptMassWith_true (t : ℕ) : M.acceptMassWith w (fun _ => True) t = M.acceptAt w t :=
  sum_congr rfl fun h _ => by
    by_cases c : (M.run w t h).control.accepting = true <;> simp [c]

theorem acceptMassWith_peak (S t : ℕ) :
    M.acceptMassWith w (fun z => z.peak ≤ S) t = M.acceptMass w S t :=
  sum_congr rfl fun h _ => by
    by_cases c : (M.run w t h).control.accepting = true ∧ (M.run w t h).peak ≤ S <;> simp [c]

variable {M w} in
/-- Finite sums of accepting masses are below the probability of acceptance:
distinct accepting steps are disjoint up to null sets, because halting is final. -/
theorem sum_le_acceptedWith (Q : M.Frame w → Prop) (T : ℕ) :
    ENNReal.ofReal (∑ t ∈ range T, M.acceptMassWith w Q t) ≤ M.outcomeLaw w (M.acceptedWith w Q) := by
  classical
  let K (t : ℕ) : Set (ℕ → Option M.Choice) :=
    M.kEvent w (fun z => (z.control.accepting = true ∧ Q z) ∧ z.wave ≠ 0) t
  have meas (t : ℕ) : M.pathLaw w (K t) = ENNReal.ofReal (M.acceptMassWith w Q t) := by
    rw [pathLaw_kEvent]
    refine congrArg _ (sum_congr rfl fun h _ => ?_)
    by_cases c : (M.run w t h).control.accepting = true ∧ Q (M.run w t h)
    · by_cases nz : (M.run w t h).wave = 0
      · have : ¬0 < (M.run w t h).mass := fun pos => (M.run_mass_pos w t h).mp pos nz
        have zero : (M.run w t h).mass = 0 := le_antisymm (not_lt.mp this) (Frame.mass_nonneg _)
        simp [c, nz, zero]
      · simp [c, nz]
    · simp [c]
  have disj : (↑(range T) : Set ℕ).PairwiseDisjoint K := by
    have key (s t : ℕ) (lt : s < t) : Disjoint (K s) (K t) := by
      rw [Set.disjoint_left]
      rintro ω ⟨hs, es, ⟨acc, _⟩, _⟩ ⟨ht, et, _, nz⟩
      obtain ⟨n, rfl⟩ : ∃ n, t = s + n + 1 := ⟨t - s - 1, by omega⟩
      have halt : (M.run w s hs).control.running = false := by
        cases hc : (M.run w s hs).control <;> simp_all [Control.running, Control.accepting]
      exact nz (M.wave_zero_of_halted w ω hs es halt n _ (by rw [et, listRun_ofFn])).1
    intro s _ t _ ne
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact key s t lt
    · exact (key t s gt).symm
  have sub : (⋃ t ∈ range T, K t) ⊆ M.forget ⁻¹' M.acceptedWith w Q := by
    intro ω hω
    simp only [Set.mem_iUnion] at hω
    obtain ⟨t, _, h, eq, hP, _⟩ := hω
    exact Set.mem_iUnion.mpr ⟨t, h, M.forget_cylinder eq, hP⟩
  rw [outcomeLaw, Measure.map_apply M.measurable_forget (M.measurableSet_acceptedWith w Q),
    ENNReal.ofReal_sum_of_nonneg fun t _ => M.acceptMassWith_nonneg w Q t]
  refine le_trans (le_of_eq ?_) (measure_mono sub)
  rw [measure_biUnion_finset disj fun t _ => M.measurableSet_kEvent w _ t]
  exact sum_congr rfl fun t _ => (meas t).symm

variable {M w} in
/-- The probability of acceptance is at most the sum of the accepting masses. -/
theorem acceptedWith_le {Q : M.Frame w → Prop} (inv : M.ShapeInvariant w Q) :
    M.outcomeLaw w (M.acceptedWith w Q) ≤
      ⨆ T, ENNReal.ofReal (∑ t ∈ range T, M.acceptMassWith w Q t) := by
  classical
  refine (measure_iUnion_le _).trans ?_
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_mono fun T => le_of_eq ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun t _ => M.acceptMassWith_nonneg w Q t]
  refine sum_congr rfl fun t _ => (outcomeLaw_oEvent (accept_invariant inv) t).trans
    (congrArg _ (sum_congr rfl fun h _ => ?_))
  by_cases c : (M.run w t h).control.accepting = true ∧ Q (M.run w t h) <;> simp [c]

/-- Partial sums of the accepting masses are below the acceptance probability. -/
theorem acceptBy_le_accepted (T : ℕ) :
    ENNReal.ofReal (M.acceptBy w T) ≤ M.outcomeLaw w (M.accepted w) := by
  have h := sum_le_acceptedWith (M := M) (w := w) (fun _ => True) (T + 1)
  simp only [acceptMassWith_true] at h
  exact h

/-- If acceptance within `S` cells has probability at least `a`, finitely
many steps already carry almost all of it. -/
theorem exists_acceptWithin (S : ℕ) {a : ℝ}
    (ha : ENNReal.ofReal a ≤ M.outcomeLaw w (M.acceptedWithin w S)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T, a - δ ≤ M.acceptWithin w S T := by
  by_contra none
  push Not at none
  have neg : 0 < a - δ := by
    by_contra le
    exact absurd (none 0) (not_lt.mpr ((not_lt.mp le).trans
      (sum_nonneg fun t _ => M.acceptMass_nonneg w S t)))
  have bound := ha.trans (acceptedWith_le (M.peak_invariant w S))
  have le : (⨆ T, ENNReal.ofReal (∑ t ∈ range T, M.acceptMassWith w (fun z => z.peak ≤ S) t)) ≤
      ENNReal.ofReal (a - δ) := by
    refine iSup_le fun T => ENNReal.ofReal_le_ofReal ?_
    simp only [acceptMassWith_peak]
    cases T with
    | zero => simpa using neg.le
    | succ T => exact (none T).le
  have := (ENNReal.ofReal_le_ofReal_iff neg.le).mp (bound.trans le)
  linarith

/-- Accepting runs that use at most `S` cells accept within `S` cells. -/
theorem accepted_inter_space_subset (S : ℕ) :
    M.accepted w ∩ {ω | M.space w ω ≤ S} ⊆ M.acceptedWithin w S := by
  rintro ω ⟨acc, sp⟩
  obtain ⟨t, h, eq, a, _⟩ := Set.mem_iUnion.mp acc
  refine Set.mem_iUnion.mpr ⟨t, h, eq, a, ?_⟩
  have : ((M.run w t h).peak : ℕ∞) ≤ M.space w ω :=
    le_iSup_of_le t (le_iSup_of_le h (le_iSup_of_le eq le_rfl))
  exact_mod_cast this.trans sp

/-! ## Running time -/

/-- The machine has performed `t` steps and has not halted. -/
def runningAt (t : ℕ) : Set (ℕ → Option (Fin M.outcomes)) :=
  M.oEvent w (fun z => z.control.running = true) t

/-- The number of steps of a run: the number of times `t` at which the
machine is still running. Infinite on runs that never halt. -/
def steps (ω : ℕ → Option (Fin M.outcomes)) : ℝ≥0∞ :=
  ∑' t, (M.runningAt w t).indicator 1 ω

/-- The expected number of steps. -/
def expectedTime : ℝ≥0∞ := ∫⁻ ω, M.steps w ω ∂M.outcomeLaw w

theorem outcomeLaw_runningAt (t : ℕ) :
    M.outcomeLaw w (M.runningAt w t) = ENNReal.ofReal (M.aliveMass w t) := by
  classical
  rw [runningAt, outcomeLaw_oEvent (M.running_invariant w)]
  refine congrArg _ (sum_congr rfl fun h _ => ?_)
  by_cases c : (M.run w t h).control.running = true <;> simp [c]

theorem expectedTime_eq : M.expectedTime w = ∑' t, ENNReal.ofReal (M.aliveMass w t) := by
  unfold expectedTime steps runningAt
  rw [lintegral_tsum fun t => (measurable_one.indicator (M.measurableSet_oEvent w _ t)).aemeasurable]
  refine tsum_congr fun t => ?_
  rw [lintegral_indicator_one (M.measurableSet_oEvent w _ t)]
  exact M.outcomeLaw_runningAt w t

theorem alive_sum_le {T : ℝ} (hT : 0 ≤ T) (time : M.expectedTime w ≤ ENNReal.ofReal T) (N : ℕ) :
    ∑ t ∈ range N, M.aliveMass w t ≤ T := by
  rw [expectedTime_eq] at time
  have := (sum_le_tsum (f := fun t => ENNReal.ofReal (M.aliveMass w t)) (range N)).trans time
  rw [← ENNReal.ofReal_sum_of_nonneg fun t _ => M.aliveMass_nonneg w t] at this
  exact (ENNReal.ofReal_le_ofReal_iff hT).mp this

/-! ## The single-cut bound under the outcome law -/

/-- **Single-cut lower bound of Theorem 2 under the outcome law.** Crossed
words are accepted with probability at most `ε < 1/2`; diagonal words are
accepted, on runs using at most `S` work cells, with probability at least
`1 - ε`; the expected number of steps on diagonal words is at most `T`. -/
theorem fooling_space_law {ι : Type*} [Fintype ι] (S : ℕ) (hS : 1 ≤ S)
    (p z : ι → List α) {ε T : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1 / 2) (hT : 0 ≤ T) {K : ℕ} (hK : 0 < K)
    (hTK : 4 * T ≤ (1 - 2 * ε) * K) (h : ℕ) (card : Fintype.card ι = 2 ^ h)
    (time : ∀ i, M.expectedTime (p i ++ z i) ≤ ENNReal.ofReal T)
    (diag : ∀ i, ENNReal.ofReal (1 - ε) ≤ M.outcomeLaw (p i ++ z i)
      (M.accepted (p i ++ z i) ∩ {ω | M.space (p i ++ z i) ω ≤ S}))
    (cross : ∀ i j, i ≠ j → M.outcomeLaw (p i ++ z j) (M.accepted (p i ++ z j)) ≤ ENNReal.ofReal ε) :
    (h : ℝ) ≤ 2 ^ (2 * (M.rate * (S + 1) + 2)) * Real.logb 2 (1 + 4 * K / (1 - 2 * ε)) := by
  refine M.fooling_space_bound S hS p z hε hK hTK h card
    (fun i N => M.alive_sum_le _ hT (time i) N)
    (fun i δ hδ => M.exists_acceptWithin _ S
      ((diag i).trans (measure_mono (M.accepted_inter_space_subset _ S))) hδ)
    (fun i j ne T' => ?_)
  have le := (M.acceptBy_le_accepted (p i ++ z j) T').trans (cross i j ne)
  rcases ENNReal.ofReal_le_ofReal_iff'.mp le with h1 | h2
  · exact h1
  · exact h2.trans hε0

end
end WorkMachine
end QuantumSpaceGap
