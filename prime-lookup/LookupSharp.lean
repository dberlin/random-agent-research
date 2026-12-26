module

public import LookupBias
public import LookupCoins
public import LookupCentered

@[expose] public section

namespace PrimeLookup

open Filter Finset
open scoped BigOperators

abbrev ScheduledInput (b : ℕ) :=
  ((Fin b → Bool) → Bool) × (Fin (lookupBlocks b) → Fin b → Bool)

variable {p b q e s : ℕ} {es : List ℕ+}

noncomputable def scheduledSum (w : ScheduledInput b) : ZMod p :=
  ∑ i, if w.1 (w.2 i) then 1 else 0

/-- Layer-two pins index the charged bottom occurrences. The top fan-in
is a finite set, while the gate alphabets and intermediate fan-ins may
vary with the circuit. No row, entropy or survival data are fields. -/
structure ScheduledCircuit (b p q e : ℕ) (es : List ℕ+) where
  G : Type
  J : G → Type
  ι : Type
  [fg : Fintype G]
  [fj : ∀ g, Fintype (J g)]
  W : (Σ g, J g) → BottomWire (Fin (lookupBlocks b)) b
  F : ∀ g, (J g → Bool) → Bool
  lower : ∀ g, LowerSignal q (F g)
  test : ZMod (p ^ e) → ℝ
  sign : ∀ z, |test z| = 1
  wt : ι → ℤ
  S : Finset ι
  offset : ℤ
  f : ι → (G → Bool) → Bool
  upper : ∀ j ∈ S, UpperSignal p G es (f j)

attribute [instance] ScheduledCircuit.fg ScheduledCircuit.fj

noncomputable def ScheduledCircuit.cost (C : ScheduledCircuit b p q e es) : ℝ :=
  Fintype.card (Σ g, C.J g)

noncomputable def ScheduledCircuit.out (C : ScheduledCircuit b p q e es)
    (w : ScheduledInput b) : ℝ :=
  physicalOutput (p := p) (e := e) C.W C.F C.test C.wt C.S C.offset C.f w.1 w.2

theorem ScheduledCircuit.out_sign (C : ScheduledCircuit b p q e es) (w : ScheduledInput b) :
    |C.out w| = 1 := C.sign _

/-- The exponent convention includes the all-binary degree-zero case. -/
def lookupExponent (p : ℕ) (es : List ℕ+) (s : ℕ) := max 1 (lookupDegree p es s)

/-- The two upper constructions, with the schedule and the physical wire bill. -/
theorem scheduledExact (hp : p.Prime) (q : ℕ) (a : ℕ+) (es : List ℕ+) (s : ℕ)
    (target : ZMod p → ℝ) (htarget : ∀ z, |target z| = 1) (hb : 0 < b) :
    ∃ C : ScheduledCircuit b p q (s + 1) (a :: es),
      (∀ w, C.out w = target (scheduledSum w)) ∧
      C.cost ≤ 4 * (lookupExponent p (a :: es) s : ℝ) * lookupCost b (lookupExponent p (a :: es) s) := by
  let I := Fin (lookupBlocks b)
  let D := lookupDegree p (a :: es) s
  by_cases h : D = 0
  · obtain ⟨test, ht, hl, hu, hv, _⟩ := Direct.construction hp h I b q target htarget
    let C : ScheduledCircuit b p q (s + 1) (a :: es) :=
      { G := Direct.Signal I b, J := fun _ => Unit, ι := Direct.Signal I b,
        W := Direct.wire, F := Direct.identity, lower := hl, test := test, sign := ht,
        wt := fun _ => 1, S := univ, offset := 0, f := Direct.project, upper := hu }
    refine ⟨C, fun w => hv w.1 w.2, ?_⟩
    have hr : lookupExponent p (a :: es) s = 1 := by change max 1 D = 1; rw [h]; decide
    rw [hr]
    have hc : C.cost = lookupCost b 1 := (directCosts b).1
    rw [hc, Nat.cast_one, mul_one]
    have hn : 0 ≤ lookupCost b 1 := by unfold lookupCost; positivity
    linarith
  · have hd := Nat.pos_of_ne_zero h
    obtain ⟨test, wt, f, ht, _, hu, _, _, hv⟩ := chunkedLookup hp hd (a := a) (es := es)
      (s := s) rfl I b target htarget
    let C : ScheduledCircuit b p q (s + 1) (a :: es) :=
      { G := Chunks.Signal I b D, J := fun _ => Unit, ι := LookupTerms I b p a s,
        W := Chunks.wire hd, F := Chunks.identity, lower := Chunks.lower q,
        test := test, sign := ht, wt := wt, S := univ, offset := 0, f := f,
        upper := fun j _ => hu j }
    refine ⟨C, fun w => hv w.1 w.2, ?_⟩
    have hr : lookupExponent p (a :: es) s = D := max_eq_right hd
    rw [hr]
    exact chunkedWireCount hb hd

/-- Uniform-input part of Theorem 1. The constants are chosen before b
and before any circuit. The upper circuit has zero error on every input. -/
theorem uniformLookupSharp [NeZero p] (hp : p.Prime) (hq : 4 ≤ q)
    (a : ℕ+) (es : List ℕ+) (s : ℕ) (target : ZMod p → ℝ)
    (htarget : ∀ z, |target z| = 1) {δ : ℝ} (hδ : |𝔼 z, target z| / 2 < δ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ b in atTop,
      (∀ V : ScheduledCircuit b p q (s + 1) (a :: es),
        (𝔼 w : ScheduledInput b, if target (scheduledSum w) = V.out w then (0 : ℝ) else 1)
          ≤ 1/2 - δ → c * lookupScale b (lookupExponent p (a :: es) s) ≤ V.cost) ∧
      (∃ V : ScheduledCircuit b p q (s + 1) (a :: es),
        (∀ w, V.out w = target (scheduledSum w)) ∧
        V.cost ≤ C * lookupScale b (lookupExponent p (a :: es) s)) := by
  let r := lookupExponent p (a :: es) s
  have hr : 1 ≤ r := le_max_left _ _
  have hd : lookupDegree p (a :: es) (s + 1 - 1) ≤ r := le_max_right _ _
  obtain ⟨c, hc, b₀, t, _, lower⟩ := physicalWireLowerBound (e := s + 1) hp hq hr hd target htarget hδ
  obtain ⟨l, u, hl, hu, hs⟩ := lookupScale_bounds r
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  refine ⟨c * l, 4 * r * u, by positivity, by positivity, ?_⟩
  filter_upwards [hs, eventually_ge_atTop b₀, eventually_gt_atTop 0,
    lookupBlocks_tendsto.eventually (eventually_ge_atTop (2 * t))] with b h hb hb' ht
  constructor
  · intro V herr
    have hi : 2 * t ≤ Fintype.card (Fin (lookupBlocks b)) := by simpa only [Fintype.card_fin] using ht
    have low := lower b hb hi V.W V.F V.lower V.test V.sign V.wt V.S V.offset V.f V.upper herr
    rw [Fintype.card_fin, mul_assoc] at low
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left h.1 hc.le).trans low
  · obtain ⟨V, hv, cost⟩ := scheduledExact hp q a es s target htarget hb'
    refine ⟨V, hv, cost.trans ?_⟩
    rw [mul_assoc (4 * (r : ℝ)) u]
    exact mul_le_mul_of_nonneg_left h.2 (by positivity)

open MeasureTheory

/-- Pointwise agreement, even with expected rather than worst-case charged
cost. The same exact deterministic construction witnesses the upper bound. -/
theorem pointwiseLookupSharp [NeZero p] (hp : p.Prime) (hq : 4 ≤ q)
    (a : ℕ+) (es : List ℕ+) (s : ℕ) (target : ZMod p → ℝ)
    (htarget : ∀ z, |target z| = 1) (hn : ∃ x y, target x ≠ target y)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ b in atTop,
      (∀ {ι : Type*} [MeasurableSpace ι] (μ : Measure ι) [IsProbabilityMeasure μ]
        (V : ι → ScheduledCircuit b p q (s + 1) (a :: es)),
        (∀ w, MeasurableSet {i | (V i).out w ≠ target (scheduledSum w)}) →
        (∀ w, μ.real {i | (V i).out w ≠ target (scheduledSum w)} ≤ 1/2 - δ) →
        Integrable (fun i => (V i).cost) μ →
        c * lookupScale b (lookupExponent p (a :: es) s) ≤ ∫ i, (V i).cost ∂μ) ∧
      (∃ V : ScheduledCircuit b p q (s + 1) (a :: es),
        (∀ w, V.out w = target (scheduledSum w)) ∧
        V.cost ≤ C * lookupScale b (lookupExponent p (a :: es) s)) := by
  let r := lookupExponent p (a :: es) s
  have hr : 1 ≤ r := le_max_left _ _
  have hd : lookupDegree p (a :: es) (s + 1 - 1) ≤ r := le_max_right _ _
  obtain ⟨hγ, hz, hg⟩ := lookupCentered_spec target htarget hn hδ
  obtain ⟨c, hc, b₀, t, _, lower⟩ := physicalCenteredWireLowerBound (e := s + 1)
    hp hq hr hd (lookupCentered target) hg hz hγ
  obtain ⟨l, u, hl, hu, hs⟩ := lookupScale_bounds r
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  refine ⟨c * l * lookupCoinGap target δ, 4 * r * u, by positivity, by positivity, ?_⟩
  filter_upwards [hs, eventually_ge_atTop b₀, eventually_gt_atTop 0,
    lookupBlocks_tendsto.eventually (eventually_ge_atTop (2 * t))] with b h hb hb' ht
  constructor
  · intro ι _ μ _ V hm herr hw
    obtain ⟨i, hcor, hcost⟩ := lookupCoinsIntegral μ (scheduledSum (b := b)) target htarget hn hδ
      (fun i => (V i).out) (fun i => (V i).out_sign) hm herr (fun i => (V i).cost)
      (fun i => Nat.cast_nonneg _) hw
    have hi : 2 * t ≤ Fintype.card (Fin (lookupBlocks b)) := by simpa only [Fintype.card_fin] using ht
    have low := lower b hb hi (V i).W (V i).F (V i).lower (V i).test (V i).sign (V i).wt
      (V i).S (V i).offset (V i).f (V i).upper hcor
    rw [Fintype.card_fin, mul_assoc] at low
    rw [mul_right_comm (c * l), mul_assoc c l]
    exact (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left h.1 hc.le).trans low) hγ.le).trans hcost
  · obtain ⟨V, hv, cost⟩ := scheduledExact hp q a es s target htarget hb'
    refine ⟨V, hv, cost.trans ?_⟩
    rw [mul_assoc (4 * (r : ℝ)) u]
    exact mul_le_mul_of_nonneg_left h.2 (by positivity)

/-- A uniform cap needs only measurable error events. The actual circuit cost
need not itself be a measurable function of the seed. -/
theorem cappedLookupLower [NeZero p] (hp : p.Prime) (hq : 4 ≤ q)
    (a : ℕ+) (es : List ℕ+) (s : ℕ) (target : ZMod p → ℝ)
    (htarget : ∀ z, |target z| = 1) (hn : ∃ x y, target x ≠ target y)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ b in atTop,
      ∀ {ι : Type*} [MeasurableSpace ι] (μ : Measure ι) [IsProbabilityMeasure μ]
        (V : ι → ScheduledCircuit b p q (s + 1) (a :: es)) (cap : ℝ),
        (∀ w, MeasurableSet {i | (V i).out w ≠ target (scheduledSum w)}) →
        (∀ w, μ.real {i | (V i).out w ≠ target (scheduledSum w)} ≤ 1/2 - δ) →
        (∀ i, (V i).cost ≤ cap) → c * lookupScale b (lookupExponent p (a :: es) s) ≤ cap := by
  let r := lookupExponent p (a :: es) s
  have hr : 1 ≤ r := le_max_left _ _
  have hd : lookupDegree p (a :: es) (s + 1 - 1) ≤ r := le_max_right _ _
  obtain ⟨hγ, hz, hg⟩ := lookupCentered_spec target htarget hn hδ
  obtain ⟨c, hc, b₀, t, _, lower⟩ := physicalCenteredWireLowerBound (e := s + 1)
    hp hq hr hd (lookupCentered target) hg hz hγ
  obtain ⟨l, _, hl, _, hs⟩ := lookupScale_bounds r
  refine ⟨c * l, mul_pos hc hl, ?_⟩
  filter_upwards [hs, eventually_ge_atTop b₀,
    lookupBlocks_tendsto.eventually (eventually_ge_atTop (2 * t))] with b h hb ht
  intro ι _ μ _ V cap hm herr hcap
  obtain ⟨i, hcor, _⟩ := lookupCoinsIntegral μ (scheduledSum (b := b)) target htarget hn hδ
    (fun i => (V i).out) (fun i => (V i).out_sign) hm herr (fun _ => 0)
    (fun _ => le_rfl) (integrable_const 0)
  have hi : 2 * t ≤ Fintype.card (Fin (lookupBlocks b)) := by simpa only [Fintype.card_fin] using ht
  have low := lower b hb hi (V i).W (V i).F (V i).lower (V i).test (V i).sign (V i).wt
    (V i).S (V i).offset (V i).f (V i).upper hcor
  rw [Fintype.card_fin, mul_assoc] at low
  rw [mul_assoc]
  exact ((mul_le_mul_of_nonneg_left h.1 hc.le).trans low).trans (hcap i)

end PrimeLookup
