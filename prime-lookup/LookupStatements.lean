module

public import LookupEntropy

@[expose] public section

namespace PrimeLookup

open Filter Finset MeasureTheory
open scoped BigOperators Topology

universe u

/-- **Lemma 2.** For `q = p^a`: in the multilinear integer expansion of a `q`-periodic
integer function of an affine sum of bits, a coefficient of degree greater than
`q - 1 + s φ(q)` is divisible by `p^(s+1)`. For the last-residue indicator and
`n = q - 1 + s φ(q)` one has `Δ^n g(0) ≡ (-C(q, q/p))^s (mod p^(s+1))`, and this
difference has `p`-adic valuation exactly `s`. -/
theorem lemma2 {p a : ℕ} (hp : p.Prime) (ha : 0 < a) :
    (∀ {ι : Type u} (g : ZMod (p ^ a) → ℤ) (w : ι → ℤ) (S : Finset ι) (c : ℤ),
      ∃ b : Finset ι → ℤ,
        (∀ x : ι → Bool,
          g ((c : ZMod (p ^ a)) + ∑ i ∈ S, (w i : ZMod (p ^ a)) * (x i).toNat) =
            ∑ T ∈ S.powerset, b T * ∏ i ∈ T, ((x i).toNat : ℤ)) ∧
        ∀ T s, p ^ a - 1 + s * (p ^ a).totient < T.card → (p : ℤ) ^ (s + 1) ∣ b T) ∧
    ∀ s : ℕ,
      difference (lastResidue (p ^ a)) (p ^ a - 1 + s * (p ^ a).totient) 0 ≡
        (-((p ^ a).choose (p ^ (a - 1)) : ℤ)) ^ s [ZMOD (p : ℤ) ^ (s + 1)] ∧
      (p : ℤ) ^ s ∣ difference (lastResidue (p ^ a)) (p ^ a - 1 + s * (p ^ a).totient) 0 ∧
      ¬ (p : ℤ) ^ (s + 1) ∣
        difference (lastResidue (p ^ a)) (p ^ a - 1 + s * (p ^ a).totient) 0 := by
  refine ⟨fun g w S c => modular_gate_expansion hp ha g w S c, fun s => ?_⟩
  refine ⟨lastResidue_boundary hp ha s, ?_⟩
  obtain ⟨v, hv, h⟩ := lastResidue_unit hp ha s
  obtain ⟨k, hk⟩ := (Int.modEq_iff_dvd.mp h.symm)
  have hx : difference (lastResidue (p ^ a)) (p ^ a - 1 + s * (p ^ a).totient) 0 =
      (p : ℤ) ^ s * (v + p * k) := by
    rw [pow_succ] at hk
    linear_combination hk
  rw [hx]
  refine ⟨dvd_mul_right _ _, fun hd => hv ?_⟩
  have hp0 : (p : ℤ) ^ s ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  rw [pow_succ] at hd
  have hd' := (mul_dvd_mul_iff_left hp0).mp hd
  exact (dvd_add_left (dvd_mul_right _ _)).mp hd'

/-- **Lemma 3.** For formal Boolean inputs to layers `3..d`, the integer affine sum
entering the output, before the output predicate, has every coefficient of
degree greater than `T_{d-1} + s L_{d-1}` divisible by `p^(s+1)`. The list `es`
gives the exponents from layer `d-1` down to layer `3`. -/
theorem lemma3 {α ι : Type*} {p : ℕ} [Fintype α] (hp : p.Prime) {es : List ℕ+} (w : ι → ℤ)
    (S : Finset ι) (c : ℤ) (f : ι → (α → Bool) → Bool)
    (hf : ∀ i ∈ S, UpperSignal p α es (f i)) :
    ∃ b : Finset α → ℤ,
      (∀ x, c + ∑ i ∈ S, w i * (f i x).toNat =
        ∑ R : Finset α, b R * ∏ i ∈ R, ((x i).toNat : ℤ)) ∧
      ∀ R s, upperT p es + s * upperL p es < R.card → (p : ℤ) ^ (s + 1) ∣ b R :=
  upper_affine_expansion hp w S c f hf

section Identity

/-- The unary identity is simultaneously a threshold, a symmetric and a group gate. -/
theorem unitIdentity_spec : Fintype.card Unit = 1 ∧
    (fun z : Unit → Bool => z ()) = thresholdGate (fun _ => 1) 1 ∧
    (fun z : Unit → Bool => z ()) = symmetricGate (fun n => decide (1 ≤ n)) ∧
    (fun z : Unit → Bool => z ()) = groupGate (fun _ => (1 : ZMod 2)) 0 {1} := by
  refine ⟨rfl, ?_, ?_, ?_⟩ <;> funext z
  · cases h : z () <;> simp [thresholdGate, h]
  · cases h : z () <;> simp [symmetricGate, h]
  · cases h : z () <;> simp [groupGate, h]

variable {p b q e : ℕ} {es : List ℕ+}

/-- Every layer-two gate has exactly one pin and is the identity, written in
each of the three allowed gate types. Such a circuit has no bottom skips, so its
charged cost is the paper's `W₁₂` with multiplicity. -/
def ScheduledCircuit.UnaryIdentity (C : ScheduledCircuit b p q e es) : Prop :=
  ∀ g, Fintype.card (C.J g) = 1 ∧
    C.F g = thresholdGate (fun _ => 1) 1 ∧
    C.F g = symmetricGate (fun n => decide (1 ≤ n)) ∧
    C.F g = groupGate (fun _ => (1 : ZMod 2)) 0 {1}

end Identity

variable {p b q s : ℕ} {es : List ℕ+}

/-- `scheduledExact` with the identity-gate property of its second layer. -/
theorem scheduledExactIdentity (hp : p.Prime) (q : ℕ) (a : ℕ+) (es : List ℕ+) (s : ℕ)
    (target : ZMod p → ℝ) (htarget : ∀ z, |target z| = 1) (hb : 0 < b) :
    ∃ C : ScheduledCircuit b p q (s + 1) (a :: es), C.UnaryIdentity ∧
      (∀ w, C.out w = target (scheduledSum w)) ∧
      C.cost ≤ 4 * (lookupExponent p (a :: es) s : ℝ) *
        lookupCost b (lookupExponent p (a :: es) s) := by
  let I := Fin (lookupBlocks b)
  let D := lookupDegree p (a :: es) s
  by_cases h : D = 0
  · obtain ⟨test, ht, hl, hu, hv, _⟩ := Direct.construction hp h I b q target htarget
    let C : ScheduledCircuit b p q (s + 1) (a :: es) :=
      { G := Direct.Signal I b, J := fun _ => Unit, ι := Direct.Signal I b,
        W := Direct.wire, F := Direct.identity, lower := hl, test := test, sign := ht,
        wt := fun _ => 1, S := univ, offset := 0, f := Direct.project, upper := hu }
    refine ⟨C, fun _ => unitIdentity_spec, fun w => hv w.1 w.2, ?_⟩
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
    refine ⟨C, fun _ => unitIdentity_spec, fun w => hv w.1 w.2, ?_⟩
    have hr : lookupExponent p (a :: es) s = D := max_eq_right hd
    rw [hr]
    exact chunkedWireCount hb hd

theorem lookupCost_nonneg (b r : ℕ) : 0 ≤ lookupCost b r := by
  unfold lookupCost
  positivity

theorem lookupScale_nonneg (b r : ℕ) : 0 ≤ lookupScale b r := by
  unfold lookupScale
  have h1 : (1 : ℝ) ≤ lookupSize b := by
    have : 1 ≤ lookupSize b := (Nat.one_le_two_pow (n := b)).trans (Nat.le_add_right _ _)
    exact_mod_cast this
  exact div_nonneg (Real.rpow_nonneg (by linarith) _) (Real.logb_nonneg one_lt_two h1)

private theorem both_lower {c l cb sc X : ℝ} (hc : 0 < c) (hcb : 0 ≤ cb)
    (hsc : 0 ≤ sc) (h1 : l * sc ≤ cb) (h : c * cb ≤ X) :
    c * min 1 l * cb ≤ X ∧ c * min 1 l * sc ≤ X := by
  have hm1 : min 1 l ≤ 1 := min_le_left _ _
  have hml : min 1 l ≤ l := min_le_right _ _
  constructor
  · have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm1 hc.le) hcb
    linarith
  · have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hml hc.le) hsc
    have h3 := mul_le_mul_of_nonneg_left h1 hc.le
    linarith

private theorem both_upper {K u cb sc X : ℝ} (hK : 0 ≤ K) (hcb : 0 ≤ cb) (hsc : 0 ≤ sc)
    (h2 : cb ≤ u * sc) (h : X ≤ K * cb) :
    X ≤ K * max 1 u * cb ∧ X ≤ K * max 1 u * sc := by
  have hm1 : 1 ≤ max 1 u := le_max_left _ _
  have hmu : u ≤ max 1 u := le_max_right _ _
  constructor
  · have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm1 hK) hcb
    linarith
  · have h3 := mul_le_mul_of_nonneg_left h2 hK
    have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmu hK) hsc
    linarith

/-- Uniform lower bound on the `B M^(1/r)` scale. -/
theorem uniformLookupLower [NeZero p] (hp : p.Prime) (hq : 4 ≤ q)
    (a : ℕ+) (es : List ℕ+) (s : ℕ) (target : ZMod p → ℝ)
    (htarget : ∀ z, |target z| = 1) {δ : ℝ} (hδ : |𝔼 z, target z| / 2 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ b in atTop,
      ∀ V : ScheduledCircuit b p q (s + 1) (a :: es),
        (𝔼 w : ScheduledInput b, if target (scheduledSum w) = V.out w then (0 : ℝ) else 1)
          ≤ 1/2 - δ → c * lookupCost b (lookupExponent p (a :: es) s) ≤ V.cost := by
  let r := lookupExponent p (a :: es) s
  have hr : 1 ≤ r := le_max_left _ _
  have hd : lookupDegree p (a :: es) (s + 1 - 1) ≤ r := le_max_right _ _
  obtain ⟨c, hc, b₀, t, _, lower⟩ :=
    physicalWireLowerBound (e := s + 1) hp hq hr hd target htarget hδ
  refine ⟨c, hc, ?_⟩
  filter_upwards [eventually_ge_atTop b₀,
    lookupBlocks_tendsto.eventually (eventually_ge_atTop (2 * t))] with b hb ht
  intro V herr
  have hi : 2 * t ≤ Fintype.card (Fin (lookupBlocks b)) := by
    simpa only [Fintype.card_fin] using ht
  have low := lower b hb hi V.W V.F V.lower V.test V.sign V.wt V.S V.offset V.f V.upper herr
  rw [Fintype.card_fin, mul_assoc] at low
  exact low

/-- Pointwise randomized lower bound for expected cost on the `B M^(1/r)` scale. -/
theorem pointwiseLookupLower [NeZero p] (hp : p.Prime) (hq : 4 ≤ q)
    (a : ℕ+) (es : List ℕ+) (s : ℕ) (target : ZMod p → ℝ)
    (htarget : ∀ z, |target z| = 1) (hn : ∃ x y, target x ≠ target y)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ b in atTop,
      ∀ {ι : Type u} [MeasurableSpace ι] (μ : Measure ι) [IsProbabilityMeasure μ]
        (V : ι → ScheduledCircuit b p q (s + 1) (a :: es)),
        (∀ w, MeasurableSet {i | (V i).out w ≠ target (scheduledSum w)}) →
        (∀ w, μ.real {i | (V i).out w ≠ target (scheduledSum w)} ≤ 1/2 - δ) →
        Integrable (fun i => (V i).cost) μ →
        c * lookupCost b (lookupExponent p (a :: es) s) ≤ ∫ i, (V i).cost ∂μ := by
  let r := lookupExponent p (a :: es) s
  have hr : 1 ≤ r := le_max_left _ _
  have hd : lookupDegree p (a :: es) (s + 1 - 1) ≤ r := le_max_right _ _
  obtain ⟨hγ, hz, hg⟩ := lookupCentered_spec target htarget hn hδ
  obtain ⟨c, hc, b₀, t, _, lower⟩ := physicalCenteredWireLowerBound (e := s + 1)
    hp hq hr hd (lookupCentered target) hg hz hγ
  refine ⟨c * lookupCoinGap target δ, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop b₀,
    lookupBlocks_tendsto.eventually (eventually_ge_atTop (2 * t))] with b hb ht
  intro ι _ μ _ V hm herr hw
  obtain ⟨i, hcor, hcost⟩ := lookupCoinsIntegral μ (scheduledSum (b := b)) target htarget hn hδ
    (fun i => (V i).out) (fun i => (V i).out_sign) hm herr (fun i => (V i).cost)
    (fun i => Nat.cast_nonneg _) hw
  have hi : 2 * t ≤ Fintype.card (Fin (lookupBlocks b)) := by
    simpa only [Fintype.card_fin] using ht
  have low := lower b hb hi (V i).W (V i).F (V i).lower (V i).test (V i).sign (V i).wt
    (V i).S (V i).offset (V i).f (V i).upper hcor
  rw [Fintype.card_fin, mul_assoc] at low
  have low' : c * lookupCost b r ≤ (V i).cost := low
  have := mul_le_mul_of_nonneg_right low' hγ.le
  rw [mul_right_comm]
  exact this.trans hcost

/-- **Theorem 1.** Fix a prime `p`, upper exponents (`a :: es` from layer `d-1` down
to layer 3, output exponent `s + 1`), a bound `q ≥ 4` on the second-layer group
orders, and a nonconstant sign predicate `target` of the lookup sum modulo `p`.
With `r = max(1, D)`:

* for every fixed `δ > |μ|/2`, the least charged bottom-output cost of a circuit
  agreeing with the target on a `1/2 + δ` fraction of uniform inputs is
  `Θ(B M^(1/r)) = Θ(N^(1+1/r)/log N)`; the upper bound circuit is exact on every
  input and uses only unary identity gates at layer two;
* the best constant output has advantage tending to `|μ|/2`;
* for every fixed `δ > 0` the same order holds for distributions over circuits
  with error at most `1/2 - δ` on each input, even for expected cost. -/
theorem theorem1 [NeZero p] (hp : p.Prime) (hq : 4 ≤ q) (a : ℕ+) (es : List ℕ+) (s : ℕ)
    (target : ZMod p → ℝ) (htarget : ∀ z, |target z| = 1)
    (hn : ∃ x y, target x ≠ target y) :
    (∀ δ : ℝ, |𝔼 z, target z| / 2 < δ → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ b in atTop,
      (∀ V : ScheduledCircuit b p q (s + 1) (a :: es),
        (𝔼 w : ScheduledInput b, if target (scheduledSum w) = V.out w then (0 : ℝ) else 1)
          ≤ 1/2 - δ →
        c * lookupCost b (lookupExponent p (a :: es) s) ≤ V.cost ∧
        c * lookupScale b (lookupExponent p (a :: es) s) ≤ V.cost) ∧
      ∃ V : ScheduledCircuit b p q (s + 1) (a :: es), V.UnaryIdentity ∧
        (∀ w, V.out w = target (scheduledSum w)) ∧
        V.cost ≤ C * lookupCost b (lookupExponent p (a :: es) s) ∧
        V.cost ≤ C * lookupScale b (lookupExponent p (a :: es) s)) ∧
    Tendsto (fun b => max (lookupConstantAdvantage target b 1)
      (lookupConstantAdvantage target b (-1))) atTop (𝓝 (|𝔼 z, target z| / 2)) ∧
    (∀ δ : ℝ, 0 < δ → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ b in atTop,
      (∀ {ι : Type u} [MeasurableSpace ι] (μ : Measure ι) [IsProbabilityMeasure μ]
        (V : ι → ScheduledCircuit b p q (s + 1) (a :: es)),
        (∀ w, MeasurableSet {i | (V i).out w ≠ target (scheduledSum w)}) →
        (∀ w, μ.real {i | (V i).out w ≠ target (scheduledSum w)} ≤ 1/2 - δ) →
        Integrable (fun i => (V i).cost) μ →
        c * lookupCost b (lookupExponent p (a :: es) s) ≤ ∫ i, (V i).cost ∂μ ∧
        c * lookupScale b (lookupExponent p (a :: es) s) ≤ ∫ i, (V i).cost ∂μ) ∧
      ∃ V : ScheduledCircuit b p q (s + 1) (a :: es), V.UnaryIdentity ∧
        (∀ w, V.out w = target (scheduledSum w)) ∧
        V.cost ≤ C * lookupCost b (lookupExponent p (a :: es) s) ∧
        V.cost ≤ C * lookupScale b (lookupExponent p (a :: es) s)) := by
  let r := lookupExponent p (a :: es) s
  have hr : 1 ≤ r := le_max_left _ _
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  obtain ⟨l, u, hl, hu, hs⟩ := lookupScale_bounds r
  have upper : ∀ᶠ b in atTop, ∃ V : ScheduledCircuit b p q (s + 1) (a :: es),
      V.UnaryIdentity ∧ (∀ w, V.out w = target (scheduledSum w)) ∧
      V.cost ≤ 4 * r * max 1 u * lookupCost b r ∧
      V.cost ≤ 4 * r * max 1 u * lookupScale b r := by
    filter_upwards [hs, eventually_gt_atTop 0] with b h hb
    obtain ⟨V, hid, hv, cost⟩ := scheduledExactIdentity hp q a es s target htarget hb
    exact ⟨V, hid, hv, both_upper (by positivity) (lookupCost_nonneg b r)
      (lookupScale_nonneg b r) h.2 cost⟩
  have hC : 0 < 4 * (r : ℝ) * max 1 u := by positivity
  refine ⟨fun δ hδ => ?_, bestConstantAdvantage_tendsto target htarget, fun δ hδ => ?_⟩
  · obtain ⟨c, hc, lower⟩ := uniformLookupLower (q := q) hp hq a es s target htarget hδ
    refine ⟨c * min 1 l, 4 * r * max 1 u, by positivity, hC, ?_⟩
    filter_upwards [hs, lower, upper] with b h low up
    exact ⟨fun V herr => both_lower hc (lookupCost_nonneg b r) (lookupScale_nonneg b r)
      h.1 (low V herr), up⟩
  · obtain ⟨c, hc, lower⟩ := pointwiseLookupLower.{u} (q := q) hp hq a es s target htarget hn hδ
    refine ⟨c * min 1 l, 4 * r * max 1 u, by positivity, hC, ?_⟩
    filter_upwards [hs, lower, upper] with b h low up
    exact ⟨fun μ _ V hm herr hw => both_lower hc (lookupCost_nonneg b r)
      (lookupScale_nonneg b r) h.1 (low μ V hm herr hw), up⟩

/-- The hypotheses of Theorem 1 are satisfiable: lookup parity with upper moduli
`(2, 4)`, for which `D = 1`. -/
theorem theorem1_parity_witness :
    let target : ZMod 2 → ℝ := fun z => if z = 0 then 1 else -1
    (∀ z, |target z| = 1) ∧ (∃ x y, target x ≠ target y) ∧
    lookupExponent 2 [1] 1 = 1 := by
  refine ⟨fun z => ?_, ⟨0, 1, ?_⟩, by decide⟩
  · dsimp only
    split <;> simp
  · have h : (1 : ZMod 2) ≠ 0 := by decide
    simp only [↓reduceIte, ite_eq_right h]
    norm_num

/-- Theorem 1 instantiated at the parity witness. -/
example := theorem1.{0} (p := 2) (q := 4) Nat.prime_two le_rfl 1 [] 1
  (fun z => if z = 0 then 1 else -1) theorem1_parity_witness.1 theorem1_parity_witness.2.1

end PrimeLookup
