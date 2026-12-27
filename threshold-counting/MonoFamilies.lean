module

public import MonoFamiliesList
public import BinaryPowers

@[expose] public section

/-! Theorem 5 for independent signs or bits. Each family is a separate
monomial input with binary exponents. Only the coordinate order is common;
comparison and summand indices are dependent on the family. -/

namespace ThresholdCounting.MonoFamilies
open Counted Finset ProductPanel Families

set_option maxHeartbeats 2000000

variable {I F : Type} {K : F → Type} {J : ∀ i, K i → Type} {d : ℕ} {ε : ℚ}
    [DecidableEq F] [∀ i, DecidableEq (K i)] [∀ i k, DecidableEq (J i k)]
    (c : Cube) (io : Order I) (ko : ∀ i, Order (K i)) (js : ∀ i k, Order (J i k))
    (po : ∀ i, Order (K i → Bool)) (fo : Order F)
    (f : ∀ i k, J i k → Monomial I) (a : ∀ i, K i → ℚ)

/-- Store the normalized rows once for all rounds and all prefixes. The
extra scans cover the three family lookups and the roster length. -/
def prepare : Counted (∀ i k, J i k → Monomial I) :=
  cfillD (Q := fun i => ∀ k, J i k → Monomial I) (fun i => do
    tick (4 * fo.items.length)
    BinaryPowers.run c (ko i) (js i) (f i)) f fo.items

lemma prepare_val (i : F) (k : K i) (j : J i k) :
    (prepare c ko js fo f).val i k j = BinaryPowers.normalize c (f i k j) := by
  rw [prepare, cfillD_val _ _ fo]
  exact BinaryPowers.run_val c (ko i) (js i) (f i) k j

lemma prepare_size (i : F) :
    monoInputSize io (ko i) (js i) ((prepare c ko js fo f).val i) (a i) ε =
      monoInputSize io (ko i) (js i) (f i) (a i) ε := by
  simp only [monoInputSize, prepare_val, BinaryPowers.normalize, List.length_map]

lemma prepare_cost {Y : ℕ} (h : ∀ i, BinaryPowers.inputSize (ko i) (js i) (f i) ≤ Y) :
    (prepare c ko js fo f).cost ≤ fo.items.length * (4 * fo.items.length + (1 + 32 * Y ^ 2) + 1) := by
  refine cfillD_cost _ _ _ fun i => ?_
  rw [bind_cost, tick_cost]
  exact Nat.add_le_add_left ((BinaryPowers.run_cost c (ko i) (js i) (f i)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left (h i) _)) _)) _

variable [Fintype F]

/-- Largest input length of one family. The first term charges the rational
payload, rosters, variables and precision; the second charges the binary
exponents, allowing a constant factor for the repeated cell headers. -/
abbrev maxInput (ε : ℚ) : ℕ :=
  univ.sup fun i : F => monoInputSize io (ko i) (js i) (f i) (a i) ε +
    BinaryPowers.inputSize (ko i) (js i) (f i)

variable [DecidableEq I] [Fintype I] (hd : ∀ i k j, ((f i k j).support c).card ≤ d)

omit [Fintype F] in
include hd in
lemma prepare_degree (i : F) (k : K i) (j : J i k) :
    (((prepare c ko js fo f).val i k j).support c).card ≤ d := by
  rw [prepare_val, BinaryPowers.support]
  exact hd i k j

variable [∀ i, Fintype (K i)] [∀ i k, Fintype (J i k)] (he : 0 < ε)

/-- Neither clearing nor the magnitude bound uses a denominator for each
possible assignment: both depend on the coefficients and thresholds alone. -/
lemma prepare_width :
    maxWidth c (prepare c ko js fo f).val (prepare_degree c ko js fo f hd) a = maxWidth c f hd a := by
  have eq (i : F) : mwidths c ((prepare c ko js fo f).val i) (prepare_degree c ko js fo f hd i) (a i) =
      mwidths c (f i) (hd i) (a i) := by
    funext k
    simp only [mwidths, inputBits, scoreBound, commonDen, Fintype.prod_option, Fintype.sum_option,
      withThreshold, encodeMonomials, Monomial.fraction, prepare_val, BinaryPowers.normalize]
  simp only [maxWidth, eq]

/-- Chronological specification of the output. -/
def familyList : Fin (listLength (patterns K) (Fintype.card F) ε) → I → Bool :=
  coreList c io ko js (prepare c ko js fo f).val (prepare_degree c ko js fo f hd) a he

/-- The clocked simultaneous algorithm. The normalized data used by the
loop is the value actually returned by the one-time binary traversal. -/
def runWith (eps η : ℚ) (m : ℕ) {τ : ℚ} (hτ : 0 < τ) : Counted (List (I → Bool)) :=
  let data := prepare c ko js fo f
  let r := coreWith c io ko js po fo data.val (prepare_degree c ko js fo f hd) a eps η m hτ
  ⟨r.val, data.cost + r.cost⟩

/-- Specialize the clocked loop to the parameters of Theorem 5. -/
def run : Counted (List (I → Bool)) :=
  runWith c io ko js po fo f a hd ε (rate ε) (listLength (patterns K) (Fintype.card F) ε)
    (Families.tolerance_pos (I := I) he)

lemma runWith_eq {η τ : ℚ} {m : ℕ} (hτ : 0 < τ) (ht : τ = Families.tolerance I ε)
    (hη : η = rate ε) (hm : m = listLength (patterns K) (Fintype.card F) ε) :
    runWith c io ko js po fo f a hd ε η m hτ = run c io ko js po fo f a hd he := by
  subst τ η m
  rfl

lemma run_val : (run c io ko js po fo f a hd he).val =
    (List.ofFn (familyList c io ko js fo f a hd he)).reverse :=
  core_val c io ko js po fo _ (prepare_degree c ko js fo f hd) a he

lemma family_spec (hr : ε ≤ 1) :
    let xs := familyList c io ko js fo f a hd he
    (∀ j, 0 < wordMass fairLaw (xs j)) ∧
    ∀ (i : F) (event : (K i → Bool) → Bool),
      |eventFrequency xs (event ∘ comparisons (Monomial.value c) (f i) (a i)) -
        eventMass fairLaw (event ∘ comparisons (Monomial.value c) (f i) (a i))| ≤ ε := by
  have h := core_spec c io ko js (prepare c ko js fo f).val (prepare_degree c ko js fo f hd) a he hr
  intro xs
  refine ⟨h.1, fun i event => ?_⟩
  have eq : out c (prepare c ko js fo f).val a i = comparisons (Monomial.value c) (f i) (a i) := by
    funext x k
    simp only [out, comparisons, prepare_val, BinaryPowers.value]
  rw [← eq]
  exact h.2 i event

private lemma combine {Y H d : ℕ} (hy : 2 ≤ Y) :
    H * (4 * H + (1 + 32 * Y ^ 2) + 1) + (H + 1) ^ 60 * Y ^ (210000 * 2 ^ d) ≤
      (H + 1) ^ 60 * Y ^ (210001 * 2 ^ d) := by
  have hh : 1 ≤ H + 1 := by omega
  have : Fact (2 ≤ Y) := ⟨hy⟩
  have : Fact (1 ≤ H + 1) := ⟨hh⟩
  have : Pw Y (H + 1) Y 1 0 := ⟨by simp⟩
  have : Pw Y (H + 1) H 0 1 := ⟨by simp⟩
  have : Pw Y (H + 1) (H + 1) 0 1 := ⟨by simp⟩
  rw [mul_comm ((H + 1) ^ 60) (Y ^ (210001 * 2 ^ d))]
  refine Pw.bound Y (H + 1) _ hy hh ?_ (by omega)
  have := Nat.one_le_two_pow (n := d)
  omega

variable [Nonempty F]

/-- Theorem 5 on either cube, with arbitrary binary powers and heterogeneous
family sizes. The prescribed rosters, rate, tolerance and round count are
inputs to the simultaneous loop. It returns exactly the advertised number
of supported words, latest first. The events refer to the original powers. -/
theorem families_bit_cost (hr : ε ≤ 1) :
    let r := run c io ko js po fo f a hd he
    let xs := familyList c io ko js fo f a hd he
    let m := listLength (patterns K) (Fintype.card F) ε
    0 < m ∧ r.val.length = m ∧ r.val = (List.ofFn xs).reverse ∧
    (∀ j, 0 < wordMass fairLaw (xs j)) ∧
    (∀ (i : F) (event : (K i → Bool) → Bool),
      |eventFrequency xs (event ∘ comparisons (Monomial.value c) (f i) (a i)) -
        eventMass fairLaw (event ∘ comparisons (Monomial.value c) (f i) (a i))| ≤ ε) ∧
    r.cost ≤ (Fintype.card F + 1) ^ 60 *
      (maxInput io ko js f a ε + maxWidth c f hd a + ⌈1 / ε⌉₊) ^ (210001 * 2 ^ d) := by
  intro r xs m
  obtain ⟨i₀⟩ := ‹Nonempty F›
  have hp : 0 < patterns K := lt_of_lt_of_le (Fintype.card_pos_iff.mpr ⟨fun _ => false⟩)
    (pattern_bound K i₀)
  have hv := run_val c io ko js po fo f a hd he
  obtain ⟨supp, events⟩ := family_spec c io ko js fo f a hd he hr
  refine ⟨listLength_pos he hp, ?_, hv, supp, events, ?_⟩
  · exact (congrArg List.length hv).trans (by rw [List.length_reverse, List.length_ofFn])
  let Y := maxInput io ko js f a ε + maxWidth c f hd a + ⌈1 / ε⌉₊
  have h (i : F) : monoInputSize io (ko i) (js i) (f i) (a i) ε +
      BinaryPowers.inputSize (ko i) (js i) (f i) ≤ Y :=
    (le_sup (f := fun i => monoInputSize io (ko i) (js i) (f i) (a i) ε +
      BinaryPowers.inputSize (ko i) (js i) (f i)) (mem_univ i)).trans
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have hl (i : F) : monoInputSize io (ko i) (js i) ((prepare c ko js fo f).val i) (a i) ε ≤ Y := by
    rw [prepare_size]; exact (Nat.le_add_right _ _).trans (h i)
  have hy : 2 ≤ Y := (mis_two _ _ _ _ _ _).trans (hl i₀)
  have hc := core_cost c io ko js po fo (prepare c ko js fo f).val (prepare_degree c ko js fo f hd)
    a he hl (by rw [prepare_width (hd := hd)]; unfold Y; omega) (by unfold Y; omega)
  have hb := prepare_cost c ko js fo f (Y := Y) (fun i => (Nat.le_add_left _ _).trans (h i))
  rw [fo.length] at hb
  exact (Nat.add_le_add hb hc).trans (combine hy)

#print axioms run_val
#print axioms family_spec
#print axioms families_bit_cost

end ThresholdCounting.MonoFamilies
