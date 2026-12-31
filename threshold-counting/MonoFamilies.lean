module

public import MonoFamiliesList
public import BinaryPowers
public import FamilySetup

@[expose] public section

/-! Theorem 5 for independent signs or bits. Each family is a separate
monomial input with binary exponents. Only the coordinate order is common;
comparison and summand indices are dependent on the family. -/

namespace ThresholdCounting.MonoFamilies
open Counted Finset ProductPanel Families

private lemma header_bound {L H K W E : ℕ} (h : K ≤ W) :
    (L + H + K + E)^32 ≤ (L + W + E + H)^32 :=
  Nat.pow_le_pow_left (by omega) _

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
    monoInputSize io (ko i) (js i) ((prepare c ko js fo f).val i) (a i) ε ≤
      monoInputSize io (ko i) (js i) (f i) (a i) ε :=
  BinaryPowers.input_le c io (ko i) (js i) _ (f i) (a i) ε (prepare_val c ko js fo f i)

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

/-- Enumerate all answer patterns and derive the other loop inputs before
normalizing binary powers. Neither step is repeated by the prefix search. -/
def run : Counted (List (I → Bool)) :=
  let p := FamilySetup.prepare fo ko io ε
  let r := runWith c io ko js p.val.po fo f a hd ε p.val.rate p.val.listLength
    (τ := p.val.tolerance) (FamilySetup.prepare_pos fo ko io he)
  ⟨r.val, p.cost + r.cost⟩

lemma runWith_eq {η τ : ℚ} {m : ℕ} (hτ : 0 < τ) (ht : τ = Families.tolerance I ε)
    (hη : η = rate ε) (hm : m = listLength (patterns K) (Fintype.card F) ε) :
    runWith c io ko js po fo f a hd ε η m hτ =
      let data := prepare c ko js fo f
      let r := core c io ko js po fo data.val (prepare_degree c ko js fo f hd) a he
      ⟨r.val, data.cost + r.cost⟩ := by
  subst τ η m
  rfl

theorem run_split :
    let p := FamilySetup.prepare fo ko io ε
    let data := prepare c ko js fo f
    let r := core c io ko js p.val.po fo data.val (prepare_degree c ko js fo f hd) a he
    run c io ko js fo f a hd he = ⟨r.val, p.cost + (data.cost + r.cost)⟩ := by
  have h := runWith_eq c io ko js (FamilySetup.prepare fo ko io ε).val.po fo f a hd he
    (FamilySetup.prepare_pos fo ko io he) (FamilySetup.prepare_tolerance fo ko io ε)
    (FamilySetup.prepare_rate fo ko io ε) (FamilySetup.prepare_listLength fo ko io ε)
  simp only [run, h]

lemma run_val : (run c io ko js fo f a hd he).val =
    (List.ofFn (familyList c io ko js fo f a hd he)).reverse := by
  rw [run_split]
  exact core_val c io ko js _ fo _ (prepare_degree c ko js fo f hd) a he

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
    (Y + H)^32 + (H * (4 * H + (1 + 32 * Y ^ 2) + 1) + (H + 1) ^ 60 * Y ^ (210000 * 2 ^ d)) ≤
      (H + 1) ^ 60 * Y ^ (210001 * 2 ^ d) := by
  have hh : 1 ≤ H + 1 := by omega
  have : Fact (2 ≤ Y) := ⟨hy⟩
  have : Fact (1 ≤ H + 1) := ⟨hh⟩
  have : Pw Y (H + 1) Y 1 0 := ⟨by simp⟩
  have : Pw Y (H + 1) H 0 1 := ⟨by simp⟩
  have : Pw Y (H + 1) (H + 1) 0 1 := ⟨by simp⟩
  rw [← Nat.add_assoc ((Y + H)^32), mul_comm ((H + 1) ^ 60) (Y ^ (210001 * 2 ^ d))]
  refine Pw.bound Y (H + 1) _ hy hh ?_ (by omega)
  have := Nat.one_le_two_pow (n := d)
  omega

variable [Nonempty F]

/-- Theorem 5 on either cube, with arbitrary binary powers and heterogeneous
family sizes. Setup computes the pattern orders, rate, tolerance and round
count. The loop returns exactly the advertised number
of supported words, latest first. The events refer to the original powers. -/
theorem families_bit_cost (hr : ε ≤ 1) :
    let r := run c io ko js fo f a hd he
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
  have hv := run_val c io ko js fo f a hd he
  obtain ⟨supp, events⟩ := family_spec c io ko js fo f a hd he hr
  refine ⟨listLength_pos he hp, ?_, hv, supp, events, ?_⟩
  · exact (congrArg List.length hv).trans (by rw [List.length_reverse, List.length_ofFn])
  let Y := maxInput io ko js f a ε + maxWidth c f hd a + ⌈1 / ε⌉₊
  let L := maxInput io ko js f a ε
  have upper : L ≤ Y := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have h (i : F) : monoInputSize io (ko i) (js i) (f i) (a i) ε +
      BinaryPowers.inputSize (ko i) (js i) (f i) ≤ L :=
    le_sup (f := fun i => monoInputSize io (ko i) (js i) (f i) (a i) ε +
      BinaryPowers.inputSize (ko i) (js i) (f i)) (mem_univ i)
  have raw (i : F) : monoInputSize io (ko i) (js i) (f i) (a i) ε ≤ L :=
    (Nat.le_add_right _ _).trans (h i)
  have hl (i : F) : monoInputSize io (ko i) (js i) ((prepare c ko js fo f).val i) (a i) ε ≤ Y :=
    (prepare_size (ε := ε) c io ko js fo f a i).trans ((raw i).trans upper)
  have hy : 2 ≤ Y := (mis_two _ _ _ _ _ _).trans (hl i₀)
  have data := (raw i₀).trans (Nat.le_add_right L (Fintype.card F))
  have hi := (mis_io io (ko i₀) (js i₀) (f i₀) (a i₀) ε).trans data
  have heps := (mis_eps io (ko i₀) (js i₀) (f i₀) (a i₀) ε).trans data
  have hN : patterns K ≤ maxWidth c f hd a := by
    refine Finset.sup_le fun i _ => ?_
    have hpat := (panel_parameters (mwidths c (f i) (hd i) (a i))).1
    rw [Fintype.card_fun, Fintype.card_bool] at hpat
    exact hpat.trans (le_sup (f := fun i => PanelCost.size (mwidths c (f i) (hd i) (a i)))
      (mem_univ i))
  have setup : (FamilySetup.prepare fo ko io ε).cost ≤ (Y + Fintype.card F)^32 :=
    (FamilySetup.prepare_cost fo ko io (L := L + Fintype.card F)
      he (Nat.le_add_left _ _) hi heps).trans (header_bound hN)
  have width : maxWidth c (prepare c ko js fo f).val (prepare_degree c ko js fo f hd) a ≤ Y :=
    (prepare_width c ko js fo f a hd).le.trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  have hc := core_cost c io ko js (FamilySetup.prepare fo ko io ε).val.po fo
    (prepare c ko js fo f).val (prepare_degree c ko js fo f hd) a he hl width (Nat.le_add_left _ _)
  have hb := prepare_cost c ko js fo f (Y := Y)
    (fun i => (Nat.le_add_left _ _).trans ((h i).trans upper))
  rw [fo.length] at hb
  unfold r
  rw [run_split]
  exact (Nat.add_le_add setup (Nat.add_le_add hb hc)).trans (combine hy)

#print axioms run_split
#print axioms run_val
#print axioms family_spec
#print axioms families_bit_cost

end ThresholdCounting.MonoFamilies
