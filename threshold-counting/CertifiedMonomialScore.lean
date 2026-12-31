module
public import CertifiedMonomialSource

@[expose] public section
namespace ThresholdCounting.Certified.Succinct
open Counted Finset ProductPanel
variable {I K : Type} [DecidableEq I] [Fintype I] [Fintype K]
  {J : K → Type} [∀ i, Fintype (J i)] {d : ℕ}
  (c : Cube) (io : Order I) (ko : Order K) (js : ∀ i, Order (J i))
  (f : ∀ i, J i → Monomial I) (hd : ∀ i j, ((f i j).support c).card ≤ d)
  (a : K → ℚ) (D U : K → ℕ) (ε : ℚ)

/-- The caller supplies common multiples, not necessarily products of
    denominators. Repeated variables do not add denominators. -/
structure Multiples : Prop where
  pos : ∀ i, 0 < D i
  threshold : ∀ i, (a i).den ∣ D i
  coeff : ∀ i j, (f i j).coeff.den ∣ D i

/-- This is the actual range of the final score, after cancellation. -/
def Bounded := ∀ (x : I → Bool) i,
  |(D i : ℚ) * ((∑ j, (f i j).value c x) - a i)| ≤ U i

omit [Fintype K] [∀ i, Fintype (J i)] in
lemma clears (h : Multiples f a D) : Clears (data c f hd a) D := by
  refine ⟨h.pos, ?_⟩
  intro i j x
  cases j with
  | none =>
    simp only [data, withThreshold, LocalFraction.value, Int.cast_neg, neg_div, Rat.num_div_den,
      Rat.neg_den]
    exact h.threshold i
  | some j =>
    simp only [data,withThreshold,encodeMonomials,Monomial.fraction_value,Monomial.value_eq]
    exact (Rat.mul_den_dvd _ _).trans (by simpa using h.coeff i j)

omit [Fintype K] in
lemma score_eq (h : Multiples f a D) (x : I → Bool) (i : K) :
    (scores (cleared (data c f hd a) D) x i : ℚ) = D i * ((∑ j, (f i j).value c x) - a i) := by
  rw [scores_cast D _ (clears c f hd a D h),Fintype.sum_option,add_comm,sub_eq_add_neg]
  congr 2
  · exact sum_congr rfl fun j _ => Monomial.fraction_value c (f i j) (hd i j) x
  · simp only [data,withThreshold,LocalFraction.value,Int.cast_neg,neg_div,Rat.num_div_den]

omit [Fintype K] in
lemma range (h : Multiples f a D) (hu : Bounded c f a D U) (x : I → Bool) (i : K) :
    |scores (cleared (data c f hd a) D) x i| < half (widths U i) := by
  rw [widths_eq]
  refine range_lt D _ U ?_ x i
  intro y k
  have eq := hu y k
  rw [← score_eq c f hd a D h, ← Int.cast_abs, ← Int.natCast_natAbs] at eq
  exact_mod_cast eq

omit [Fintype K] in
lemma correct (h : Multiples f a D) (x : I → Bool) :
    answers (scores (cleared (data c f hd a) D) x) = comparisons (Monomial.value c) f a x := by
  unfold data
  rw [answers_eq D (encodeMonomials c f hd) a (clears c f hd a D h)]
  funext i
  simp only [comparisons,encodeMonomials,Monomial.fraction_value]

omit [Fintype I] [∀ i, Fintype (J i)] in
lemma scope_price (i : K) (j : Option (J i)) :
    (scope c io ko js f i j).cost ≤ operandPrice (input io ko js f a D U ε) := by
  let L := input io ko js f a D U ε
  have raw : monoInputSize io ko js f a ε ≤ L := (Nat.le_succ _).trans (raw_le io ko js f a D U ε)
  have n : io.items.length ≤ L := by unfold monoInputSize at raw; omega
  have k := (mis_ko io ko js f a ε).trans raw
  have t := (mis_js io ko js f a ε i).trans raw
  cases j with
  | none => exact Nat.zero_le _
  | some j =>
    have paid := scannedScope_cost c io (f i j) n ((mis_pow io ko js f a ε i j).trans raw)
    simp only [scope,bind_cost,tick_cost]
    change _ ≤ operandPrice L
    unfold operandPrice readPrice
    omega

/-- Compiling the real measured scopes is essential here: a `Source`
    carrying abstract mathematical supports does not itself pay for them. -/
def measured : CScore (fun _ : I => Bool) d (fun i => Option (J i))
    (input io ko js f a D U ε + input io ko js f a D U ε)
    (operandPrice (input io ko js f a D U ε)) :=
  let G := source c io ko js f hd a D U ε
  let L := input io ko js f a D U ε
  have hd' (i : K) : scalarBits (D i : ℚ) ≤ L :=
    (Nat.le_add_right _ _).trans (cert_le io ko js f a D U ε i)
  { score := cleared (data c f hd a) D
    cscope := scope c io ko js f
    scope_val := by
      intro i j
      cases j with
      | none => rfl
      | some j => exact scannedScope_val c io (f i j)
    scope_cost := scope_price c io ko js f a D U ε
    widthPrice := widthPrice L
    width_le := Nat.le_add_left _ _
    cval := scaledRead G D
    val_val := scaledRead_val G D
    val_cost := fun i j x => (scaledRead_bounds G D hd' i j x).1.trans (Nat.le_add_right _ _)
    val_abs := fun i j x => (scaledRead_bounds G D hd' i j x).2 }

end ThresholdCounting.Certified.Succinct
