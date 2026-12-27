module

public import RationalPanel

@[expose] public section

namespace ThresholdCounting
open Finset

variable {K I : Type} {A : I → Type} {J : K → Type} {d : ℕ}

/-- A rational summand stored with one denominator. The numerator bound is
local: this representation also works for succinct monomials. -/
structure LocalFraction (A : I → Type) (d : ℕ) where
  num : LocalScore A d
  den : ℕ
  pos : 0 < den
  cap : ℕ
  bound : ∀ x, (num.value x).natAbs ≤ cap

def LocalFraction.value (t : LocalFraction A d) (x : Word A) : ℚ :=
  (t.num.value x : ℚ) / t.den

/-- A literal table, including the unique row of a nullary table. -/
structure RationalTable (A : I → Type) (d : ℕ) where
  scope : Finset I
  size : scope.card ≤ d
  entry : (∀ i : scope, A i) → ℚ

def RationalTable.value (t : RationalTable A d) (x : Word A) := t.entry (fun i => x i)

private lemma scaled_cast (z : ℤ) {n D : ℕ} (hn : 0 < n) (hd : n ∣ D) :
    ((z * (D / n : ℕ) : ℤ) : ℚ) = (D : ℚ) * ((z : ℚ) / n) := by
  rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div hd (by positivity)]
  ring

section Tables
variable [DecidableEq I] [∀ i, Fintype (A i)] (t : RationalTable A d)

def RationalTable.den := ∏ r, (t.entry r).den

lemma RationalTable.den_pos : 0 < t.den := prod_pos fun _ _ => Rat.den_pos _

def RationalTable.scaled (r : ∀ i : t.scope, A i) : ℤ :=
  (t.entry r).num * (t.den / (t.entry r).den : ℕ)

def RationalTable.fraction : LocalFraction A d where
  num := ⟨t.scope, t.size, fun x => t.scaled (fun i => x i),
    fun _ _ h => congrArg t.scaled (funext fun i => h i i.property)⟩
  den := t.den
  pos := t.den_pos
  cap := univ.sup fun r => (t.scaled r).natAbs
  bound x := le_sup (f := fun r => (t.scaled r).natAbs) (mem_univ (fun i : t.scope => x i))

lemma RationalTable.fraction_value (x : Word A) : t.fraction.value x = t.value x := by
  let r : ∀ i : t.scope, A i := fun i => x i
  change (t.scaled r : ℚ) / t.den = t.entry r
  have hd : (t.entry r).den ∣ t.den := dvd_prod_of_mem (fun s => (t.entry s).den) (mem_univ r)
  have hp := t.den_pos
  rw [scaled, scaled_cast _ (Rat.den_pos _) hd, Rat.num_div_den, mul_div_cancel_left₀ _
    (by positivity : (t.den : ℚ) ≠ 0)]

end Tables

/-- Index `none` is the constant minus the threshold. This neither consumes a
coordinate nor requires a nonempty list of supplied summands. -/
def withThreshold (f : ∀ i, J i → LocalFraction A d) (a : K → ℚ) (i : K) :
    Option (J i) → LocalFraction A d
  | none => ⟨⟨∅, by simp, fun _ => -(a i).num, fun _ _ _ => rfl⟩, (a i).den,
    Rat.den_pos _, (a i).num.natAbs, fun _ => by simp⟩
  | some j => f i j

variable [∀ i, Fintype (J i)]

def commonDen (g : ∀ i, J i → LocalFraction A d) (i : K) := ∏ j, (g i j).den

lemma commonDen_pos (g : ∀ i, J i → LocalFraction A d) (i : K) : 0 < commonDen g i :=
  prod_pos fun j _ => (g i j).pos

lemma commonDen_dvd (g : ∀ i, J i → LocalFraction A d) (i : K) (j : J i) :
    (g i j).den ∣ commonDen g i := dvd_prod_of_mem (fun r => (g i r).den) (mem_univ j)

def clearFractions (g : ∀ i, J i → LocalFraction A d) (i : K) (j : J i) : LocalScore A d :=
  let t := g i j
  ⟨t.num.scope, t.num.size, fun x => t.num.value x * (commonDen g i / t.den : ℕ),
    fun x y h => congrArg (· * ((commonDen g i / t.den : ℕ) : ℤ)) (t.num.localValue x y h)⟩

lemma clearFractions_eq (g : ∀ i, J i → LocalFraction A d) (x : Word A) (i : K) :
    (scores (clearFractions g) x i : ℚ) = commonDen g i * ∑ j, (g i j).value x := by
  rw [scores, Int.cast_sum, mul_sum]
  exact sum_congr rfl fun j _ => scaled_cast _ (g i j).pos (commonDen_dvd g i j)

lemma threshold_score (f : ∀ i, J i → LocalFraction A d) (a : K → ℚ) (x : Word A) (i : K) :
    (scores (clearFractions (withThreshold f a)) x i : ℚ) =
      commonDen (withThreshold f a) i * ((∑ j, (f i j).value x) - a i) := by
  rw [clearFractions_eq, Fintype.sum_option, add_comm, sub_eq_add_neg]
  simp only [withThreshold, LocalFraction.value, Int.cast_neg, neg_div, Rat.num_div_den]

/-- Answers use the original rational comparisons, including ties. -/
def comparisons {T : Type} (v : T → Word A → ℚ) (f : ∀ i, J i → T)
    (a : K → ℚ) (x : Word A) (i : K) := decide (a i ≤ ∑ j, v (f i j) x)

lemma threshold_answers (f : ∀ i, J i → LocalFraction A d) (a : K → ℚ) (x : Word A) :
    answers (scores (clearFractions (withThreshold f a)) x) = comparisons LocalFraction.value f a x := by
  funext i
  unfold answers comparisons
  apply decide_eq_decide.mpr
  have hp : (0 : ℚ) < commonDen (withThreshold f a) i := by exact_mod_cast commonDen_pos _ _
  have h (z : ℤ) : 0 ≤ z ↔ (0 : ℚ) ≤ z := by norm_cast
  rw [h, threshold_score, mul_nonneg_iff_of_pos_left hp, sub_nonneg]

/-- The sum of the scaled local absolute bounds, evaluated without enumerating words. -/
def scoreBound (g : ∀ i, J i → LocalFraction A d) (i : K) :=
  ∑ j, (g i j).cap * (commonDen g i / (g i j).den)

lemma scoreBound_valid (g : ∀ i, J i → LocalFraction A d) (x : Word A) (i : K) :
    (scores (clearFractions g) x i).natAbs ≤ scoreBound g i := by
  rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs, scores, scoreBound, Nat.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [← Int.natCast_natAbs, Nat.cast_le, clearFractions, Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.mul_le_mul_right _ ((g i j).bound x)

/-- `integer_counting` indexes widths from two, not zero. -/
def extraBits (U : ℕ) := Nat.log 2 U

lemma extraBits_half (U : ℕ) : U < half (extraBits U) := by
  simpa [half, extraBits, pow_succ, mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) U

lemma extraBits_minimal (U w : ℕ) : extraBits U + 2 ≤ w ↔ 2 ≤ w ∧ 2 * U < 2 ^ w := by
  rcases w with _ | _ | w
  · simp
  · simp
  rw [pow_succ, pow_succ]
  by_cases h : U = 0
  · subst U; simp [extraBits]
  have e := Nat.log_lt_iff_lt_pow (x := w+1) (by decide : 1 < 2) h
  rw [pow_succ] at e
  unfold extraBits; omega

def inputBits (g : ∀ i, J i → LocalFraction A d) (i : K) := extraBits (scoreBound g i)

/-- Binary digits of the absolute numerator and positive denominator, allowing
one digit for zero. Sign and framing bits can only increase the input length. -/
def scalarBits (q : ℚ) := (Nat.log 2 q.den + 1) + (Nat.log 2 q.num.natAbs + 1)

lemma scalarBits_bound (q : ℚ) : q.den * (q.num.natAbs + 1) ≤ 2 ^ scalarBits q := by
  rw [scalarBits, pow_add]
  exact Nat.mul_le_mul (Nat.lt_pow_succ_log_self (by decide) q.den).le
    (Nat.lt_pow_succ_log_self (by decide) q.num.natAbs)

private lemma sum_le_prod_succ {T : Type} (s : Finset T) (f : T → ℕ) :
    ∑ i ∈ s, f i ≤ ∏ i ∈ s, (f i + 1) := by
  classical
  suffices (∑ i ∈ s, f i) + 1 ≤ ∏ i ∈ s, (f i + 1) by omega
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    refine le_trans ?_ (Nat.mul_le_mul_left (f i + 1) ih)
    rw [add_mul, one_mul, mul_add, mul_one]
    omega

/-- An additive bit budget suffices despite the product of denominators. -/
lemma inputBits_le (g : ∀ i, J i → LocalFraction A d) (i : K) (cost : J i → ℕ)
    (h : ∀ j, (g i j).den * ((g i j).cap + 1) ≤ 2 ^ cost j) :
    inputBits g i ≤ ∑ j, cost j := by
  have hu : scoreBound g i ≤ 2 ^ ∑ j, cost j := calc
    _ ≤ ∑ j, (g i j).cap * commonDen g i :=
      sum_le_sum fun j _ => Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
    _ = (∑ j, (g i j).cap) * commonDen g i := (sum_mul ..).symm
    _ ≤ (∏ j, ((g i j).cap + 1)) * commonDen g i :=
      Nat.mul_le_mul_right _ (sum_le_prod_succ _ _)
    _ = ∏ j, (g i j).den * ((g i j).cap + 1) := by rw [mul_comm, commonDen, prod_mul_distrib]
    _ ≤ ∏ j, 2 ^ cost j := prod_le_prod fun j _ => h j
    _ = _ := prod_pow_eq_pow_sum ..
  exact (Nat.log_mono_right hu).trans_eq (Nat.log_pow (by decide) _)

section TableBits
variable [DecidableEq I] [∀ i, Fintype (A i)] (t : RationalTable A d)

def RationalTable.bits := ∑ r, scalarBits (t.entry r)

lemma RationalTable.bits_bound : t.fraction.den * (t.fraction.cap + 1) ≤ 2 ^ (2 * t.bits) := by
  let N := ∑ r, (Nat.log 2 (t.entry r).num.natAbs + 1)
  let D := ∑ r, (Nat.log 2 (t.entry r).den + 1)
  have hd : t.den ≤ 2 ^ D := by
    unfold D RationalTable.den
    rw [← prod_pow_eq_pow_sum]
    exact prod_le_prod fun r _ => (Nat.lt_pow_succ_log_self (by decide) _).le
  have he : t.bits = D + N := by unfold RationalTable.bits scalarBits; rw [sum_add_distrib]
  have hp := t.den_pos
  have hc : t.fraction.cap + 1 ≤ 2 ^ t.bits := by
    rw [he, pow_add]
    refine le_trans ?_ (Nat.mul_le_mul_right (2 ^ N) hd)
    apply Nat.succ_le_of_lt
    rw [← Nat.le_sub_one_iff_lt (by positivity)]
    refine Finset.sup_le fun r _ => ?_
    rw [Nat.le_sub_one_iff_lt (by positivity), RationalTable.scaled, Int.natAbs_mul,
      Int.natAbs_natCast, mul_comm]
    have hn : (t.entry r).num.natAbs < 2 ^ N :=
      lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide) _)
        (Nat.pow_le_pow_right (by decide)
          (single_le_sum (f := fun s => Nat.log 2 (t.entry s).num.natAbs + 1)
            (fun _ _ => Nat.zero_le _) (mem_univ r)))
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.div_le_self _ _))
      (Nat.mul_lt_mul_of_pos_left hn hp)
  rw [two_mul, pow_add]
  exact Nat.mul_le_mul (hd.trans (Nat.pow_le_pow_right (by decide) (by omega))) hc

/-- The actual paper width is at most twice the displayed rational payload
plus two; the bound is per comparison and includes its threshold. -/
lemma table_width_le (f : ∀ i, J i → RationalTable A d) (a : K → ℚ) (i : K) :
    inputBits (withThreshold (J := J) (fun k j => (f k j).fraction) a) i + 2 ≤
      scalarBits (a i) + 2 * (∑ j, (f i j).bits) + 2 := by
  let cost : Option (J i) → ℕ := fun j => j.elim (scalarBits (a i)) (fun r => 2 * (f i r).bits)
  have h := inputBits_le (withThreshold (J := J) (fun k j => (f k j).fraction) a) i cost (by
    rintro (_ | j)
    · exact scalarBits_bound _
    · exact (f i j).bits_bound)
  rw [Fintype.sum_option] at h
  rw [mul_sum]
  exact Nat.add_le_add_right h _

end TableBits

section Probabilities
variable [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)]

def wordMass (μ : ∀ i, A i → ℚ) (x : Word A) := ∏ i, μ i (x i)

def eventMass (μ : ∀ i, A i → ℚ) (accept : Word A → Bool) :=
  ∑ x, if accept x then wordMass μ x else 0

def eventFrequency {n : ℕ} (D : Fin n → Word A) (accept : Word A → Bool) :=
  ∑ j, if accept (D j) then (n : ℚ)⁻¹ else 0

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)] in
lemma eventFrequency_mem {n : ℕ} (hn : 0 < n) (D : Fin n → Word A) (accept : Word A → Bool) :
    eventFrequency D accept ∈ Set.Icc (0 : ℚ) 1 := by
  constructor
  · exact sum_nonneg fun j _ => by split <;> positivity
  · calc
      _ ≤ ∑ _ : Fin n, (n : ℚ)⁻¹ := sum_le_sum fun j _ => by split <;> simp [inv_nonneg]
      _ = 1 := by simp [mul_inv_cancel₀ (by positivity : (n : ℚ) ≠ 0)]

omit [DecidableEq I] [∀ i, Fintype (A i)] in
lemma wordMass_cast (μ : ∀ i, A i → ℚ) (x : Word A) :
    (wordMass μ x : ℝ) = law (fun i u => (μ i u : ℝ)) x := Rat.cast_prod _ _

lemma eventMass_cast (μ : ∀ i, A i → ℚ) (accept : Word A → Bool) :
    ((eventMass μ accept : ℝ) : ℂ) = mix (law (fun i u => (μ i u : ℝ)))
      (fun x => if accept x then 1 else 0) := by
  rw [eventMass, Rat.cast_sum, Complex.ofReal_sum, mix]
  refine sum_congr rfl fun x _ => ?_
  cases h : accept x <;> simp [wordMass_cast, Complex.real_smul]

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)] in
lemma eventFrequency_cast {n : ℕ} (D : Fin n → Word A) (accept : Word A → Bool) :
    ((eventFrequency D accept : ℝ) : ℂ) = mix (uniform n) (fun j => if accept (D j) then 1 else 0) := by
  rw [eventFrequency, Rat.cast_sum, Complex.ofReal_sum, mix]
  refine sum_congr rfl fun j _ => ?_
  cases h : accept (D j) <;> simp [uniform, Complex.real_smul]

variable [Fintype K] [DecidableEq K] {ε : ℚ}

/-- A single supported list works for every subsequent query. Both the estimate
and exact finite product probability are rational. The panel and recursion
bounds retain the same parameters as `integer_counting`. -/
def RationalCounting (μ : ∀ i, A i → ℚ) (out : Word A → K → Bool)
    (b : K → ℕ) (d : ℕ) (ε : ℚ) : Prop :=
  Fintype.card (Tests b ε) ≤ Fintype.card (Box b) * sampleCount (∑ i, b i) (accuracy b ε) ∧
  0 < trials I (Tests b ε) (tolerance b ε) ∧
  (∃ D : Fin (trials I (Tests b ε) (tolerance b ε)) → Word A,
    (∀ j, 0 < wordMass μ (D j)) ∧ ∀ event : (K → Bool) → Bool,
      eventFrequency D (event ∘ out) ∈ Set.Icc (0 : ℚ) 1 ∧
      |eventFrequency D (event ∘ out) - eventMass μ (event ∘ out)| ≤ 3 * ε / 4) ∧
  (∀ M : ℝ, 1 ≤ M → (∀ i, (Fintype.card (A i) : ℝ) ≤ M) →
    (calls A (Tests b ε) (tolerance b ε) d : ℝ) ≤
      (64 * Fintype.card (Tests b ε) * (max 1 (Fintype.card I : ℝ)) ^ 2 * M *
        Fintype.card (Box b) / ε) ^ (9 * (2 ^ d - 1)))

theorem fraction_counting_of_bound {μ : ∀ i, A i → ℚ} (hμ : ∀ i u, 0 ≤ μ i u)
    (mass : ∀ i, ∑ u, μ i u = 1) (f : ∀ i, J i → LocalFraction A d) (a : K → ℚ)
    (U : K → ℕ) (hu : ∀ x i, (scores (clearFractions (withThreshold f a)) x i).natAbs ≤ U i)
    (he : 0 < ε) (he1 : ε ≤ 1) :
    RationalCounting μ (comparisons LocalFraction.value f a) (fun i => extraBits (U i)) d ε := by
  have : ∀ i, Nonempty (A i) := by
    intro i
    by_contra! h
    simpa using mass i
  have hm (i) : ∑ u, (μ i u : ℝ) = 1 := by exact_mod_cast mass i
  let b := fun i => extraBits (U i)
  have hp : 0 < (ε : ℝ) := by exact_mod_cast he
  have hμ' (i) (u) : 0 ≤ (μ i u : ℝ) := by exact_mod_cast hμ i u
  have ht := panel_nonempty b hp
  have hn : 0 < trials I (Tests b ε) (tolerance b ε) := trials_pos (by unfold tolerance; positivity)
  obtain ⟨D, hd, ha⟩ := supported_list hμ' hm (clearFractions (withThreshold f a))
    (b := b) (ε := ε) (fun x i => by
      rw [← Int.natCast_natAbs, Nat.cast_lt]
      exact lt_of_le_of_lt (hu x i) (extraBits_half _))
    (fun g hg => joint_counting hμ' hm hp (by positivity : 0 < (Fintype.card (Box b) : ℝ))
      (rationalTest (b := b) univ.toList ε g) (rationalTest_factors _ _ g)
      (fun x => answers (scores g x)) (rational_panel (List.Perm.refl _) he g hg))
  refine ⟨panel_size b hp, hn, ⟨D, fun j => ?_, fun event => ⟨eventFrequency_mem hn D _, ?_⟩⟩,
    panel_calls d b hp (by exact_mod_cast he1)⟩
  · rw [← Rat.cast_pos (K := ℝ), wordMass_cast]; exact hd j
  · have h := ha event
    simp only [threshold_answers] at h
    rw [← Rat.cast_le (K := ℝ), Rat.cast_abs, Rat.cast_sub, ← Real.norm_eq_abs,
      ← Complex.norm_real, Complex.ofReal_sub, eventFrequency_cast, eventMass_cast]
    push_cast
    exact h

theorem fraction_counting {μ : ∀ i, A i → ℚ} (hμ : ∀ i u, 0 ≤ μ i u)
    (mass : ∀ i, ∑ u, μ i u = 1) (f : ∀ i, J i → LocalFraction A d) (a : K → ℚ)
    (he : 0 < ε) (he1 : ε ≤ 1) :
    RationalCounting μ (comparisons LocalFraction.value f a) (inputBits (withThreshold f a)) d ε :=
  fraction_counting_of_bound hμ mass f a _ (scoreBound_valid _) he he1

/-- Theorem 1 for explicit rational local tables and rational product laws.
No cleared data, width bound or positivity of individual letters is required. -/
theorem rational_counting {μ : ∀ i, A i → ℚ} (hμ : ∀ i u, 0 ≤ μ i u)
    (mass : ∀ i, ∑ u, μ i u = 1) (f : ∀ i, J i → RationalTable A d) (a : K → ℚ)
    (he : 0 < ε) (he1 : ε ≤ 1) :
    RationalCounting μ (comparisons RationalTable.value f a)
      (inputBits (withThreshold (J := J) (fun i j => (f i j).fraction) a)) d ε := by
  have h := fraction_counting (J := J) hμ mass (fun i j => (f i j).fraction) a he he1
  have e : comparisons LocalFraction.value (J := J) (fun i j => (f i j).fraction) a =
      comparisons RationalTable.value f a := by
    funext x i; simp only [comparisons, RationalTable.fraction_value]
  rw [e] at h
  exact h

end Probabilities
end ThresholdCounting
