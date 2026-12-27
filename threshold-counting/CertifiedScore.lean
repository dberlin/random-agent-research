module

public import ClockModel

/-! The size of an operand and the range of the *sum* are distinct. A supplied
multiplier clears each displayed value, not the product of all denominators
in its table. The range certificate may exploit cancellation across summands. -/
@[expose] public section
namespace ThresholdCounting.Certified
open Counted Finset

variable {I K : Type} {A : I → Type} {J : K → Type} {d L c : ℕ}

/-- Rational access to local summands; neither a row denominator nor a
per-table common denominator is used as the multiplier of the whole score. -/
structure Source (A : I → Type) (d : ℕ) (J : K → Type) (L c : ℕ) where
  data : ∀ i, J i → LocalFraction A d
  access : ∀ i, J i → Word A → Counted ℚ
  value : ∀ i j x, (access i j x).val = (data i j).value x
  cost : ∀ i j x, (access i j x).cost ≤ c
  fits : ∀ i j x, Fits ((data i j).value x) L

/-- Positive integer divisibility at every displayed entry, including the
constant minus the threshold. -/
structure Clears (g : ∀ i, J i → LocalFraction A d) (D : K → ℕ) : Prop where
  pos : ∀ i, 0 < D i
  dvd : ∀ i j x, ((g i j).value x).den ∣ D i

private theorem cast_num (q : ℚ) (m : ℕ) (hd : q.den ∣ m) :
    (((m : ℚ) * q).num : ℚ) = (m : ℚ) * q := by
  have h : (m : ℚ) * q = ((q.num * ((m / q.den : ℕ) : ℤ) : ℤ) : ℚ) := by
    rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div hd (by positivity)]
    calc (m : ℚ) * q = m * ((q.num : ℚ) / q.den) := by rw [Rat.num_div_den]
      _ = _ := by ring
  rw [h, Rat.num_intCast]

def cleared (g : ∀ i, J i → LocalFraction A d) (D : K → ℕ) (i : K) (j : J i) : LocalScore A d :=
  ⟨(g i j).num.scope, (g i j).num.size, fun x => ((D i : ℚ) * (g i j).value x).num,
    fun _ _ h => by unfold LocalFraction.value; rw [(g i j).num.localValue _ _ h]⟩

variable (G : Source A d J L c) (D : K → ℕ)

/-- Charge the multiplier read, rational multiplication and copying out the
integer numerator of the normalized product. -/
def scaledRead (i : K) (j : J i) (x : Word A) : Counted ℤ := do
  let q ← G.access i j x
  tick (scalarBits (D i : ℚ))
  let y ← cmul (D i) q
  tick (scalarBits y)
  pure y.num

lemma scaledRead_val (i : K) (j : J i) (x : Word A) :
    (scaledRead G D i j x).val = (cleared G.data D i j).value x := by
  simp only [scaledRead, bind_val, pure_val, cmul_val, G.value]
  rfl

lemma scaledRead_bounds (hD : ∀ i, scalarBits (D i : ℚ) ≤ L) (i : K) (j : J i) (x : Word A) :
    (scaledRead G D i j x).cost ≤ c + L + (4 * L + 5)^2 + 2 * (L + L + 1) ∧
      ((cleared G.data D i j).value x).natAbs ≤ 2 ^ (L + L) := by
  have hd := Fits.ofBits (hD i)
  have hf := G.fits i j x
  have hm := hd.mul hf
  refine ⟨?_, hm.reduced.1⟩
  have hop := opCost_le' hd hf le_rfl le_rfl
  have hr := G.cost i j x
  have hs := hm.bits
  have hi := hD i
  simp only [scaledRead, bind_cost, pure_cost, tick_cost, cmul_cost, cmul_val, G.value]
  omega

variable [∀ i, Fintype (J i)]

lemma scores_cast (g : ∀ i, J i → LocalFraction A d) (hD : Clears g D) (x : Word A) (i : K) :
    (scores (cleared g D) x i : ℚ) = D i * ∑ j, (g i j).value x := by
  rw [scores, Int.cast_sum, mul_sum]
  exact sum_congr rfl fun j _ => cast_num _ _ (hD.dvd i j x)

lemma answers_eq (f : ∀ i, J i → LocalFraction A d) (a : K → ℚ)
    (hD : Clears (withThreshold f a) D) (x : Word A) :
    answers (scores (cleared (withThreshold f a) D) x) = comparisons LocalFraction.value f a x := by
  funext i
  unfold answers comparisons
  apply decide_eq_decide.mpr
  have hp : (0 : ℚ) < D i := by exact_mod_cast hD.pos i
  have cast (z : ℤ) : 0 ≤ z ↔ (0 : ℚ) ≤ z := by norm_cast
  rw [cast, scores_cast D _ hD, mul_nonneg_iff_of_pos_left hp, Fintype.sum_option, add_comm]
  simp only [withThreshold, LocalFraction.value, Int.cast_neg, neg_div, Rat.num_div_den,
    ← sub_eq_add_neg, sub_nonneg]

/-- No restriction on how a valid upper bound on the final sum is proved. -/
lemma range_lt (g : ∀ i, J i → LocalFraction A d) (U : K → ℕ)
    (h : ∀ x i, (scores (cleared g D) x i).natAbs ≤ U i) (x : Word A) (i : K) :
    |scores (cleared g D) x i| < half (extraBits (U i)) := by
  rw [← Int.natCast_natAbs, Nat.cast_lt]
  exact (h x i).trans_lt (extraBits_half _)

#print axioms scaledRead_bounds
#print axioms scores_cast
#print axioms answers_eq
#print axioms range_lt
end ThresholdCounting.Certified
