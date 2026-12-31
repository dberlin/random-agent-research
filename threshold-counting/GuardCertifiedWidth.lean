module
public import GcostBudget
public import CertifiedTables

@[expose] public section
namespace ThresholdCounting.Gcost.CertifiedRows
open Finset ProjectionGuard ProjectionGuard.GuardPanel ProductPanel
noncomputable section

variable {I J : Type} [Fintype J] (W : I → J → ℚ) (θ : I → ℚ) (M U : I → ℕ)

def scale (i : I) (j : J) := (M i : ℚ) * W i j

def offset (i : I) := (M i : ℚ) * θ i

/-- A single clearing multiple per row, and a bound on the complete
    cleared score for every Boolean word of this layer. In particular the
    top certificate applies to arbitrary answers, not just feasible ones. -/
structure Valid : Prop where
  pos : ∀ i, 0 < M i
  den : ∀ i j, (W i j).den ∣ M i
  shift : ∀ i, (θ i).den ∣ M i
  range : ∀ (x : J → Bool) i,
    |(M i : ℚ) * ((∑ j, if x j then W i j else 0) - θ i)| ≤ U i

omit [Fintype J] in
lemma scale_add (V : I → J → ℚ) : scale W M + scale V M = scale (W+V) M := by
  funext i j
  exact (mul_add (M i : ℚ) (W i j) (V i j)).symm

private lemma integer_den {q : ℚ} {m : ℕ} (h : q.den ∣ m) : ((m : ℚ) * q).den = 1 := by
  have eq : (m : ℚ) * q = ((q.num * ((m / q.den : ℕ) : ℤ) : ℤ) : ℚ) := by
    rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div h (by positivity)]
    calc (m : ℚ) * q = m * ((q.num : ℚ) / q.den) := by rw [Rat.num_div_den]
      _ = _ := by ring
  rw [eq, Rat.den_intCast]

private lemma integer_abs {q : ℚ} (h : q.den = 1) : (q.num.natAbs : ℚ) = |q| := by
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,Rat.intCast_num_of_den_eq_one h]

lemma scaled_range (v : Valid W θ M U) (x : J → Bool) (i : I) :
    |(∑ j, if x j then scale W M i j else 0) - offset θ M i| ≤ U i := by
  simpa only [mul_sub,mul_sum,mul_ite,mul_zero,scale,offset] using v.range x i

/-- The empty word controls the offset. Selecting the positive entries and
    then the negative entries controls their combined absolute sum. -/
lemma triangle (v : Valid W θ M U) (i : I) :
    |offset θ M i| + (∑ j, |scale W M i j|) ≤ 3 * (U i : ℚ) := by
  let hi := fun j => decide (0 ≤ scale W M i j)
  let lo := fun j => !(hi j)
  have z : |offset θ M i| ≤ U i := by
    simpa using scaled_range W θ M U v (fun _ => false) i
  have p := (abs_le.mp (scaled_range W θ M U v hi i)).2
  have n := (abs_le.mp (scaled_range W θ M U v lo i)).1
  have split : (∑ j, |scale W M i j|) =
      (∑ j, if hi j then scale W M i j else 0) - (∑ j, if lo j then scale W M i j else 0) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : 0 ≤ scale W M i j
    · simp [hi,lo,h,abs_of_nonneg h]
    · simp [hi,lo,h,abs_of_neg (lt_of_not_ge h)]
  rw [split]; linarith

lemma absolute_score (v : Valid W θ M U) (i : I) :
    scoreBound (row (scale W M) (offset θ M)) i ≤ 3 * U i := by
  have den (j : J) : (scale W M i j).den = 1 := integer_den (v.den i j)
  have shift : (offset θ M i).den = 1 := integer_den (v.shift i)
  have common : commonDen (row (scale W M) (offset θ M)) i = 1 := by
    simp [commonDen,Fintype.prod_option,row,withThreshold,literal,den,shift]
  rw [scoreBound,Fintype.sum_option]
  simp only [common]
  simp only [row,withThreshold,literal,den,shift,Nat.div_one,mul_one]
  rw [← Nat.cast_le (α:=ℚ), Nat.cast_add,Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat,
    integer_abs shift]
  have eq (j : J) : ((scale W M i j).num.natAbs : ℚ) = |scale W M i j| := integer_abs (den j)
  simp only [eq]
  exact triangle W θ M U v i

lemma width_square (v : Valid W θ M U) (i : I) :
    bits (scale W M) (offset θ M) i + 2 ≤ (extraBits (U i) + 2)^2 := by
  have upper := absolute_score W θ M U v i
  have lim := ((extraBits_minimal (U i) _).mp (le_refl _)).2
  have pad : bits (scale W M) (offset θ M) i + 2 ≤ extraBits (U i) + 2 + 2 := by
    apply (extraBits_minimal _ _).mpr
    rw [pow_add]
    omega
  exact pad.trans (by nlinarith)

end
end ThresholdCounting.Gcost.CertifiedRows
