module

public import RationalInput

@[expose] public section

namespace ThresholdCounting
open Finset

/-- The same fair Boolean word can be read as independent signs or bits. -/
inductive Cube where
  | signs
  | bits

def Cube.letter : Cube → Bool → ℤ
  | .signs, false => -1
  | .bits, false => 0
  | _, true => 1

def Cube.active : Cube → ℕ → Bool
  | .signs, n => decide (n % 2 = 1)
  | .bits, n => decide (n ≠ 0)

lemma Cube.letter_pow (c : Cube) (z : Bool) (n : ℕ) :
    c.letter z ^ n = if c.active n then c.letter z else 1 := by
  cases z
  · cases c
    · conv_lhs => rw [← Nat.mod_add_div n 2, pow_add, pow_mul]
      rcases show n % 2 = 0 ∨ n % 2 = 1 by omega with h | h <;> simp [letter, active, h]
    · cases n <;> simp [letter, active]
  · cases c <;> simp [letter]

variable {I K : Type} {J : K → Type} {d : ℕ}

/-- The input need not be sorted. Repeated appearances of one variable,
zero exponents and the empty product are allowed. -/
structure Monomial (I : Type) where
  coeff : ℚ
  powers : List (I × ℕ)

def Monomial.value (c : Cube) (m : Monomial I) (x : I → Bool) : ℚ :=
  m.coeff * ((m.powers.map fun p => c.letter (x p.1) ^ p.2).prod : ℤ)

variable [DecidableEq I] [Fintype I]

def totalExponent : List (I × ℕ) → I → ℕ
  | [], _ => 0
  | (k,n)::l, i => (if i = k then n else 0) + totalExponent l i

lemma collect_powers (x : I → ℤ) (l : List (I × ℕ)) :
    (l.map fun p => x p.1 ^ p.2).prod = ∏ i, x i ^ totalExponent l i := by
  induction l with
  | nil => simp [totalExponent]
  | cons p l ih =>
    obtain ⟨k,n⟩ := p
    simp only [List.map_cons, List.prod_cons, ih, totalExponent, pow_add, prod_mul_distrib]
    have h (i : I) : x i ^ (if i = k then n else 0) = if i = k then x i ^ n else 1 := by
      split <;> simp
    simp_rw [h]
    simp

def Monomial.support (c : Cube) (m : Monomial I) :=
  univ.filter fun i => c.active (totalExponent m.powers i)

def Monomial.reduced (c : Cube) (m : Monomial I) (x : I → Bool) :=
  ∏ i ∈ m.support c, c.letter (x i)

lemma Monomial.value_eq (c : Cube) (m : Monomial I) (x : I → Bool) :
    m.value c x = m.coeff * (m.reduced c x : ℚ) := by
  unfold value reduced support
  rw [collect_powers (fun i => c.letter (x i)), prod_filter]
  simp only [Cube.letter_pow]

lemma Monomial.reduced_bound (c : Cube) (m : Monomial I) (x : I → Bool) :
    (m.reduced c x).natAbs ≤ 1 := by
  rw [reduced, Int.natAbs_prod]
  calc
    _ ≤ ∏ _i ∈ m.support c, 1 := prod_le_prod fun i _ => by
      cases c <;> cases x i <;> simp [Cube.letter]
    _ = 1 := prod_const_one

/-- The denominator is charged once per coefficient. Evaluation only reads
the reduced support; there is no table with exponentially many rows. -/
def Monomial.fraction (c : Cube) (m : Monomial I) (hd : (m.support c).card ≤ d) :
    LocalFraction (fun _ : I => Bool) d where
  num := ⟨m.support c, hd, fun x => m.coeff.num * m.reduced c x, by
    intro x y h
    exact congrArg (m.coeff.num * ·) (prod_congr rfl fun i hi => congrArg c.letter (h i hi))⟩
  den := m.coeff.den
  pos := Rat.den_pos _
  cap := m.coeff.num.natAbs
  bound x := by
    change (m.coeff.num * m.reduced c x).natAbs ≤ _
    rw [Int.natAbs_mul]
    exact (Nat.mul_le_mul_left _ (m.reduced_bound c x)).trans_eq (mul_one _)

lemma Monomial.fraction_value (c : Cube) (m : Monomial I) (hd : (m.support c).card ≤ d)
    (x : I → Bool) : (m.fraction c hd).value x = m.value c x := by
  rw [value_eq]
  change ((m.coeff.num * m.reduced c x : ℤ) : ℚ) / m.coeff.den = _
  rw [Int.cast_mul, mul_div_right_comm, Rat.num_div_den]

variable [∀ i, Fintype (J i)]

def encodeMonomials (c : Cube) (f : ∀ i, J i → Monomial I)
    (hd : ∀ i j, ((f i j).support c).card ≤ d) (i : K) (j : J i) :=
  (f i j).fraction c (hd i j)

lemma monomial_width_le (c : Cube) (f : ∀ i, J i → Monomial I)
    (hd : ∀ i j, ((f i j).support c).card ≤ d) (a : K → ℚ) (i : K) :
    inputBits (withThreshold (encodeMonomials c f hd) a) i + 2 ≤
      scalarBits (a i) + (∑ j, scalarBits (f i j).coeff) + 2 := by
  let cost : Option (J i) → ℕ := fun j => j.elim (scalarBits (a i)) (fun r => scalarBits (f i r).coeff)
  have h := inputBits_le (withThreshold (encodeMonomials c f hd) a) i cost (by
    rintro (_ | j)
    · exact scalarBits_bound (a i)
    · exact scalarBits_bound (f i j).coeff)
  rw [Fintype.sum_option] at h
  exact Nat.add_le_add_right h _

def fairLaw (_ : I) (_ : Bool) : ℚ := 1 / 2

variable [Fintype K] [DecidableEq K] {ε : ℚ}

/-- Theorem 1 on both uniform cubes. The conclusion evaluates the original
powers, but only the size of the reduced support enters the call bound. -/
theorem monomial_counting (c : Cube) (f : ∀ i, J i → Monomial I)
    (hd : ∀ i j, ((f i j).support c).card ≤ d) (a : K → ℚ) (he : 0 < ε) (he1 : ε ≤ 1) :
    RationalCounting fairLaw (comparisons (Monomial.value c) f a)
      (inputBits (withThreshold (encodeMonomials c f hd) a)) d ε := by
  have h := fraction_counting (μ := fairLaw) (fun i u => by norm_num [fairLaw])
    (fun i => by norm_num [fairLaw]) (encodeMonomials c f hd) a he he1
  have e : comparisons LocalFraction.value (encodeMonomials c f hd) a =
      comparisons (Monomial.value c) f a := by
    funext x i; simp only [comparisons, encodeMonomials, Monomial.fraction_value]
  rw [e] at h
  exact h

end ThresholdCounting
