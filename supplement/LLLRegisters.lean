import LLLPrep

namespace NoisyRecovery.LLL
open NRLLL NRLLL.LLL Cogentic

variable {w n d : ℕ} {x y : ℚ}

lemma Fits.mono (h : Fits w x) (le : w ≤ n) : Fits n x :=
  ⟨h.1.trans (Nat.pow_le_pow_right (by decide) le), h.2.trans (Nat.pow_le_pow_right (by decide) le)⟩

lemma Fits.bits (h : Fits w x) : BinaryRational.width x ≤ w+1 :=
  max_le ((Nat.size_le_size h.1).trans Nat.size_pow.le) ((Nat.size_le_size h.2).trans Nat.size_pow.le)

lemma Fits.neg (h : Fits w x) : Fits w (-x) := by simpa [Fits] using h
lemma Fits.inv (h : Fits w x) : Fits w x⁻¹ := by
  by_cases e : x = 0
  · subst x; simp [Fits,one_le_pow₀]
  simpa [Fits, Rat.num_inv, Int.natAbs_mul, Int.natAbs_sign, Rat.num_eq_zero.not.mpr e,
    Rat.den_inv_of_ne_zero e] using And.intro h.2 h.1

lemma Fits.int {z : ℤ} (h : z.natAbs ≤ 2^w) : Fits w (z:ℚ) := by
  simp [Fits,h,one_le_pow₀]

lemma Fits.rounded (h : Fits w x) : Fits (w+w+1) (round x : ℚ) := by
  apply Fits.int
  have hx : |x| ≤ (2:ℚ)^w := by
    have a : (x.num.natAbs:ℚ) ≤ 2^w := by exact_mod_cast h.1
    rw [rat_abs, ← Rat.den_mul_eq_num, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at a
    exact (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast x.den_pos : (1:ℚ) ≤ x.den)).trans a
  have a := abs_le.mp (abs_sub_round x)
  have b := abs_le.mp hx
  have c : (1:ℚ) ≤ 2^w := one_le_pow₀ (by norm_num)
  have e : ((round x).natAbs:ℚ) ≤ 2^(w+1) := by
    rw [rat_abs,pow_succ,abs_le]; constructor <;> linarith
  exact (show (round x).natAbs ≤ 2^(w+1) by exact_mod_cast e).trans
    (Nat.pow_le_pow_right (by decide) (by omega))

private lemma scaled {z t : ℤ} (ht : 0 < t) (eq : (t:ℚ)*x = z)
    (a : t.natAbs ≤ 2^w) (b : z.natAbs ≤ 2^w) : Fits w x := by
  apply ratio ht eq
  · have h : (t.natAbs:ℚ) ≤ 2^w := by exact_mod_cast a
    rwa [rat_abs, abs_of_pos (by positivity : (0:ℚ) < t)] at h
  · rw [← rat_abs]; exact_mod_cast b

lemma Fits.mul (hx : Fits w x) (hy : Fits n y) : Fits (w+n) (x*y) := by
  apply scaled (z := x.num*y.num) (t := (x.den:ℤ)*y.den) (by positivity)
  · push_cast; rw [mul_mul_mul_comm, Rat.den_mul_eq_num, Rat.den_mul_eq_num]
  · simpa [Int.natAbs_mul,pow_add] using Nat.mul_le_mul hx.2 hy.2
  · rw [Int.natAbs_mul,pow_add]; exact Nat.mul_le_mul hx.1 hy.1

lemma Fits.add (hx : Fits w x) (hy : Fits n y) : Fits (w+n+1) (x+y) := by
  apply scaled (z := x.num*y.den+y.num*x.den) (t := (x.den:ℤ)*y.den) (by positivity)
  · push_cast; rw [mul_add,mul_right_comm,Rat.den_mul_eq_num,mul_comm (x.den:ℚ),
      mul_right_comm (y.den:ℚ),Rat.den_mul_eq_num]
  · rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,pow_succ,pow_add]
    exact (Nat.mul_le_mul hx.2 hy.2).trans (Nat.le_mul_of_pos_right _ (by decide))
  · refine (Int.natAbs_add_le ..).trans ?_
    simp only [Int.natAbs_mul, Int.natAbs_natCast, pow_succ, pow_add, mul_two]
    exact Nat.add_le_add (Nat.mul_le_mul hx.1 hy.2) (by rw [mul_comm]; exact Nat.mul_le_mul hx.2 hy.1)

lemma Fits.sub (hx : Fits w x) (hy : Fits n y) : Fits (w+n+1) (x-y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

lemma Fits.div (hx : Fits w x) (hy : Fits n y) : Fits (w+n) (x/y) := by
  rw [div_eq_mul_inv]; exact hx.mul hy.inv

/-- A source-level data-flow certificate. `depth` counts operations on the
longest path from one table lookup. Operands may be reused; this lemma does
not assume common subexpression elimination. -/
inductive Wire (w : ℕ) : ℚ → ℕ → Prop
  | load {x : ℚ} : Fits w x → Wire w x 0
  | plus {x y : ℚ} {i j} : Wire w x i → Wire w y j → Wire w (x+y) (max i j+1)
  | minus {x y : ℚ} {i j} : Wire w x i → Wire w y j → Wire w (x-y) (max i j+1)
  | times {x y : ℚ} {i j} : Wire w x i → Wire w y j → Wire w (x*y) (max i j+1)
  | divide {x y : ℚ} {i j} : Wire w x i → Wire w y j → Wire w (x/y) (max i j+1)
  | nearest {x : ℚ} {i} : Wire w x i → Wire w (round x:ℚ) (i+1)

private lemma combine {i j} : (2^i*(w+1)-1) + (2^j*(w+1)-1) + 1 ≤ 2^(max i j+1)*(w+1)-1 := by
  have a := Nat.mul_le_mul_right (w+1) (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left i j))
  have b := Nat.mul_le_mul_right (w+1) (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right i j))
  have c : 0 < 2^i*(w+1) := by positivity
  have e : 0 < 2^j*(w+1) := by positivity
  rw [pow_succ',mul_assoc]; omega

theorem Wire.bound (h : Wire w x n) : Fits (2^n*(w+1)-1) x := by
  induction h with
  | load h => simpa using h
  | plus _ _ a b => exact (a.add b).mono combine
  | minus _ _ a b => exact (a.sub b).mono combine
  | times _ _ a b => exact (a.mul b).mono (le_trans (Nat.le_succ _) combine)
  | divide _ _ a b => exact (a.div b).mono (le_trans (Nat.le_succ _) combine)
  | @nearest _ i _ a => exact a.rounded.mono (by simpa using (combine (i:=i) (j:=i) (w:=w)))

theorem Wire.bits (h : Wire w x n) (hn : n ≤ 16) : BinaryRational.width x ≤ 2^16*(w+1) := by
  refine h.bound.bits.trans ?_
  rw [Nat.sub_add_cancel (show 1 ≤ 2^n*(w+1) from Nat.succ_le_of_lt (by positivity))]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hn)

/-- Circuit realization, including reduction to canonical numerator and
denominator, at every binary wire in a kernel. -/
theorem Wire.gates {m} (a : Wire w x n) (b : Wire w y m) (hn : n ≤ 16) (hm : m ≤ 16) :
    let W := 2^16*(w+1)
    ((BinaryRational.binaryAdd x y).1 = x+y ∧ (BinaryRational.binaryAdd x y).2 ≤ Runtime.unitCost W) ∧
    ((BinaryRational.binarySub x y).1 = x-y ∧ (BinaryRational.binarySub x y).2 ≤ Runtime.unitCost W) ∧
    ((BinaryRational.binaryMul x y).1 = x*y ∧ (BinaryRational.binaryMul x y).2 ≤ Runtime.unitCost W) ∧
    ((BinaryRational.binaryDiv x y).1 = x/y ∧ (BinaryRational.binaryDiv x y).2 ≤ Runtime.unitCost W) :=
  Runtime.rational_circuits x y (a.bits hn) (b.bits hm)

/-- Every pivot's nontrivial formula and the final initialization quotient. -/
theorem pivot_wires {A : Mat d} (ha : A.det ≠ 0) {m} (hm : m ≤ d) (a b k : Fin d) :
    let H := pivots (gram A) m
    let W := width d (bits A)
    Wire W (H a b - H a k * H k b / H k k) 3 ∧ Wire W (H a b / H b b) 1 := by
  have t (i j) := Wire.load (pivot_small ha hm i j)
  exact ⟨(t a b).minus (((t a k).times (t k b)).divide (t k k)), (t a b).divide (t b b)⟩

/-- The integer and rational branches of the row update both read one
bounded row and a bounded rounding operand. -/
theorem reduction_wires {s : State d} (hs : Small w s) (k l j : Fin d) :
    let r := (round (s.μ k l) : ℚ)
    Wire w (s.μ k j - r * s.μ l j) 3 ∧ Wire w ((s.b k j:ℚ) - r * s.b l j) 3 := by
  have m (i j) := Wire.load (hs.2.1 i j)
  have b (i j) := Wire.load (Fits.int (hs.1 i j))
  have r := (m k l).nearest
  exact ⟨(m k j).minus (r.times (m l j)), (b k j).minus (r.times (b l j))⟩

theorem exchange_wires {s : State d} (hs : Small w s) (p k i : Fin d) :
    let μ := s.μ k p
    let B := s.B k + μ ^ 2 * s.B p
    let ν := μ*s.B p/B
    let a := s.μ i k
    let b := s.μ i p
    Wire w B 3 ∧ Wire w ν 4 ∧ Wire w (b - μ*a) 2 ∧ Wire w (a+ν*(b-μ*a)) 6 ∧
      Wire w (s.B p*s.B k/B) 4 := by
  dsimp only; rw [sq]
  have m (i j) := Wire.load (hs.2.1 i j)
  have n (i) := Wire.load (hs.2.2 i)
  have B := (n k).plus (((m k p).times (m k p)).times (n p))
  have ν := ((m k p).times (n p)).divide B
  have t := (m i p).minus ((m k p).times (m i k))
  exact ⟨B,ν,t,(m i k).plus (ν.times t),((n p).times (n k)).divide B⟩

end NoisyRecovery.LLL

#print axioms NoisyRecovery.LLL.Wire.gates
#print axioms NoisyRecovery.LLL.exchange_wires
