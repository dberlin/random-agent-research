module

public import BinarySize

@[expose] public section

/-!
# Cost model for the running-time theorems

An instrumented program is a value of `Counted α`: a result together with a natural number of
charged bit operations.  `bind` adds the charges.  The model is the following.

* Every rational (or integer, viewed as a rational) addition, subtraction, multiplication,
  division, negation or comparison on operands `x`, `y` is charged
  `opCost x y = (scalarBits x + scalarBits y + 1)^2`, where `scalarBits q` is the binary length of
  the absolute numerator plus the binary length of the denominator of `q` in lowest terms.
  Unary operations take `y = 0`.  Natural numbers occurring as operands are charged as rationals.
* Every list cell that is visited, created or updated is charged at least `1` (`tick`).
* Every lookup in a table (a function stored by successive updates) with `n` entries is charged
  `n`, not `log n`.
* No Turing machine encoding is used; the count is the number of charged elementary operations of
  the instrumented program, weighted by the schoolbook cost of each arithmetic operation.

An instrumented twin `cfoo` of a pure function `foo` comes with two statements:
`(cfoo ..).val = foo ..` and an upper bound on `(cfoo ..).cost`.

The file also contains the calculus used to dominate polynomial expressions by powers:
`Pw T E x a b` states `x ≤ T^a * E^b`; the exponents are computed by instance resolution.
-/
namespace ThresholdCounting

/-- A value with the number of bit operations charged for computing it. -/
structure Counted (α : Type) where
  val : α
  cost : ℕ

namespace Counted
variable {α β : Type}

instance : Monad Counted where
  pure a := ⟨a, 0⟩
  bind x f := ⟨(f x.val).val, x.cost + (f x.val).cost⟩

@[simp] lemma pure_val (a : α) : (pure a : Counted α).val = a := rfl
@[simp] lemma pure_cost (a : α) : (pure a : Counted α).cost = 0 := rfl
@[simp] lemma bind_val (x : Counted α) (f : α → Counted β) : (x >>= f).val = (f x.val).val := rfl
@[simp] lemma bind_cost (x : Counted α) (f : α → Counted β) :
    (x >>= f).cost = x.cost + (f x.val).cost := rfl

/-- Charge `n` elementary steps. -/
def tick (n : ℕ) : Counted Unit := ⟨(), n⟩

@[simp] lemma tick_cost (n : ℕ) : (tick n).cost = n := rfl

end Counted

open Counted

/-- Charge for one arithmetic operation or comparison on two rationals. -/
def opCost (x y : ℚ) : ℕ := (scalarBits x + scalarBits y + 1) ^ 2

def cadd (x y : ℚ) : Counted ℚ := ⟨x + y, opCost x y⟩
def csub (x y : ℚ) : Counted ℚ := ⟨x - y, opCost x y⟩
def cmul (x y : ℚ) : Counted ℚ := ⟨x * y, opCost x y⟩
def cdiv (x y : ℚ) : Counted ℚ := ⟨x / y, opCost x y⟩
def cneg (x : ℚ) : Counted ℚ := ⟨-x, opCost x 0⟩
def cle (x y : ℚ) : Counted Bool := ⟨decide (x ≤ y), opCost x y⟩
def clt (x y : ℚ) : Counted Bool := ⟨decide (x < y), opCost x y⟩

@[simp] lemma cadd_val (x y : ℚ) : (cadd x y).val = x + y := rfl
@[simp] lemma csub_val (x y : ℚ) : (csub x y).val = x - y := rfl
@[simp] lemma cmul_val (x y : ℚ) : (cmul x y).val = x * y := rfl
@[simp] lemma cdiv_val (x y : ℚ) : (cdiv x y).val = x / y := rfl
@[simp] lemma cneg_val (x : ℚ) : (cneg x).val = -x := rfl
@[simp] lemma cle_val (x y : ℚ) : (cle x y).val = decide (x ≤ y) := rfl
@[simp] lemma clt_val (x y : ℚ) : (clt x y).val = decide (x < y) := rfl
@[simp] lemma cadd_cost (x y : ℚ) : (cadd x y).cost = opCost x y := rfl
@[simp] lemma csub_cost (x y : ℚ) : (csub x y).cost = opCost x y := rfl
@[simp] lemma cmul_cost (x y : ℚ) : (cmul x y).cost = opCost x y := rfl
@[simp] lemma cdiv_cost (x y : ℚ) : (cdiv x y).cost = opCost x y := rfl
@[simp] lemma cneg_cost (x : ℚ) : (cneg x).cost = opCost x 0 := rfl
@[simp] lemma cle_cost (x y : ℚ) : (cle x y).cost = opCost x y := rfl
@[simp] lemma clt_cost (x y : ℚ) : (clt x y).cost = opCost x y := rfl

/-! ### Sizes -/

lemma Fits.mono {q : ℚ} {n m : ℕ} (h : Fits q n) (hnm : n ≤ m) : Fits q m := by
  obtain ⟨a,b,hb,e,x,y⟩ := h
  exact ⟨a,b,hb,e,x.trans (Nat.pow_le_pow_right (by decide) hnm),
    y.trans (Nat.pow_le_pow_right (by decide) hnm)⟩

lemma Fits.sub {q r : ℚ} {n m : ℕ} (h : Fits q n) (g : Fits r m) : Fits (q - r) (n+m+1) := by
  rw [sub_eq_add_neg]; exact h.add g.neg

/-- A natural number fits in as many bits as its value. -/
lemma Fits.natSelf (k : ℕ) : Fits (k : ℚ) k := Fits.nat Nat.lt_two_pow_self.le

lemma Fits.natLe {k n : ℕ} (h : k ≤ n) : Fits (k : ℚ) n := (Fits.natSelf k).mono h

lemma Fits.ofBits {q : ℚ} {n : ℕ} (h : scalarBits q ≤ n) : Fits q n := (Fits.of_bits q).mono h

lemma opCost_le {x y : ℚ} {a b : ℕ} (hx : Fits x a) (hy : Fits y b) :
    opCost x y ≤ (2 * (a+1) + 2 * (b+1) + 1) ^ 2 := by
  unfold opCost
  have h1 := hx.bits
  have h2 := hy.bits
  exact Nat.pow_le_pow_left (by omega) 2

lemma scalarBits_zero : scalarBits 0 = 2 := by simp [scalarBits]

lemma opCost_zero_le {x : ℚ} {a : ℕ} (hx : Fits x a) : opCost x 0 ≤ (2 * (a+1) + 3) ^ 2 := by
  unfold opCost
  have h1 := hx.bits
  rw [scalarBits_zero]
  exact Nat.pow_le_pow_left (by omega) 2

@[simp] lemma scalarBits_neg (q : ℚ) : scalarBits (-q) = scalarBits q := by
  simp [scalarBits]

lemma fits_of_over {q : ℚ} {D a b : ℕ} (hd : q.den ∣ D) (hD : 0 < D) (ha : D ≤ 2^a)
    (hb : |q| ≤ 2^b) : Fits q (a+b) := by
  obtain ⟨k,rfl⟩ := hd
  have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hD)
  have hden : (0:ℚ) < q.den := by exact_mod_cast q.den_pos
  refine ⟨q.num * k, (q.den * k : ℕ), by positivity, ?_, ?_, ?_⟩
  · push_cast
    rw [mul_div_mul_right _ _ (by positivity : (k:ℚ) ≠ 0), Rat.num_div_den]
  · have e : |q| * ((q.den * k : ℕ) : ℚ) = ((q.num * k).natAbs : ℚ) := by
      have hq : |q| = |(q.num : ℚ)| / q.den := by
        conv_lhs => rw [← Rat.num_div_den q]
        rw [abs_div, abs_of_pos hden]
      rw [hq, Int.natAbs_mul, Int.natAbs_natCast]
      push_cast
      rw [Nat.cast_natAbs, Int.cast_abs]
      field_simp
    have le : ((q.num * k).natAbs : ℚ) ≤ ((2^a * 2^b : ℕ) : ℚ) := by
      rw [← e]; push_cast
      rw [mul_comm ((2:ℚ)^a)]
      exact mul_le_mul hb (by exact_mod_cast ha) (by positivity) (by positivity)
    rw [pow_add]
    exact_mod_cast le
  · rw [Int.natAbs_natCast]
    exact ha.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right a b))

lemma Fits.abs_le {q : ℚ} {n : ℕ} (h : Fits q n) : |q| ≤ 2 ^ n := by
  obtain ⟨a,b,hb,rfl,x,y⟩ := h
  have hb' : (1:ℚ) ≤ |(b:ℚ)| := by exact_mod_cast Int.one_le_abs hb
  rw [abs_div, div_le_iff₀ (by positivity)]
  have ha : |(a:ℚ)| ≤ 2 ^ n := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast x
  calc |(a:ℚ)| ≤ 2 ^ n * 1 := by simpa using ha
    _ ≤ 2 ^ n * |(b:ℚ)| := by gcongr

lemma opCost_le' {x y : ℚ} {a b G : ℕ} (hx : Fits x a) (hy : Fits y b) (ha : a ≤ G) (hb : b ≤ G) :
    opCost x y ≤ (4 * G + 5) ^ 2 :=
  (opCost_le hx hy).trans (Nat.pow_le_pow_left (by omega) 2)

/-! ### Domination by powers -/

/-- `x ≤ T^a * E^b`, with the exponents determined by the syntactic form of `x`. -/
class Pw (T E x : ℕ) (a b : outParam ℕ) : Prop where
  le : x ≤ T ^ a * E ^ b

namespace Pw
variable {T E x y a b a' b' : ℕ}

variable [hT : Fact (2 ≤ T)] [hE : Fact (1 ≤ E)]

lemma one_le_T : 1 ≤ T := le_trans (by decide) hT.out

instance add [Pw T E x a b] [Pw T E y a' b'] : Pw T E (x + y) (max a a' + 1) (max b b') where
  le := by
    have h1 : x ≤ T ^ (max a a') * E ^ (max b b') := (Pw.le (T := T) (E := E)).trans
      (Nat.mul_le_mul (Nat.pow_le_pow_right one_le_T (le_max_left _ _))
        (Nat.pow_le_pow_right hE.out (le_max_left _ _)))
    have h2 : y ≤ T ^ (max a a') * E ^ (max b b') := (Pw.le (T := T) (E := E)).trans
      (Nat.mul_le_mul (Nat.pow_le_pow_right one_le_T (le_max_right _ _))
        (Nat.pow_le_pow_right hE.out (le_max_right _ _)))
    calc x + y ≤ 2 * (T ^ (max a a') * E ^ (max b b')) := by omega
      _ ≤ T * (T ^ (max a a') * E ^ (max b b')) := Nat.mul_le_mul_right _ hT.out
      _ = _ := by rw [pow_succ]; ring

instance mul [Pw T E x a b] [Pw T E y a' b'] : Pw T E (x * y) (a + a') (b + b') where
  le := by
    calc x * y ≤ (T ^ a * E ^ b) * (T ^ a' * E ^ b') :=
          Nat.mul_le_mul (Pw.le (T := T) (E := E)) (Pw.le (T := T) (E := E))
      _ = _ := by rw [pow_add, pow_add]; ring

instance pow (k : ℕ) [Pw T E x a b] : Pw T E (x ^ k) (a * k) (b * k) where
  le := by
    calc x ^ k ≤ (T ^ a * E ^ b) ^ k := Nat.pow_le_pow_left (Pw.le (T := T) (E := E)) k
      _ = _ := by rw [mul_pow, pow_mul, pow_mul]

omit hE in
lemma ofLit (n k : ℕ) (h : n ≤ 2 ^ k) : Pw T E n k 0 where
  le := by
    rw [pow_zero, mul_one]
    exact h.trans (Nat.pow_le_pow_left hT.out _)

instance lit0 : Pw T E 0 0 0 := ofLit 0 0 (by decide)
instance lit1 : Pw T E 1 0 0 := ofLit 1 0 (by decide)
instance lit2 : Pw T E 2 1 0 := ofLit 2 1 (by decide)
instance lit3 : Pw T E 3 2 0 := ofLit 3 2 (by decide)
instance lit4 : Pw T E 4 2 0 := ofLit 4 2 (by decide)
instance lit5 : Pw T E 5 3 0 := ofLit 5 3 (by decide)
instance lit6 : Pw T E 6 3 0 := ofLit 6 3 (by decide)
instance lit7 : Pw T E 7 3 0 := ofLit 7 3 (by decide)
instance lit8 : Pw T E 8 3 0 := ofLit 8 3 (by decide)
instance lit9 : Pw T E 9 4 0 := ofLit 9 4 (by decide)
instance lit10 : Pw T E 10 4 0 := ofLit 10 4 (by decide)
instance lit11 : Pw T E 11 4 0 := ofLit 11 4 (by decide)
instance lit12 : Pw T E 12 4 0 := ofLit 12 4 (by decide)
instance lit13 : Pw T E 13 4 0 := ofLit 13 4 (by decide)
instance lit14 : Pw T E 14 4 0 := ofLit 14 4 (by decide)
instance lit15 : Pw T E 15 4 0 := ofLit 15 4 (by decide)
instance lit16 : Pw T E 16 4 0 := ofLit 16 4 (by decide)
instance lit17 : Pw T E 17 5 0 := ofLit 17 5 (by decide)
instance lit18 : Pw T E 18 5 0 := ofLit 18 5 (by decide)
instance lit19 : Pw T E 19 5 0 := ofLit 19 5 (by decide)
instance lit20 : Pw T E 20 5 0 := ofLit 20 5 (by decide)
instance lit21 : Pw T E 21 5 0 := ofLit 21 5 (by decide)
instance lit22 : Pw T E 22 5 0 := ofLit 22 5 (by decide)
instance lit23 : Pw T E 23 5 0 := ofLit 23 5 (by decide)
instance lit24 : Pw T E 24 5 0 := ofLit 24 5 (by decide)
instance lit25 : Pw T E 25 5 0 := ofLit 25 5 (by decide)
instance lit26 : Pw T E 26 5 0 := ofLit 26 5 (by decide)
instance lit27 : Pw T E 27 5 0 := ofLit 27 5 (by decide)
instance lit28 : Pw T E 28 5 0 := ofLit 28 5 (by decide)
instance lit29 : Pw T E 29 5 0 := ofLit 29 5 (by decide)
instance lit30 : Pw T E 30 5 0 := ofLit 30 5 (by decide)
instance lit31 : Pw T E 31 5 0 := ofLit 31 5 (by decide)
instance lit32 : Pw T E 32 5 0 := ofLit 32 5 (by decide)
instance lit33 : Pw T E 33 6 0 := ofLit 33 6 (by decide)
instance lit48 : Pw T E 48 6 0 := ofLit 48 6 (by decide)
instance lit64 : Pw T E 64 6 0 := ofLit 64 6 (by decide)
instance lit128 : Pw T E 128 7 0 := ofLit 128 7 (by decide)
instance lit256 : Pw T E 256 8 0 := ofLit 256 8 (by decide)

omit hT hE in
lemma bound (T E x : ℕ) {a b : ℕ} [Pw T E x a b] {k l : ℕ} (hT : 2 ≤ T) (hE : 1 ≤ E)
    (ha : a ≤ k) (hb : b ≤ l) : x ≤ T ^ k * E ^ l :=
  (Pw.le (T := T) (E := E)).trans (Nat.mul_le_mul (Nat.pow_le_pow_right (le_trans (by decide) hT) ha)
    (Nat.pow_le_pow_right hE hb))

omit hT hE in
lemma bound1 (T x : ℕ) {a b : ℕ} [Pw T 1 x a b] {k : ℕ} (hT : 2 ≤ T) (ha : a ≤ k) :
    x ≤ T ^ k :=
  (bound T 1 x (a := a) (b := b) (k := k) (l := b) hT le_rfl ha le_rfl).trans_eq (by simp)

end Pw

end ThresholdCounting
