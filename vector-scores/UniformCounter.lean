module

public import AC0Family

@[expose] public section

/-!
Typed counters for a write-only transducer. A range counter runs from zero to its
exclusive bound. Sums concatenate traversals, products use a nested loop. A block
counter is a little-endian array of `n` words of `w` bits, traversed by increment
with carry. `atIndex` below specifies the streaming order by quotient/remainder;
it is not an enumeration chosen using `Fintype`. The bound includes the terminal
counter value. No set of records is stored by the printer.
-/
namespace VectorScores.Printer

inductive Counter : Type → Type 1 where
  | unit : Counter Unit
  | bit : Counter Bool
  | bits : Counter (Fin 3 → Bool)
  | range (n : ℕ) : Counter (Fin n)
  | blocks (n w : ℕ) : Counter (Fin n → Fin (2 ^ w))
  | pair {A B : Type} : Counter A → Counter B → Counter (A × B)
  | either {A B : Type} : Counter A → Counter B → Counter (A ⊕ B)

namespace Counter

variable {A : Type}

def limit : {T : Type} → Counter T → ℕ
  | _, .unit => 1
  | _, .bit => 2
  | _, .bits => 2 ^ 3
  | _, .range n => n
  | _, .blocks n w => (2 ^ w) ^ n
  | _, .pair a b => limit a * limit b
  | _, .either a b => limit a + limit b

def width : {T : Type} → Counter T → ℕ
  | _, .unit => 1
  | _, .bit => 1
  | _, .bits => 3
  | _, .range n => Nat.size n
  | _, .blocks n w => w * n
  | _, .pair a b => width a + width b
  | _, .either a b => width a + width b + 1

def boolCode : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := decide (i = 1)
  left_inv := by decide
  right_inv := by decide

/-- Mixed-radix ranking. Its inverse uses only tag comparisons, quotient and remainder. -/
def rank : {T : Type} → (c : Counter T) → T ≃ Fin c.limit
  | _, .unit => (⟨fun _ => 0, fun _ => (), fun _ => rfl, fun _ => Subsingleton.elim _ _⟩ :
      Unit ≃ Fin 1)
  | _, .bit => boolCode
  | _, .bits => (Equiv.arrowCongr (Equiv.refl _) boolCode).trans finFunctionFinEquiv
  | _, .range n => Equiv.refl (Fin n)
  | _, .blocks _ _ => finFunctionFinEquiv
  | _, .pair a b => (Equiv.prodCongr (rank a) (rank b)).trans finProdFinEquiv
  | _, .either a b => (Equiv.sumCongr (rank a) (rank b)).trans finSumFinEquiv

def atIndex (c : Counter A) (i : Fin c.limit) : A := c.rank.symm i

theorem covers (c : Counter A) : Function.Surjective c.atIndex := c.rank.symm.surjective

theorem capacity (c : Counter A) : c.limit ≤ 2 ^ c.width := by
  induction c with
  | unit | bit | bits => decide
  | range n => exact (Nat.lt_size_self _).le
  | blocks n w => exact (pow_mul 2 w n).symm.le
  | pair a b ha hb =>
    rw [limit, width, pow_add]
    exact Nat.mul_le_mul ha hb
  | either a b ha hb =>
    rw [limit, width, pow_succ, mul_two]
    exact Nat.add_le_add (ha.trans (Nat.pow_le_pow_right (by decide) (by omega)))
      (hb.trans (Nat.pow_le_pow_right (by decide) (by omega)))

/-- The loop test, including its terminating value, fits in one more bit. -/
theorem terminal (c : Counter A) : Nat.size c.limit ≤ c.width + 1 := by
  apply Nat.size_le.mpr
  exact lt_of_le_of_lt c.capacity (Nat.pow_lt_pow_right (by decide) (by omega))

end Counter

open Counter

/-- One tuple per gate in the ACircuit, in constructor order. -/
def gates (k m b w : ℕ) : Counter (Gate k m b 8 w) :=
  .either (.pair (.range (2 ^ k)) (.range (2 ^ k))) <|
  .either (.range (2 ^ k)) <|
  .either (.pair (.range 3) (.pair (.range m) (.range (2 ^ k)))) <|
  .either (.pair (.range 3) (.range m)) <|
  .either (.pair (.range m) .bits) <|
  .either (.range m) <|
  .either (.pair .bit (.pair (.range 9) (.pair (.range (b ^ 8)) (.range w)))) <|
  .either (.pair .bit (.pair (.range 8) (.pair (.range (b ^ 8)) (.blocks b w)))) <|
  .either (.pair .bit (.range (2 ^ w))) .unit

/-- One port counter per kind of gate. The extra unit slot at a bit gate is for a
leaf. The slot carries no wire at internal levels; conversely a leaf ignores all
block slots. -/
def ports {k m b w : ℕ} : Gate k m b 8 w → Σ T, Counter T
  | .inl _ => ⟨_, .bit⟩
  | .inr (.inl _) => ⟨_, .range (2 ^ k)⟩
  | .inr (.inr (.inl _)) => ⟨_, .either .unit (.range k)⟩
  | .inr (.inr (.inr (.inl _))) => ⟨_, .range (2 ^ k)⟩
  | .inr (.inr (.inr (.inr (.inl _)))) => ⟨_, .range 3⟩
  | .inr (.inr (.inr (.inr (.inr (.inl _))))) => ⟨_, .bits⟩
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl _)))))) => ⟨_, .either .unit (.blocks b w)⟩
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl _))))))) =>
    ⟨_, .pair (.range b) (.range w)⟩
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl _)))))))) =>
    ⟨_, .either .unit (.range w)⟩
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr _)))))))) =>
    ⟨_, .pair .bit (.range (2 ^ w))⟩

/-- Left-to-right scan of a block counter. No list of partial sums is retained. -/
def scan {b w : ℕ} (c : Fin b → Fin (2 ^ w)) (i : ℕ) : ℕ :=
  ∑ r ∈ Finset.range i, if h : r < b then (c ⟨r,h⟩).val else 0

theorem scan_zero {b w : ℕ} (c : Fin b → Fin (2 ^ w)) : scan c 0 = 0 := by simp [scan]

theorem scan_step {b w : ℕ} (c : Fin b → Fin (2 ^ w)) (i : Fin b) :
    scan c (i.val + 1) = scan c i.val + (c i).val := by
  simp [scan, Finset.sum_range_succ, i.isLt]

theorem scan_done {b w : ℕ} (c : Fin b → Fin (2 ^ w)) : scan c b = ∑ i, (c i).val := by
  unfold scan
  rw [← Fin.sum_univ_eq_sum_range]
  simp

theorem scan_le {b w : ℕ} (c : Fin b → Fin (2 ^ w)) {i : ℕ} (hi : i ≤ b) :
    scan c i ≤ b * 2 ^ w := by
  calc scan c i ≤ ∑ _ ∈ Finset.range i, 2 ^ w := by
          apply Finset.sum_le_sum
          intro r _
          split
          · exact (Fin.isLt _).le
          · exact Nat.zero_le _
    _ = i * 2 ^ w := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hi

end VectorScores.Printer
