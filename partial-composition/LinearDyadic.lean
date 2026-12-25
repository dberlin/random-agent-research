module
public import LinearMaterialize

@[expose] public section
namespace PartialComposition.Secret.Linear

variable {N n : ℕ} {P : Printed n}

/-- Bits for the old literal's slot, including the unique initial slot. -/
def weightBits (a : ℕ) : List ℕ → ℕ
  | [] => 0
  | t :: l => 3 + 2*(t+12) + ((t :: l).length*a + (t :: l).sum)

theorem weight_dyadic (a : ℕ) (l : List ℕ) : weight a l = 2^weightBits a l := by
  cases l with
  | nil => rfl
  | cons t l =>
    rw [weight, alphabet, degree, weightBits, pow_add 2 (3 + 2*(t+12)), pow_add 2 3]
    rfl

/-- Slot, pattern and within-half symbols for a single old occurrence. -/
def radixBits (N t : ℕ) (l : List ℕ) :=
  weightBits (bits N) l + ((groups N - labels N) + (2*t+23)*groups N)

theorem radix_dyadic (N t : ℕ) (l : List ℕ) : radix N t l = 2^radixBits N t l := by
  have half : alphabet t / 2 = 2^(2*t+23) := by
    rw [alphabet, show 2*(t+12) = 2*t+23+1 by omega, pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  rw [radix, weight_dyadic, half, radixBits, pow_add 2 (weightBits (bits N) l),
    pow_add 2 (groups N - labels N), pow_mul 2 (2*t+23)]

/-- One seed bit followed by a fixed-length block for each old occurrence. -/
def indexBits (N : ℕ) : List ℕ → ℕ
  | [] => 1
  | t :: l => indexBits N l + radixBits N t l * groups N ^ l.length

theorem termCount_dyadic (N : ℕ) (l : List ℕ) : termCount N l = 2^indexBits N l := by
  induction l with
  | nil => rfl
  | cons t l ih => rw [termCount, ih, radix_dyadic, indexBits, pow_add, pow_mul]

theorem indexBits_pos (N : ℕ) (l : List ℕ) : 0 < indexBits N l := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons t l ih => rw [indexBits]; exact Nat.add_pos_left ih _

/-- Little-endian bit strings: coordinate zero is least significant. -/
def bitIndex (N : ℕ) (l : List ℕ) : (Fin (indexBits N l) → Bool) ≃ Fin (termCount N l) :=
  (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv.symm).trans
    (finFunctionFinEquiv.trans (finCongr (termCount_dyadic N l).symm))

private theorem seed_digit (N : ℕ) (l : List ℕ) (i : Fin (termCount N l)) :
    colorAt N l (unpack N l i) = ((i.val / 2^(indexBits N l - 1) % 2) == 1) := by
  induction l with
  | nil =>
    rw [colorAt, unpack, indexBits]
    exact (by decide : ∀ j : Fin 2, finTwoEquiv j = ((j.val / 2^(1-1) % 2) == 1)) i
  | cons t l ih =>
    change colorAt N l (unpack N l (finProdFinEquiv.symm i).1) = _
    rw [ih]
    change ((i.val / (radix N t l ^ (groups N ^ l.length)) / 2^(indexBits N l - 1) % 2) == 1) = _
    have h := indexBits_pos N l
    rw [Nat.div_div_eq_div_mul, radix_dyadic, ← pow_mul, ← pow_add, indexBits,
      show radixBits N t l * groups N ^ l.length + (indexBits N l - 1) =
        indexBits N l + radixBits N t l * groups N ^ l.length - 1 by omega]

/-- The seed carried through all stages is the most significant bit. -/
theorem bitIndex_seed (N : ℕ) (l : List ℕ) (b : Fin (indexBits N l) → Bool) :
    colorAt N l (unpack N l (bitIndex N l b)) =
      b ⟨indexBits N l - 1, Nat.sub_lt (indexBits_pos N l) Nat.one_pos⟩ := by
  rw [seed_digit]
  exact congrFun ((bitIndex N l).symm_apply_apply b)
    ⟨indexBits N l - 1, Nat.sub_lt (indexBits_pos N l) Nat.one_pos⟩

theorem Access.indexBits_bounds (a : Access N (plan N) P) (large : 16 ≤ depth N)
    (size : P.size ≤ 2^(80 * P.width)) :
    let w := groups N ^ (plan N).length
    31*w ≤ indexBits N (plan N) ∧ indexBits N (plan N) ≤ 80*w := by
  obtain ⟨_, _, head, _, _, total, _⟩ := plan_spec large
  obtain ⟨width, _, low, high, _⟩ := a.resources large head total.le size
  rw [width, termCount_dyadic] at low high
  exact ⟨(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp low,
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp high⟩

#check weight_dyadic
#print axioms weight_dyadic
#check radix_dyadic
#print axioms radix_dyadic
#check termCount_dyadic
#print axioms termCount_dyadic
#check indexBits_pos
#print axioms indexBits_pos
#check bitIndex
#print axioms bitIndex
#check bitIndex_seed
#print axioms bitIndex_seed
#check Access.indexBits_bounds
#print axioms Access.indexBits_bounds
end PartialComposition.Secret.Linear
