module
public import LinearDyadic

@[expose] public section
namespace PartialComposition.Secret.Linear

/-- The `w` bits starting at little-endian offset `a`. -/
def window (x a w : ℕ) := x / 2^a % 2^w

theorem window_inside (x a w b v : ℕ) (h : b+v ≤ w) :
    window (window x a w) b v = window x (a+b) v := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  unfold window
  rw [Nat.add_assoc b, pow_add 2 b, Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_add_right v d)),
    Nat.div_div_eq_div_mul, pow_add 2 a]

theorem window_bits {x y a w : ℕ}
    (h : ∀ j : ℕ, j < w → x / 2^(a+j) % 2 = y / 2^(a+j) % 2) :
    window x a w = window y a w := by
  let pack (z : ℕ) : Fin (2^w) := ⟨window z a w, Nat.mod_lt _ (by positivity)⟩
  suffices pack x = pack y from congrArg Fin.val this
  apply (finFunctionFinEquiv (m := 2) (n := w)).symm.injective
  funext j
  apply Fin.ext
  change window (window x a w) j.val 1 = window (window y a w) j.val 1
  rw [window_inside _ _ _ _ _ j.isLt, window_inside _ _ _ _ _ j.isLt]
  exact h j.val j.isLt

theorem window_bit {N : ℕ} {l : List ℕ} (b : Fin (indexBits N l) → Bool)
    (j : Fin (indexBits N l)) : (bitIndex N l b).val / 2^j.val % 2 = (b j).toNat := by
  have digit := congrFun ((bitIndex N l).symm_apply_apply b) j
  rw [← digit]
  exact (by decide : ∀ i : Fin 2, i.val = (finTwoEquiv i).toNat)
    (finFunctionFinEquiv.symm (finCongr (termCount_dyadic N l) (bitIndex N l b)) j)

/-- Read exactly `w` little-endian coordinates starting at `a`. -/
def readField (b : ℕ → Bool) (a w : ℕ) : ℕ :=
  (finFunctionFinEquiv (fun j : Fin w => finTwoEquiv.symm (b (a+j.val)))).val

theorem readField_spec (x a w : ℕ) :
    readField (fun j => (x / 2^j % 2 == 1)) a w = window x a w := by
  let z : Fin (2^w) := ⟨window x a w, Nat.mod_lt _ (by positivity)⟩
  unfold readField
  change _ = z.val
  apply congrArg Fin.val
  apply finFunctionFinEquiv.eq_symm_apply.mp
  funext j
  apply finTwoEquiv.symm_apply_eq.mpr
  change (x / 2^(a+j.val) % 2 == 1) = finTwoEquiv (finFunctionFinEquiv.symm z j)
  rw [(by decide : ∀ i : Fin 2, finTwoEquiv i = (i.val == 1))]
  change _ = (window (window x a w) j.val 1 == 1)
  rw [window_inside _ _ _ _ _ j.isLt]
  rfl

theorem readField_congr {b c : ℕ → Bool} {a w : ℕ}
    (h : ∀ j : ℕ, j < w → b (a+j) = c (a+j)) :
    readField b a w = readField c a w := by
  unfold readField
  exact congrArg Fin.val (congrArg finFunctionFinEquiv
    (funext fun j => congrArg finTwoEquiv.symm (h j.val j.isLt)))

#check readField
#print axioms readField
#check readField_spec
#print axioms readField_spec
#check readField_congr
#print axioms readField_congr
#check window
#print axioms window
#check window_inside
#print axioms window_inside
#check window_bits
#print axioms window_bits
#check window_bit
#print axioms window_bit
end PartialComposition.Secret.Linear
