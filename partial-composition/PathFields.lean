module
public import LinearDyadic

@[expose] public section
namespace PartialComposition.Secret.Linear

/-- The high slot (of width zero initially), pattern, and little-endian symbol fields. -/
theorem digit_fields {N t : ℕ} {l : List ℕ} (d : Fin (radix N t l)) (j : Group N) :
    let a := digitAt N t l d
    let u := 2*t+23
    let h := u*groups N
    a.1.val = d.val / 2^(h+(groups N-labels N)) ∧
    a.2.1.val = d.val / 2^h % 2^(groups N-labels N) ∧
    (a.2.2 j).val = d.val / 2^(u*j.val) % 2^u := by
  have half : alphabet t / 2 = 2^(2*t+23) := by
    rw [alphabet, show 2*(t+12) = 2*t+23+1 by omega, pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  let b := alphabet t / 2
  let p := 2^(groups N-labels N)
  let s := b^groups N
  refine ⟨?_, ?_, ?_⟩
  · change d.val / (p*s) = _
    rw [pow_add, pow_mul, ← half, Nat.mul_comm p s]
  · change d.val % (p*s) / s = _
    rw [pow_mul, ← half, Nat.mul_comm p s, Nat.mod_mul_right_div_self]
  · change d.val % (p*s) % s / b^j.val % b = _
    have dvd : b^j.val * b ∣ s := by
      rw [← pow_succ]
      exact pow_dvd_pow b j.isLt
    rw [pow_mul, ← half, Nat.mod_mod_of_dvd _ (dvd_mul_left s p),
      ← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ dvd, Nat.mod_mul_right_div_self]

#check digit_fields
#print axioms digit_fields
end PartialComposition.Secret.Linear
